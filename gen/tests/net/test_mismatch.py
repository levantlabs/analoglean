"""Mismatch: per-device gain factor δβ, the offset window [spec.offset], and the Pelgrom
front end (gen/net/pelgrom.py)."""
import dataclasses
from fractions import Fraction

import numpy as np
import pytest

from gen.net import cert, check, netlist, numeric, pelgrom, ranges, search
from gen.net.fixed import D

DECK = "specs/net/ota5_unity.sp"
BASE = "specs/net/ota5_unity_mm_base.toml"
RG = "specs/net/ota5_unity_mm.toml"


def load(path=RG):
    rg = ranges.load(path)
    net = netlist.load(DECK, models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


def test_pelgrom_derived_file_is_current(tmp_path):
    text, table = pelgrom.derive(DECK, BASE)
    assert open(RG, encoding="utf-8").read() == text
    # M1: W·L = 8 µm², A_vt = 5 mV·µm, k = 3: 3·5/√16 = 3.75 mV exactly; A_β = 1 %·µm: 0.75 %
    rg = ranges.load(RG)
    assert rg.param_range("M1.dvt0") == ((-375, 100000), (375, 100000)) or \
        tuple(Fraction(*x) for x in rg.param_range("M1.dvt0")) == (Fraction(-375, 100000),
                                                                   Fraction(375, 100000))
    lo, hi = (Fraction(*x) for x in rg.param_range("M3.dvt0"))
    # outward: the bound squared is at least k²·A²/(2·W·L), and one step less is not
    want2 = Fraction(9) * Fraction(5, 1000) ** 2 / 24
    assert hi ** 2 >= want2 and (hi - Fraction(1, 10 ** 6)) ** 2 < want2 and lo == -hi


def test_ranges_dbeta_and_offset_errors(tmp_path):
    base = open(RG, encoding="utf-8").read()
    p = tmp_path / "r.toml"
    p.write_text(base.replace("max_v = 0.02", "max_v = 0"))
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))
    p.write_text(base.replace('b = "vcm"', 'b = "OUT"'))           # a = b
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))
    for a, b in (('"XX"', '"vcm"'), ('"vdd"', '"vcm"'), ('"0"', '"vcm"')):
        p.write_text(base.replace('a = "OUT"', f"a = {a}"))      # unknown / no free terminal
        rg = ranges.load(str(p))
        with pytest.raises(netlist.NetlistError):
            netlist.validate_ranges(netlist.load(DECK, models=rg.models), rg)


def test_beta_off_ok_bound():
    net, rg = load()
    assert check.beta_off_ok(rg) == ""
    v = "M1.dbeta"
    bad = dataclasses.replace(rg, sources={**rg.sources, v: ((-3, 5), (3, 5))})
    assert "M1" in check.beta_off_ok(bad)


def test_pelgrom_audit_refuses_edited_range(tmp_path):
    net, rg = load()
    assert len(pelgrom.audit(net, rg)) == 6
    p = tmp_path / "r.toml"
    p.write_text(open(RG, encoding="utf-8").read().replace("dvt0 = [-0.003750, 0.003750]",
                                                          "dvt0 = [-0.003000, 0.003000]", 1))
    rg2 = ranges.load(str(p))
    with pytest.raises(pelgrom.PelgromError):
        pelgrom.audit(net, rg2)


def test_x_path_keying():
    from gen.net import prove
    net, rg = load()
    assert prove.x_path(net, rg)
    plain = dataclasses.replace(rg, dev_off={}, vars=[], offset=None, mismatch=None)
    assert not prove.x_path(net, plain)
    only_vt = dataclasses.replace(rg, offset=None,
                                  dev_off={k: v for k, v in rg.dev_off.items() if k[1] == "dvt0"})
    assert prove.x_path(net, only_vt)
    assert prove.unread_params(only_vt)        # the dbeta variables are then read by no device


def test_float_dbeta_scales_k():
    net, rg = load()
    m = numeric.Model(net, rg)
    p = np.array([float(Fraction(*a) + Fraction(*b)) / 2 for a, b in
                  (rg.param_range(nm) for nm in rg.param_names)])
    j = rg.param_names.index("M1.dbeta")
    dv = next(d for d in m.devs if d["name"] == "M1")
    p[j] = 0.01
    assert m.k0(dv, p) == pytest.approx(p[dv["jmu"]] * dv["wl"] * 1.01)


@pytest.fixture(scope="module")
def narrow(tmp_path_factory):
    """The derived ranges over a 1 °C slice, offset bound 30 mV."""
    net, rg = load()
    lo, hi = (Fraction(v) + ranges.KELVIN for v in (25, 26))
    rg = dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                             t_hi=(hi.numerator, hi.denominator),
                             offset=dataclasses.replace(rg.offset, max=(3, 100)))
    d = tmp_path_factory.mktemp("mm")
    tree, st, _ = search.build(net, rg, jobs=1, log=lambda *a: None,
                               ckpt_dir=str(d / "c.json.parts"))
    assert st.open_boxes == 0
    return net, rg, tree, str(d)


@pytest.mark.deprecated_pyref
def test_offset_cover_checks_and_is_sound_on_samples(narrow):
    net, rg, tree, base = narrow
    cr = check.check_cover(net, rg, tree, base=base)
    assert cr.ok and cr.offset is not None
    lo, hi = cr.offset[0] / D, cr.offset[1] / D
    assert -0.03 <= lo and hi <= 0.03
    # float samples (δβ and ΔVt included) lie inside the proven hull
    s = numeric.sample(net, rg, n=200, seed=3)
    iO, jv = net.nodes.index("OUT"), rg.param_names.index("vcm")
    for p, x in zip(s["P"], s["X"]):
        if np.isnan(x[0]):
            continue
        assert lo - 1e-9 <= x[iO] - p[jv] <= hi + 1e-9


@pytest.mark.deprecated_pyref
def test_offset_tighter_bound_fails_the_same_cover(narrow):
    net, rg, tree, base = narrow
    rg2 = dataclasses.replace(rg, offset=dataclasses.replace(rg.offset, max=(1, 1000)))
    cr = check.check_cover(net, rg2, tree, base=base)
    assert not cr.ok and any("offset" in why for _p, why in cr.failures)


def test_beta_needs_slot0_gain_model():
    net, rg = load()
    assert "Slot0Gain" in check.beta_off_ok(dataclasses.replace(rg, device_model="bsimfit"))


@pytest.mark.deprecated_pyref
def test_diffxw_vectors(tmp_path):
    from gen.net import vectors
    text = vectors.diffxw_file(str(tmp_path))
    assert "betaOff := [(.ext 4), (.ext 6)" in text
    assert "NetCheck.betaOffOk netlist ranges = true" in text
    assert "[⟨.free 2, .rail 1, (-3 / 100 : Rat), (3 / 100 : Rat)⟩]" in text
    assert text.count("cert = false := by native_decide") >= 6
