"""Diodes (docs/net-checker-spec.md §17): the ranges file's [diodes.<model>], D cards, the
trusted law in the float model against SPICE's D formula, the integer forms against the float
law, the refusals of every path but the Python reference's DC check, and the DC check end to end
on a temperature slice of the PTAT cell (specs/net/ptat_diode.*)."""
import math
from fractions import Fraction

import numpy as np
import pytest

from net import check, netlist, numeric, ranges, search
from net.fixed import D
from net.netlist import NetlistError
from net.ranges import RangesError

from net_certs import SPECS

DECK = (SPECS / "ptat_diode.sp").read_text()
TOML = (SPECS / "ptat_diode.toml").read_text()
K_Q = 1 / 11604.518121550082          # k_B/q in V/K (SI exact, as a float)


def load(toml=TOML, deck=DECK):
    rg = ranges.parse(toml)
    net = netlist.parse(deck, "<ptat>", models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


def test_loader_constants_and_ranged_is0():
    net, rg = load()
    dm = rg.diodes["dq"]
    assert dm.n == (1, 1) and dm.xti == (3, 1) and dm.eg == (111, 100)
    assert Fraction(*dm.lnis) == ranges.ln_at_d(Fraction(1, 10**11), "near")
    assert abs(Fraction(*dm.lnis) - Fraction(math.log(1e-11))) < Fraction(1, D)
    assert [e.name for e in net.diodes] == ["D1", "D2", "D3"]
    assert net.element("D2").value == (8, 1) and net.element("D1").value == (1, 1)
    assert check.Q_OVER_K == Fraction(1602176634, 10**28) / Fraction(1380649, 10**29)
    rr = ranges.parse(TOML.replace("is0_ua = 1e-11 ", "is0_ua = [0.5e-11, 2e-11] "))
    assert rr.diodes["dq"].lnis is None and rr.param_names[-1] == "lnis_dq"
    lo, hi = (Fraction(*v) for v in rr.sources["lnis_dq"])
    assert lo < Fraction(math.log(0.5e-11)) - Fraction(1, D) / 2
    assert hi > Fraction(math.log(2e-11)) + Fraction(1, D) / 2
    assert hi - lo < Fraction(math.log(4)) + Fraction(4, D)
    assert "lnis_dq" not in rr.deck_sources()


@pytest.mark.parametrize("edit, key", [
    ("n = 1\n", "diodes.dq.n"),                                 # missing
    ("is0_ua = 1e-11 ", "is0_ua = 0 #"),
    ("n = 1\n", "n = 0\n"),
    ("n = 1\n", "n = 1\nbv = 5\n"),
])
def test_loader_rejects(edit, key):
    text = TOML.replace(edit, "") if key.startswith("diodes") else TOML.replace(edit, key)
    with pytest.raises(RangesError):
        ranges.parse(text)


def test_is0_unit_keys():
    """is0_a (amperes) is is0_ua (µA) times 10⁶ exactly; a plain is0, both keys or neither
    is rejected, naming both keys."""
    ua = ranges.parse(TOML).diodes["dq"]
    a = ranges.parse(TOML.replace("is0_ua = 1e-11 ", "is0_a = 1e-17 ")).diodes["dq"]
    assert a == ua
    ar = ranges.parse(TOML.replace("is0_ua = 1e-11 ", "is0_a = [0.5e-17, 2e-17] "))
    ur = ranges.parse(TOML.replace("is0_ua = 1e-11 ", "is0_ua = [0.5e-11, 2e-11] "))
    assert ar.diodes == ur.diodes and ar.sources["lnis_dq"] == ur.sources["lnis_dq"]
    for edit in ("is0 = 1e-11 ", "is0_a = 1e-17\nis0_ua = 1e-11 ", "#"):
        with pytest.raises(RangesError, match="is0_a.*is0_ua"):
            ranges.parse(TOML.replace("is0_ua = 1e-11 ", edit))


def test_reserved_source_name():
    with pytest.raises(RangesError, match="lnis_"):
        ranges.parse(TOML.replace("[sources.vdd]", "[sources.lnis_x]\nvalue = [0, 1]\n\n"
                                  "[sources.vdd]"))


def test_d_cards():
    with pytest.raises(NetlistError, match="area must be positive"):
        load(deck=DECK.replace("D2 C  0  dq 8", "D2 C  0  dq -8"))
    with pytest.raises(NetlistError, match="no \\[diodes.dz\\]"):
        load(deck=DECK.replace("D3 E  0  dq 1", "D3 E  0  dz 1"))
    with pytest.raises(NetlistError, match="D card needs"):
        load(deck=DECK.replace("D3 E  0  dq 1", "D3 E  0"))
    with pytest.raises(NetlistError, match="not an unknown node"):
        load(toml=TOML.replace("E = 0.70", "Q = 0.70"))


def test_refusals():
    """Every path but the DC checks (the reference's, `prove`'s `dcx` module, test_dcx.py) and
    the dead check with branches (`checkDeadX`, test_dead.py) refuses a deck with diodes, and
    nothing that writes Lean drops them silently."""
    net, rg = load()
    why = netlist.checker_support(net, rg)
    assert why and "D1, D2, D3" in why
    assert netlist.checker_support(net, rg, reference=True) is None
    assert netlist.checker_support(net, rg, diodes=True) is None
    assert "spec §17" in check.plain_vals(net, rg)
    from net import vectors
    for f in (lambda: vectors.lean_inputs(net, rg),):
        with pytest.raises(ValueError, match="spec §17"):
            f()


def spice_diode(v, T, is0, area, xti=3.0, eg=1.11, n=1.0, T0=300.15):
    vt = n * K_Q * T
    isat = area * is0 * (T / T0) ** (xti / n) * math.exp(eg / (n * K_Q) * (1 / T0 - 1 / T))
    return isat * (math.exp(v / vt) - 1), isat * math.exp(v / vt) / vt


def test_float_law_is_spice():
    net, rg = load()
    m = numeric.Model(net, rg)
    rng = np.random.default_rng(3)
    p = numeric.nominal_params(net, rg)
    for dio in m.dio:
        area = math.exp(dio[5])
        for _ in range(300):
            v, T = rng.uniform(-0.3, 0.9), rng.uniform(233.15, 398.15)
            p[m.jT] = T
            I, g = m.diode(dio, v, p)
            Is, gs = spice_diode(v, T, 1e-11, area)
            assert I == pytest.approx(Is, rel=1e-9, abs=1e-25)
            assert g == pytest.approx(gs, rel=1e-9)


def test_integer_forms_enclose_the_float_law():
    """The root box's leaf data (passing or not): the integer residual forms (w = 0, no aux), at
    the centre (every ε = 0), contain the float residual there: |c − F| ≤ r."""
    net, rg = load(TOML.replace("lo_c = -40", "lo_c = 25").replace("hi_c = 125", "hi_c = 30"))
    box = check.root_box(net, rg)
    _, info = search.make_leaf(net, rg, box)
    leaf = check.Leaf(box=box, c0=info["c0"], S=info["S"], C=info["C"],
                      w=[max(1, int(v * D)) for v in info["w"]], regions=dict(info["sb"]["regions"]))
    st = check.Settings()
    _, (N, pr, th) = check.leaf_structure(net, rg, leaf, st)
    ar = check.IntAr(N, st.rule)
    P, TH, X = check.leaf_inputs(ar, net, rg, leaf.box, leaf.c0, leaf.S, None, pr, th)
    F, _, dev = check.circuit_forms(ar, net, rg, X, P, TH, leaf.regions, "F")
    m = numeric.Model(net, rg)
    pc = np.array([(lo + hi) / 2 / D for lo, hi in leaf.box])
    xc = np.array(leaf.c0) / D
    Ff = m.F(xc, pc)
    for i in range(len(net.nodes)):
        f = F[i]
        assert abs(f.c / D - Ff[i]) <= f.r / D + 1e-9, (net.nodes[i], f.c / D, Ff[i], f.r / D)


@pytest.mark.deprecated_pyref
def test_dc_check_on_a_slice(tmp_path):
    net, rg = load(TOML.replace("lo_c = -40", "lo_c = 25").replace("hi_c = 125", "hi_c = 30"))
    tree, stats, _ = search.build(net, rg, jobs=1, time_cap=120, log=lambda *a: None,
                                  ckpt_dir=str(tmp_path / "cert.json.parts"))
    from net import cert
    res = cert.check_cover(net, rg, tree, base=str(tmp_path))
    assert res.ok and res.leaves >= 1 and not res.failures
    m = numeric.Model(net, rg)
    lo = np.array([res.windows[nd][0] for nd in net.nodes]) / D
    hi = np.array([res.windows[nd][1] for nd in net.nodes]) / D
    for p in numeric.sample_points(rg, 60, 2):
        x = numeric.solve(net, rg, p, model=m)
        assert x is not None and np.all(x >= lo - 1e-9) and np.all(x <= hi + 1e-9)


def test_lean_inputs_with_diodes():
    """`lean_inputs(..., diodes=True)` (the vectors of NetCheck.Dev.checkCertX) writes the D
    cards as `diodes` in deck order with the §17.1 constants, not as `elems`; a ranged is0 is
    `lnIs := (.ext k)` with k the index of `lnis_dq` (the last parameter)."""
    from net import vectors
    net, rg = load()
    text = vectors.lean_inputs(net, rg, diodes=True)
    elems = text.split("elems := [")[1].split("]\n")[0]
    assert ".mos" in elems and "D1" not in elems
    dio = text.split("diodes := [")[1].split("\n\ndef ranges")[0]
    assert [ln.split('"')[1] for ln in dio.splitlines() if "name :=" in ln] == ["D1", "D2", "D3"]
    assert "(.const (16021766340 / 1380649 : Rat))" in dio    # c, the third value
    assert dio.count("(.const (0 / 1 : Rat))]") == 2         # lnA last: D1 and D3, area 1
    net, rg = load(TOML.replace("is0_ua = 1e-11 ", "is0_ua = [0.9e-11, 1.1e-11] "))
    k = list(rg.sources).index("lnis_dq")
    assert k == len(rg.sources) - 1
    assert vectors.lean_inputs(net, rg, diodes=True).count(f"vals := [(.ext {k}),") == 3
