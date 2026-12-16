"""Leaf and cover checks on a two-transistor mirror with a resistor load."""
import dataclasses
import math
import pathlib

import numpy as np
import pytest

from net import cert, check, netlist, numeric, ranges, search

MIRROR = """* mirror with resistor load
MB1 VBN VBN 0 0 nfet_01v8 W=4 L=1
M2  OUT VBN 0 0 nfet_01v8 W=8 L=1
R1  vdd OUT 10k
vdd vdd 0 1.8
iref vdd VBN 20u
.end
"""

RANGES = """
[temperature]
lo_c = 25
hi_c = 29
ref_c = 27
[process.n]
mucox = [295, 305]
vt0 = [0.42, 0.43]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.08
[process.p]
mucox = [63, 77]
vt0 = [0.50, 0.55]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.10
[sources.vdd]
value = [1.79, 1.81]
[sources.iref]
value = [19.9, 20.1]
[spec]
margin = 0.02
d_min = 0.02
triode_by_design = []
[models]
nfet_01v8 = { pol = "n" }
pfet_01v8 = { pol = "p" }
"""


@pytest.fixture(scope="module")
def mirror(tmp_path_factory):
    d = tmp_path_factory.mktemp("mirror")
    (d / "m.sp").write_text(MIRROR)
    (d / "m.toml").write_text(RANGES)
    rg = ranges.load(d / "m.toml")
    net = netlist.load(d / "m.sp", models=rg.models)
    return net, rg


@pytest.fixture(scope="module")
def leaf(mirror):
    net, rg = mirror
    lf, diag = search.make_leaf(net, rg, check.root_box(net, rg))
    assert lf is not None, diag
    return lf


def test_numeric_solution(mirror):
    net, rg = mirror
    p = numeric.nominal_params(net, rg)
    x = numeric.solve(net, rg, p)
    i = net.nodes.index("OUT")
    # 40 µA through 10 kΩ, plus about 6 % from lambda (vds 1.4 V against 0.5 V)
    assert x[i] == pytest.approx(1.8 - 0.01 * 40 * 1.06, abs=0.01)


def test_numeric_matches_level1t(mirror):
    from models import level1t
    net, rg = mirror
    p = numeric.nominal_params(net, rg)
    T = p[rg.param_names.index("T")]
    for bias in [(0.6, 0.5, 0.0), (0.6, 0.05, 0.1), (0.3, 0.5, 0.0), (0.7, -0.1, 0.0)]:
        prm = level1t.Params(k0=300.0 * 8, vt0=0.425, lam=0.08, eta=0.2, kappa=0.001,
                             T0=300.15)
        want = level1t.current(prm, T, bias)
        got = numeric.mos_current(300.0 * 8, 0.425, 0.2, 0.08, 0.001, 300.15,
                                  (T / 300.15) ** -1.5, T, *bias)
        assert got == pytest.approx(want, rel=1e-12, abs=1e-15)


@pytest.mark.deprecated_pyref
def test_leaf_passes(mirror, leaf):
    net, rg = mirror
    res = check.check_leaf(net, rg, leaf)
    assert res.ok, res.reason
    assert res.ops > 0
    assert res.headroom["M2"] >= 20 * 10**9      # >= 0.02 V at D = 10**12


@pytest.mark.deprecated_pyref
@pytest.mark.parametrize("rule,aux", [("plain", True), ("tight", False), ("tight", True)])
def test_leaf_passes_in_every_variant(mirror, rule, aux):
    net, rg = mirror
    lf, info = search.make_leaf(net, rg, check.root_box(net, rg), rule=rule, aux=aux)
    assert lf is not None, info["status"]
    res = check.check_leaf(net, rg, lf, check.Settings(rule=rule, aux=aux))
    assert res.ok, res.reason


@pytest.mark.deprecated_pyref
def test_float_twin_matches_integer_check(mirror, leaf):
    """The search's float twin and the integer check compute the same bound B."""
    net, rg = mirror
    res = check.check_leaf(net, rg, leaf)
    ctx = search.Ctx(net, rg, check.DEFAULT_RULE)      # the normative variant, as the leaf
    tw = search.twin_J(ctx, leaf.box, leaf.c0, leaf.S, leaf.C, leaf.w, leaf.regions)
    B = np.array(res.B2, dtype=float) / 10**24
    assert np.allclose(B, tw.B, rtol=1e-6, atol=1e-10)   # integer rounding only


@pytest.mark.deprecated_pyref
def test_leaf_with_doubled_preconditioner_fails(mirror, leaf):
    net, rg = mirror
    bad = dataclasses.replace(leaf, C=[[2 * v for v in row] for row in leaf.C])
    res = check.check_leaf(net, rg, bad)
    assert not res.ok
    assert "contraction" in res.reason or "self-map" in res.reason


@pytest.mark.deprecated_pyref
def test_leaf_with_wrong_region_fails_naming_device(mirror, leaf):
    net, rg = mirror
    bad = dataclasses.replace(leaf, regions={**leaf.regions, "M2": "triode"})
    res = check.check_leaf(net, rg, bad)
    assert not res.ok
    assert "M2" in res.reason and "triode" in res.reason


@pytest.mark.deprecated_pyref
def test_cover_of_two_leaves(mirror):
    net, rg = mirror
    box = check.root_box(net, rg)
    j = rg.param_names.index("vdd")
    lo, hi = box[j]
    at = (lo + hi) // 2
    b1 = list(box); b1[j] = (lo, at)
    b2 = list(box); b2[j] = (at, hi)
    l1, _ = search.make_leaf(net, rg, b1)
    l2, _ = search.make_leaf(net, rg, b2)
    tree = {"split": {"param": "vdd", "at": at}, "lo": {"leaf": l1}, "hi": {"leaf": l2}}
    res = check.check_cover(net, rg, tree)
    assert res.ok, res.failures
    assert res.leaves == 2
    assert set(res.windows) == set(net.nodes)
    assert all(r > 0 for r in res.isolation.values())
    # a split value outside the box is rejected
    bad = {"split": {"param": "vdd", "at": hi + 1}, "lo": {"leaf": l1}, "hi": {"leaf": l2}}
    assert not check.check_cover(net, rg, bad).ok


@pytest.mark.deprecated_pyref
def test_certificate_json_round_trip(mirror, leaf, tmp_path):
    net, rg = mirror
    tree = {"leaf": leaf}
    path = tmp_path / "c.json"
    search.write_cert(path, net, rg, tree)
    tree2, st, base = cert.read(path, net, rg)
    assert st == check.Settings()
    assert check.check_cover(net, rg, tree2, st, base=base).ok


@pytest.mark.deprecated_pyref
def test_cover_with_part_files(mirror, tmp_path):
    """A subtree stored in a part file is checked with the box its path gives."""
    import json
    net, rg = mirror
    box = check.root_box(net, rg)
    j = rg.param_names.index("iref")
    lo, hi = box[j]
    at = (lo + hi) // 2
    b1 = list(box); b1[j] = (lo, at)
    b2 = list(box); b2[j] = (at, hi)
    l1, _ = search.make_leaf(net, rg, b1)
    l2, _ = search.make_leaf(net, rg, b2)
    part = tmp_path / "c.json.parts" / "sub0000.json"
    part.parent.mkdir()
    part.write_text(json.dumps(search.tree_to_json({"leaf": l2})))
    tree = {"split": {"param": "iref", "at": at}, "lo": {"leaf": l1}, "hi": {"part": str(part)}}
    search.write_cert(tmp_path / "c.json", net, rg, tree)
    tree2, st, base = cert.read(tmp_path / "c.json", net, rg)
    assert tree2["hi"] == {"part": "c.json.parts/sub0000.json"}     # stored relative
    res, _ = cert.check_cover_parallel(net, rg, tree2, st, jobs=1, base=base)
    assert res.ok and res.leaves == 2, res.failures
    seq = check.check_cover(net, rg, tree2, st, base=base)
    assert seq.ok and seq.leaves == 2 and seq.ops == res.ops
    # a part placed under a malformed split must fail
    bad = {"split": {"param": "iref", "at": lo}, "lo": {"leaf": l1},
           "hi": {"part": "c.json.parts/sub0000.json"}}
    assert not cert.check_cover_parallel(net, rg, bad, st, base=base)[0].ok
    assert not check.check_cover(net, rg, bad, st, base=base).ok


@pytest.mark.deprecated_pyref
def test_search_with_task_hand_off_covers_ota5_slice(tmp_path, monkeypatch):
    """build() with tiny task budgets (many hand-offs, nested parts) gives a cover that
    check_cover_parallel accepts, with every leaf counted once and full volume."""
    import pathlib
    root = pathlib.Path(__file__).resolve().parents[3] / "specs" / "net"
    rg = ranges.load(root / "ota5_unity.toml")
    lo, hi = (ranges.Fraction(v) + ranges.KELVIN for v in (25, 29))
    rg = dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                             t_hi=(hi.numerator, hi.denominator))
    net = netlist.load(root / "ota5_unity.sp", models=rg.models)
    monkeypatch.setattr(search, "TASK_BOXES", 5)
    monkeypatch.setattr(search, "SPILL_LEAVES", 3)
    cpath = tmp_path / "c.json"
    # the linear plain variant needs ~36 leaves here (the normative check 2): enough hand-offs
    tree, st, info = search.build(net, rg, jobs=1, log=lambda s: None, rule="plain", aux=False,
                                  quad=False, ckpt_dir=str(cpath) + ".parts")
    assert info["tasks"] > 3 and st.open_boxes == 0
    assert info["covered"] == pytest.approx(1.0)
    search.write_cert(cpath, net, rg, tree, check.Settings("plain", False, False))
    with pytest.raises(cert.CertError, match="not the normative"):
        cert.read(cpath, net, rg)
    tree2, sett, base = cert.read(cpath, net, rg, allow_non_normative=True)
    res, _ = cert.check_cover_parallel(net, rg, tree2, sett, jobs=2, base=base)
    assert res.ok, res.failures[:3]
    assert res.leaves == st.leaves
    seq = check.check_cover(net, rg, tree2, sett, base=base)
    assert (seq.ok, seq.leaves, seq.ops, seq.windows, seq.isolation, seq.headroom) == \
        (res.ok, res.leaves, res.ops, res.windows, res.isolation, res.headroom)


@pytest.mark.deprecated_pyref
@pytest.mark.parametrize("rule,aux", [("plain", False), ("tight", True)])
def test_quadratic_residual_leaf_passes_and_twin_agrees(mirror, rule, aux):
    net, rg = mirror
    lf, info = search.make_leaf(net, rg, check.root_box(net, rg), rule=rule, aux=aux, quad=True)
    assert lf is not None, info["status"]
    st = check.Settings(rule=rule, aux=aux, quad=True)
    res = check.check_leaf(net, rg, lf, st)
    assert res.ok, res.reason
    rho = np.array(res.rho2, dtype=float) / 10**24
    # integer rounding (1e-12 per coefficient, amplified by k ~ 1e3 µA/V²) only
    assert np.allclose(rho, info["rho"], rtol=1e-4, atol=1e-12)
    # the quadratic residual bound is never larger than the affine one on the same leaf
    res_aff = check.check_leaf(net, rg, lf, check.Settings(rule=rule, aux=aux))
    assert all(q <= a + 10**6 for q, a in zip(res.rho2, res_aff.rho2))


@pytest.mark.deprecated_pyref
def test_wrong_cutoff_tag_is_rejected(mirror, leaf):
    """M2 conducts: a cutoff tag fails its guard -d > 0, and the reason names the device."""
    net, rg = mirror
    bad = dataclasses.replace(leaf, regions={**leaf.regions, "M2": "cutoff"})
    res = check.check_leaf(net, rg, bad)
    assert not res.ok and "M2" in res.reason and "cutoff" in res.reason


CUTOFF = MIRROR.replace(".end", """M3  X 0 0 0 nfet_01v8 W=1 L=1
R2  X 0 10k
I2  vdd X 1u
.end""")


@pytest.mark.deprecated_pyref
def test_cutoff_guard_requires_positive_vds(tmp_path):
    """M3 (gate at 0) is off; its drain X sits at 10 mV. The search's leaf passes. Moving the
    centre of X to -50 mV keeps -d > 0 true but makes vds > 0 fail (spec §6.3)."""
    (tmp_path / "c.sp").write_text(CUTOFF)
    # specs skip M3 (its d < 0 is below d_min by design here)
    (tmp_path / "c.toml").write_text(RANGES.replace("triode_by_design = []",
                                                    'triode_by_design = ["M3"]'))
    rg = ranges.load(tmp_path / "c.toml")
    net = netlist.load(tmp_path / "c.sp", models=rg.models)
    lf, info = search.make_leaf(net, rg, check.root_box(net, rg))
    assert lf is not None, info["status"]
    assert lf.regions["M3"] == "cutoff"
    assert check.check_leaf(net, rg, lf).ok
    i = net.nodes.index("X")
    c0 = list(lf.c0)
    c0[i] = -50 * 10**9
    res = check.check_leaf(net, rg, dataclasses.replace(lf, c0=c0))
    assert not res.ok and res.failed == "region"
    assert "M3" in res.reason and "vds > 0" in res.reason


@pytest.mark.deprecated_pyref
def test_negative_eta_is_rejected(tmp_path):
    """The semantics assumes eta >= 0: a box with a negative eta lower bound fails 'structure'."""
    (tmp_path / "m.sp").write_text(MIRROR)
    (tmp_path / "m.toml").write_text(RANGES.replace("eta = [0.15, 0.25]\nkappa = 0.001\nlambda0 = 0.08",
                                                    "eta = [-0.05, 0.25]\nkappa = 0.001\nlambda0 = 0.08"))
    rg = ranges.load(tmp_path / "m.toml")
    net = netlist.load(tmp_path / "m.sp", models=rg.models)
    lf, info = search.make_leaf(net, rg, check.root_box(net, rg))
    assert lf is not None, info["status"]
    res = check.check_leaf(net, rg, lf)
    assert not res.ok and res.failed == "structure" and "n.eta" in res.reason
