"""All DC states (docs/net-checker-spec.md §14): the [states] ranges form, the corner
enclosure (orientation first) and the derivative hull against the float semantics, a latch
certificate from the producer, tampered variants, and the NS1 text."""
import copy
import pathlib
import random

import pytest

from net import check, netlist, ranges, states, states_search
from net.pyref_gen import states_vectors
from net.fixed import D
from net.ranges import RangesError

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
LATCH_SP = SPECS / "latch.sp"
LATCH = (SPECS / "latch.toml").read_text()
# narrow temperature and supply so the test cover is small
NARROW = LATCH.replace("lo_c = -40\nhi_c = 125", "lo_c = 20\nhi_c = 35").replace(
    "value = [1.75, 1.85]", "value = [1.79, 1.81]")


def load(text):
    rg = ranges.parse(text)
    net = netlist.load(LATCH_SP, models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


@pytest.fixture(scope="module")
def latch():
    net, rg = load(NARROW)
    tree, st = states_search.produce(net, rg, slope="mvt", time_cap=120)
    return net, rg, tree, st


# ------------------------------------------------------------------ ranges form

def test_states_table_parsed():
    from fractions import Fraction as F
    rg = ranges.parse(LATCH)
    assert rg.states.box == (F(-1, 10), F(195, 100))
    assert len(rg.states.windows) == 3
    assert rg.states.windows[2]["X"] == (F(46, 100), F(99, 100))


def test_states_sample_n():
    assert ranges.parse(LATCH).states.sample_n is None
    rg = ranges.parse(LATCH.replace("box = [-0.1, 1.95]", "box = [-0.1, 1.95]\nsample_n = 100"))
    assert rg.states.sample_n == 100


@pytest.mark.parametrize("edit, key", [
    ("box = [-0.1, 1.95]", "box = [-0.1, 1.95]\nextra = 1"),
    ("box = [-0.1, 1.95]", "box = [-0.1]"),
    ("box = [-0.1, 1.95]", "box = [-0.1, 1.95]\nsample_n = 0"),
    ("box = [-0.1, 1.95]", "box = [-0.1, 1.95]\nsample_n = 2.5"),
    ("box = [-0.1, 1.95]", "box = [-0.1, 1.95]\nsample_n = true"),
])
def test_states_table_rejected(edit, key):
    with pytest.raises(RangesError):
        ranges.parse(LATCH.replace(edit, key))


def test_states_not_with_gain():
    text = LATCH.replace("[spec]\n", "[spec]\ngain = { break = \"M1.g\", min = 1 }\n")
    with pytest.raises(RangesError):
        ranges.parse(text)


@pytest.mark.parametrize("old, new, msg", [
    ("{ X = [0.46, 0.99], Y = [0.46, 0.99] }", "{ X = [0.46, 0.99], Z = [0.46, 0.99] }",
     "free nodes"),
    ("{ X = [0.46, 0.99], Y = [0.46, 0.99] }", "{ X = [0.40, 1.2], Y = [0.40, 1.2] }",
     "not apart"),
    ("box = [-0.1, 1.95]", "box = [-0.1, 1.9]", "not inside the box"),
    ("eta = [0.15, 0.25]\nkappa", "eta = [-0.01, 0.25]\nkappa", "eta"),
    ("box = [-0.1, 1.95]", "box = [-0.1, 1.9500000000001]", "not exact at D"),
    ("box = [-0.1, 1.95]", "box = [1.95, -0.1]", "item 8"),
])
def test_statement_structure(old, new, msg):
    assert old in LATCH
    net, rg = load(LATCH.replace(old, new))
    with pytest.raises(states.StatesError, match=msg):
        states.statement(net, rg)


def _replace_elem(net, name, **kw):
    import dataclasses
    els = [dataclasses.replace(e, **kw) if e.name == name else e for e in net.elements]
    return dataclasses.replace(net, elements=els)


@pytest.mark.deprecated_pyref
def test_statement_checks_inputs_itself():
    """§14.3 items 1-7 are checked by states.statement, not only by the loaders."""
    import dataclasses
    net, rg = load(LATCH)
    m0 = net.mos[0]
    cases = [
        (net, dataclasses.replace(rg, sources={k: (v[1], v[0]) for k, v in rg.sources.items()}),
         "item 1"),
        (_replace_elem(net, m0.name, l=(0, 1)), rg, "item 2"),
        (_replace_elem(net, m0.name, wl=(-1, 1)), rg, "item 2"),
        (_replace_elem(net, m0.name, terminals=m0.terminals[:3] + (net.nodes[0],)), rg, "item 2"),
        (net, dataclasses.replace(rg, t0=(3 * 10**15 + 1, 10**13)), "item 3"),
    ]
    v0 = next(e for e in net.elements if e.kind == "V")
    cases.append((_replace_elem(net, v0.name, terminals=(v0.terminals[0], net.nodes[0])), rg,
                  "item 4"))
    r0 = next((e for e in net.elements if e.kind == "R"), None)
    if r0 is not None:
        cases.append((_replace_elem(net, r0.name, value=(0, 1)), rg, "item 5"))
    pr = dict(rg.process)
    pr["p"] = dict(pr["p"], mucox=((-1, 1), pr["p"]["mucox"][1]))
    cases.append((net, dataclasses.replace(rg, process=pr), "item 6"))
    pr = dict(rg.process)
    pr["n"] = dict(pr["n"], lambda0=(-1, 100))
    cases.append((net, dataclasses.replace(rg, process=pr), "item 6"))
    Bq, Wq = states.statement_values(net, rg)
    for net2, rg2, msg in cases:
        with pytest.raises(states.StatesError, match=msg):
            states.statement(net2, rg2)
        assert states.check_states(net2, rg2, {"leaf": {"states": [], "xtree": {"excl": "X"}}}
                                   ).failed == "structure"
    with pytest.raises(states.StatesError, match="item 7"):
        states.statement(net, rg, Bq[:1], Wq)
    with pytest.raises(states.StatesError, match="item 7"):
        states.statement(net, rg, Bq, [Wq[0][:1]] + Wq[1:])


@pytest.mark.deprecated_pyref
def test_no_exception_escapes(latch):
    net, rg, tree, _ = latch
    for bad in ({}, {"leaf": {}}, {"leaf": {"states": None, "xtree": None}},
                {"split": {"param": "T", "at": "x"}, "lo": {}, "hi": {}}):
        r = states.check_states(net, rg, bad)
        assert not r.ok and r.failed
    import dataclasses
    rg2 = dataclasses.replace(rg, t0=(0, 1))
    r = states.check_states(net, rg2, tree)
    assert not r.ok and r.failed == "structure"


@pytest.mark.deprecated_pyref
def test_leaf_with_zero_temperature_rejected(latch):
    net, rg, tree, _ = latch
    B, W = states.statement(net, rg)
    leaf = tree
    while "split" in leaf:
        leaf = leaf["lo"]
    box = check.root_box(net, rg)
    jT = rg.param_names.index("T")
    box[jT] = (0, box[jT][1])
    f = states.check_param_leaf(net, rg, box, leaf["leaf"], B, W, "", states.StatesResult(False))
    assert f[0] == "structure" and "item 11" in f[1]


def test_no_orientation_is_a_region_rejection(latch):
    net, rg, tree, _ = latch
    B, W = states.statement(net, rg)
    leaf = tree
    box = check.root_box(net, rg)
    while "split" in leaf:
        j = rg.param_names.index(leaf["split"]["param"])
        box[j] = (box[j][0], leaf["split"]["at"])
        leaf = leaf["lo"]
    ln = states.LeafNums(net, rg, box)
    assert states.mvt_slopes(ln.dev[0], (D, -D), (0, D), (D, -D), (0, 0)) is None
    rec = leaf["leaf"]["states"][0]
    w = rec["wide"]
    n = len(net.nodes)
    cmin, cmax = states_vectors.malformed_hull(W[0], w)
    assert states.region_check(ln, rec, W[0], cmin, cmax) == "region-orient"


# ------------------------------------------------------------------ enclosures

def chan(vd, vg, vs, vb, k, vt0e, eta, lam):
    """Semantics.chanCur (NMOS-normalised, floats)."""
    if vs <= vd:
        d = vg - vs - (vt0e + eta * (vs - vb))
        if d <= 0:
            return 0.0
        x = vd - vs
        if x < d:
            return k * (d * x - x * x / 2) * (1 + lam * x)
        return k / 2 * d * d * (1 + lam * x)
    return -chan(vs, vg, vd, vb, k, vt0e, eta, lam)


def _dev(rng):
    kL = rng.uniform(100, 1000)
    lL = rng.uniform(0, 0.1)
    eL = rng.uniform(0, 0.2)
    tL = rng.uniform(0.3, 0.5)
    fx = lambda a, b: (int(a * D), int(b * D))
    return dict(k=fx(kL, kL * 1.2), lam=fx(lL, lL + 0.02), eta=fx(eL, eL + 0.05),
                vt=fx(tL, tL + 0.05), K=fx(-0.05, 0.05))


def _box(rng, straddle):
    c = rng.uniform(0, 1.5)
    iv = lambda a, w: (int(a * D), int((a + w) * D))
    d = iv(c, rng.uniform(0, 0.3))
    s = iv(c - rng.uniform(0, 0.2) if straddle else rng.uniform(0, 1.5), rng.uniform(0, 0.3))
    g = iv(rng.uniform(0, 1.8), rng.uniform(0, 0.4))
    b = iv(rng.uniform(-0.2, 0.0), rng.uniform(0, 0.1))
    return d, g, s, b


def _sample(rng, dv, box):
    u = lambda iv: rng.uniform(iv[0], iv[1]) / D
    pv = lambda iv: rng.uniform(iv[0], iv[1]) / D
    vd, vg, vs, vb = (u(iv) for iv in box)
    k, lam, eta = pv(dv["k"]), pv(dv["lam"]), pv(dv["eta"])
    vt0e = pv(dv["vt"]) - pv(dv["K"])
    return (vd, vg, vs, vb), (k, vt0e, eta, lam)


@pytest.mark.parametrize("straddle", [True, False])
def test_corner_encloses_semantics(straddle):
    """Orientation-first corner bounds hold on boxes where vd − vs changes sign (§14.6)."""
    rng = random.Random(7 + straddle)
    for _ in range(300):
        dv = _dev(rng)
        box = _box(rng, straddle)
        lo, hi = states.corner_nmos(dv, *box)
        for _ in range(40):
            (vd, vg, vs, vb), (k, vt0e, eta, lam) = _sample(rng, dv, box)
            i = chan(vd, vg, vs, vb, k, vt0e, eta, lam) * D
            assert lo - 1e-3 * D * 1e-6 <= i <= hi + 1e-3 * D * 1e-6


def test_fixed_gate_corner_would_be_unsound():
    """The pre-correction rule (gate at vgL for the lower bound) misses a reversed device."""
    dv = dict(k=(D * 500, D * 500), lam=(0, 0), eta=(0, 0), vt=(D // 2, D // 2), K=(0, 0))
    d, s, b = (0, 0), (D // 10, D // 10), (0, 0)          # reversed: vs > vd
    g = (D, 2 * D)
    lo, _ = states.corner_nmos(dv, d, g, s, b)
    i_true = chan(0.0, 2.0, 0.1, 0.0, 500, 0.5, 0, 0) * D    # gate high: most negative
    i_fixed = chan(0.0, 1.0, 0.1, 0.0, 500, 0.5, 0, 0) * D   # what vgL alone would give
    assert lo <= i_true + 1 and i_true < i_fixed


@pytest.mark.parametrize("rule", ["mvt", "dhull"])
def test_slopes_enclose_difference_quotients(rule):
    rng = random.Random(3)
    f = states.mvt_slopes if rule == "mvt" else states.dhull
    for _ in range(300):
        dv = _dev(rng)
        box = _box(rng, rng.random() < 0.5)
        parts = f(dv, *box)
        for _ in range(20):
            (vd, vg, vs, vb), (k, vt0e, eta, lam) = _sample(rng, dv, box)
            for t, (lo, hi) in enumerate(parts):
                v = [vd, vg, vs]
                iv = box[t]
                h = 1e-7
                if v[t] + h > iv[1] / D:
                    continue
                v2 = list(v); v2[t] += h
                q = (chan(*v2, vb, k, vt0e, eta, lam) - chan(*v, vb, k, vt0e, eta, lam)) / h
                assert lo / D - 1e-3 <= q <= hi / D + 1e-3


# ------------------------------------------------------------------ the latch

@pytest.mark.deprecated_pyref
def test_latch_produced_and_checked(latch):
    net, rg, tree, st = latch
    res = states.check_states(net, rg, tree, "mvt")
    assert res.ok, res.reason
    assert res.leaves == st["leaves"] >= 1
    assert states.check_states(net, rg, tree, "dhull").ok


@pytest.mark.deprecated_pyref
def test_latch_route_b_does_not_contract(latch):
    """Comparison: the global-L rule (Slope.Lsl, §14.13) fails on the latch."""
    net, rg, tree, _ = latch
    res = states.check_states(net, rg, tree, "lsl")
    assert not res.ok and res.failed == "region-contract"


def _first_leaf(tree):
    while "split" in tree:
        tree = tree["lo"]
    return tree["leaf"]


def _check(net, rg, tree):
    return states.check_states(net, rg, tree, "mvt")


@pytest.mark.deprecated_pyref
def test_tamper_removed_xtree_leaf(latch):
    net, rg, tree, _ = latch
    t = copy.deepcopy(tree)
    lf = _first_leaf(t)
    assert "split" in lf["xtree"]
    lf["xtree"] = lf["xtree"]["lo"]
    assert not _check(net, rg, t).ok


@pytest.mark.deprecated_pyref
def test_tamper_wrong_tag(latch):
    net, rg, tree, _ = latch
    t = copy.deepcopy(tree)
    lf = _first_leaf(t)
    node = lf["xtree"]
    while "split" in node:
        node = node["lo"]
    if "excl" in node:
        node.clear(); node["inside"] = 0
    else:
        node.clear(); node["excl"] = net.nodes[0]
    assert not _check(net, rg, t).ok


@pytest.mark.deprecated_pyref
def test_tamper_widened_region(latch):
    net, rg, tree, _ = latch
    t = copy.deepcopy(tree)
    rec = _first_leaf(t)["states"][2]
    rec["wide"] = [v * 4 for v in rec["wide"]]
    res = _check(net, rg, t)
    assert not res.ok and res.failed.startswith("region")


@pytest.mark.deprecated_pyref
def test_tamper_region_below_tube(latch):
    net, rg, tree, _ = latch
    t = copy.deepcopy(tree)
    rec = _first_leaf(t)["states"][0]
    rec["wide"] = [max(1, v // 2) for v in rec["w"]]
    res = _check(net, rg, t)
    assert not res.ok and res.failed == "region-exist"


@pytest.mark.deprecated_pyref
def test_window_that_misses_a_state(latch):
    net, rg, tree, _ = latch
    net2, rg2 = load(NARROW.replace("{ X = [1.0, 1.95], Y = [-0.1, 0.45] }",
                                    "{ X = [1.0, 1.5], Y = [-0.1, 0.45] }"))
    res = _check(net2, rg2, tree)
    assert not res.ok and res.failed == "region-window"


@pytest.mark.deprecated_pyref
def test_overlapping_windows(latch):
    net, rg, tree, _ = latch
    net2, rg2 = load(NARROW.replace("{ X = [0.46, 0.99], Y = [0.46, 0.99] }",
                                    "{ X = [0.30, 1.2], Y = [0.30, 1.2] }"))
    res = _check(net2, rg2, tree)
    assert not res.ok and res.failed == "structure"


@pytest.mark.deprecated_pyref
def test_box_that_cuts_a_state_off(latch):
    net, rg, tree, _ = latch
    text = NARROW.replace("box = [-0.1, 1.95]", "box = [-0.1, 1.7]").replace(
        "{ X = [1.0, 1.95], Y = [-0.1, 0.45] }", "{ X = [1.0, 1.7], Y = [-0.1, 0.45] }").replace(
        "{ X = [-0.1, 0.45], Y = [1.0, 1.95] }", "{ X = [-0.1, 0.45], Y = [1.0, 1.7] }")
    net2, rg2 = load(text)
    res = _check(net2, rg2, tree)
    # S_min's claim window is the box (§14.2): the DC record's tube leaves it first
    assert not res.ok and res.failed == "dc" and "claim" in res.reason


@pytest.mark.deprecated_pyref
def test_tamper_dc_record(latch):
    net, rg, tree, _ = latch
    t = copy.deepcopy(tree)
    rec = _first_leaf(t)["states"][1]
    rec["c0"] = [v + D // 100 for v in rec["c0"]]
    res = _check(net, rg, t)
    assert not res.ok and res.failed == "dc"


@pytest.mark.deprecated_pyref
def test_missing_state_record(latch):
    net, rg, tree, _ = latch
    t = copy.deepcopy(tree)
    _first_leaf(t)["states"].pop()
    res = _check(net, rg, t)
    assert not res.ok and res.failed == "structure"


def test_minspec_agrees_with_ranges_spec(latch):
    net, rg, tree, _ = latch
    B, _ = states.statement(net, rg)
    states_vectors.minspec_agrees(net, rg, tree, B)


def test_json_round_trip(latch, tmp_path):
    net, rg, tree, _ = latch
    p = tmp_path / "c.json"
    states.write(p, tree)
    assert states.read(p) == tree
    with pytest.raises(states.StatesError):
        states.from_json({"format": states.FORMAT, "slope": "dhull",
                          "tree": states.to_json(tree)["tree"]})


# ------------------------------------------------------------------ NS1 text

def test_ns1_text(latch):
    net, rg, tree, _ = latch
    s = states.to_text(tree, net, rg)
    r = states.parse_text(s)
    assert r is not None and r[:4] == (2, len(rg.param_names), 2, 3)
    assert states.parse_text(s.replace("NS1", "NS2", 1)) is None
    assert states.parse_text(s + " 0") is None
    assert states.parse_text(s[: len(s) // 2]) is None
    assert states.parse_text("NS1 2 8 2 3 P") is None


def test_vectors_states_generated():
    from net.pyref_gen import states_vectors
    text = states_vectors.states_file()
    assert text.count("example :") >= 250
    for nm in ("tWide", "tC", "tExclNode", "tInsideK", "tXCut", "tPCut", "tKShort", "pMagic",
               "pTrailing", "pTruncated", "pDeep", "pDeep200", "tXNodeN"):
        assert f"def {nm} : String" in text
    assert text.count("structOk netlist") >= 9
    assert "namespace NetCheckTests.States.Diode" in text
    assert "namespace NetCheckTests.States.Hand" in text and "devsOk" in text
    for frag in ("= some none", ").isNone = true", "-- region-orient", "netlistRails",
                 "netlistBulkFree", "netlistT0", "rangesSwapped", "rangesMuNeg", "T_lo = 0",
                 ".map NetCheck.States.slopeMat = some"):
        assert frag in text, frag


# ------------------------------------------------------------------ CLI

@pytest.mark.deprecated_pyref
def test_from_text_round_trip(latch):
    net, rg, tree, _ = latch
    text = states.to_text(tree, net, rg)
    t2 = states.from_text(text, net, rg)
    assert states.to_text(t2, net, rg) == text
    assert states.check_states(net, rg, t2).ok
    n = len(net.nodes)
    bad = text.replace(" E 0 ", f" E {n} ", 1)
    assert bad != text
    r = states.check_states(net, rg, states.from_text(bad, net, rg))
    assert not r.ok
    assert states.from_text("NS2" + text[3:], net, rg) is None


def test_cli_states(tmp_path):
    from net import cli
    toml = tmp_path / "latch.toml"
    toml.write_text(NARROW)
    out = tmp_path / "latch.ns1"
    # `--draft` is no longer required; an old command line that passes it still works
    assert cli.main(["states", str(LATCH_SP), str(toml), "--draft", "-o", str(out),
                     "--time-cap", "120"]) == 0
    assert cli.main(["states", str(LATCH_SP), str(toml), "-o", str(out),
                     "--time-cap", "120"]) == 0
    assert cli.main(["states", str(LATCH_SP), str(toml), "--check", str(out)]) == 0
    text = out.read_text()
    toks = text.split()
    i = toks.index("P") + 1                       # first c0 entry of the first record
    toks[i] = str(int(toks[i]) + 10**11)
    bad = tmp_path / "bad.ns1"
    bad.write_text(" ".join(toks) + "\n")
    assert cli.main(["states", str(LATCH_SP), str(toml), "--check", str(bad)]) == 1


def test_cli_states_lean_module(tmp_path):
    import re
    from net import cli, states_emit
    toml = tmp_path / "latch.toml"
    toml.write_text(NARROW)
    out, lean = tmp_path / "latch.ns1", tmp_path / "LatchStates.lean"
    assert cli.main(["states", str(LATCH_SP), str(toml), "--lean", str(lean)]) == 2
    assert cli.main(["states", str(LATCH_SP), str(toml), "-o", str(out),
                     "--lean", str(tmp_path / "bad-name.lean")]) == 2
    assert cli.main(["states", str(LATCH_SP), str(toml), "-o", str(out),
                     "--lean", str(lean), "--time-cap", "120"]) == 0
    text = lean.read_text()
    assert states_emit.audit(text) == []
    assert "namespace LatchStates" in text and text.rstrip().endswith("end LatchStates")
    assert "theorem schecked : NetCheck.checkSCert netlist ranges box windows scert = true" in text
    assert ("theorem states :\n    Net.AllStates netlist ranges (NetSound.States.boxF 2 box) "
            "(NetSound.States.winF 2 windows) :=") in text
    assert ".ncard = 3 := by" in text
    assert text.count("  native_decide\n") == 1        # one native_decide proof (schecked)
    body = text.split("-/\n", 1)[1]
    import hashlib
    assert re.search(r"body-sha256: ([0-9a-f]{64})", text).group(1) == \
        hashlib.sha256(body.encode()).hexdigest()
    assert states_emit.audit(text + "\nopen Foo\n") and \
        states_emit.audit(text.replace("theorem count :", "theorem count (x : Nat) :"))


def test_cli_states_lean_check(tmp_path):
    from net import cli
    toml = tmp_path / "latch.toml"
    toml.write_text(NARROW)
    out, lean = tmp_path / "latch.ns1", tmp_path / "LatchStates.lean"
    assert cli.main(["states", str(LATCH_SP), str(toml), "-o", str(out),
                     "--lean", str(lean), "--time-cap", "120"]) == 0
    assert cli.main(["states", "--lean-check", str(lean)]) == 0
    assert cli.main(["states", str(LATCH_SP), "--lean-check", str(lean)]) == 2
    good = lean.read_text()
    lean.write_text(good.replace("theorem count :", "theorem count  :"))
    assert cli.main(["states", "--lean-check", str(lean)]) == 1
    # a tampered certificate digit fails the reference check
    i = good.index('def scert : String := "') + len('def scert : String := "NS1 2 8 2 3 ')
    lean.write_text(good[:i] + good[i:].replace(" P ", " P 9", 1))
    assert cli.main(["states", "--lean-check", str(lean)]) == 1
    lean.write_text(good)
    toml.write_text(NARROW + "\n# edited\n")
    assert cli.main(["states", "--lean-check", str(lean)]) == 1


def test_states_float_cross_check(tmp_path, latch):
    from net import cli, states_num
    net, rg, _, _ = latch
    B, W = states.statement(net, rg)
    ok, lines = states_num.check(net, rg, B, W, n=40)
    assert ok, lines
    assert "120 solutions" in lines[-1]
    ok, lines = states_num.check(net, rg, B, W[:2], n=10)      # the metastable window dropped
    assert not ok and "in no window" in lines[0]
    toml = tmp_path / "latch.toml"
    toml.write_text(NARROW)
    out, lean = tmp_path / "latch.ns1", tmp_path / "LatchStates.lean"
    assert cli.main(["states", str(LATCH_SP), str(toml), "-o", str(out),
                     "--lean", str(lean), "--time-cap", "120"]) == 0
    assert cli.main(["states", "--lean-sample", str(lean), "-n", "40"]) == 0


def _ngspice():
    from net import spicecheck
    exe = spicecheck.ngspice_path()
    if exe is None:
        pytest.skip("ngspice not found")
    return exe


def test_states_spice_cross_check(tmp_path, latch):
    from net import cli, numeric, spicecheck, states_num, states_spice
    exe = _ngspice()
    net, rg, _, _ = latch
    B, W = states.statement(net, rg)
    sp = LATCH_SP.read_text()
    viol, rows, counts = states_spice.check(net, rg, sp, B, W, exe)
    assert not viol and len(rows) == 3 * len(spicecheck.points(rg))
    # a window list with a window holding no solution is caught
    wrong = W[:2] + [[(B[0][0], B[0][0] + 10**10), (B[1][0], B[1][0] + 10**10)]]
    viol, _, _ = states_spice.check(net, rg, sp, B, wrong, exe)
    assert viol and all("finds 0 solutions" in v for v in viol)
    # fallbacks: an off-diagonal window around the metastable point (its centre leads ngspice's
    # Newton away from the saddle), and the pinned-node check when ngspice's op cannot be used
    model = numeric.Model(net, rg)
    label, p = spicecheck.points(rg)[0]
    xm = [x for x in states_num.solutions(model, p, B, W)
          if abs(x[0] - x[1]) < 1e-6][0]
    a = int(xm[0] * D)
    w_off = [(a - 10**10, a + 16 * 10**11), (a - 82 * 10**10, a + 2 * 10**10)]  # centre ≈ (1.5, 0.3)
    mode, v, _ = states_spice.check_window(net, rg, sp, p, w_off, xm, model, exe)
    assert mode == states_spice.MODES[1]
    import unittest.mock as um
    with um.patch.object(spicecheck, "run_ngspice", side_effect=spicecheck.SpiceCheckError("x")):
        mode, v, det = states_spice.check_window(net, rg, sp, p, W[2], xm, model, exe)
    assert mode.startswith("pinned node") and "pin current" in det
    # CLI on a generated module
    toml = tmp_path / "latch.toml"
    toml.write_text(NARROW)
    out, lean = tmp_path / "latch.ns1", tmp_path / "LatchStates.lean"
    assert cli.main(["states", str(LATCH_SP), str(toml), "-o", str(out),
                     "--lean", str(lean), "--time-cap", "120"]) == 0
    assert cli.main(["states", "--lean-spice", str(lean)]) == 0


# ------------------------------------------------------------------ slope-existence (measurement only)

@pytest.mark.deprecated_pyref
def test_slope_existence_variant_latch_and_cmos():
    """Measurement prototype (states_slope.py, no spec, no Lean): closes the resistor latch and
    the CMOS latch (stable states at vds = 0, which no §6 record can hold); tampers fail."""
    from net import states_slope
    net, rg = load(NARROW)
    tree, st = states_slope.produce(net, rg, time_cap=120)
    ok, f, why, leaves, _ = states_slope.check(net, rg, tree)
    assert ok, (f, why)
    t2 = copy.deepcopy(tree)
    lf = t2
    while "split" in lf:
        lf = lf["lo"]
    lf["leaf"]["states"][0]["C"] = [[0, 0], [0, 0]]
    assert states_slope.check(net, rg, t2)[1] == "region-contract"
    t2 = copy.deepcopy(tree)
    lf = t2
    while "split" in lf:
        lf = lf["lo"]
    lf["leaf"]["states"][2]["wide"] = [10**9, 10**9]
    assert states_slope.check(net, rg, t2)[1] == "selfmap"
    sp = SPECS / "cmos_latch.sp"
    text = (SPECS / "cmos_latch.toml").read_text().replace(
        "lo_c = -40\nhi_c = 125", "lo_c = 20\nhi_c = 35").replace(
        "value = [1.75, 1.85]", "value = [1.79, 1.81]")
    rg2 = ranges.parse(text)
    net2 = netlist.load(sp, models=rg2.models)
    tree2, _ = states_slope.produce(net2, rg2, time_cap=120)
    assert states_slope.check(net2, rg2, tree2)[0]


def test_split_param_skips_exhausted_parameters():
    # the producer used to pick the highest-motion parameter even when its box could no longer be
    # halved, and stopped with "cannot split parameter … further" (seen on the beta multiplier)
    box = [(0, 1), (0, 100), (5, 6), (0, 50)]
    assert states_search.split_param(box, [9.0, 1.0, 8.0, 2.0]) == 3
    assert states_search.split_param(box, [9.0, 3.0, 8.0, 2.0]) == 1
    assert states_search.split_param(box, [0.0, 1.0, 0.0, 1.0]) == 1      # tie: first index
    with pytest.raises(RuntimeError, match="cannot split any parameter"):
        states_search.split_param([(0, 1), (3, 4)], [1.0, 1.0])
