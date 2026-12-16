"""Damage the real Lean checker executable must reject: one test per kind of tamper whose Python
test is now `deprecated_pyref` (the Python checker's own verdict) and which the executable's
vectors (exe_vectors: tube w = 1, parser errors, stab X, states record centre, confinement
exclusion, dead candidate, XW window, frequency slices) and test_exe_kinds (spec windows
narrowed) do not already cover. Each starts from a committed module's leaf or certificate, which
the executable accepts, and changes one thing. No Python verdict is computed (gen/net/pyref.py)."""
import dataclasses
import os
import pathlib
from fractions import Fraction

import pytest

from gen.net import check, exe_vectors, gain, lean_emit, leanexe, netlist, ranges, vectors

pytestmark = pytest.mark.needs_exe

CERTS = pathlib.Path(__file__).resolve().parents[3] / "AnalogLeanCerts"


@pytest.fixture(autouse=True)
def _real(monkeypatch):
    monkeypatch.setenv("NETCHECK_EXE", os.environ.get("NETCHECK_EXE_REAL", ""))
    monkeypatch.delenv("ANALOG_GATE", raising=False)


def _load(mod):
    text = (CERTS / f"{mod}.lean").read_text()
    rg = ranges.load(exe_vectors._pin(text, "ranges"))
    net = netlist.load(exe_vectors._pin(text, "netlist"), models=rg.models)
    claim = lean_emit.read_claim_raw(text)
    which, ctext = exe_vectors._cert_string(text)
    gain_ = which in ("gcert", "fcert")
    names, mos = rg.param_names, [e.name for e in net.mos]
    plain = (vectors.parse_gain_text(ctext, magic=vectors.FMAGIC) if which == "fcert"
             else vectors.parse_gain_text(ctext) if gain_ else vectors.parse_lean_text(ctext))
    leaves = exe_vectors._leaves(plain, check.root_box(net, rg), names, mos, gain_)
    return text, net, rg, claim, ctext, leaves


def _leaf_ok(net, rg, claim, box, leaf):
    with leanexe.LeanChecker(net, rg, claim=claim) as g:
        return g.check_leaf(box, leaf)[0]


def _first(mod):
    text, net, rg, claim, ctext, leaves = _load(mod)
    box, lf = leaves[0]
    assert _leaf_ok(net, rg, claim, box, lf), "the committed leaf must pass (control)"
    return net, rg, claim, box, lf


# ------------------------------------------------------------------ DC leaf (NC1)

def test_wrong_region_tag_is_rejected():
    """test_net_check: wrong region / wrong cutoff tag (naming the device)."""
    net, rg, claim, box, lf = _first("Ota5Unity")
    other = {"sat": "triode", "triode": "sat", "cutoff": "sat"}
    for dev in lf.regions:
        bad = dataclasses.replace(lf, regions={**lf.regions, dev: other[lf.regions[dev]]})
        assert not _leaf_ok(net, rg, claim, box, bad), dev


def test_doubled_preconditioner_is_rejected():
    """test_net_check: the leaf's preconditioner C doubled."""
    net, rg, claim, box, lf = _first("Ota5Unity")
    bad = dataclasses.replace(lf, C=[[2 * x for x in row] for row in lf.C])
    assert not _leaf_ok(net, rg, claim, box, bad)


def test_moved_centre_is_rejected():
    """test_forced / test_net_check mutation controls: the centre c0 moved by 0.1 V."""
    net, rg, claim, box, lf = _first("Ota5Unity")
    bad = dataclasses.replace(lf, c0=[lf.c0[0] + 10 ** 11] + lf.c0[1:])
    assert not _leaf_ok(net, rg, claim, box, bad)


@pytest.mark.parametrize("what", ["T low end 0 K", "eta low end negative",
                                  "duplicate MOS", "bulk on a free node"])
def test_leaf_structure_tamper_is_rejected(what):
    """test_net_claim / test_net_check structure cases: a leaf box with T down to 0 K or a
    negative eta; a netlist with a MOS twice or a bulk on a free node (the circuit the
    executable loads, the committed leaf unchanged)."""
    net, rg, claim, box, lf = _first("Ota5Unity")
    box = list(box)
    if what == "T low end 0 K":
        j = rg.param_names.index("T")
        box[j] = (0, box[j][1])
    elif what == "eta low end negative":
        j = rg.param_names.index("n.eta")
        box[j] = (-5 * 10 ** 10, box[j][1])
    elif what == "duplicate MOS":
        net = dataclasses.replace(net, elements=net.elements + [net.mos[0]])
    else:
        net = dataclasses.replace(net, elements=[
            dataclasses.replace(e, terminals=e.terminals[:3] + ("P",)) if e.name == "M2" else e
            for e in net.elements])
    try:
        ok = _leaf_ok(net, rg, claim, box, lf)
    except leanexe.LeanExeError:            # refused (err) is a rejection too
        ok = False
    assert not ok


# ------------------------------------------------------------------ the claim

def _cert_ok(net, rg, claim, ctext):
    with leanexe.LeanChecker(net, rg, claim=claim) as g:
        return g.check_cert(ctext, leanexe.cert_kind(net, rg))


def test_isolation_radius_one_microvolt_too_large_is_rejected():
    """test_net_claim: a radius 1 µV larger than the certificate supports."""
    text, net, rg, claim, ctext, _ = _load("Ota5Unity")
    assert _cert_ok(net, rg, claim, ctext)
    nd = next(iter(claim.isolation))
    r = Fraction(*claim.isolation[nd]) + Fraction(1, 10 ** 6)
    bad = dataclasses.replace(claim, isolation={**claim.isolation,
                                                nd: (r.numerator, r.denominator)})
    assert not _cert_ok(net, rg, bad, ctext)


def test_zero_isolation_radius_is_rejected():
    """test_net_claim: a zero radius fails the spec signs (the isolation clause would be
    vacuous)."""
    text, net, rg, claim, ctext, _ = _load("Ota5Unity")
    nd = next(iter(claim.isolation))
    bad = dataclasses.replace(claim, isolation={**claim.isolation, nd: (0, 1)})
    try:
        ok = _cert_ok(net, rg, bad, ctext)
    except leanexe.LeanExeError:                # refused as an error is a rejection too
        ok = False
    assert not ok


# ------------------------------------------------------------------ gain (NC2)

def test_tampered_gain_data_is_rejected():
    """test_net_gain: the leaf's gain data xg moved."""
    net, rg, claim, box, lf = _first("Ota5UnityGain")
    g = lf.gain
    bad = dataclasses.replace(lf, gain=gain.GainData(C=g.C, x=[g.x[0] + 10 ** 12] + g.x[1:],
                                                     w=g.w))
    assert not _leaf_ok(net, rg, claim, box, bad)


def test_gain_minimum_above_the_proven_bound_is_rejected():
    """test_net_gain: [spec.gain] min raised far above what the certificate proves."""
    text, net, rg, claim, ctext, _ = _load("Ota5UnityGain")
    assert _cert_ok(net, rg, claim, ctext)
    hi = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, min=(10 ** 9, 1)))
    assert not _cert_ok(net, hi, claim, ctext)


# ------------------------------------------------------------------ forced (NC3)

def test_forced_leaf_tamper_is_rejected():
    """test_forced: a forced leaf's gain data (the offset solution) moved."""
    text, net, rg, claim, ctext, leaves = _load("Ota5Open")
    from gen.net import forced
    claim = forced.claim_by_unknown(net, rg, claim)
    box, lf = leaves[0]
    assert _leaf_ok(net, rg, claim, box, lf)
    g = lf.gain
    bad = dataclasses.replace(lf, gain=gain.GainData(C=g.C, x=[g.x[0] + 10 ** 12] + g.x[1:],
                                                     w=g.w))
    assert not _leaf_ok(net, rg, claim, box, bad)


@pytest.mark.parametrize("what", ["centre off by 10 mV", "tube w = 1", "offset_max 1 uV"])
def test_forced_leaf_dc_and_offset_tampers_are_rejected(what):
    """The other cases of test_forced.test_tampers: the forced unknown's centre moved, its tube
    far too thin, and an offset bound below what the leaf proves."""
    text, net, rg, claim, ctext, leaves = _load("Ota5Open")
    from gen.net import forced
    claim = forced.claim_by_unknown(net, rg, claim)
    box, lf = leaves[0]
    assert _leaf_ok(net, rg, claim, box, lf)
    o = net.nodes.index("OUT")
    if what == "centre off by 10 mV":
        c0 = list(lf.c0); c0[o] += 10 ** 10
        lf = dataclasses.replace(lf, c0=c0)
    elif what == "tube w = 1":
        w = list(lf.w); w[o] = 1
        lf = dataclasses.replace(lf, w=w)
    else:
        rg = dataclasses.replace(rg, solve=dataclasses.replace(rg.solve, offset_max=(1, 10 ** 6)))
    assert not _leaf_ok(net, rg, claim, box, lf)


# ------------------------------------------------------------------ all DC states v2 (NS2)

def _states2():
    """(net, rg, circuit source, root box, tree) of BetaMultStartupNom (one leaf)."""
    from gen.net import lean_emit as LE, states_search, states_v2
    text = (CERTS / "BetaMultStartupNom.lean").read_text()
    rg_ = exe_vectors._pin(text, "ranges")
    net, rg = states_search.load(str(exe_vectors._pin(text, "netlist")), str(rg_))
    import re
    lit = re.search(r'^def scert : String := ("(?:[^"\\]|\\.)*")', text, re.S | re.M)
    cert = " ".join(LE._unq(lit.group(1)[1:-1]).split()) + "\n"
    tree = states_v2.from_text(cert, net, rg)
    return (net, rg, exe_vectors._defs(text, "netlist", "scert"),
            check.root_box(net, rg), tree)


def _states2_ok(src, box, text):
    with leanexe.LeanChecker.from_source(src, "BetaMultStartupNomT") as g:
        try:
            return g.check_leaf_text("states2", box, text)[0]
        except leanexe.LeanExeError:            # refused (err) is a rejection too
            return False


def _first2(t):
    while "split" in t:
        t = t["lo"]
    return t["leaf"]


STATES2_TAMPERS = [
    ("record count", lambda t, n: _first2(t)["states"].pop()),
    ("wide 0", lambda t, n: _first2(t)["states"][0].update(wide=[0] * n)),
    ("wide past the window", lambda t, n: _first2(t)["states"][0].update(wide=[10 ** 13] * n)),
    ("C = 0", lambda t, n: _first2(t)["states"][0].update(C=[[0] * n for _ in range(n)])),
    ("node-tree leaf excludes a state", lambda t, n: _first2(t).update(xtree={"excl": "X"})),
    ("inside of no state", lambda t, n: _first2(t).update(xtree={"inside": 9})),
    ("node-tree cut outside the box", lambda t, n: _first2(t).update(
        xtree={"split": {"node": "X", "at": 10 ** 14}, "lo": {"excl": "X"}, "hi": {"excl": "X"}})),
]


@pytest.mark.parametrize("name,edit", STATES2_TAMPERS, ids=[c[0] for c in STATES2_TAMPERS])
def test_states2_tamper_is_rejected(name, edit):
    """test_states_v2 test_tamper_each_check, case by case, on LEAF states2 (the exe's vectors
    already move a record's centre)."""
    import copy
    from gen.net import states_v2
    net, rg, src, box, tree = _states2()
    assert _states2_ok(src, box, states_v2.to_text(tree, net, rg)), "control"
    t = copy.deepcopy(tree)
    edit(t, len(net.nodes))
    try:
        text = states_v2.to_text(t, net, rg)
    except Exception:                           # not even encodable: nothing to send
        pytest.skip(f"{name}: the tampered tree has no NS2 text")
    assert not _states2_ok(src, box, text), name


def test_states2_split_at_the_box_end_is_rejected():
    """test_states_v2 test_parameter_split_and_fail_closed: a parameter split whose cut is the
    box's lower end, on CERT ns2 (the whole certificate)."""
    import copy
    from gen.net import states_v2
    net, rg, src, box, tree = _states2()
    j = next(k for k, (lo, hi) in enumerate(box) if lo < hi)
    cut = {"split": {"param": rg.param_names[j], "at": box[j][0]},
           "lo": copy.deepcopy(tree), "hi": copy.deepcopy(tree)}
    with leanexe.LeanChecker.from_source(src, "BetaMultStartupNomT") as g:
        assert g.check_cert(states_v2.to_text(tree, net, rg), "ns2"), "control"
        try:
            ok = g.check_cert(states_v2.to_text(cut, net, rg), "ns2")
        except leanexe.LeanExeError:
            ok = False
    assert not ok


# ------------------------------------------------------------------ all DC states v1 (NS1)
# No LEAF/CERT kind: the verdict on an NS1 text is the EVAL of the module stating it
# (states_cli._check_text), as in `cli states`.

@pytest.fixture(scope="module")
def latch_ns1(tmp_path_factory):
    from gen.net import netlist as NL, ranges as RG, states_search
    specs = CERTS.parent / "specs" / "net"
    narrow = (specs / "latch.toml").read_text().replace(
        "lo_c = -40\nhi_c = 125", "lo_c = 20\nhi_c = 35").replace(
        "value = [1.75, 1.85]", "value = [1.79, 1.81]")
    d = tmp_path_factory.mktemp("latch")
    rgp = d / "latch_narrow.toml"
    rgp.write_text(narrow)
    net, rg = states_search.load(str(specs / "latch.sp"), str(rgp))
    tree, _ = states_search.produce(net, rg, slope="mvt", time_cap=120)
    return net, rg, tree, str(specs / "latch.sp"), str(rgp)


def _ns1_ok(net, rg, tree, deck, rgp):
    from gen.net import states, states_cli
    res, _ = states_cli._check_text(states.to_text(tree, net, rg), net, rg, False, deck, rgp)
    return res is not None and res.ok


def _leaf1(t):
    while "split" in t:
        t = t["lo"]
    return t["leaf"]


def _wrong_tag(t, net):
    node = _leaf1(t)["xtree"]
    while "split" in node:
        node = node["lo"]
    if "excl" in node:
        node.clear(); node["inside"] = 0
    else:
        node.clear(); node["excl"] = net.nodes[0]


def _dc_record(t, net):
    rec = _leaf1(t)["states"][0]
    rec["c0"] = [rec["c0"][0] + 10 ** 11] + rec["c0"][1:]


NS1_TAMPERS = [
    ("removed node-tree leaf", lambda t, net: _leaf1(t).update(xtree=_leaf1(t)["xtree"]["lo"])),
    ("wrong tag", _wrong_tag),
    ("widened region", lambda t, net: _leaf1(t)["states"][2].update(
        wide=[v * 4 for v in _leaf1(t)["states"][2]["wide"]])),
    ("region below the tube", lambda t, net: _leaf1(t)["states"][0].update(
        wide=[max(1, v // 2) for v in _leaf1(t)["states"][0]["w"]])),
    ("DC record moved", _dc_record),
]


@pytest.mark.parametrize("name,edit", NS1_TAMPERS, ids=[c[0] for c in NS1_TAMPERS])
def test_states1_tamper_is_rejected(latch_ns1, name, edit):
    """test_states: tamper_removed_xtree_leaf, tamper_wrong_tag, tamper_widened_region,
    tamper_region_below_tube, tamper_dc_record, on the module EVAL."""
    import copy
    net, rg, tree, deck, rgp = latch_ns1
    assert _ns1_ok(net, rg, tree, deck, rgp), "control"
    t = copy.deepcopy(tree)
    edit(t, net)
    assert not _ns1_ok(net, rg, t, deck, rgp), name


# ------------------------------------------------------------------ all DC states v3 (NS3)

def _states3():
    """(net, rg, circuit source, root box, tree) of the states v3 vectors' circuit
    (NetCheckTests/States3V.lean: beta_mult_startup_pd nominal, one parameter leaf)."""
    from gen.net import states_search, states_v3
    import re
    text = (CERTS.parent / "NetCheckTests" / "States3V.lean").read_text()
    specs = CERTS.parent / "specs" / "net"
    net, rg = states_search.load(str(specs / "beta_mult_startup_pd.sp"),
                                 str(specs / "beta_mult_startup_pd_nom.toml"))
    cert = re.search(r'^def cert : String := "([^"]*)"', text, re.M).group(1)
    tree = states_v3.from_text(cert, net, rg)
    assert tree is not None
    return net, rg, exe_vectors._defs(text, "netlist", "pbox"), check.root_box(net, rg), tree


def _states3_ok(src, box, text):
    with leanexe.LeanChecker.from_source(src, "States3VT") as g:
        try:
            return g.check_leaf_text("states3", box, text)[0]
        except leanexe.LeanExeError:
            return False


def _walk(t):
    yield t
    if "split" in t:
        yield from _walk(t["lo"])
        yield from _walk(t["hi"])


def _excl_to_inside(t):
    nodes = [x for x in _walk(_leaf1(t)["ttrees"][0]) if any(k in x for k in "EFKU")]
    victim = max(nodes, key=lambda x: len(str(x)))
    victim.clear()
    victim["I"] = 1


NS3_TAMPERS = [
    ("tube too thin", lambda t: _leaf1(t)["states"][0].update(
        w=[max(1, v // 1000) for v in _leaf1(t)["states"][0]["w"]])),
    ("exclusion leaf made inside", _excl_to_inside),
    ("extLo one short", lambda t: _leaf1(t)["states"][0].update(
        extLo=_leaf1(t)["states"][0]["extLo"][:-1])),
    ("centre outside the window", lambda t: _leaf1(t)["states"][0].update(
        c0=[c + 2 * 10 ** 12 for c in _leaf1(t)["states"][0]["c0"]])),
]


@pytest.mark.parametrize("name,edit", NS3_TAMPERS, ids=[c[0] for c in NS3_TAMPERS])
def test_states3_tamper_is_rejected(name, edit):
    """test_states_v3: tamper_tube_radius, tamper_exclusion_leaf_to_inside,
    tamper_ext_and_window, on LEAF states3."""
    import copy
    from gen.net import states_v3
    net, rg, src, box, tree = _states3()
    assert _states3_ok(src, box, states_v3.to_text(tree, net, rg)), "control"
    t = copy.deepcopy(tree)
    edit(t)
    try:
        text = states_v3.to_text(t, net, rg)
    except Exception:
        pytest.skip(f"{name}: the tampered tree has no NS3 text")
    assert not _states3_ok(src, box, text), name


# ------------------------------------------------------------------ stability leaf (NC6)
# exe_vectors covers sigma above the slowest pole (CERT fail) and X(0,0) negated (LEAF fail);
# these are the other two cases of test_stab.test_ota_tampers.

def _stab_case():
    import re as _re
    from gen.net import stab
    root = CERTS.parent
    text = (root / "NetCheckTests/StabV.lean").read_text()
    base = text[text.index("def netlist"):text.index("def cert")]
    ctext = _re.search(r'^def cert : String := "([^"]*)"', text, _re.M).group(1)
    net = netlist.load(root / "specs/net/ota5_unity_cl.sp")
    rg = ranges.load(root / "specs/net/ota5_unity_stab_cox.toml")
    n, m, nm = len(net.nodes), len(rg.param_names), len(net.mos)
    plain, ys = stab.parse_stab_text(ctext)
    path, t = "", plain
    while t[0] == "split":
        path, t = path + "0", t[3]
    box, lf = exe_vectors._plain_leaves(plain, check.root_box(net, rg))[0]

    def leaf_text(y):
        toks = vectors.encode_plain(lf, n, m, nm).split()
        return " ".join([stab.SMAGIC] + toks[1:] + ["Y"] + [str(v) for v in (*y.X, *y.LX, *y.LQ)])
    src = base + "def stabSpec : NetCheck.StabSpec := ⟨100000000⟩\n"
    return src, box, ys[path], leaf_text


@pytest.mark.parametrize("what", ["control", "LQ flat", "X one short"])
def test_stab_leaf_tamper_is_rejected(what):
    from gen.net import stab
    src, box, y, leaf_text = _stab_case()
    if what == "LQ flat":
        y = stab.YData(y.X, y.LX, [10 * check.D] * len(y.LQ))
    elif what == "X one short":
        y = stab.YData(y.X[:-1], y.LX, y.LQ)
    with leanexe.LeanChecker.from_source(src, "StabVT") as g:
        try:
            ok = g.check_leaf_text("stab", box, leaf_text(y))[0]
        except leanexe.LeanExeError:            # refused (err) is a rejection too
            ok = False
    assert ok == (what == "control")
