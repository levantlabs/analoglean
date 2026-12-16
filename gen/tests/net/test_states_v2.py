"""All DC states v2 (docs/net-checker-spec.md §14.14): slope existence. Produce + check on
the resistor latch and the CMOS latch (narrowed ranges), one tamper per check, the NS2 text."""
import copy
import pathlib

import pytest

from net import check, netlist, ranges, states, states_v2
from net.fixed import D

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"


def narrow(name):
    text = (SPECS / f"{name}.toml").read_text().replace(
        "lo_c = -40\nhi_c = 125", "lo_c = 20\nhi_c = 35").replace(
        "value = [1.75, 1.85]", "value = [1.79, 1.81]")
    rg = ranges.parse(text)
    net = netlist.load(SPECS / f"{name}.sp", models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


@pytest.fixture(scope="module", params=["latch", "cmos_latch"])
def circ(request):
    net, rg = narrow(request.param)
    tree, _ = states_v2.produce(net, rg, time_cap=120)
    return net, rg, tree


def _first(t):
    while "split" in t:
        t = t["lo"]
    return t["leaf"]


def _tampered(net, rg, tree, f):
    t = copy.deepcopy(tree)
    f(t)
    return states_v2.check_states(net, rg, t)


@pytest.mark.deprecated_pyref
def test_produced_certificate_passes(circ):
    net, rg, tree = circ
    r = states_v2.check_states(net, rg, tree)
    assert r.ok, (r.failed, r.reason)


@pytest.mark.deprecated_pyref
def test_ns2_round_trip_and_parser(circ):
    net, rg, tree = circ
    text = states_v2.to_text(tree, net, rg)
    t2 = states_v2.from_text(text, net, rg)
    assert states_v2.to_text(t2, net, rg) == text and states_v2.check_states(net, rg, t2).ok
    for bad in ("NS1" + text[3:], text.rstrip() + " 0\n", text[: len(text) // 2]):
        assert states_v2.from_text(bad, net, rg) is None


@pytest.mark.parametrize("name, edit, failed", [
    ("record count", lambda t: _first(t)["states"].pop(), "structure"),
    ("record shape", lambda t: _first(t)["states"][0].update(w=[1, 1]), "structure"),
    ("wide 0", lambda t: _first(t)["states"][0].update(wide=[0, 0]), "region-exist"),
    ("wide past the window", lambda t: _first(t)["states"][0].update(wide=[10**13, 10**13]),
     "region-window"),
    ("C = 0", lambda t: _first(t)["states"][0].update(C=[[0, 0], [0, 0]]), "region-contract"),
    ("wide below the residual", lambda t: _first(t)["states"][2].update(wide=[10**6, 10**6]),
     "region-selfmap"),
    ("node-tree leaf", lambda t: _first(t).update(xtree={"excl": "X"}), "excl"),
    ("inside of no state", lambda t: _first(t).update(xtree={"inside": 3}), "inside"),
    ("node-tree cut outside", lambda t: _first(t).update(
        xtree={"split": {"node": "X", "at": 10**14}, "lo": {"excl": "X"}, "hi": {"excl": "X"}}),
     "xsplit"),
])
@pytest.mark.deprecated_pyref
def test_tamper_each_check(circ, name, edit, failed):
    net, rg, tree = circ
    r = _tampered(net, rg, tree, edit)
    assert not r.ok and r.failed == failed, (name, r.failed, r.reason)


@pytest.mark.deprecated_pyref
def test_centre_moved_fails_selfmap(circ):
    net, rg, tree = circ
    def move(t):
        rec = _first(t)["states"][2]                 # the metastable state
        rec["c0"] = [rec["c0"][0] + rec["wide"][0] // 2, rec["c0"][1]]
    r = _tampered(net, rg, tree, move)
    assert not r.ok and r.failed in ("region-selfmap", "region-window"), r.failed


@pytest.mark.deprecated_pyref
def test_parameter_split_and_fail_closed(circ):
    net, rg, tree = circ
    if "split" in tree:
        def cut(t):
            t["split"]["at"] = check.root_box(net, rg)[rg.param_names.index(t["split"]["param"])][0]
        assert _tampered(net, rg, tree, cut).failed == "split"
    for bad in ({}, {"leaf": None}, {"leaf": {"states": "x"}}, [1]):
        r = states_v2.check_states(net, rg, bad)
        assert not r.ok and r.failed


@pytest.mark.deprecated_pyref
def test_leaf_with_zero_temperature(circ):
    net, rg, tree = circ
    B, W = states.statement(net, rg)
    box = check.root_box(net, rg)
    jT = rg.param_names.index("T")
    box[jT] = (0, box[jT][1])
    f = states_v2.check_param_leaf(net, rg, box, _first(tree), B, W, "", states.StatesResult(False))
    assert f[0] == "structure"


def test_cmos_stable_states_need_v2():
    """The CMOS latch's stable states sit at vds = 0: v1's §6 record cannot hold them (strict
    guard), v2 does (above)."""
    from net import search
    net, rg = narrow("cmos_latch")
    B, W = states.statement(net, rg)
    box = check.root_box(net, rg)
    import numpy as np
    lf, info = search.make_leaf(net, rg, box, xguess=np.array([(a + b) / 2 for a, b in W[0]]) / D)
    assert lf is None and info["status"] == "region"


def test_cli_v2_module(tmp_path):
    from net import cli, states_emit
    for name in ("latch", "cmos_latch"):
        toml = tmp_path / f"{name}.toml"
        toml.write_text((SPECS / f"{name}.toml").read_text().replace(
            "lo_c = -40\nhi_c = 125", "lo_c = 20\nhi_c = 35").replace(
            "value = [1.75, 1.85]", "value = [1.79, 1.81]"))
        sp = SPECS / f"{name}.sp"
        out, lean = tmp_path / f"{name}.ns2", tmp_path / "CmosLatchStates.lean"
        assert cli.main(["states", str(sp), str(toml), "--v2", "-o", str(out),
                         "--lean", str(lean), "--time-cap", "120"]) == 0
        text = lean.read_text()
        assert states_emit.audit(text) == []
        assert "states --v2 --lean" in text.splitlines()[1]
        assert "theorem schecked : NetCheck.checkSCert2 netlist ranges box windows scert" in text
        assert cli.main(["states", "--lean-check", str(lean)]) == 0
        assert cli.main(["states", str(sp), str(toml), "--v2", "--check", str(out)]) == 0
        assert cli.main(["states", str(sp), str(toml), "--check", str(out)]) == 1
        assert cli.main(["states", "--v2", "--lean-check", str(lean)]) == 2
        toks = out.read_text().split()
        i = toks.index("P") + 1
        toks[i] = str(int(toks[i]) + 3 * 10**11)
        bad = tmp_path / "bad.ns2"
        bad.write_text(" ".join(toks) + "\n")
        assert cli.main(["states", str(sp), str(toml), "--v2", "--check", str(bad)]) == 1


def test_v1_module_still_current():
    from net import states_cli
    assert states_cli.lean_check(ROOT / "AnalogLeanCerts" / "LatchStates.lean") == []


def test_vectors_states2_generated():
    from net.pyref_gen import states_vectors2
    text = states_vectors2.states2_file()
    assert text.count("example :") >= 100
    for ns in ("Latch", "CmosLatch", "Diode", "Hand"):
        assert f"namespace NetCheckTests.States2.{ns}" in text
    for nm in ("tCount", "tExist", "tWindow", "tC", "tSelfmap", "tExcl", "tInside", "tXCut",
               "pMagic", "pTrailing", "pTruncated", "pDeep", "pDeep200"):
        assert f"def {nm} : String" in text
    for frag in ("-- region-selfmap", "-- region-contract", "-- region-window", "-- region-exist"):
        assert frag in text
