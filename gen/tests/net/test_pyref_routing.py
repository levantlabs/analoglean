"""The deprecated Python integer checker (pyref.py) is reached by no shipped producer under the
Lean gate: each producer's own leaf checks go to the Lean checker executable. One test per routed
producer; each forces the path that makes new leaves (a split) and fails if a registered entry
point runs (ANALOG_PYREF_LOG stays empty) or the leaf does not reach the executable."""
import pathlib

import pytest

from net import check, freq_search, stab, gain_search, netlist, pyref, ranges, search

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"


class FakeGate:
    """Records the leaves sent; passes every leaf except those whose box is in `fail`."""
    def __init__(self):
        self.leaves, self.texts, self.fail = [], [], set()

    def check_leaf(self, box, leaf):
        self.leaves.append((tuple(box), leaf.gain is not None))
        return tuple(box) not in self.fail, None, None

    def check_leaf_text(self, kind, box, text):
        self.texts.append((kind, tuple(box)))
        ok = tuple(box) not in self.fail
        return ok, None if ok else "stab"


@pytest.fixture
def lean(monkeypatch, tmp_path):
    """Lean gate; the Python checker's entry points raise; the gate is a recorder."""
    monkeypatch.setenv("ANALOG_GATE", "lean")
    log = tmp_path / "pyref.jsonl"
    monkeypatch.setenv("ANALOG_PYREF_LOG", str(log))
    for name, fn in pyref.ENTRIES.items():
        mod, f = name.split(".")
        target = __import__(f"net.{mod}", fromlist=[f])

        def boom(*a, _n=name, **k):
            raise AssertionError(f"the deprecated Python checker ran: {_n}")
        monkeypatch.setattr(target, f, boom)
    gate = FakeGate()
    monkeypatch.setattr(search, "lean_gate", lambda ctx: gate)
    yield gate
    assert not log.exists(), log.read_text()


def _leaf(box):
    n = 1
    return check.Leaf(box=list(box), c0=[0] * n, S=[[0]], C=[[1]], w=[1], regions={})


def _ugf():
    rg = ranges.load(SPECS / "ota5_unity_ugf.toml")
    return netlist.load(SPECS / "ota5_unity_cl.sp", models=rg.models), rg


def _new_leaves(monkeypatch):
    monkeypatch.setattr(search, "try_box", lambda ctx, box, x: (_leaf(box), None))
    monkeypatch.setattr(gain_search, "make_gain", lambda ctx, lf: (object(), 1))


def test_ugf_slicing_splits_go_to_the_exe(lean, monkeypatch):
    net, rg = _ugf()
    root = check.root_box(net, rg)
    _new_leaves(monkeypatch)
    monkeypatch.setattr(freq_search, "leaf_slices",
                        lambda net, rg, lf, *a, **k: None if lf.box == root else [1])
    _, slices, stats = freq_search.produce(net, rg, {"leaf": _leaf(root)}, log=lambda s: None)
    assert stats["splits"] == 1 and stats["failed"] == 0
    assert len(lean.leaves) == 2 and all(g for _, g in lean.leaves)


def test_pm_slicing_splits_go_to_the_exe(lean, monkeypatch):
    rg = ranges.load(SPECS / "miller2_unity_pm_cox.toml")
    net = netlist.load(SPECS / "miller2_unity.sp", models=rg.models)
    root = check.root_box(net, rg)
    _new_leaves(monkeypatch)
    monkeypatch.setattr(freq_search, "pm_leaf_slices",
                        lambda net, rg, lf, t, we, st=None:
                        (None, ("split", 0, 0, "x")) if lf.box == root else (([1], [2]), None))
    monkeypatch.setattr(freq_search, "_pm_split_param", lambda *a: 0)
    tree, slices, stats, fails = freq_search._pm_subtree(
        (net, rg, _leaf(root), root, root, 1, 1, 4, float("inf")))
    assert stats["splits"] == 1 and not fails
    assert len(lean.leaves) == 2 and all(g for _, g in lean.leaves)


def test_stab_refine_y_checks_go_to_the_exe(lean, monkeypatch):
    rg = ranges.load(SPECS / "ota5_unity_stab_cox.toml")
    net = netlist.load(SPECS / "ota5_unity_cl.sp", models=rg.models)
    root = check.root_box(net, rg)
    _new_leaves(monkeypatch)
    lean.fail.add(tuple(root))           # the root's Y fails: the leaf is split
    monkeypatch.setattr(stab, "make_y", lambda net, rg, leaf, st=None: object())
    monkeypatch.setattr(stab, "to_lean_stab_text", lambda *a, **k: "Y")
    monkeypatch.setattr(stab, "_margin_score", lambda *a: 0.0)
    tree, ys, fails = stab.refine(net, rg, {"leaf": _leaf(root)}, log=lambda s: None)
    assert not fails and len(ys) == 2
    assert [k for k, _ in lean.texts] == ["stab"] * 3


STUB = pathlib.Path(__file__).with_name("stub_netcheck.py")


@pytest.fixture
def stub(tmp_path, monkeypatch, lean):
    """The stub executable (stub_netcheck.py) as NETCHECK_EXE; its requests in `.log`."""
    import json
    import stat
    import sys
    exe = tmp_path / "netcheck"
    exe.write_text(f"#!/bin/sh\nexec {sys.executable} {STUB} \"$@\"\n")
    exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
    log = tmp_path / "stub.log"
    monkeypatch.setenv("NETCHECK_EXE", str(exe))
    monkeypatch.setenv("NETCHECK_EXE_UNCHECKED", "1")
    monkeypatch.setenv("STUB_LOG", str(log))
    for k in ("STUB_LEAF", "STUB_CERT", "STUB_CIRCUIT", "STUB_EVAL"):
        monkeypatch.delenv(k, raising=False)

    class S:
        def reqs(self):
            return [" ".join([r["op"]] + r["args"]) for r in map(json.loads, open(log))] \
                if log.exists() else []
    return S()


def test_dead_search_candidates_go_to_the_exe(stub, monkeypatch):
    from net import dead
    rc, lines, mod = dead.build(str(SPECS / "beta_mult.sp"), str(SPECS / "beta_mult.toml"),
                                None, write=False)
    assert rc == 0, lines
    assert stub.reqs()[:2] == ["CIRCUIT DeadCand1", "CERT dead"]
    monkeypatch.setenv("STUB_CERT", "fail")          # every candidate refused by the exe
    from net import falsify
    monkeypatch.setattr(falsify, "falsify_dead", lambda net, rg: (False, []))
    rc, lines, _ = dead.build(str(SPECS / "beta_mult.sp"), str(SPECS / "beta_mult.toml"), None,
                              write=False)
    assert rc == 1 and "no all-off DC point" in lines[0]


def test_dead_search_with_diodes_asks_deadx(stub):
    from net import dead
    rc, lines, _ = dead.build(str(SPECS / "ptat_diode.sp"), str(SPECS / "ptat_diode.toml"), None,
                              write=False)
    assert rc == 0, lines
    assert stub.reqs()[1] == "CERT deadx"


def test_dead_search_of_another_device_model_is_unsupported(stub, capsys):
    from net import dead, routing
    rc = dead.main([str(SPECS / "beta_mult.sp"), str(SPECS / "beta_mult_lin.toml")])
    assert rc == routing.EXIT_UNSUPPORTED
    assert "unsupported under the Lean gate" in capsys.readouterr().err
    assert stub.reqs() == []


def test_dead_currency_check_takes_the_module_candidate_and_evals(stub):
    from net import dead
    assert dead.lean_check(ROOT / "AnalogLeanCerts" / "BetaMultDead.lean") == []
    assert [r for r in stub.reqs() if r.split()[0] not in ("EVAL", "QUIT")] == []
    assert any(r.startswith("EVAL") for r in stub.reqs())


def _embedded(mod, lit):
    import re
    from net import lean_emit
    text = (ROOT / "AnalogLeanCerts" / mod).read_text()
    m = re.search(rf'^def {lit} : String := ("(?:[^"\\]|\\.)*")', text, re.S | re.M)
    return " ".join(lean_emit._unq(m.group(1)[1:-1]).split()) + "\n"


def test_states_recheck_is_the_module_eval(stub, monkeypatch):
    from net import states_cli, states_search
    deck, rgp = SPECS / "beta_mult_startup.sp", SPECS / "beta_mult_startup_nom.toml"
    net, rg = states_search.load(str(deck), str(rgp))
    cert = _embedded("BetaMultStartupNom.lean", "scert")
    res, _ = states_cli._check_text(cert, net, rg, True, str(deck), str(rgp))
    assert res.ok and res.leaves >= 1
    assert any(r.startswith("EVAL") for r in stub.reqs())
    monkeypatch.setenv("STUB_EVAL", "fail")
    res, _ = states_cli._check_text(cert, net, rg, True, str(deck), str(rgp))
    assert not res.ok and res.reason


def test_confine_recheck_is_the_module_eval(stub, monkeypatch):
    from net import confine, confine_cli, states_search
    deck, rgp = SPECS / "beta_mult_startup_pd.sp", SPECS / "beta_mult_startup_pd_confine.toml"
    net, rg = states_search.load(str(deck), str(rgp))
    B, Rg = confine.statement(net, rg)
    cert = _embedded("BetaMultStartupPdConfine.lean", "ccert")
    res, _ = confine_cli._check_text(cert, net, rg, B, Rg, str(deck), str(rgp))
    assert res.ok
    assert any(r.startswith("EVAL") for r in stub.reqs())
    monkeypatch.setenv("STUB_EVAL", "fail")
    res, _ = confine_cli._check_text(cert, net, rg, B, Rg, str(deck), str(rgp))
    assert not res.ok


def test_states_search_records_go_to_the_exe_with_the_min_spec(lean, monkeypatch):
    from net import leanexe, states, states_search
    seen = {}

    class Fake:
        def __init__(self, net, rg, claim=None, **k):
            seen["claim"] = claim

        def check_leaf(self, box, leaf):
            seen["leaf"] = box
            return True, None, None

        def close(self):
            seen["closed"] = True
    monkeypatch.setattr(leanexe, "LeanChecker", Fake)
    deck, rgp = SPECS / "beta_mult_startup.sp", SPECS / "beta_mult_startup_nom.toml"
    net, rg = states_search.load(str(deck), str(rgp))
    B, W = states.statement(net, rg)
    g = states_search.DCGate(net, rg, B)
    assert seen["claim"] == states.min_spec(net, rg, B)[1]
    root = check.root_box(net, rg)
    assert g.ok(root, _leaf(root)) and seen["leaf"] == root
    g.close()
    assert seen["closed"]


def test_states3_check_is_the_module_eval(stub, tmp_path, capsys):
    import re
    from net import lean_emit, states3_cli
    d = ROOT / "AnalogLeanCerts" / "BetaMultStartupPdStates"
    lit = r'^def {} : String := ("(?:[^"\\]|\\.)*")'
    norm = lambda m: " ".join(lean_emit._unq(m.group(1)[1:-1]).split())    # noqa: E731
    skel = norm(re.search(lit.format("skel"), (d / "Base.lean").read_text(), re.S | re.M))
    texts = {}
    for q in d.glob("Part*.lean"):
        for m in re.finditer(r'^def scert_(\d+) : String := ("(?:[^"\\]|\\.)*")', q.read_text(),
                             re.S | re.M):
            texts[int(m.group(1))] = " ".join(lean_emit._unq(m.group(2)[1:-1]).split())
    certs = tmp_path / "c.txt"
    certs.write_text("\n".join([skel] + [texts[k] for k in sorted(texts)]) + "\n")
    rc = states3_cli.main([str(SPECS / "beta_mult_startup_pd.sp"),
                           str(SPECS / "beta_mult_startup_pd_states.toml"),
                           "--certs", str(certs), "--check"])
    assert rc == 0, capsys.readouterr().out
    reqs = stub.reqs()
    assert reqs and all(r.split()[0] in ("EVAL", "QUIT") for r in reqs)


def test_states_search_gate_failures_are_not_search_failures(stub, tmp_path, monkeypatch, capsys):
    """A checker that dies is exit 2 (nothing decided), not FAILED search and the falsifier; a
    device model without an executable route is exit 6."""
    from net import cli, falsify, routing
    monkeypatch.setattr(falsify, "falsify_states",
                        lambda *a, **k: pytest.fail("the falsifier ran on a gate failure"))
    deck, rgp = SPECS / "beta_mult_startup.sp", SPECS / "beta_mult_startup_nom.toml"
    monkeypatch.setenv("STUB_DIE_AFTER", "1")
    rc = cli.main(["states", str(deck), str(rgp), "-o", str(tmp_path / "c")])
    assert rc == 2 and "Lean checker gate" in capsys.readouterr().err
    monkeypatch.delenv("STUB_DIE_AFTER")

    def no_route(net, rg):
        raise routing.RoutingError("unsupported under the Lean gate: (test)")
    monkeypatch.setattr(routing, "route", no_route)
    rc = cli.main(["states", str(deck), str(rgp), "-o", str(tmp_path / "c")])
    assert rc == routing.EXIT_UNSUPPORTED, capsys.readouterr()
