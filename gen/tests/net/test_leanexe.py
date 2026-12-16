"""The Lean checker gate (leanexe.py) against a stub executable: framing, verdicts, errors, and
that the search accepts a leaf exactly when the executable says ok (the Python integer check is
never called on this path)."""
import dataclasses
import json
import os
import pathlib
import stat
import sys

import pytest

from gen.net import cert, check, leanexe, netlist, ranges, search

pytestmark = pytest.mark.lean_gate

ROOT = pathlib.Path(__file__).resolve().parents[3]
STUB = pathlib.Path(__file__).with_name("stub_netcheck.py")


@pytest.fixture
def stub(tmp_path, monkeypatch):
    exe = tmp_path / "netcheck"
    exe.write_text(f"#!/bin/sh\nexec {sys.executable} {STUB} \"$@\"\n")
    exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
    log = tmp_path / "stub.log"
    monkeypatch.setenv("NETCHECK_EXE", str(exe))
    monkeypatch.setenv("NETCHECK_EXE_UNCHECKED", "1")      # a stub, not a lake build
    monkeypatch.setenv("STUB_LOG", str(log))
    monkeypatch.setenv("ANALOG_GATE", "lean")
    for k in ("STUB_LEAF", "STUB_CERT", "STUB_CIRCUIT", "STUB_DIE_AFTER", "STUB_EVAL",
              "STUB_HANG", "NETCHECK_DEADLINE", "NETCHECK_DEADLINE_PER_MB"):
        monkeypatch.delenv(k, raising=False)

    def requests():
        if not log.exists():
            return []
        return [json.loads(x) for x in log.read_text().splitlines()]
    return requests


@pytest.fixture(scope="module")
def ota():
    rg = ranges.load(ROOT / "specs" / "net" / "ota5_unity.toml")
    lo, hi = (ranges.Fraction(v) + ranges.KELVIN for v in (25, 29))
    rg = dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                             t_hi=(hi.numerator, hi.denominator))
    net = netlist.load(ROOT / "specs" / "net" / "ota5_unity.sp", models=rg.models)
    return net, rg


@pytest.fixture
def no_reference(monkeypatch):
    def boom(*a, **k):
        raise AssertionError("the Python integer check was called on the Lean gate path")
    monkeypatch.setattr(check, "check_leaf", boom)


def _leaf(net, rg):
    """A float-accepted leaf: the root box shrunk around its centre until the twin accepts."""
    box = check.root_box(net, rg)
    for _ in range(12):
        lf, info = search.make_leaf(net, rg, box)
        if lf is not None:
            return box, lf
        box = [((3 * lo + hi) // 4, (lo + 3 * hi) // 4) for lo, hi in box]
    raise AssertionError(info["status"])


def test_no_executable_is_an_error_not_a_fallback(monkeypatch, ota):
    monkeypatch.delenv("NETCHECK_EXE", raising=False)
    with pytest.raises(leanexe.LeanExeError, match="NETCHECK_EXE"):
        leanexe.LeanChecker(*ota)
    monkeypatch.setenv("NETCHECK_EXE", "/nonexistent/netcheck")
    with pytest.raises(leanexe.LeanExeError, match="not an executable"):
        leanexe.LeanChecker(*ota)


def test_circuit_is_the_theorem_modules_lean_source(stub, ota):
    net, rg = ota
    with leanexe.LeanChecker(net, rg, name="Ota") as g:
        pass
    r = stub()
    assert [x["op"] for x in r] == ["CIRCUIT", "QUIT"]
    assert r[0]["args"] == ["Ota"]
    src = r[0]["payload"]
    from gen.net import vectors
    assert vectors.lean_inputs(net, rg) in src
    assert f"def spec : NetCheck.Spec {len(net.nodes)}" in src
    assert src == leanexe.circuit_source(net, rg, leanexe.search_claim(net))
    assert g.calls == 1


def test_leaf_payload_is_box_and_one_leaf_nc1(stub, ota):
    net, rg = ota
    box, lf = _leaf(net, rg)
    with leanexe.LeanChecker(net, rg) as g:
        ok, stage, win = g.check_leaf(box, lf)
    assert ok and stage is None
    assert win == {nd: (-10 ** 12, 2 * 10 ** 12) for nd in net.nodes}
    leaf = [x for x in stub() if x["op"] == "LEAF"]
    assert len(leaf) == 1 and leaf[0]["args"] == ["dc"]
    first, rest = leaf[0]["payload"].split("\n", 1)
    toks = first.split()
    assert toks[0] == "B" and [int(x) for x in toks[1:]] == [v for b in box for v in b]
    from gen.net import vectors
    assert rest == vectors.to_lean_text({"leaf": lf}, net, rg)
    assert vectors.parse_lean_text(rest)[0] == "leaf"


@pytest.mark.parametrize("reply,stage", [("fail contraction", "contraction"),
                                         ("fail region", "region"),
                                         ("fail", "unknown"), ("fail bogus", "unknown")])
def test_fail_stages(stub, ota, monkeypatch, reply, stage):
    monkeypatch.setenv("STUB_LEAF", reply)
    net, rg = ota
    box, lf = _leaf(net, rg)
    with leanexe.LeanChecker(net, rg) as g:
        assert g.check_leaf(box, lf) == (False, stage, None)


def test_err_reply_crash_and_bad_circuit_raise(stub, ota, monkeypatch):
    net, rg = ota
    box, lf = _leaf(net, rg)
    monkeypatch.setenv("STUB_LEAF", "err boom")
    with leanexe.LeanChecker(net, rg) as g:
        with pytest.raises(leanexe.LeanExeError, match="boom"):
            g.check_leaf(box, lf)
    monkeypatch.setenv("STUB_LEAF", "okw")
    monkeypatch.setenv("STUB_DIE_AFTER", "2")
    g = leanexe.LeanChecker(net, rg)
    with pytest.raises(leanexe.LeanExeError, match="died|closed"):
        g.check_leaf(box, lf)
    g.close()
    monkeypatch.delenv("STUB_DIE_AFTER")
    monkeypatch.setenv("STUB_CIRCUIT", "fail")
    with pytest.raises(leanexe.LeanExeError, match="rejected the circuit"):
        leanexe.LeanChecker(net, rg)
    monkeypatch.setenv("STUB_CIRCUIT", "ok")
    monkeypatch.setenv("STUB_LEAF", "ok 1 2")
    with leanexe.LeanChecker(net, rg) as g:
        with pytest.raises(leanexe.LeanExeError, match="window values"):
            g.check_leaf(box, lf)


def test_search_accepts_exactly_the_lean_ok_leaves(stub, ota, no_reference):
    net, rg = ota
    tree, st, info = search.build(net, rg, jobs=1, log=lambda s: None, time_cap=300)
    leaves = [x for x in stub() if x["op"] == "LEAF"]
    assert st.open_boxes == 0 and st.leaves > 0
    assert len(leaves) == st.leaves and st.int_rejected == 0


def test_search_lean_rejections_split(stub, ota, no_reference, monkeypatch):
    """Every leaf the float twin accepts, the stub rejects: the search must split, never
    accept."""
    monkeypatch.setenv("STUB_LEAF", "fail contraction")
    net, rg = ota
    tree, st, info = search.build(net, rg, jobs=1, log=lambda s: None, time_cap=300,
                                  max_depth=3)
    assert st.leaves == 0 and st.int_rejected > 0 and st.open_boxes > 0


def test_claim_is_written_only_on_lean_cert_acceptance(stub, ota, no_reference, tmp_path,
                                                       monkeypatch):
    net, rg = ota
    out = str(tmp_path / "c.json")
    tree, st, info = search.build(net, rg, jobs=1, log=lambda s: None, time_cap=300,
                                  ckpt_dir=out + ".parts")
    search.write_cert(out, net, rg, tree, check.Settings())
    assert search.lean_claim(net, rg, out, log=lambda s: None) == 0
    doc = json.loads(pathlib.Path(out + ".claim.json").read_text())
    assert all(doc["windows"][nd] == ["-1.0000", "2.0000"] for nd in net.nodes)
    certs = [x for x in stub() if x["op"] == "CERT"]
    assert len(certs) == 1 and certs[0]["args"] == ["nc1"]
    assert certs[0]["payload"].startswith("NC1 ")
    circ = [x for x in stub() if x["op"] == "CIRCUIT"][-1]["payload"]
    claim = cert.read_claim(out + ".claim.json", net, rg)
    assert circ == leanexe.circuit_source(net, rg, claim)
    os.remove(out + ".claim.json")
    monkeypatch.setenv("STUB_CERT", "fail")
    assert search.lean_claim(net, rg, out, log=lambda s: None) == 1
    assert not os.path.exists(out + ".claim.json")
    assert not os.path.exists(out + ".claim.json.pending")


@pytest.fixture
def no_reference_cover(monkeypatch, no_reference):
    from gen.net import vectors

    def boom(*a, **k):
        raise AssertionError("a Python reference verdict was used on the Lean gate path")
    for mod, fn in ((cert, "check_cover_parallel"), (cert, "check_cover"),
                    (vectors, "py_verdict"), (vectors, "py_gain_verdict")):
        monkeypatch.setattr(mod, fn, boom)


@pytest.mark.parametrize("toml,kind", [("ota5_unity.toml", "nc1"),
                                       ("ota5_unity_gain.toml", "nc2")])
def test_prove_takes_the_lean_verdict(stub, no_reference_cover, tmp_path, monkeypatch, toml,
                                      kind):
    import shutil
    from gen.net import prove
    for f in ("ota5_unity.sp", toml):
        shutil.copy(ROOT / "specs" / "net" / f, tmp_path / f)
    out = tmp_path / "M.lean"
    args = [str(tmp_path / "ota5_unity.sp"), str(tmp_path / toml), "-o", str(out), "--jobs", "1",
            "--work", str(tmp_path / "work"), "--no-falsify"]
    assert prove.main(args) == 0
    certs = [x for x in stub() if x["op"] == "CERT"]
    assert certs and certs[-1]["args"] == [kind]
    assert out.exists()
    out.unlink()
    monkeypatch.setenv("STUB_CERT", "fail")
    assert prove.main(args) == 1
    assert not out.exists()


def test_exe_vectors_from_committed_modules(tmp_path):
    """The vectors build; their circuit sources occur verbatim in the modules (exe_vectors
    asserts it); every kind of expectation is present."""
    from gen.net import exe_vectors
    V = exe_vectors.write(tmp_path / "v.jsonl")
    kinds = {(v["req"].split()[0], v["expect"]) for v in V}
    assert {("CIRCUIT", "ok"), ("CERT", "ok"), ("LEAF", "ok"), ("LEAF", "fail"),
            ("CERT", "fail"), ("LEAF", "err")} <= kinds
    assert any(v["req"] == "LEAF gain" for v in V) and any(v["req"] == "LEAF dc" for v in V)
    reqs = {(v["req"], v["expect"]) for v in V}
    assert {("CERT xnc1", "ok"), ("CERT xnc1", "fail"), ("LEAF xdc", "ok"), ("LEAF xdc", "fail"),
            ("CERT xwnc1", "ok"), ("CERT xwnc1", "fail"), ("LEAF xwdc", "ok"),
            ("LEAF xwdc", "fail"), ("LEAF xwdc", "err"), ("CERT xnc2", "ok"),
            ("CERT xnc2", "fail"), ("LEAF xgain", "ok"), ("CERT nc6", "ok"), ("CERT nc6", "fail"),
            ("LEAF stab", "ok"), ("LEAF stab", "fail"), ("LEAF bw", "err")} <= reqs
    for c, k in (("nc4", "ugf"), ("nc4-2", "ugf2"), ("nc5", "pm"), ("nc5x", "pmx")):
        assert {(f"CERT {c}", "ok"), (f"LEAF {k}", "ok"), (f"LEAF {k}", "fail")} <= reqs
    assert {v["module"] for v in V} >= {"Ota5UnityMm", "Ota5UnitySzg", "Ota5UnityStabCox",
                                         "Ota5UnityBw25Cox"}
    assert ("LEAF bw", "ok") in reqs and ("CERT nc7", "ok") in reqs
    assert {("CERT ns2", "ok"), ("CERT ns2", "fail"), ("LEAF states2", "ok"),
            ("LEAF states2", "fail"), ("LEAF states3", "ok"), ("LEAF states3", "fail"),
            ("CERT ncf", "ok"), ("CERT ncf", "fail"), ("LEAF confine", "ok"),
            ("LEAF confine", "fail"), ("CERT dead", "ok"), ("CERT dead", "fail"),
            ("CERT deadx", "ok"), ("CERT deadx", "fail")} <= reqs


@pytest.mark.needs_exe
def test_exe_vectors_against_the_real_executable(tmp_path, monkeypatch):
    from gen.net import exe_vectors
    exe_vectors.write(tmp_path / "v.jsonl")
    assert exe_vectors.run(tmp_path / "v.jsonl", exe=os.environ["NETCHECK_EXE_REAL"]) == 0


def _pkg(tmp_path, lake_rc):
    """A binary in a lake package's .lake/build/bin and a fake `lake` answering --no-build
    with `lake_rc` (0 current, 3 out of date)."""
    b = tmp_path / "pkg" / ".lake" / "build" / "bin"
    b.mkdir(parents=True)
    (tmp_path / "pkg" / "lakefile.toml").write_text('name = "x"\n')
    exe = b / "netcheck"
    exe.write_text(f"#!/bin/sh\nexec {sys.executable} {STUB} \"$@\"\n")
    exe.chmod(0o755)
    lake = tmp_path / "lake"
    lake.write_text(f"#!/bin/sh\necho \"$PWD $*\" >> {tmp_path / 'lake.log'}\n"
                    f"echo 'error: target is out-of-date'\nexit {lake_rc}\n")
    lake.chmod(0o755)
    return exe, lake


@pytest.mark.parametrize("rc,ok", [(0, True), (3, False), (1, False)])
def test_currency_is_lakes_content_rule(tmp_path, monkeypatch, rc, ok):
    """The binary is current exactly when `lake build netcheck --no-build` in its package says
    so (exit 0); out of date (3) and an undecided lake (other) are refused. No mtime is read."""
    monkeypatch.setattr(leanexe, "_CURRENT", {})
    monkeypatch.delenv("NETCHECK_EXE_UNCHECKED", raising=False)
    exe, lake = _pkg(tmp_path, rc)
    monkeypatch.setenv("LAKE", str(lake))
    monkeypatch.setenv("NETCHECK_EXE", str(exe))
    if ok:
        assert leanexe.exe_path() == str(exe)
        leanexe.exe_path()                       # once per process
        assert (tmp_path / "lake.log").read_text().splitlines() == [
            f"{tmp_path / 'pkg'} build netcheck --no-build"]
    else:
        with pytest.raises(leanexe.LeanExeError,
                           match="out of date with its sources" if rc == 3 else "could not tell"):
            leanexe.exe_path()


def test_a_binary_outside_a_lake_package_is_refused(tmp_path, monkeypatch):
    monkeypatch.setattr(leanexe, "_CURRENT", {})
    monkeypatch.delenv("NETCHECK_EXE_UNCHECKED", raising=False)
    exe = tmp_path / "netcheck"
    exe.write_text("#!/bin/sh\n")
    exe.chmod(0o755)
    monkeypatch.setenv("NETCHECK_EXE", str(exe))
    with pytest.raises(leanexe.LeanExeError, match="not inside a lake package"):
        leanexe.exe_path()
    monkeypatch.setenv("NETCHECK_EXE_UNCHECKED", "1")
    assert leanexe.exe_path() == str(exe)


@pytest.mark.parametrize("layout", ["manifest", "require"])
def test_lake_is_never_started_where_it_would_fetch(tmp_path, monkeypatch, layout):
    """A package whose packages are not under .lake/packages (a fresh worktree): refused with
    lakeguard's message, and lake is not started."""
    monkeypatch.setattr(leanexe, "_CURRENT", {})
    monkeypatch.delenv("NETCHECK_EXE_UNCHECKED", raising=False)
    exe, lake = _pkg(tmp_path, 0)
    pkg = tmp_path / "pkg"
    if layout == "manifest":
        (pkg / "lake-manifest.json").write_text('{"packages": [{"name": "mathlib"}]}')
    else:
        (pkg / "lakefile.toml").write_text('name = "x"\n\n[[require]]\nname = "mathlib"\n')
    monkeypatch.setenv("LAKE", str(lake))
    monkeypatch.setenv("NETCHECK_EXE", str(exe))
    with pytest.raises(leanexe.LeanExeError, match="refusing to run lake here"):
        leanexe.exe_path()
    assert not (tmp_path / "lake.log").exists()
    (pkg / ".lake" / "packages" / "mathlib").mkdir(parents=True)
    if layout == "manifest":
        assert leanexe.exe_path() == str(exe)


@pytest.mark.skipif(__import__("shutil").which("lake") is None, reason="needs lake (elan)")
def test_currency_on_a_real_lake_build(tmp_path, monkeypatch):
    """A real lake package with an executable: a checkout-style mtime bump with unchanged
    content is current; a one-byte source change is refused (the binary was built before it);
    after the rebuild it is current again."""
    import shutil
    import subprocess as sp
    monkeypatch.delenv("NETCHECK_EXE_UNCHECKED", raising=False)
    monkeypatch.delenv("LAKE", raising=False)
    pkg = tmp_path / "tiny"
    pkg.mkdir()
    shutil.copy(ROOT / "lean-toolchain", pkg / "lean-toolchain")
    (pkg / "lakefile.toml").write_text('name = "tiny"\n\n[[lean_exe]]\nname = "netcheck"\n'
                                       'root = "Main"\n')
    src = pkg / "Main.lean"
    src.write_text("def main : IO Unit := pure ()\n")
    build = lambda: sp.run(["lake", "build", "netcheck"], cwd=pkg, capture_output=True,
                           timeout=600)
    assert build().returncode == 0
    exe = pkg / ".lake" / "build" / "bin" / "netcheck"

    def current():
        monkeypatch.setattr(leanexe, "_CURRENT", {})
        return leanexe.exe_current(str(exe))
    assert current() == ""
    st = src.stat()
    os.utime(src, (st.st_atime + 3600, st.st_mtime + 3600))      # checkout: same content
    assert current() == ""
    src.write_text("def main : IO Unit := pure () \n")             # one byte more
    assert "out of date" in current()
    assert build().returncode == 0
    assert current() == ""


@pytest.mark.parametrize("jobs", [1, 2])
def test_search_leaves_no_checker_process_behind(stub, ota, no_reference, tmp_path, jobs):
    """Every checker process a search starts (the main process's, a sequential run's worker
    context's, each pool worker's) has exited when `build` returns: the real one holds about
    500 MB."""
    import time
    net, rg = ota
    tree, st, info = search.build(net, rg, jobs=jobs, log=lambda s: None, time_cap=300)
    assert st.leaves > 0 and any(x["op"] == "CIRCUIT" for x in stub())
    deadline = time.time() + 10
    while time.time() < deadline and _live_stubs(tmp_path):
        time.sleep(0.1)
    assert _live_stubs(tmp_path) == []


def _live_stubs(tmp_path):
    """Live stub checkers of this test: processes whose environment names this test's log."""
    want = f"STUB_LOG={tmp_path / 'stub.log'}".encode()
    out = []
    for d in pathlib.Path("/proc").iterdir():
        if not d.name.isdigit() or int(d.name) == os.getpid():
            continue
        try:
            env = (d / "environ").read_bytes().split(b"\0")
            cmd = (d / "cmdline").read_bytes()
            state = (d / "stat").read_text().rsplit(")", 1)[1].split()[0]
        except OSError:
            continue
        if want in env and b"stub_netcheck.py" in cmd and state != "Z":
            out.append(int(d.name))
    return out


def test_search_closes_its_checker_when_it_fails(stub, ota, no_reference, tmp_path, monkeypatch):
    import time
    monkeypatch.setenv("STUB_LEAF", "err boom")
    with pytest.raises(leanexe.LeanExeError):
        search.build(*ota, jobs=1, log=lambda s: None, time_cap=300)
    deadline = time.time() + 10
    while time.time() < deadline and _live_stubs(tmp_path):
        time.sleep(0.1)
    assert _live_stubs(tmp_path) == []


# ------------------------------------------------------------------ EVAL: whole-module verdicts

def test_module_gate_takes_every_def_and_checked_expression():
    """For every committed module: the EVAL payload has all of the module's definitions, no
    theorem, and gateVerdict is the conjunction of its checked theorems' left-hand sides."""
    import glob
    import re
    r = leanexe.resolve_cert_module(str(ROOT))
    mods = sorted(glob.glob(str(ROOT / "AnalogLeanCerts" / "*.lean")))
    assert len(mods) > 40
    for f in mods:
        if "Sharded" in f:
            continue
        t = pathlib.Path(f).read_text()
        if pathlib.Path(f[:-len(".lean")]).is_dir() and not leanexe._CHECKED.search(t):
            # the final file of a sharded process-box module: its checks are in the part
            # files (one `pchecked_i` each); `prove --shard` does not EVAL it
            with pytest.raises(leanexe.ModuleGateError):
                leanexe.module_gate(t, r)
            continue
        ns, p = leanexe.module_gate(t, r)
        own = set(re.findall(r"^def (\w+)", t, re.M))
        assert own <= set(re.findall(r"^def (\w+)", p, re.M)), f
        assert not re.search(r"^theorem ", p, re.M), f
        lhs = [e.strip() for _, e in leanexe._CHECKED.findall(t)]
        v = p[p.rindex("def gateVerdict : Bool :="):]
        assert all(f"({e})" in v for e in lhs), f
        assert all(i.startswith("NetCheck") for i in re.findall(r"^import (\S+)", p, re.M)), f


def test_prove_evaluates_the_module_before_writing(stub, no_reference_cover, tmp_path,
                                                    monkeypatch):
    """Before the module is written, EVAL sends its definitions and gateVerdict = its checked
    expression; a fail leaves no file."""
    import shutil
    from gen.net import prove
    for f in ("ota5_unity.sp", "ota5_unity.toml"):
        shutil.copy(ROOT / "specs" / "net" / f, tmp_path / f)
    out = tmp_path / "M.lean"
    args = [str(tmp_path / "ota5_unity.sp"), str(tmp_path / "ota5_unity.toml"), "-o", str(out),
            "--jobs", "1", "--work", str(tmp_path / "w"), "--no-falsify"]
    assert prove.main(args) == 0
    ev = [x for x in stub() if x["op"] == "EVAL"]
    assert len(ev) == 1 and ev[0]["args"] == ["M"]
    p = ev[0]["payload"]
    assert "def gateVerdict : Bool :=\n  (NetCheck.checkCert netlist ranges spec cert)" in p
    ns, want = leanexe.module_gate(out.read_text())
    assert p == want
    out.unlink()
    monkeypatch.setenv("STUB_EVAL", "fail")
    assert prove.main(args) == 1 and not out.exists()


def test_gate_before_write_resolves_parts_of_the_same_run(stub, monkeypatch):
    """A sharded module's parts written in the same run are taken from `pending`, not from
    the repository."""
    import glob
    main = ROOT / "AnalogLeanCerts" / "BetaMultStartupPdStates.lean"
    if not main.exists():
        pytest.skip("no sharded module in this tree")
    r = leanexe.resolve_cert_module(str(ROOT))
    t = main.read_text()
    part = "AnalogLeanCerts.BetaMultStartupPdStates.Part0"
    pending = {part: r(part).replace("namespace BetaMultStartupPdStates",
                                     "namespace BetaMultStartupPdStates\n\ndef marker0 : Nat := 0", 1)}
    assert leanexe.gate_before_write(t, pending, log=lambda s: None) == ""
    ev = [x for x in stub() if x["op"] == "EVAL"]
    # one EVAL per imported module with checks (Base, every part), then the module's own
    nparts = len(glob.glob(str(main.parent / "BetaMultStartupPdStates" / "Part*.lean")))
    assert len(ev) >= nparts + 1
    assert any("def marker0 : Nat := 0" in x["payload"] for x in ev[:-1])
    assert all("gateVerdict_" not in x["payload"] for x in ev)
    assert "schecked" not in ev[-1]["payload"] and "ss_0.length" in ev[-1]["payload"]


def test_parts_share_the_main_namespace_and_other_modules_nest():
    """The executable elaborates the payload inside `namespace <main>`: a shard part's
    definitions (same namespace) are not wrapped again (ns.ns.scert_k would be unknown from ns);
    another module's (a dead module's DC module) go in its own namespace, named ns2.x from ns."""
    r = leanexe.resolve_cert_module(str(ROOT))
    main = ROOT / "AnalogLeanCerts" / "BetaMultStartupPdStates.lean"
    if main.exists():
        ns, p = leanexe.module_gate(main.read_text(), r)
        assert ns == "BetaMultStartupPdStates"
        assert f"namespace {ns}" not in p and "gateVerdict_0" in p
        assert f"{ns}.gateVerdict_" not in p
    ns, p = leanexe.module_gate((ROOT / "AnalogLeanCerts" / "BetaMultDead.lean").read_text(), r)
    assert ns == "BetaMultDead" and "namespace BetaMult\n" in p and "end BetaMult\n" in p


def test_every_module_write_is_gated_by_eval(stub, monkeypatch):
    """There is no gate mode without the module EVAL: gate_before_write always asks the
    executable (the Python reference is deprecated, ANALOG_GATE=python-reference refused)."""
    t = (ROOT / "AnalogLeanCerts" / "Ota5Unity.lean").read_text()
    assert leanexe.gate_before_write(t, log=lambda s: None) == ""
    assert [x for x in stub() if x["op"] == "EVAL"]
    monkeypatch.setenv("STUB_EVAL", "fail")
    assert leanexe.gate_before_write(t, log=lambda s: None) != ""


# ------------------------------------------------------------------ X path (spec §16, §17)

@pytest.mark.parametrize("mod,has", [("PtatDiode", "diodes :="),
                                     ("Ota5UnityMm", "def wins :"),
                                     ("Ota5UnitySzg", "def gainSpec"),
                                     ("Ota5UnityUgf", "def ugfSpec"),
                                     ("Ota5UnityUgfCox", "def ugfSpec"),
                                     ("Miller2UnityPmCox", "def pmSpec"),
                                     ("Miller2UnityXoverCox", "def xSpec"),
                                     ("Ota5UnityStabCox", "def stabSpec"),
                                     ("Ota5UnityBw25Cox", "def bwSpec")])
def test_circuit_source_is_the_modules_own_text(mod, has):
    """The CIRCUIT source of an X-path module (diodes; offsets with the difference windows
    `wins`; offsets with gain) or of a UGF, PM, crossover, stability or bandwidth module is
    made of the committed module's own definitions, verbatim."""
    import re
    from gen.net import exe_vectors, lean_emit, netlist, ranges
    text = (ROOT / "AnalogLeanCerts" / f"{mod}.lean").read_text()
    rg = ranges.load(exe_vectors._pin(text, "ranges"))
    net = netlist.load(exe_vectors._pin(text, "netlist"), models=rg.models)
    src = leanexe.circuit_source(net, rg, lean_emit.read_claim_raw(text))
    assert has in src
    for block in re.split(r"\n\n+", src.strip()):
        assert block.strip() in text, block[:200]


# ------------------------------------------------------------------ request deadlines

def test_a_silent_checker_is_killed_at_the_request_deadline(stub, ota, monkeypatch):
    """A checker that never answers: the request fails at its deadline, naming the request,
    and the process is killed (no wait without end)."""
    import time
    monkeypatch.setenv("STUB_HANG", "LEAF")
    net, rg = ota
    g = leanexe.LeanChecker(net, rg, timeout=1.5)
    t = time.monotonic()
    with pytest.raises(leanexe.LeanExeError, match=r"request #2 \(LEAF dc, \d+ bytes\).*deadline of 2 s.*killed"):
        g.check_leaf(*_leaf(net, rg))
    assert time.monotonic() - t < 30
    assert g.proc.poll() is not None
    g.close()


def test_a_silent_eval_is_killed_at_its_deadline(stub, monkeypatch):
    monkeypatch.setenv("STUB_HANG", "EVAL")
    monkeypatch.setenv("NETCHECK_DEADLINE", "1")
    text = (ROOT / "AnalogLeanCerts" / "Ota5Unity.lean").read_text()
    with pytest.raises(leanexe.LeanExeError, match=r"EVAL Ota5Unity .*deadline of 1 s.*killed"):
        leanexe.eval_module(text, leanexe.resolve_cert_module(str(ROOT)))


def test_deadlines_scale_with_size_and_are_never_infinite(monkeypatch):
    monkeypatch.delenv("NETCHECK_DEADLINE", raising=False)
    monkeypatch.delenv("NETCHECK_DEADLINE_PER_MB", raising=False)
    small, big = leanexe.deadline("CERT", 1000), leanexe.deadline("CERT", 50_000_000)
    assert 0 < small < big < float("inf")
    assert big >= 81 * 60                     # the process-box gain CERT took 81 min
    assert leanexe.deadline("LEAF", 10) < small
    assert leanexe.deadline("LEAF", 10, fixed=3) == 3
    monkeypatch.setenv("NETCHECK_DEADLINE_PER_MB", "10")
    assert leanexe.deadline("CERT", 2_000_000) == leanexe.DEADLINE_BASE["CERT"] + 20
    monkeypatch.setenv("NETCHECK_DEADLINE", "42")
    assert leanexe.deadline("EVAL", 10**9) == 42
    for bad in ("0", "-1", "inf", "nan", "x"):
        monkeypatch.setenv("NETCHECK_DEADLINE", bad)
        with pytest.raises(leanexe.LeanExeError):
            leanexe.deadline("CERT", 1)
