"""Sharded states v3 modules (`cli states3`, gen/net/states3_emit.py, states3_cli.py).

The verdict on the skeleton and the shards is the Lean checker executable's EVAL of the module;
here the executable is the protocol stub (stub_netcheck.py: EVAL ok, or fail with
STUB_EVAL=fail), except in the `needs_exe` test: these tests cover the skeleton, the file layout,
the Lean text and `--lean-check`'s regeneration. The deprecated Python shard check
(`states_v3.shard_ref`) has its own `deprecated_pyref` tests."""
import os
import pathlib

import pytest

STUB = pathlib.Path(__file__).with_name("stub_netcheck.py")


@pytest.fixture(autouse=True)
def stub_exe(tmp_path, monkeypatch):
    import stat
    import sys
    exe = tmp_path / "netcheck"
    exe.write_text(f"#!/bin/sh\nexec {sys.executable} {STUB} \"$@\"\n")
    exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
    monkeypatch.setenv("NETCHECK_EXE", str(exe))
    monkeypatch.setenv("NETCHECK_EXE_UNCHECKED", "1")
    monkeypatch.delenv("STUB_EVAL", raising=False)

from gen.net import states3_cli as C
from gen.net import states3_emit as E

ROOT = pathlib.Path(__file__).resolve().parents[3]
DECK = ROOT / "specs" / "net" / "beta_mult_startup_pd.sp"
NOM = ROOT / "specs" / "net" / "beta_mult_startup_pd_nom.toml"


def test_parse_skel():
    assert E.parse_skel("NSS Z") == ("Z",)
    assert E.parse_skel("NSS S 6 300 Z S 0 5 Z Z") == ("S", 6, 300, ("Z",), ("S", 0, 5, ("Z",), ("Z",)))
    for bad in ("NSS S 6 300 Z", "NSS Z Z", "NS3 Z", "NSS P", "", "NSS S -1 3 Z Z", "NSS S 0 x Z Z"):
        with pytest.raises(E.SkelError):
            E.parse_skel(bad)


def test_skel_boxes_as_lean():
    # NetCheckTests/States3Shard.lean
    b2 = [(0, 10), (0, 4)]
    t = E.parse_skel("NSS S 0 5 Z S 1 2 Z Z")
    assert E.skel_boxes(t, b2) == [[(0, 5), (0, 4)], [(5, 10), (0, 2)], [(5, 10), (2, 4)]]
    assert E.skel_boxes(E.parse_skel("NSS S 0 11 Z Z"), b2) is None
    assert E.skel_boxes(E.parse_skel("NSS S 0 5 Z Z"), b2, k=0) is None
    assert E.skel_boxes(E.parse_skel("NSS S 0 0 Z Z"), b2) is None       # cut on the edge


def test_groups():
    assert E.groups(["a" * 3, "b" * 3, "c" * 3], 6) == [[0, 1], [2]]
    assert E.groups(["a" * 10, "b"], 6) == [[0], [1]]
    assert E.groups(["a"], 6) == [[0]]


SHARD = "NS3 4 8 6 1 P 1 2 3"          # never parsed: the executable is stubbed


def _write(tmp_path, skel, n, monkeypatch, max_bytes=None):
    certs = tmp_path / "c.txt"
    certs.write_text(skel + "\n" + "".join(f"{SHARD} {k}\n" for k in range(n)))
    out = tmp_path / "PdS3.lean"
    args = [str(DECK), str(NOM), "--certs", str(certs), "--lean", str(out)]
    if max_bytes:
        args += ["--max-bytes", str(max_bytes)]
    return C.main(args), out


def test_module_files_and_lean_check(tmp_path, monkeypatch):
    # split T (parameter 6) at the midpoint of the nominal range, then vdd (7)
    from gen.net import states_search
    from gen.net.check import root_box
    net, rg = states_search.load(str(DECK), str(NOM))
    rb = root_box(net, rg)
    cT = (rb[6][0] + rb[6][1]) // 2
    cV = (rb[7][0] + rb[7][1]) // 2
    skel = f"NSS S 6 {cT} Z S 7 {cV} Z Z"
    rc, out = _write(tmp_path, skel, 3, monkeypatch, max_bytes=2 * len(SHARD) + 4)
    assert rc == 0
    d = tmp_path / "PdS3"
    assert sorted(p.name for p in d.iterdir()) == ["Base.lean", "Part0.lean", "Part1.lean"]
    base, final = (d / "Base.lean").read_text(), out.read_text()
    assert "theorem skchecked : NetCheck.checkSSkel3 netlist ranges box windows skel pboxes = true" in base
    assert "max-bytes" in base
    p0, p1 = (d / "Part0.lean").read_text(), (d / "Part1.lean").read_text()
    assert "theorem schecked_0 : NetCheck.checkSShardAt3 netlist box windows pboxes 0 scert_0 = true" in p0
    assert "schecked_1" in p0 and "schecked_2" in p1
    for k in range(3):
        assert f"def ss_{k} : List String := scert_{k} :: ss_{k + 1}" in final
        assert f"NetCheck.JoinStates3.cons schecked_{k} joined_{k + 1}" in final
    assert "def ss_3 : List String := []" in final
    assert ("Net.AllStates netlist ranges (NetSound.States.boxF 4 box) "
            "(NetSound.States.winF 4 windows) :=\n  NetSound.States.checkSShards3_sound netlist "
            "ranges box windows skel pboxes ss_0\n    (NetCheck.JoinStates3.shards skchecked lenchecked "
            "joined_0)") in final
    assert "import AnalogLeanCerts.PdS3.Part0\nimport AnalogLeanCerts.PdS3.Part1\n" in final
    for t in (base, p0, p1, final):
        assert E.audit(t) == []
    assert C.lean_check(out) == []
    # tamper with a shard text, an extra file, a missing part
    (d / "Part1.lean").write_text(p1.replace(f"{SHARD} 2", f"{SHARD} 9"))
    assert any("Part1.lean differs" in b for b in C.lean_check(out))
    (d / "Part1.lean").write_text(p1)
    (d / "Part7.lean").write_text("-- extra\n")
    assert any("not part of the module" in b for b in C.lean_check(out))
    (d / "Part7.lean").unlink()
    (d / "Part1.lean").unlink()
    assert C.lean_check(out) != []


def test_refusals(tmp_path, monkeypatch):
    rc, _ = _write(tmp_path, "NSS S 6 0 Z Z", 2, monkeypatch)        # cut outside the T range
    assert rc == 1
    rc, _ = _write(tmp_path, "NSS Z", 2, monkeypatch)                # 2 shards, 1 box
    assert rc == 1
    monkeypatch.setenv("STUB_EVAL", "fail")            # the executable rejects the module
    certs = tmp_path / "c2.txt"
    certs.write_text("NSS Z\n" + SHARD + "\n")
    assert C.main([str(DECK), str(NOM), "--certs", str(certs), "--check"]) == 1
    assert not (tmp_path / "PdS3x").exists()


@pytest.mark.needs_exe
def test_real_executable_rejects_a_bad_shard(tmp_path, capsys, monkeypatch):
    """The real executable: the module of a malformed shard evaluates to false (or is refused),
    and no module is written."""
    monkeypatch.setenv("NETCHECK_EXE", os.environ["NETCHECK_EXE_REAL"])
    certs = tmp_path / "c.txt"
    certs.write_text("NSS Z\n" + SHARD + "\n")
    assert C.main([str(DECK), str(NOM), "--certs", str(certs), "--lean", str(tmp_path / "X.lean")]) == 1
    assert "FAILED" in capsys.readouterr().out
    assert not (tmp_path / "X.lean").exists()


@pytest.mark.deprecated_pyref
def test_ref_wraps_check_shard_with_the_box_at_index_0(monkeypatch):
    from gen.net import states, states_v3
    seen = []

    def fake(net, rg, pbs, k, text, st=None):
        seen.append((pbs, k, text))
        return states.StatesResult(ok=text == "good", failed="excl", reason="row", path="A.0")
    monkeypatch.setattr(states_v3, "check_shard", fake)
    from gen.net import states_v3
    ref = states_v3.shard_ref()
    assert ref(None, None, None, None, [(1, 2)], "good") == (True, "")
    assert ref(None, None, None, None, [(1, 2)], "bad") == (False, "excl: row at A.0")
    assert seen == [([[(1, 2)]], 0, "good"), ([[(1, 2)]], 0, "bad")]


def test_lean_sample_and_spice_delegate_with_the_states3_header(monkeypatch):
    from gen.net import states3_cli, states_cli
    seen = []
    monkeypatch.setattr(states_cli, "lean_sample",
                        lambda path, n, seed, hre: seen.append(("sample", path, n, seed, hre)) or 0)
    monkeypatch.setattr(states_cli, "lean_spice",
                        lambda path, hre: seen.append(("spice", path, hre)) or 0)
    assert states3_cli.main(["--lean-sample", "F.lean", "-n", "7"]) == 0
    assert states3_cli.main(["--lean-spice", "F.lean"]) == 0
    assert seen == [("sample", "F.lean", 7, 1, states3_cli.HEADER_RE),
                    ("spice", "F.lean", states3_cli.HEADER_RE)]


def test_lean_sample_reads_the_inputs_from_a_states3_header(tmp_path):
    from gen.net import states3_cli, states_cli
    f = tmp_path / "X.lean"
    f.write_text("/-\nGenerated by `python -m gen.net.cli states3 --lean` (x). Do not edit.\n"
                 "netlist: specs/net/none.sp sha256 " + "0" * 64 + "\n"
                 "ranges: specs/net/none.toml sha256 " + "0" * 64 + "\n-/\n")
    import re
    assert re.match(states3_cli.HEADER_RE, f.read_text())
    assert not re.match(states_cli.HEADER_RE, f.read_text())
    with pytest.raises(SystemExit):
        states3_cli.main(["--lean-sample", str(f), "--lean-spice", str(f)])


def test_jobs_gives_the_serial_verdicts_in_shard_order():
    from gen.net import states_search
    from gen.net.check import root_box
    net, rg = states_search.load(str(DECK), str(NOM))
    rb = root_box(net, rg)
    cT = (rb[6][0] + rb[6][1]) // 2
    cV = (rb[7][0] + rb[7][1]) // 2
    skel = f"NSS S 6 {cT} Z S 7 {cV} Z Z"
    texts = [f"{SHARD} {k}" for k in range(3)]

    def ref(net, rg, B, W, pb, t):
        return (not t.endswith((" 0", " 2")), f"no {t[-1]} on {pb[6]}")
    serial = C.check_all(net, rg, None, None, skel, texts, ref=ref)
    for j in (2, 3, 8):
        assert C.check_all(net, rg, None, None, skel, texts, ref=ref, jobs=j) == serial
    assert [b.split(":")[0] for b in serial[1]] == ["shard 0", "shard 2"]


@pytest.mark.deprecated_pyref
def test_check_jobs_with_the_python_shard_check(tmp_path):
    """DEPRECATED: the Python shard check run by check_all in 2 processes."""
    from gen.net import states_search, states_v3
    from gen.net.check import root_box
    net, rg = states_search.load(str(DECK), str(NOM))
    pbs, probs = C.check_all(net, rg, None, None, "NSS Z", [SHARD], ref=states_v3.shard_ref(),
                             jobs=2)
    assert probs == ["shard 0: structure: shard does not parse"]
