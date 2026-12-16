"""`prove DECK RANGES --check FILE` binds DECK and RANGES to FILE: the check used to read only
the paths in FILE's header, so a module was reported "current" (exit 0) for another circuit's
inputs, for files that do not exist, and for a stricter spec it does not prove. The wrapper
passes the user's deck and ranges with --check, so its PROVEN line rested on that.

The refusals need no checker: they come before the module is regenerated. The accepting cases
with the real Lean checker need NETCHECK_EXE_REAL=<path of netcheck> and skip without it."""
import hashlib
import os
import pathlib
import shutil
import subprocess
import sys

import pytest

from gen.net import bind_inputs, prove

ROOT = pathlib.Path(__file__).resolve().parents[3]
NET = ROOT / "specs" / "net"
MOD = ROOT / "AnalogLeanCerts" / "Ota5Unity.lean"
SP, TOML = NET / "ota5_unity.sp", NET / "ota5_unity.toml"

real = pytest.mark.skipif(
    not os.environ.get("NETCHECK_EXE_REAL"),
    reason="needs the real executable: NETCHECK_EXE_REAL=<path of netcheck>")


@pytest.fixture
def no_regeneration(monkeypatch):
    """The module must not be regenerated or sent to the checker when the supplied inputs are
    not its own."""
    def boom(*a, **k):
        raise AssertionError("the module was checked although the supplied inputs are not its own")
    monkeypatch.setattr(prove, "regenerate", boom)
    monkeypatch.setattr(prove, "leanexe_gate", boom)


def run(args, capsys):
    rc = prove.main([str(x) for x in args])
    return rc, capsys.readouterr().out


def sha(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()


def strict(tmp_path):
    p = tmp_path / "strict.toml"
    text = TOML.read_text()
    assert "margin = 0.02 " in text
    p.write_text(text.replace("margin = 0.02 ", "margin = 0.10 ", 1))
    return p


# ---- the three cases that were reported "current"

def test_another_circuits_inputs_are_refused(capsys, no_regeneration):
    sp, tm = NET / "miller2_unity.sp", NET / "miller2_unity.toml"
    rc, out = run([sp, tm, "--check", MOD], capsys)
    assert rc == 1 and "current" not in out
    assert f"NOT BOUND: the supplied netlist {sp}" in out
    assert sha(sp)[:16] in out and sha(SP)[:16] in out          # both hashes, each named
    assert f"NOT BOUND: the supplied ranges file {tm}" in out
    assert sha(tm)[:16] in out and sha(TOML)[:16] in out
    assert "specs/net/ota5_unity.sp" in out and "specs/net/ota5_unity.toml" in out


def test_files_that_do_not_exist_are_refused(capsys, no_regeneration, tmp_path):
    rc, out = run([tmp_path / "no.sp", tmp_path / "no.toml", "--check", MOD], capsys)
    assert rc == 1 and "current" not in out
    assert f"NOT BOUND: the supplied netlist {tmp_path / 'no.sp'} does not exist" in out
    assert f"NOT BOUND: the supplied ranges file {tmp_path / 'no.toml'} does not exist" in out


def test_same_deck_with_a_stricter_spec_is_refused(capsys, no_regeneration, tmp_path):
    tm = strict(tmp_path)
    rc, out = run([SP, tm, "--check", MOD], capsys)
    assert rc == 1 and "current" not in out
    assert "supplied netlist" not in out                         # the deck is the module's
    assert f"NOT BOUND: the supplied ranges file {tm}" in out
    assert sha(tm)[:16] in out and sha(TOML)[:16] in out


# ---- one missing, only one of the two wrong

@pytest.mark.parametrize("args", [[SP], [SP, "--text-only"]])
def test_one_positional_input_with_check_is_a_usage_error(args, capsys):
    with pytest.raises(SystemExit) as e:
        prove.main([str(x) for x in args] + ["--check", str(MOD)])
    assert e.value.code == 2
    assert "both the netlist and the ranges file, or neither" in capsys.readouterr().err


def test_nonexistent_deck_alone_and_nonexistent_ranges_alone(capsys, no_regeneration, tmp_path):
    rc, out = run([tmp_path / "no.sp", TOML, "--check", MOD], capsys)
    assert rc == 1 and "netlist" in out and "ranges file" not in out
    rc, out = run([SP, tmp_path / "no.toml", "--check", MOD], capsys)
    assert rc == 1 and "ranges file" in out and "supplied netlist" not in out


# ---- accepted: the module's own inputs, by any spelling of the path, and by content

@pytest.fixture
def checked(monkeypatch):
    """The module texts that reached the verdict step (the Lean checker, stubbed here) after
    the ordinary check: header pins, body hash, regeneration."""
    calls = []
    monkeypatch.setattr(prove, "leanexe_gate", lambda full: calls.append(full) or "")
    return calls


def test_the_modules_own_inputs_pass_to_the_ordinary_check(capsys, checked, tmp_path,
                                                          monkeypatch):
    rc, out = run([SP, TOML, "--check", MOD], capsys)
    assert rc == 0 and len(checked) == 1 and "NOT BOUND" not in out and "note" not in out
    monkeypatch.chdir(NET)                                       # a relative spelling
    rc, out = run(["ota5_unity.sp", "./ota5_unity.toml", "--check", MOD], capsys)
    assert rc == 0 and len(checked) == 2 and "note" not in out
    link = tmp_path / "l.sp"
    link.symlink_to(SP)                                          # a symlink to the same file
    rc, out = run([link, TOML, "--check", MOD], capsys)
    assert rc == 0 and len(checked) == 3 and "note" not in out


def test_same_content_at_another_path_is_accepted_with_a_note(capsys, checked, tmp_path):
    """The pin is the content: a copy with the header's sha256 is the input the theorem is
    about. The check still reads (and hashes) the file at the header's path, and says so."""
    sp, tm = tmp_path / "copy.sp", tmp_path / "copy.toml"
    shutil.copy(SP, sp)
    shutil.copy(TOML, tm)
    rc, out = run([sp, tm, "--check", MOD], capsys)
    assert rc == 0 and len(checked) == 1
    assert f"note: the supplied netlist {sp} is a copy" in out
    assert "specs/net/ota5_unity.sp" in out and sha(SP)[:16] in out


def test_standalone_check_is_unchanged(capsys, checked):
    rc, out = run(["--check", MOD], capsys)
    assert rc == 0 and checked == [MOD.read_text()]
    assert out.splitlines()[-1] == f"{MOD}: current" and "note" not in out


def pins_of(module):
    """The header pins as check_file hands them to bind_inputs."""
    from gen.net import header_path
    import re
    out = {}
    for key in ("netlist", "ranges"):
        m = re.search(rf"^{key}: (\S+) sha256 ([0-9a-f]{{64}})$", module.read_text(), re.M)
        out[key] = (header_path.decode(m.group(1)), prove.resolve(m.group(1)), m.group(2))
    return out


def test_header_paths_are_decoded_and_typed_paths_are_not(tmp_path):
    """A header path with an encoded space or dash names the decoded file; a path the user
    typed is taken literally."""
    d = tmp_path / "my decks" / "-x"
    d.mkdir(parents=True)
    sp, tm = d / "a b.sp", d / "r.toml"
    shutil.copy(SP, sp)
    shutil.copy(TOML, tm)
    head = (f"/-\nGenerated by `python -m gen.net.cli prove`\n"
            f"netlist: {prove.relpath(sp)} sha256 {sha(sp)}\n"
            f"ranges: {prove.relpath(tm)} sha256 {sha(tm)}\n-/\n")
    assert " " not in prove.relpath(sp) and "%20" in prove.relpath(sp)
    m = tmp_path / "M.lean"
    m.write_text(head)
    pins = pins_of(m)
    assert pins["netlist"][1] == sp
    assert bind_inputs.problems(pins, sp, tm) == ([], [])
    probs, _ = bind_inputs.problems(pins, prove.relpath(sp), tm)   # the encoded spelling, typed
    assert len(probs) == 1 and "does not exist" in probs[0]
    probs, notes = bind_inputs.problems(pins, SP, tm)             # same content elsewhere
    assert probs == [] and len(notes) == 1 and str(sp) in notes[0]
    tm.write_text(tm.read_text() + "\n# changed\n")
    probs, _ = bind_inputs.problems(pins, sp, tm)
    assert len(probs) == 1 and "ranges file" in probs[0]


def test_a_file_without_a_header_is_not_current(tmp_path, capsys, no_regeneration):
    m = tmp_path / "M.lean"
    m.write_text("theorem dc : True := trivial\n")
    rc, out = run([SP, TOML, "--check", m], capsys)
    assert rc == 1 and "no generator header" in out and "current" not in out
    rc, out = run([SP, TOML, "--check", tmp_path / "absent.lean"], capsys)
    assert rc == 1 and "cannot read" in out and "current" not in out
    m.write_bytes(b"\xff\xfe")
    rc, out = run([SP, TOML, "--check", m], capsys)
    assert rc == 1 and "cannot read" in out


def test_tightened_default_path_is_the_generators(tmp_path):
    from gen.net import tighten
    src = tmp_path / "my.ranges.toml"
    assert tighten.ranges_out(str(src), None) == tmp_path / "my.ranges.tight.toml"
    assert tighten.ranges_out(str(src), str(tmp_path / "w.toml")) == tmp_path / "w.toml"


@real
def test_real_checker_accepts_the_modules_inputs_and_refuses_the_others(tmp_path):
    """The reviewer's reproduction, through the CLI with the Lean checker as the gate."""
    env = {**os.environ, "NETCHECK_EXE": os.environ["NETCHECK_EXE_REAL"], "ANALOG_GATE": "lean"}

    def cli(*args):
        r = subprocess.run([sys.executable, "-m", "gen.net.cli", "prove", *map(str, args)],
                           cwd=ROOT, env=env, capture_output=True, text=True, timeout=900)
        return r.returncode, r.stdout + r.stderr
    rc, out = cli(SP, TOML, "--check", MOD)
    assert rc == 0 and out.strip().endswith("current"), out
    rc, out = cli("--check", MOD)
    assert rc == 0 and out.strip().endswith("current"), out
    for args in ((NET / "miller2_unity.sp", NET / "miller2_unity.toml"),
                 (tmp_path / "no.sp", tmp_path / "no.toml"), (SP, strict(tmp_path))):
        rc, out = cli(*args, "--check", MOD)
        assert rc == 1 and "NOT BOUND" in out and "current" not in out, out


class TwoProbes:
    """tighten's clock for this test: its --budget is wall-clock time, and on a loaded machine
    a small budget ended before the first probe closed. This clock stands still for tighten's
    first ten readings (the sampling, the probe at the file's bound and one probe above it)
    and is past the budget afterwards: the run does two probes however long they take, each
    with the whole budget as its search cap."""

    def __init__(self):
        self.n = 0

    def time(self):
        self.n += 1
        return 0.0 if self.n <= 10 else 1.0e6


def test_tighten_flow_binds_to_the_ranges_it_wrote(tmp_path, capsys, monkeypatch):
    """--tighten proves a tightened copy of the ranges file. The module is the theorem of that
    copy: checked with it, it is bound; checked with the file that was given, it is refused
    (unless nothing was tightened and the two files are equal). The search, the probes and the
    check are the real ones; only tighten's clock is replaced (TwoProbes)."""
    from gen.net import tighten
    monkeypatch.setattr(tighten, "time", TwoProbes())
    for f in ("ota5_unity.sp", "ota5_unity_gain.toml"):
        shutil.copy(NET / f, tmp_path / f)
    sp, src = tmp_path / "ota5_unity.sp", tmp_path / "ota5_unity_gain.toml"
    out, tight = tmp_path / "Ota5UnityGain.lean", tmp_path / "t.toml"
    rc = prove.main([str(sp), str(src), "-o", str(out), "--tighten", "--budget", "600", "--jobs",
                     "1", "--work", str(tmp_path / "w"), "--write-ranges", str(tight)])
    log = capsys.readouterr().out
    assert rc == 0, log
    assert f"wrote {out} and {tight}" in log                  # the summary names the file proved
    assert bind_inputs.problems(pins_of(out), sp, tight) == ([], [])
    assert prove.main([str(sp), str(tight), "--check", str(out)]) == 0
    capsys.readouterr()
    if tight.read_bytes() != src.read_bytes():
        rc = prove.main([str(sp), str(src), "--check", str(out)])
        o = capsys.readouterr().out
        assert rc == 1 and f"NOT BOUND: the supplied ranges file {src}" in o and "current" not in o


# ---- one module file, read once: the path the user typed, relative to the caller's directory

def _cli(args, cwd, env=None):
    """The CLI as a user runs it from `cwd` (the package on PYTHONPATH)."""
    e = {**os.environ, "PYTHONPATH": str(ROOT), "ANALOG_GATE": "lean", **(env or {})}
    e.pop("NETCHECK_EXE", None)          # the cases below are decided before any checker runs
    r = subprocess.run([sys.executable, "-m", "gen.net.cli", "prove", *map(str, args)],
                       cwd=cwd, env=e, capture_output=True, text=True, timeout=300)
    return r.returncode, r.stdout + r.stderr


@pytest.fixture
def edited_copy(tmp_path):
    """Another working directory holding AnalogLeanCerts/Ota5Unity.lean, a copy of the shipped
    module with a comment appended (its body no longer has the header's body-sha256)."""
    d = tmp_path / "elsewhere"
    (d / "AnalogLeanCerts").mkdir(parents=True)
    p = d / "AnalogLeanCerts" / "Ota5Unity.lean"
    p.write_text(MOD.read_text() + "\n-- edited\n")
    return d, p


@pytest.mark.parametrize("inputs", [(), (SP, TOML)], ids=["standalone", "with-inputs"])
def test_relative_module_path_names_the_callers_file(edited_copy, inputs):
    """The same relative name exists in the caller's directory (edited) and in the repository
    (intact). The check used to bind to one file and regenerate against the other, and said
    "current" for the edited one. Relative and absolute spelling must agree: STALE."""
    d, p = edited_copy
    for name in ("AnalogLeanCerts/Ota5Unity.lean", str(p)):
        rc, out = _cli([*inputs, "--check", name], d)
        assert rc == 1 and "current" not in out, (name, out)
        assert "STALE: the file body was edited" in out, (name, out)


def test_relative_module_path_from_a_directory_that_is_not_the_root(tmp_path, monkeypatch,
                                                                    capsys):
    """An intact copy, named relative to the caller's directory, is the file that is checked
    (its bytes reach the verdict step); a path the user typed is not percent-decoded."""
    d = tmp_path / "my%20work"
    d.mkdir()
    shutil.copy(MOD, d / "Ota5Unity.lean")
    seen = []
    monkeypatch.setattr(prove, "leanexe_gate", lambda full: seen.append(full) or "")
    monkeypatch.chdir(d)
    assert prove.main(["--check", "Ota5Unity.lean"]) == 0
    assert seen == [MOD.read_text()] and "Ota5Unity.lean: current" in capsys.readouterr().out
    monkeypatch.chdir(tmp_path)
    assert prove.main([str(SP), str(TOML), "--check", "my%20work/Ota5Unity.lean"]) == 0
    assert len(seen) == 2
    assert prove.main(["--check", "my work/Ota5Unity.lean"]) == 1      # no such file
    assert "cannot read" in capsys.readouterr().out


def test_symlinked_module(edited_copy, tmp_path, monkeypatch, capsys):
    d, p = edited_copy
    links = tmp_path / "links"
    links.mkdir()
    (links / "Ota5Unity.lean").symlink_to(p)                  # to the edited copy
    rc, out = _cli(["--check", "links/Ota5Unity.lean"], tmp_path)
    assert rc == 1 and "STALE: the file body was edited" in out, out
    (links / "Ota5Unity.lean").unlink()
    (links / "Ota5Unity.lean").symlink_to(MOD)                # to the shipped module
    monkeypatch.setattr(prove, "leanexe_gate", lambda full: "")
    monkeypatch.chdir(tmp_path)
    assert prove.main([str(SP), str(TOML), "--check", "links/Ota5Unity.lean"]) == 0
    assert "current" in capsys.readouterr().out


def test_the_module_is_read_once(tmp_path, monkeypatch, capsys):
    """Header, body hash, input binding and regeneration all work on one snapshot of the
    module: the file is opened once, so no two steps can see different contents."""
    import io
    d = tmp_path / "w"
    d.mkdir()
    mod = d / "Ota5Unity.lean"
    shutil.copy(MOD, mod)
    opened, real_open = [], io.open

    def counting(file, *a, **k):
        if not isinstance(file, int) and os.path.realpath(os.fspath(file)) == str(mod.resolve()):
            opened.append(file)
        return real_open(file, *a, **k)
    monkeypatch.setattr(io, "open", counting)
    monkeypatch.setattr("builtins.open", counting)
    monkeypatch.setattr(prove, "leanexe_gate", lambda full: "")
    monkeypatch.chdir(d)
    assert prove.main([str(SP), str(TOML), "--check", "Ota5Unity.lean"]) == 0
    assert len(opened) == 1, opened
