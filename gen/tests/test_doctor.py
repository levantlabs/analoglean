"""`./analog doctor` approves a setup only when the README's quick start (`./analog prove` of a
shipped example) can run on it, and `./analog prove` stops with the fix when a prerequisite is
missing. Run in a temporary copy of the entry script with a stub `lake` (never the real one:
in a tree without packages it would fetch Mathlib), a stub Lean checker executable, and a
clean environment (no NETCHECK_EXE, no ANALOG_GATE, no SILK_PYTHON)."""
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import time

import pytest

from conftest import all_docs, section

ROOT = pathlib.Path(__file__).resolve().parents[2]
STUB = ROOT / "gen" / "tests" / "net" / "stub_netcheck.py"
QUICK = ["prove", "specs/net/ota5_unity.sp", "specs/net/ota5_unity.toml"]


def script(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


class Setup:
    def __init__(self, tmp):
        self.tmp, self.root, self.home = tmp, tmp / "repo", tmp / "home"
        self.root.mkdir()
        shutil.copy(ROOT / "analog", self.root / "analog")
        for name in ("gen", "specs", "scripts", "requirements.txt", "lean-toolchain",
                     "lakefile.toml"):
            (self.root / name).symlink_to(ROOT / name)
        # the packages the fake lake would need: Mathlib's directory (mathlib()), and a
        # manifest naming only it (leanexe never starts lake where it would fetch)
        (self.root / "lake-manifest.json").write_text('{"packages": [{"name": "mathlib"}]}')
        self.lake_log = tmp / "lake.log"
        self.lake()
        self.python()
        self.mathlib()
        self.netcheck()

    # each prerequisite, present by default; the tests take one away
    def lake(self, version="4.36.0", stale=False):
        # `lake build netcheck --no-build` (leanexe.exe_current's content rule): 0 current,
        # 3 out of date with its sources
        for tool in ("lake", "lean"):
            script(self.home / ".elan" / "bin" / tool,
                   f"#!/bin/sh\necho \"{tool} $*\" >> {self.lake_log}\n"
                   f"case \"$1\" in --version) echo 'Lake version 5.0.0 (Lean version {version})';; "
                   "esac\n"
                   + ("case \"$*\" in *--no-build*) echo 'error: target is out-of-date'; exit 3;; "
                      "esac\n" if stale else "") + "exit 0\n")

    def python(self, bare=False):
        # -S: no site-packages, as a venv made without `pip install -r requirements.txt`
        script(self.root / ".venv" / "bin" / "python",
               f"#!/bin/sh\nexec {sys.executable} {'-S ' if bare else ''}\"$@\"\n")

    def mathlib(self, built=True):
        d = self.root / ".lake" / "packages" / "mathlib" / ".lake" / "build"
        d.mkdir(parents=True, exist_ok=True)
        if built:
            (d / "lib" / "lean").mkdir(parents=True, exist_ok=True)
            (d / "lib" / "lean" / "Mathlib.olean").write_bytes(b"olean")

    def netcheck(self, body=None):
        exe = self.root / ".lake" / "build" / "bin" / "netcheck"
        script(exe, body or f"#!/bin/sh\nexec {sys.executable} {STUB} \"$@\"\n")
        return exe

    def run(self, *args, env=None, cwd=None):
        e = {"HOME": str(self.home), "PATH": "/usr/bin:/bin", "OMP_NUM_THREADS": "1",
             "CAP_MEM": "4G", "CAP_TIME": "3m"}
        e.update(env or {})
        return subprocess.run([str(self.root / "analog"), *args], env=e, cwd=cwd or self.root,
                              capture_output=True, text=True, timeout=240)


@pytest.fixture
def setup(tmp_path):
    return Setup(tmp_path)


def test_doctor_passes_on_a_complete_setup(setup):
    r = setup.run("doctor")
    assert r.returncode == 0, r.stderr
    for word in ("ok    lake", "ok    python", "ok    Python packages", "ok    Mathlib",
                 "ok    Lean checker executable"):
        assert word in r.stderr, r.stderr
    assert "MISSING" not in r.stderr


def test_doctor_runs_from_any_directory(setup, tmp_path):
    r = setup.run("doctor", cwd=tmp_path)
    assert r.returncode == 0, r.stderr


@pytest.mark.parametrize("breakage,fix", [
    ("no netcheck", "lake build netcheck"),
    ("netcheck not executable", "lake build netcheck"),
    ("netcheck stale", "lake build netcheck"),
    ("netcheck dies", "lake build netcheck"),
    ("netcheck rejects the example", "lake build netcheck"),
    ("bare venv", ".venv/bin/pip install -r requirements.txt"),
    ("no venv", "python3 -m venv .venv"),
    ("no mathlib", "lake exe cache get"),
    ("mathlib not downloaded", "lake exe cache get"),
    ("no lake", "elan-init.sh"),
    ("no lake", "source ~/.profile"),
    ("wrong toolchain", "lean-toolchain"),
    ("bad gate", "ANALOG_GATE"),
    ("unchecked binary", "unset NETCHECK_EXE_UNCHECKED"),
])
def test_doctor_fails_with_the_fix_when_the_quick_start_would_fail(setup, breakage, fix):
    env = {}
    exe = setup.root / ".lake" / "build" / "bin" / "netcheck"
    if breakage == "no netcheck":
        exe.unlink()
    elif breakage == "netcheck not executable":
        exe.chmod(0o644)
    elif breakage == "netcheck stale":            # lake: out of date with its sources
        setup.lake(stale=True)
    elif breakage == "netcheck dies":
        setup.netcheck("#!/bin/sh\necho 'could not execute external process lean' >&2\nexit 1\n")
    elif breakage == "netcheck rejects the example":
        env["STUB_CIRCUIT"] = "err unknown constant"
    elif breakage == "bare venv":
        setup.python(bare=True)
    elif breakage == "no venv":
        shutil.rmtree(setup.root / ".venv")
    elif breakage == "no mathlib":
        shutil.rmtree(setup.root / ".lake" / "packages")
    elif breakage == "mathlib not downloaded":
        shutil.rmtree(setup.root / ".lake" / "packages")
        setup.mathlib(built=False)
    elif breakage == "no lake":
        shutil.rmtree(setup.home / ".elan")
    elif breakage == "wrong toolchain":
        setup.lake(version="4.30.0")
    elif breakage == "bad gate":
        env["ANALOG_GATE"] = "python"
    elif breakage == "unchecked binary":           # a test setting: never in the doctor
        env["NETCHECK_EXE_UNCHECKED"] = "1"
    r = setup.run("doctor", env=env)
    assert r.returncode == 1, r.stderr
    bad = [ln for ln in r.stderr.splitlines() if ln.startswith("MISSING")]
    assert bad and any(fix in ln for ln in bad), r.stderr
    assert "Traceback" not in r.stderr
    # and the quick start does fail on this setup, with the fix and without a traceback
    p = setup.run(*QUICK, env=env)
    assert p.returncode != 0
    assert "Traceback" not in p.stderr + p.stdout, p.stderr
    assert fix in p.stderr or "./analog doctor" in p.stderr, p.stderr
    assert "PROVEN in Lean" not in p.stdout
    assert not (setup.root / "user_proofs" / "Ota5Unity.lean").exists()


def test_quick_start_reaches_the_lean_check_when_doctor_passes(setup):
    """With every prerequisite (stubs), `./analog prove` of the README's example runs the
    search through the checker executable it found by itself (no NETCHECK_EXE in the
    environment), writes the module and goes on to the Lean check stage. That stage is not
    exercised here: the stub executable's windows are not the real ones, so the currency
    check of the written file stops the run as NOT PROVEN before any lake call."""
    assert setup.run("doctor").returncode == 0
    log = setup.tmp / "stub.log"
    p = setup.run(*QUICK, env={"STUB_LOG": str(log)})
    assert "== Lean check and audit" in p.stderr, p.stderr
    assert (setup.root / "user_proofs" / "Ota5Unity.lean").exists()
    assert log.exists() and '"CERT"' in log.read_text()
    assert "PROVEN in Lean" not in p.stdout and p.returncode != 0


def test_failure_text_names_exit_3_only_for_exit_3(setup):
    (setup.root / ".lake" / "build" / "bin" / "netcheck").unlink()
    p = setup.run(*QUICK)
    assert p.returncode == 2
    assert "violating the spec" not in p.stderr


def test_the_deprecated_python_gate_is_refused_with_exit_7(setup):
    """./analog refuses ANALOG_GATE=python-reference before any command (exit 7), naming the
    deprecation and the Lean route; doctor's own gate line says MISSING."""
    for cmd in (("doctor",), ("prove", "a.sp", "b.toml"), ("list",)):
        r = setup.run(*cmd, env={"ANALOG_GATE": "python-reference"})
        assert r.returncode == 7, (cmd, r.stderr)
        assert "DEPRECATED" in r.stderr and "Lean checker executable" in r.stderr
    from gen.net import doctor
    import os
    old = os.environ.get("ANALOG_GATE")
    os.environ["ANALOG_GATE"] = "python-reference"
    try:
        lines = doctor.gate_lines()
    finally:
        if old is None:
            os.environ.pop("ANALOG_GATE")
        else:
            os.environ["ANALOG_GATE"] = old
    assert lines[0][0] == "MISSING" and "exit 7" in lines[0][1]


def _blocks(text):
    """The fenced code blocks of a page."""
    blocks, cur = [], None
    for ln in text.split("\n"):
        if ln.startswith("```"):
            if cur is None:
                cur = []
            else:
                blocks.append("\n".join(cur))
                cur = None
        elif cur is not None:
            cur.append(ln)
    return blocks


def _lake_builds(text):
    """Every `lake build …` command a page tells the reader to run: in inline code and as a
    line of a fenced block."""
    inline = re.findall(r"`(lake build [^`]*)`", " ".join(text.split()))
    return inline + [ln.strip() for b in _blocks(text) for ln in b.split("\n")
                     if ln.strip().startswith("lake build ")]


def test_documented_setup_builds_what_doctor_requires():
    """The manual setup commands of docs/usage.md build the checker executable, no page's
    setup tells a new user to build the shipped theorem files, and the stored doctor
    transcript on the usage page shows the lines doctor prints."""
    docs = all_docs()
    setup = section(docs["docs/usage.md"], "## Setup")
    builds = _lake_builds(section(setup, "### Manual setup"))
    assert builds and any(b.split()[2:] == ["AnalogLean", "NetCheck", "netcheck"]
                          for b in builds), builds
    # a new user is not told to build the shipped theorem files (minutes to an hour of
    # Lean): prove builds what the written file imports
    for part in (setup, docs["README.md"], docs["docs/tutorial.md"]):
        assert not any("AnalogLeanCerts" in b for b in _lake_builds(part))
    later = section(docs["docs/development.md"], "## Building every shipped theorem")
    assert "lake build AnalogLeanCerts`" in later and "AnalogLeanCertsSharded" in later
    assert "ok    Lean checker executable" in setup
    assert "ok    Python packages" in setup


def test_readme_start_is_three_commands_and_direct_python_recipes_name_the_executable():
    """One place to start, in the README: clone, `./analog setup`, `./analog example`, within
    its first 40 lines together with what it costs to try. The first proof with its real
    output (doctor, then prove on the shipped OTA with --jobs 1) is shown once, in the
    tutorial and on the usage page. Wherever the documentation shows the generator run
    directly on a committed module, the same block sets NETCHECK_EXE (the generator stops
    without it), and that recipe is on the maintainers' page only, in its section on
    regenerating. Setup, supported claims and common errors are on the usage page; the table
    of theorem files is not in the README."""
    docs = all_docs()
    text = docs["README.md"]
    first = "\n".join(text.split("\n")[:40])
    start = section(text, "## Try it")
    block = [b for b in _blocks(start) if "./analog" in b]
    assert len(block) == 1
    cmds = block[0].strip().split("\n")
    assert len(cmds) == 3 and cmds[0].startswith("git clone ")
    assert cmds[1:] == ["./analog setup --install-elan", "./analog example"]
    assert block[0] in first
    for word in ("Disk", "Time", "System", "GB", "minutes"):
        assert word in first, word
    assert "docs/tutorial.md" in start and "docs/usage.md#manual-setup" in start
    # the commands the README names exist in the entry script, or the README is still
    # marked as holding a placeholder for their output (scripts/scan_snapshot.py)
    import importlib.util
    spec = importlib.util.spec_from_file_location("scan_snapshot",
                                                  ROOT / "scripts" / "scan_snapshot.py")
    if spec is not None and (ROOT / "scripts" / "scan_snapshot.py").exists():
        sc = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(sc)
        entry = (ROOT / "analog").read_text()
        landed = re.search(r"^\s*setup\)", entry, re.M) and re.search(r"^\s*example\)", entry, re.M)
        assert landed or "README.md" in sc.RESIDUE_PENDING
        assert (("PLACE" + "HOLDER") in text) == ("README.md" in sc.RESIDUE_PENDING)
    assert "$ ./analog doctor\n" in docs["docs/usage.md"]
    assert ("$ ./analog prove specs/net/ota5_unity.sp specs/net/ota5_unity.toml --jobs 1"
            in docs["docs/tutorial.md"])
    dev = docs["docs/development.md"]
    direct = [b for b in _blocks(dev)
              if re.search(r"-m gen\.net\.cli prove .*-o AnalogLeanCerts/", b, re.S)]
    assert direct, "the maintainer recipe is gone"
    for b in direct:
        assert "NETCHECK_EXE=" in b, b
    maint = dev.index("## Regenerating a theorem file (maintainers)")
    for b in direct:
        assert dev.index(b) > maint
    for rel, page in docs.items():
        if rel != "docs/development.md":
            assert "-o AnalogLeanCerts/" not in page, rel
    usage = docs["docs/usage.md"]
    order = [usage.index(h) for h in ("## Setup", "## Supported claims", "## Common errors")]
    assert order == sorted(order)
    assert "## Every theorem file at a glance" in docs["docs/theorems.md"]
    from gen.net import trust
    assert trust.GLANCE_HEAD not in text
    listing = section(text, "## Documentation")
    links = [listing.index(f"]({p})") for p in ("docs/tutorial.md", "docs/usage.md",
                                                "docs/theorems.md")]
    assert links == sorted(links)
    assert text.index("\n## Try it\n") < text.index("\n## What is proven\n")


def test_wrapper_checks_the_written_module_against_the_ranges_it_proved(setup, tmp_path):
    """`./analog prove` end to end (stub tools): the check of the written module is given the
    user's deck and the ranges file the theorem is about, and that pair is bound to the module.
    With --tighten the ranges file proved is the tightened one the run writes, and the wrapper
    names it; given the original instead, the module would be refused as NOT BOUND. (The stub
    executable's windows are not the real ones, so the run then stops at the currency check.)"""
    p = setup.run(*QUICK, "--jobs", "1")
    assert "== Lean check and audit" in p.stderr and "NOT BOUND" not in p.stderr, p.stderr
    work = tmp_path / "t"
    work.mkdir()
    for f in ("ota5_unity.sp", "ota5_unity_gain.toml"):
        shutil.copy(ROOT / "specs" / "net" / f, work / f)
    p = setup.run("prove", str(work / "ota5_unity.sp"), str(work / "ota5_unity_gain.toml"),
                  "-o", str(work / "Ota5UnityGain.lean"), "--tighten", "--budget", "6",
                  "--jobs", "1")
    assert "== Lean check and audit" in p.stderr, p.stderr
    assert (work / "ota5_unity_gain.tight.toml").exists()
    assert "ota5_unity_gain.tight.toml sha256 " in (work / "Ota5UnityGain.lean").read_text()
    assert "NOT BOUND" not in p.stderr, p.stderr
    # from the caller's directory, relative names, and a tightened file with a name of its own
    p = setup.run("prove", "ota5_unity.sp", "ota5_unity_gain.toml", "-o", "Ota5UnityGain.lean",
                  "--tighten", "--write-ranges", "mine.toml", "--budget", "6", "--jobs", "1",
                  cwd=work)
    assert "== Lean check and audit" in p.stderr, p.stderr
    assert "mine.toml sha256 " in (work / "Ota5UnityGain.lean").read_text()
    assert "NOT BOUND" not in p.stderr, p.stderr
    p = setup.run("prove", str(work / "ota5_unity.sp"), str(work / "ota5_unity_gain.toml"),
                  "--write-ranges", str(work / "x.toml"))
    assert p.returncode == 2 and "--write-ranges needs --tighten" in p.stderr
