"""`./analog setup`: one command from a fresh clone to a setup `./analog doctor` approves, and
`./analog example`, the first proof without a path typed. Behaviour tests: the entry script
runs in a temporary copy with stand-in tools first on PATH (python3, curl, df) and in a
stand-in ~/.elan (elan, lake, lean), so nothing is downloaded, installed or built for real and
the real `lake` is never started."""
import os
import re
import pathlib
import shutil
import sys

import pytest

from tests.test_doctor import ROOT, STUB, Setup, script

TOOLCHAIN = (ROOT / "lean-toolchain").read_text().split()[0]
PROFILE_LINE = 'export PATH="$HOME/.elan/bin:$PATH"'


class Fresh(Setup):
    """A clone with nothing: no ~/.elan, no .venv, no .lake. Stand-ins record what setup asks
    of them in `log` and leave behind what the real tool would (see each)."""

    def __init__(self, tmp):
        super().__init__(tmp)
        self.log = tmp / "tools.log"
        self.bin = tmp / "bin"
        self.elan_src = tmp / "elan-template"         # what the elan installer would unpack
        shutil.rmtree(self.root / ".venv")
        shutil.rmtree(self.root / ".lake")
        shutil.rmtree(self.home / ".elan")
        self.tools()

    def tools(self):
        real, log, root = sys.executable, self.log, self.root
        # the venv's interpreter: without site-packages until `pip install -r` ran
        venv_python = (f"#!/bin/sh\n"
                       f"if [ \"$1 $2\" = \"-m pip\" ]; then echo \"pip $*\" >> {log}; "
                       f"touch {root}/.venv/installed; exit 0; fi\n"
                       f"if [ -f {root}/.venv/installed ]; then exec {real} \"$@\"; "
                       f"else exec {real} -S \"$@\"; fi\n")
        (self.tmp / "venv-python").write_text(venv_python)
        script(self.bin / "python3",
               f"#!/bin/sh\nif [ \"$1 $2\" = \"-m venv\" ]; then echo \"venv $3\" >> {log}; "
               f"mkdir -p \"$3/bin\"; cp {self.tmp}/venv-python \"$3/bin/python\"; "
               f"chmod +x \"$3/bin/python\"; exit 0; fi\nexec {real} \"$@\"\n")
        script(self.bin / "df",
               "#!/bin/sh\necho 'Filesystem 1048576-blocks Used Available Capacity Mounted on'\n"
               "echo \"/dev/fake 900000 1 ${FAKE_FREE_MB:-500000} 1% /\"\n")
        # curl: prints the installer, which unpacks the template into ~/.elan
        script(self.bin / "curl",
               f"#!/bin/sh\necho \"curl $*\" >> {log}\n"
               f"echo 'echo \"elan-init $*\" >> {log}; cp -r {self.elan_src} \"${{ELAN_HOME:-$HOME/.elan}}\"; "
               f"case \"$*\" in *--no-modify-path*) ;; *) echo . ~/.elan/env >> \"$HOME/.profile\" ;; esac'\n")
        state = self.tmp / "toolchains"
        script(self.elan_src / "bin" / "elan",
               f"#!/bin/sh\ncase \"$1 $2\" in\n"
               f"  'toolchain list') cat {state} 2>/dev/null; exit 0 ;;\n"
               f"  'toolchain install') echo \"elan $*\" >> {log}; echo \"$3\" >> {state}; exit 0 ;;\n"
               f"esac\nexit 1\n")
        olean = ".lake/packages/mathlib/.lake/build/lib/lean"
        for tool in ("lake", "lean"):
            script(self.elan_src / "bin" / tool,
                   f"#!/bin/sh\n"
                   f"grep -q . {state} 2>/dev/null || {{ echo \"{tool} $* WITHOUT A TOOLCHAIN\" >> {log}; exit 1; }}\n"
                   f"case \"$*\" in\n"
                   f"  --version) echo 'Lake version 5.0.0 (Lean version {TOOLCHAIN.split(':v')[1]})' ;;\n"
                   f"  *--no-build*) [ -x .lake/build/bin/netcheck ] || {{ echo 'error: target is out-of-date'; exit 3; }} ;;\n"
                   f"  'exe cache get') echo \"{tool} $*\" >> {log}\n"
                   f"     if [ \"$(ulimit -v)\" != unlimited ] || [ -n \"${{STUB_NO_THREADS:-}}\" ]; then\n"
                   f"       echo 'libc++abi: terminating due to uncaught exception of type lean::exception: failed to create thread: Resource temporarily unavailable' >&2; exit 134; fi\n"
                   f"     i=0; while [ $i -lt 39 ]; do i=$((i+1)); echo \"✔ [$i/62] Built Cache.In$i (1.0s)\"; done\n"
                   f"     echo 'Attempting to download 9117 file(s) from leanprover-community/mathlib4 cache'; echo 'Decompressed 9117 file(s)'\n"
                   f"     mkdir -p {olean}; echo olean > {olean}/Mathlib.olean ;;\n"
                   f"  build*) echo \"{tool} $* cpus=$(env -u OMP_NUM_THREADS -u OMP_THREAD_LIMIT nproc)\" >> {log}; mkdir -p .lake/build/bin\n"
                   f"     i=0; while [ $i -lt 230 ]; do i=$((i+1)); echo \"✔ [$((18000+i))/18757] Built Stand.In$i (1.0s)\"; "
                   f"echo \"warning: Stand/In$i.lean: imports Mathlib\"; done\n"
                   f"     if [ -n \"${{STUB_BUILD_FAILS:-}}\" ]; then echo 'error: Stand/In7.lean:3:1: unknown identifier'; exit 1; fi\n"
                   f"     if [ \"$(ulimit -v)\" != unlimited ]; then\n"
                   f"       echo 'libc++abi: terminating due to uncaught exception of type lean::exception: failed to create thread: Resource temporarily unavailable' >&2; exit 134; fi\n"
                   f"     printf '#!/bin/sh\\nexec {real} {STUB} \"$@\"\\n' > .lake/build/bin/netcheck; chmod +x .lake/build/bin/netcheck ;;\n"
                   f"esac\nexit 0\n")

    def have_elan(self, toolchain=True):
        shutil.copytree(self.elan_src, self.home / ".elan")
        if toolchain:
            (self.tmp / "toolchains").write_text(TOOLCHAIN + "\n")

    def run(self, *args, env=None, cwd=None, path=None):
        e = {"PATH": path or f"{self.bin}:/usr/bin:/bin"}
        e.update(env or {})
        return super().run(*args, env=e, cwd=cwd)

    def did(self):
        return self.log.read_text().splitlines() if self.log.exists() else []

    def tree(self):
        return sorted(str(p.relative_to(self.tmp)) for d in (self.root, self.home)
                      for p in d.rglob("*") if "__pycache__" not in p.parts)


@pytest.fixture
def fresh(tmp_path):
    return Fresh(tmp_path)


@pytest.fixture
def setup(tmp_path):
    return Setup(tmp_path)


def said(r):
    return r.stdout + r.stderr


def test_without_elan_setup_prints_the_install_command_and_installs_nothing(fresh):
    before = fresh.tree()
    r = fresh.run("setup")
    assert r.returncode == 1, said(r)
    assert "elan-init.sh -sSf | sh -s -- -y --default-toolchain none" in said(r)
    assert "./analog setup --install-elan" in said(r)
    assert fresh.did() == [] and fresh.tree() == before


def test_from_nothing_to_ready_then_everything_is_already_done(fresh):
    r = fresh.run("setup", "--install-elan")
    assert r.returncode == 0, said(r)
    did = fresh.did()
    order = [next(i for i, ln in enumerate(did) if ln.startswith(w)) for w in
             ("curl ", "elan-init ", f"elan toolchain install {TOOLCHAIN}", "venv ", "pip ",
              "lake exe cache get", "lake build AnalogLean NetCheck netcheck")]
    assert order == sorted(order), did
    assert not any("WITHOUT A TOOLCHAIN" in ln for ln in did), did
    assert "-r" in did[order[4]] and "requirements.txt" in did[order[4]]
    out = said(r)
    for words in ("about 3.1 GB", "about 7.4 GB", "about 12.5 GB",      # what to expect
                  "about 10 minutes on a 4-core / 8-thread laptop (measured)",
                  f"this machine has {os.cpu_count()} processors"):
        assert words in out, out
    assert "doctor: ready" in out
    # every step that did something says how long it took, and so does setup as a whole
    took = re.findall(r"^    done in (?:\d+ min )?\d+ s$", r.stdout, re.M)
    assert len(took) == 5, r.stdout
    assert re.search(r"^setup: ready in (?:\d+ min )?\d+ s\.", r.stdout, re.M), r.stdout
    last = [ln for ln in r.stdout.splitlines() if ln.strip()][-1]
    assert last.strip() == "./analog example", r.stdout
    # setup does not edit the shell profile: the installer is told not to, no profile file
    # appears, and the line to add (the caller's PATH lacks ~/.elan/bin) is printed
    assert "--no-modify-path" in did[order[1]], did
    assert not any((fresh.home / p).exists() for p in (".profile", ".bash_profile", ".bashrc",
                                                       ".zshenv", ".zprofile")), fresh.tree()
    assert PROFILE_LINE in out and "does not edit your shell profile" in out, out
    assert "capped.sh: no user systemd scope" not in out        # one line of setup's own
    assert out.count("no systemd user scope") <= 1, out
    # again: nothing to do, nothing run
    r2 = fresh.run("setup")
    assert r2.returncode == 0, said(r2)
    assert fresh.did() == did
    assert said(r2).count("ok, already done") == 5 and "done in" not in said(r2), said(r2)
    assert [ln for ln in r2.stdout.splitlines() if ln.strip()][-1].strip() == "./analog example"


def test_elan_in_home_but_not_on_path_is_used_and_the_profile_line_is_printed(fresh):
    fresh.have_elan()
    r = fresh.run("setup")
    assert r.returncode == 0, said(r)
    assert not any(ln.startswith(("curl", "elan")) for ln in fresh.did()), fresh.did()
    assert PROFILE_LINE in said(r)
    r = fresh.run("setup", path=f"{fresh.bin}:{fresh.home}/.elan/bin:/usr/bin:/bin")
    assert r.returncode == 0 and PROFILE_LINE not in said(r), said(r)


def test_a_missing_toolchain_is_a_step_of_its_own(fresh):
    fresh.have_elan(toolchain=False)
    r = fresh.run("setup")
    assert r.returncode == 0, said(r)
    assert fresh.did()[0] == f"elan toolchain install {TOOLCHAIN}", fresh.did()


def test_a_complete_setup_is_all_ok_and_runs_nothing(setup):
    """The complete stand-in setup of test_doctor.py (its lake logs every call)."""
    r = setup.run("setup")
    assert r.returncode == 0, said(r)
    assert said(r).count("ok, already done") == 5 and "doctor: ready" in said(r), said(r)
    calls = setup.lake_log.read_text().splitlines()
    assert not any("cache" in c for c in calls), calls
    assert all("--no-build" in c for c in calls if c.startswith("lake build")), calls


def test_short_disk_stops_before_any_download(fresh):
    fresh.have_elan(toolchain=False)
    r = fresh.run("setup", env={"FAKE_FREE_MB": "5000"})
    assert r.returncode == 1, said(r)
    assert "disk" in said(r) and "4.9 GB free" in said(r) and "GB needed" in said(r), said(r)
    assert fresh.did() == []
    # what is already there needs no room
    r = fresh.run("setup", env={"FAKE_FREE_MB": "500000"})
    assert r.returncode == 0, said(r)
    r = fresh.run("setup", env={"FAKE_FREE_MB": "50"})
    assert r.returncode == 0, said(r)


@pytest.mark.parametrize("state", ["nothing", "elan only", "elan and toolchain"])
def test_check_reports_what_is_missing_and_changes_nothing(fresh, state):
    if state != "nothing":
        fresh.have_elan(toolchain=state == "elan and toolchain")
    before = fresh.tree()
    r = fresh.run("setup", "--check")
    assert r.returncode == 1, said(r)
    out = said(r)
    assert out.count("MISSING") >= (3 if state == "elan and toolchain" else 4), out
    for words in (".venv", "Mathlib", "netcheck"):
        assert words in out, out
    assert ("elan-init.sh" in out) == (state == "nothing")
    assert "./analog setup" in out
    assert fresh.did() == [] and fresh.tree() == before


def test_check_on_a_complete_setup_is_ok(setup):
    before = sorted(p for p in setup.root.rglob("*") if "__pycache__" not in p.parts)
    r = setup.run("setup", "--check")
    assert r.returncode == 0 and "MISSING" not in said(r), said(r)
    assert sorted(p for p in setup.root.rglob("*") if "__pycache__" not in p.parts) == before


def test_jobs_limits_the_build(fresh):
    fresh.have_elan()
    r = fresh.run("setup", "--jobs", "2")
    assert r.returncode == 0, said(r)
    build = [ln for ln in fresh.did() if ln.startswith("lake build")]
    if (os.cpu_count() or 1) < 3:
        pytest.skip("needs three processors to show a limit of two")
    assert build == ["lake build AnalogLean NetCheck netcheck cpus=2"], build
    assert "at most 2 processors" in said(r)
    for bad in (["--jobs", "0"], ["--jobs", "x"], ["--jobs"], ["--frobnicate"]):
        r = fresh.run("setup", *bad)
        assert r.returncode == 2 and "usage: ./analog setup" in said(r), (bad, said(r))


def test_setup_runs_from_any_directory_and_names_the_command_to_type(fresh, tmp_path):
    fresh.have_elan()
    r = fresh.run("setup", cwd=tmp_path)
    assert r.returncode == 0, said(r)
    last = [ln for ln in r.stdout.splitlines() if ln.strip()][-1].strip()
    assert last == f"{fresh.root}/analog example", r.stdout


def test_a_failing_step_stops_setup_with_its_name(fresh):
    fresh.have_elan()
    lake = fresh.home / ".elan" / "bin" / "lake"
    lake.write_text(lake.read_text().replace("  'exe cache get')", "  'exe cache get') exit 1 ;;\n  'never')"))
    r = fresh.run("setup")
    assert r.returncode == 1, said(r)
    assert "lake exe cache get" in said(r) and "rerun ./analog setup" in said(r), said(r)
    assert not any(ln.startswith("lake build") for ln in fresh.did())
    assert "./analog example" not in r.stdout


def test_a_step_stopped_by_the_time_limit_says_so(fresh):
    fresh.have_elan()
    lake = fresh.home / ".elan" / "bin" / "lake"
    lake.write_text(lake.read_text().replace("  'exe cache get')", "  'exe cache get') sleep 60 ;;\n  'never')"))
    r = fresh.run("setup", env={"CAP_TIME": "5"})
    assert r.returncode == 1, said(r)
    stop = said(r)[said(r).index("setup: stopped"):]
    assert "The time limit stopped this step" in stop and "(CAP_TIME=5)" in stop, said(r)
    assert "CAP_TIME=10" in stop and "rerun ./analog setup" in stop, stop


# ---- doctor points at setup

def test_doctor_ends_with_setup_when_something_is_missing(setup):
    shutil.rmtree(setup.root / ".venv")
    r = setup.run("doctor")
    assert r.returncode == 1
    assert "./analog setup" in r.stderr.strip().splitlines()[-1], r.stderr
    p = setup.run("prove", "specs/net/ota5_unity.sp", "specs/net/ota5_unity.toml")
    assert p.returncode == 2 and "./analog setup" in p.stderr, p.stderr


# ---- the first proof without a path typed

@pytest.mark.parametrize("command", [["example"], ["prove", "--example"]])
def test_example_proves_the_shipped_example_into_user_proofs(setup, tmp_path, command):
    """As far as the stand-in tools go: the search runs on the shipped OTA example and the
    module is written under user_proofs/ (the stand-in checker's windows are not the real
    ones, so the run stops at the currency check, before PROVEN)."""
    p = setup.run(*command, cwd=tmp_path)
    assert "== Lean check and audit" in p.stderr, p.stderr
    assert (setup.root / "user_proofs" / "Ota5Unity.lean").exists()
    assert "PROVEN in Lean" not in p.stdout


def test_example_takes_no_paths(setup):
    p = setup.run("prove", "--example", "specs/net/ota5_unity.sp")
    assert p.returncode == 2 and "unknown option" in p.stderr, p.stderr


def test_plain_words_after_the_example(capsys):
    """The three lines printed after PROVEN: what was proven, for which device model, where
    the theorem file is. Generated from the module (its theorem's own description)."""
    from gen.net import trust
    mod = ROOT / "AnalogLeanCerts" / "Ota5Unity.lean"
    lines = trust.plain_lines(mod, ROOT / "specs" / "net" / "ota5_unity.toml")
    assert len(lines) == 3
    assert lines[0].startswith("What was proven: ") and "for every parameter point in the ranges" in lines[0]
    assert "DC solution that meets the spec" in lines[0]
    assert lines[1].startswith("Device model: level1t") and "not a statement about silicon" in lines[1].lower()
    assert lines[2] == f"Theorem file: {mod} (theorem dc)"
    assert trust.main(["plain", str(mod)]) == 0
    assert capsys.readouterr().out.splitlines()[0] == lines[0]


def test_help_lists_setup_and_example(setup):
    r = setup.run("help")
    assert "./analog setup" in r.stdout and "./analog example" in r.stdout
    assert "./analog list" in r.stdout and "Needs:" not in r.stdout


# ---- what setup does not fix, it does not claim to

def test_doctor_does_not_send_a_setting_problem_to_setup_in_a_loop(setup):
    """A wrong ANALOG_GATE is no step of setup: setup reports its steps done, doctor's MISSING
    line names the fix, and nothing says "run ./analog setup" from inside setup."""
    r = setup.run("setup", env={"ANALOG_GATE": "python"})
    assert r.returncode == 1, said(r)
    assert "unset ANALOG_GATE" in said(r)
    tail = said(r)[said(r).index("MISSING"):]
    assert "run ./analog setup" not in tail and "./analog example" not in tail, said(r)
    d = setup.run("doctor", env={"ANALOG_GATE": "python"})
    last = d.stderr.strip().splitlines()[-1]
    assert "./analog setup" in last and "names its own fix" in last, d.stderr


def test_a_checker_that_dies_is_rebuilt_or_reported(setup):
    setup.netcheck("#!/bin/sh\necho 'could not execute external process lean' >&2\nexit 1\n")
    r = setup.run("setup")
    assert r.returncode == 1 and "MISSING Lean checker executable" in said(r), said(r)
    assert "./analog example" not in r.stdout


def test_without_git_setup_stops_before_the_mathlib_step(fresh, tmp_path):
    """lake fetches Mathlib with git and its cache with curl: asked for before anything runs."""
    fresh.have_elan()
    bare = tmp_path / "usrbin"
    bare.mkdir()
    for d in ("/usr/bin", "/bin"):
        for p in pathlib.Path(d).iterdir():
            if p.name != "git" and not (bare / p.name).exists():
                (bare / p.name).symlink_to(p)
    r = fresh.run("setup", path=f"{fresh.bin}:{bare}")
    assert r.returncode == 1 and "git not found" in said(r), said(r)
    assert fresh.did() == []


def test_an_interrupted_mathlib_download_is_not_taken_for_done(fresh):
    """Mathlib.olean alone does not show a complete cache: unless setup's own cache step ended
    well (its marker) or the build is current, `lake exe cache get` runs again."""
    fresh.have_elan()
    d = fresh.root / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    d.mkdir(parents=True)
    (d / "Mathlib.olean").write_bytes(b"olean")
    c = fresh.run("setup", "--check")
    assert c.returncode == 1 and "Prebuilt Mathlib (.lake): MISSING" in said(c), said(c)
    r = fresh.run("setup")
    assert r.returncode == 0, said(r)
    assert "lake exe cache get" in fresh.did(), fresh.did()


def test_profile_line_when_the_profile_does_not_name_elan(fresh):
    fresh.have_elan()
    (fresh.home / ".profile").write_text("# nothing about lean\n")
    r = fresh.run("setup")
    assert PROFILE_LINE in said(r)
    (fresh.home / ".profile").write_text('. "$HOME/.elan/env"\n')
    r = fresh.run("setup")
    assert PROFILE_LINE not in said(r) and "open a new" in said(r), said(r)
    # another elan directory (ELAN_HOME): a profile that names ~/.elan does not cover it
    other = fresh.tmp / "other"
    shutil.copytree(fresh.home / ".elan", other)
    shutil.rmtree(fresh.home / ".elan")
    r = fresh.run("setup", env={"ELAN_HOME": str(other)})
    assert r.returncode == 0 and "open a new" not in said(r), said(r)
    assert f'export PATH="{other}/bin:$PATH"' in said(r), said(r)


def test_elan_home_names_another_directory(fresh, tmp_path):
    """ELAN_HOME (elan's own variable): elan is installed to and found in that directory, and
    ~/.elan is not created."""
    env = {"ELAN_HOME": str(tmp_path / "other-elan")}
    r = fresh.run("setup", "--install-elan", env=env)
    assert r.returncode == 0, said(r)
    assert (tmp_path / "other-elan" / "bin" / "lake").exists()
    assert not (fresh.home / ".elan").exists()
    assert str(tmp_path / "other-elan") in said(r)
    assert f'export PATH="{tmp_path}/other-elan/bin:$PATH"' in said(r), said(r)
    assert fresh.run("doctor", env=env).returncode == 0
    assert fresh.run("doctor").returncode == 1


def test_setup_help_lists_the_flags_and_changes_nothing(fresh):
    before = fresh.tree()
    for flag in ("--help", "-h"):
        r = fresh.run("setup", flag)
        assert r.returncode == 0, said(r)
        for word in ("./analog setup [--check] [--install-elan] [--jobs N] [--verbose]", "--check ", "--verbose ", "--install-elan ",
                     "--jobs N "):
            assert word in r.stdout, r.stdout
    assert fresh.did() == [] and fresh.tree() == before


# ---- the caps of setup's own steps (the from-nothing run of 2026-12-15 on the second machine:
# `lake exe cache get` could not create its threads under capped.sh's `ulimit -v` fallback)

def no_systemd(fresh):
    script(fresh.bin / "systemd-run", "#!/bin/sh\nexit 1\n")


def test_lake_runs_without_an_address_space_limit(fresh):
    """Without a user systemd scope capped.sh limits address space per process. lake's parallel
    build could not create its threads under it (measured on the second machine: the build of
    Mathlib's cache tool, 20 GiB limit, 8 cores; no limit or 64 GiB passed). setup's lake steps
    must not run under that limit (the stand-in lake fails as the real one did)."""
    fresh.have_elan()
    no_systemd(fresh)
    r = fresh.run("setup")
    assert r.returncode == 0, said(r)
    assert "failed to create thread" not in said(r)


def test_setup_steps_get_a_task_limit_any_thread_pool_fits_in(fresh):
    """With a systemd scope: no fixed process and thread count for setup's steps (lake starts a
    thread pool per core; the default of 400 is for this project's own searches), unless the
    caller sets CAP_TASKS."""
    fresh.have_elan()
    slog = fresh.tmp / "scope.log"
    script(fresh.bin / "systemd-run",
           f"#!/bin/sh\necho \"$*\" >> {slog}\n"
           "while [ $# -gt 0 ] && [ \"$1\" != timeout ] && [ \"$1\" != true ]; do shift; done\n"
           "exec \"$@\"\n")
    r = fresh.run("setup", env={"CAP_TASKS": ""})
    assert r.returncode == 0, said(r)
    scopes = [ln for ln in slog.read_text().splitlines() if " lake " in ln or " pip " in ln]
    assert len(scopes) >= 3 and all("TasksMax=infinity" in ln for ln in scopes), scopes
    assert all("MemoryMax=" in ln for ln in scopes)


def test_a_step_that_cannot_create_threads_says_what_to_do(fresh):
    fresh.have_elan()
    r = fresh.run("setup", env={"STUB_NO_THREADS": "1", "CAP_TASKS": "50"})
    assert r.returncode == 1, said(r)
    out = said(r)
    assert "failed to create thread" in out
    hint = out[out.index("setup: stopped"):]
    assert "limit" in hint and "ulimit -u" in hint and ("CAP_MAPPED=unlimited" in hint or "CAP_TASKS=50" in hint), out
    assert "rerun ./analog setup" in hint


def test_mathlib_step_says_what_it_fetches_and_knows_archives_already_there(fresh):
    """The archives (about 0.5 GB) go to Mathlib's cache directory and unpack to about 7.4 GB
    in .lake. When that directory already holds archives the step says so (nothing or little
    is downloaded)."""
    fresh.have_elan()
    c = fresh.run("setup", "--check")
    line = next(ln for ln in said(c).splitlines() if ln.startswith("[4/5]"))
    assert "0.5 GB" in line and "7.4 GB" in line and "~/.cache/mathlib" in line, line
    d = fresh.home / ".cache" / "mathlib"
    d.mkdir(parents=True)
    (d / "0001561b9323779b.ltar").write_bytes(b"x")
    c = fresh.run("setup", "--check")
    line = next(ln for ln in said(c).splitlines() if ln.startswith("[4/5]"))
    assert "already" in line and "~/.cache/mathlib" in line and "7.4 GB" in line, line
    c = fresh.run("setup", "--check", env={"MATHLIB_CACHE_DIR": str(fresh.tmp / "elsewhere")})
    line = next(ln for ln in said(c).splitlines() if ln.startswith("[4/5]"))
    assert str(fresh.tmp / "elsewhere") in line and "already" not in line, line


# ---- about a screen of output: the Lean steps show progress, their full output goes to a log

def test_the_build_shows_progress_not_every_file(fresh):
    fresh.have_elan()
    r = fresh.run("setup")
    assert r.returncode == 0, said(r)
    out = said(r)
    assert "Built Stand.In1 " not in out and "warning: Stand" not in out, out
    progress = [ln for ln in out.splitlines() if "files done" in ln]
    assert 2 <= len(progress) <= 6 and "230 files done" in progress[-1], out
    # the Mathlib step shows its download lines; the files of the cache tool it builds first
    # are not counted beside the 9117 archives
    assert "Decompressed 9117 file(s)" in out and "39 files done" not in out, out
    assert "1-2 min" in out
    assert len(out.splitlines()) < 60, len(out.splitlines())
    log = fresh.root / ".lake" / "analog-setup-build.log"
    assert ".lake/analog-setup-build.log" in out
    text = log.read_text()
    assert text.count("Built Stand.In") == 230 and text.count("warning: Stand") == 230


def test_a_failed_build_shows_its_whole_output(fresh):
    fresh.have_elan()
    r = fresh.run("setup", env={"STUB_BUILD_FAILS": "1"})
    assert r.returncode == 1, said(r)
    out = said(r)
    assert "error: Stand/In7.lean:3:1: unknown identifier" in out
    assert out.count("Built Stand.In") == 230 and "analog-setup-build.log" in out


def test_verbose_shows_the_raw_stream(fresh):
    fresh.have_elan()
    r = fresh.run("setup", "--verbose")
    assert r.returncode == 0, said(r)
    assert said(r).count("Built Stand.In") == 230 and "files done" not in said(r)


def test_doctor_and_setup_say_the_same_about_a_machine_without_a_scope(fresh):
    """One wording for "no systemd user scope", each true for the command that prints it; a
    doctor run by setup does not repeat setup's note."""
    fresh.have_elan()
    script(fresh.bin / "systemd-run", "#!/bin/sh\nexit 1\n")
    r = fresh.run("setup")
    assert r.returncode == 0, said(r)
    lead = "no systemd user scope on this machine: memory is not capped"
    assert said(r).count(lead) == 1 and "weaker" not in said(r), said(r)
    d = fresh.run("doctor")
    notes = [ln for ln in d.stderr.splitlines() if "scope" in ln]
    assert len(notes) == 1 and notes[0].startswith("note  " + lead), d.stderr
    assert "address space" in notes[0] and "ulimit" not in notes[0]
