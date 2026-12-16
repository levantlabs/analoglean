"""The caps of `./analog` commands on a machine without a systemd user scope (capped.sh's
fallback: an address-space limit per process). Lean reserves about 1 GiB of address space per
thread, so a small limit stops lake and lean with "failed to create thread" (the from-nothing
run on the second machine, 2026-12-15). The fallback default of `./analog` must leave room for
a Lean thread pool on this machine; a command stopped by a limit says which limits are in
force; and the fallback is announced once, in one line. With a scope nothing changes."""
import os
import pathlib
import shutil
import subprocess
import time

import pytest

from tests.test_doctor import QUICK, ROOT, Setup, script

LEAN = shutil.which("lean") or str(pathlib.Path.home() / ".elan" / "bin" / "lean")
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().split()[0]
NOTE = "no systemd user scope"
THREADS = """def main : IO Unit := do
  let ts ← (List.range N).mapM fun _ => IO.asTask (prio := .dedicated) (IO.sleep 300)
  for t in ts do let _ ← IO.wait t
  IO.println "threads ok"
"""


@pytest.fixture
def setup(tmp_path):
    return Setup(tmp_path)


def fallback(setup):
    """A PATH whose systemd-run always fails, as on a machine without a user session."""
    script(setup.tmp / "nosd" / "systemd-run", "#!/bin/sh\nexit 1\n")
    return {"PATH": f"{setup.tmp}/nosd:/usr/bin:/bin"}


def scope(setup):
    """A systemd-run that works and records how it was called."""
    script(setup.tmp / "sd" / "systemd-run",
           f"#!/bin/sh\necho \"$*\" >> {setup.tmp}/scope.log\n"
           "while [ $# -gt 0 ] && [ \"$1\" != timeout ] && [ \"$1\" != true ]; do shift; done\n"
           "exec \"$@\"\n")
    return {"PATH": f"{setup.tmp}/sd:/usr/bin:/bin"}


def test_fallback_is_announced_once_in_one_line(setup):
    p = setup.run(*QUICK, env=fallback(setup))
    assert "== Lean check and audit" in p.stderr, p.stderr          # two capped steps ran
    lines = [ln for ln in p.stderr.splitlines() if NOTE in ln or "capped.sh: no user" in ln]
    assert len(lines) == 1 and "memory is not capped" in lines[0], p.stderr
    assert len(lines[0]) < 250


def test_with_a_scope_nothing_changes(setup):
    p = setup.run(*QUICK, env=scope(setup))
    assert NOTE not in p.stderr
    calls = [ln for ln in (setup.tmp / "scope.log").read_text().splitlines() if "timeout" in ln]
    assert calls and all("TasksMax=400" in ln and "MemoryMax=4G" in ln for ln in calls), calls


def default_mapped(env=None):
    r = subprocess.run(["bash", "-c", f". {ROOT}/scripts/caplib.sh; cap_default_mapped"],
                       capture_output=True, text=True, env={**os.environ, **(env or {})})
    assert r.returncode == 0 and r.stdout.strip().endswith("G"), r.stdout + r.stderr
    return r.stdout.strip()


def test_fallback_default_grows_with_the_processors():
    one = int(default_mapped({"CAP_PROCESSORS": "1"})[:-1])
    big = int(default_mapped({"CAP_PROCESSORS": "64"})[:-1])
    assert one >= 64 and big > one and big >= 64 * 2, (one, big)


@pytest.mark.skipif(not os.access(LEAN, os.X_OK), reason="needs lean (elan)")
def test_a_lean_thread_pool_fits_under_the_fallback_default(setup, tmp_path):
    """A real Lean program with twice as many threads as this machine has processors, plus 16,
    under capped.sh's fallback: it cannot create its threads with capped.sh's own default
    (8G of mapped allowance, the limit before), and runs with the default `./analog` sets."""
    n = 2 * (os.cpu_count() or 1) + 16
    src = tmp_path / "threads.lean"
    src.write_text(THREADS.replace("N", str(n)))
    env = {**os.environ, **fallback(setup), "CAP_MEM": "12G", "CAP_TIME": "2m"}
    env["PATH"] += f":{pathlib.Path(LEAN).parent}"

    def run(mapped):
        return subprocess.run([str(ROOT / "scripts" / "capped.sh"), LEAN, f"+{TOOLCHAIN}", "--run",
                               str(src)], env={**env, "CAP_MAPPED": mapped},
                              capture_output=True, text=True, timeout=200)
    r = run("8G")
    assert r.returncode != 0 and "failed to create thread" in r.stderr, r.stdout + r.stderr
    r = run(default_mapped())
    assert r.returncode == 0 and "threads ok" in r.stdout, r.stdout + r.stderr


@pytest.mark.parametrize("mode", ["fallback", "scope"])
def test_a_command_stopped_by_a_limit_names_the_limits(setup, mode):
    """`./analog prove`: its search step cannot create a thread (stand-in). The message names
    the limits in force and what to raise."""
    py = setup.root / ".venv" / "bin" / "python"
    body = py.read_text().splitlines()
    py.write_text("\n".join([body[0], 'case "$*" in *gen.net.cli*) echo "libc++abi: terminating '
                             'due to uncaught exception of type lean::exception: failed to create '
                             'thread: Resource temporarily unavailable" >&2; exit 134;; esac',
                             *body[1:]]) + "\n")
    p = setup.run(*QUICK, env=(fallback if mode == "fallback" else scope)(setup))
    assert p.returncode != 0 and "failed to create thread" in p.stderr, p.stderr
    hint = [ln for ln in p.stderr.splitlines() if "limit" in ln and "CAP_" in ln]
    assert len(hint) == 1, p.stderr
    assert "CAP_MEM=4G" in hint[0] and "ulimit -u" in hint[0]
    assert ("CAP_MAPPED=" in hint[0]) == (mode == "fallback"), hint
    assert ("CAP_TASKS=" in hint[0]) == (mode == "scope"), hint


def test_an_ordinary_failure_gets_no_limit_hint(setup):
    (setup.root / ".lake" / "build" / "bin" / "netcheck").unlink()
    p = setup.run(*QUICK, env=fallback(setup))
    assert p.returncode == 2 and "CAP_" not in p.stderr, p.stderr


# ---- a step's children do not outlive it (five lean workers stayed behind an aborted
# `lake build` on the second machine, 2026-12-15; no scope reaps the tree in the fallback)

def gone(pidfile):
    pid = int(pidfile.read_text())
    for _ in range(80):
        if not pathlib.Path(f"/proc/{pid}").exists():
            return True
        st = pathlib.Path(f"/proc/{pid}/stat")
        try:
            if st.read_text().rsplit(")", 1)[1].split()[0] == "Z":
                return True
        except OSError:
            return True
        time.sleep(0.1)
    os.kill(pid, 9)
    return False


@pytest.mark.parametrize("mode", ["fallback", "scope"])
def test_children_of_a_failed_prove_step_are_ended(setup, mode):
    pidfile = setup.tmp / "child.pid"
    py = setup.root / ".venv" / "bin" / "python"
    body = py.read_text().splitlines()
    py.write_text("\n".join([body[0], f'case "$*" in *gen.net.cli*) sleep 300 & echo $! > {pidfile}; '
                             'sleep 0.3; exit 1;; esac', *body[1:]]) + "\n")
    p = setup.run(*QUICK, env=(fallback if mode == "fallback" else scope)(setup))
    assert p.returncode != 0
    assert pidfile.exists() and gone(pidfile), "a child of the failed step is still running"


def test_children_of_a_failed_setup_step_are_ended(tmp_path):
    from tests.test_setup import Fresh
    fresh = Fresh(tmp_path)
    fresh.have_elan()
    pidfile = tmp_path / "child.pid"
    lake = fresh.home / ".elan" / "bin" / "lake"
    lake.write_text(lake.read_text().replace(
        "  build*)", f"  build*--no-build*) exit 3 ;;\n  build*) sleep 300 & echo $! > {pidfile}; sleep 0.3; echo 'failed to create thread' >&2; exit 134 ;;\n  never*)"))
    r = fresh.run("setup")
    assert r.returncode == 1 and "lake build" in r.stdout + r.stderr
    assert pidfile.exists() and gone(pidfile), "a child of the failed step is still running"


# ---- a step stopped by the time limit is not a rejection (2026-12-15: `./analog check` of a
# process-box module was stopped at capped.sh's 30 min and reported "Lean or the audit rejected")

def module(setup):
    f = setup.tmp / "Thing.lean"
    f.write_text("theorem dc : True := trivial\n")
    return str(f)


def stub_step(setup, pattern, action="sleep 60"):
    """The venv's python does `action` instead of the step whose command line matches."""
    py = setup.root / ".venv" / "bin" / "python"
    body = py.read_text().splitlines()
    py.write_text("\n".join([body[0], f'case "$*" in {pattern}) {action};; esac', *body[1:]]) + "\n")


AUDIT, SEARCH, COMPARE, SIGNOFF = "*audit_one.py*", '*" -o "*', "*--check*", '*"cli signoff"*'
KILL = "kill -9 $$"                    # as the memory limit ends a step: status 137


def unfinished(p, word, status=124):
    """The run says that a limit stopped it, gives no verdict, and exits with the status of the
    stop: 124 for the time limit, 137 for a kill."""
    assert p.returncode == status, (p.returncode, p.stderr)
    err = p.stderr
    assert "rejected" not in err and "not what the generator produces" not in err, err
    assert "report above says why" not in err, err
    assert "PROVEN in Lean" not in p.stdout and "CHECKED by Lean" not in p.stdout, p.stdout
    last = err.strip().splitlines()[-1]
    assert word in last and f"(exit {status})" in last and "no verdict" in last and "Rerun: " in last, err
    return last


@pytest.mark.parametrize("mode", ["fallback", "scope"])
def test_check_stopped_by_the_time_limit_says_so(setup, mode):
    stub_step(setup, AUDIT)
    env = (fallback if mode == "fallback" else scope)(setup)
    f = module(setup)
    p = setup.run("check", f, env={**env, "CAP_TIME": "2"})
    last = unfinished(p, "NOT CHECKED")
    assert "The time limit stopped this step" in p.stderr and "CAP_TIME=2)" in p.stderr, p.stderr
    assert last.endswith(f"Rerun: CAP_TIME=4 ./analog check {f}"), last


def test_check_takes_its_time_limit_as_an_option(setup):
    stub_step(setup, AUDIT)
    f = module(setup)
    t0 = time.monotonic()
    p = setup.run("check", "--time-cap", "2", f, env={"CAP_TIME": "3m"})
    assert time.monotonic() - t0 < 60
    last = unfinished(p, "NOT CHECKED")
    assert "CAP_TIME=2s)" in p.stderr and last.endswith(f"CAP_TIME=4s ./analog check {f}"), p.stderr
    p = setup.run("check", "--time-cap", "soon", f)
    assert p.returncode == 2 and "--time-cap takes whole seconds" in p.stderr, p.stderr


def test_check_killed_says_so(setup):
    stub_step(setup, AUDIT, KILL)
    p = setup.run("check", module(setup))
    last = unfinished(p, "NOT CHECKED", 137)
    assert "This step was killed" in p.stderr and "CAP_MEM=4G" in p.stderr, p.stderr
    assert "CAP_MEM or CAP_TIME raised" in last, last


def test_prove_search_stopped_by_the_time_limit_says_so(setup):
    stub_step(setup, SEARCH)
    p = setup.run(*QUICK, env={"CAP_TIME": "2"})
    last = unfinished(p, "NOT PROVEN")
    assert "the search was stopped" in last and "The time limit stopped this step" in p.stderr
    assert last.endswith("Rerun: CAP_TIME=4 ./analog prove " + " ".join(QUICK[1:])), last


@pytest.mark.parametrize("step,word", [(COMPARE, "comparing the written file"),
                                       (AUDIT, "the Lean check of the written file")])
def test_prove_killed_in_a_later_step_says_so(setup, step, word):
    stub_step(setup, step, KILL)
    p = setup.run(*QUICK)
    last = unfinished(p, "NOT PROVEN", 137)
    assert word in last and "This step was killed" in p.stderr, p.stderr


def test_signoff_stopped_by_the_time_limit_says_so(setup):
    stub_step(setup, SIGNOFF)
    f = module(setup)
    p = setup.run("signoff", f, env={"CAP_TIME": "2"})
    last = unfinished(p, "NOT SIGNED OFF")
    assert last.endswith(f"Rerun: CAP_TIME=4 ./analog signoff {f}"), last


def test_signoff_keeps_the_status_of_a_run_that_finished(setup):
    stub_step(setup, SIGNOFF, "exit 3")
    p = setup.run("signoff", module(setup))
    assert p.returncode == 3 and "no verdict" not in p.stderr, p.stderr


def limits(setup, step, *args):
    """The time limit each capped step of the command was given (read from the stand-in scope)."""
    stub_step(setup, step, "exit 1")
    env = scope(setup)
    setup.run(*args, env={**env, "CAP_TIME": ""})
    return [ln.split("timeout -k 10 ")[1].split()[0]
            for ln in (setup.tmp / "scope.log").read_text().splitlines() if "timeout -k" in ln]


def test_check_gets_two_hours_unless_the_caller_sets_a_limit(setup):
    """Checking a shipped process-box module took over 30 min on a 4-core laptop."""
    assert limits(setup, AUDIT, "check", module(setup)) == ["120m"]


def test_prove_gives_its_lean_check_the_limit_of_check(setup):
    assert limits(setup, AUDIT, *QUICK) == ["1800s", "30m", "120m"]


def test_the_cap_of_the_search_leaves_room_for_the_search_limits_asked_for(setup):
    got = limits(setup, SEARCH, *QUICK, "--time-cap", "3600", "--tighten", "--budget", "600")
    assert got == ["5100s"], got


@pytest.mark.parametrize("status,line", [(1, "FAILED: the audit found a problem in"),
                                         (4, "FAILED: Lean rejected"),
                                         (5, "did not build")])
def test_a_rejection_is_still_a_rejection_and_says_which_step(setup, status, line):
    stub_step(setup, AUDIT, f"exit {status}")
    p = setup.run("check", module(setup))
    assert p.returncode == 1 and line in p.stderr.strip().splitlines()[-1], p.stderr
    assert "not a verdict" not in p.stderr and "NOT CHECKED" not in p.stderr


def test_an_audit_that_cannot_run_is_not_a_rejection(setup):
    stub_step(setup, AUDIT, "exit 2")
    p = setup.run("check", module(setup))
    last = p.stderr.strip().splitlines()[-1]
    assert p.returncode == 2 and "NOT CHECKED (exit 2)" in last and "no verdict" in last, p.stderr
    assert "FAILED" not in p.stderr and "rejected" not in p.stderr
