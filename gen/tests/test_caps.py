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
