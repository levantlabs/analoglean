"""Nothing depends on this machine's layout: capped.sh caps without systemd, ngspice and silk
are found only where the user says (NGSPICE or PATH; SILK_PYTHON or the current interpreter),
and requirements.txt pins every package."""
import os
import re
import subprocess

import pytest

from conftest import ROOT
from net import silk_import, spicecheck

CAPPED = ROOT / "scripts" / "capped.sh"


def _no_systemd_path(tmp_path):
    """A PATH whose systemd-run always fails (as in a container), ahead of the system's."""
    d = tmp_path / "bin"
    d.mkdir(exist_ok=True)
    fake = d / "systemd-run"
    fake.write_text("#!/bin/sh\nexit 1\n")
    fake.chmod(0o755)
    return f"{d}:{os.environ['PATH']}"


def _capped(tmp_path, args, **env):
    e = dict(os.environ, PATH=_no_systemd_path(tmp_path), **env)
    return subprocess.run([str(CAPPED), *args], capture_output=True, text=True, env=e, timeout=60)


def test_capped_without_systemd_caps_memory_and_says_so(tmp_path):
    r = _capped(tmp_path, ["sh", "-c", "ulimit -v"], CAP_MEM="3G")
    assert r.returncode == 0, r.stderr
    # CAP_MEM plus the default 8G allowance for memory-mapped .olean files
    assert r.stdout.strip() == str(11 * 1024 * 1024)
    assert "no user systemd scope" in r.stderr and "ulimit -v" in r.stderr
    r = _capped(tmp_path, ["sh", "-c", "ulimit -v"], CAP_MEM="3G", CAP_MAPPED="1G")
    assert r.stdout.strip() == str(4 * 1024 * 1024)


def test_capped_without_systemd_can_leave_address_space_unlimited(tmp_path):
    """CAP_MAPPED=unlimited: no `ulimit -v` in the fallback (a program with many threads
    reserves address space per thread and cannot create them under it); the time limit stays."""
    r = _capped(tmp_path, ["sh", "-c", "ulimit -v"], CAP_MEM="3G", CAP_MAPPED="unlimited")
    assert r.returncode == 0 and r.stdout.strip() == "unlimited", r.stdout + r.stderr
    assert "no user systemd scope" in r.stderr and "no memory limit" in r.stderr, r.stderr
    r = _capped(tmp_path, ["sleep", "5"], CAP_MAPPED="unlimited", CAP_TIME="1")
    assert r.returncode == 124


@pytest.mark.parametrize("mem, kib", [("512M", 512 * 1024), ("2g", 2 * 1024 * 1024),
                                      ("1073741824", 1024 * 1024), ("4096K", 4096)])
def test_capped_without_systemd_reads_memory_units(tmp_path, mem, kib):
    r = _capped(tmp_path, ["sh", "-c", "ulimit -v"], CAP_MEM=mem, CAP_MAPPED="0")
    assert r.returncode == 0, r.stderr
    assert r.stdout.strip() == str(kib)


@pytest.mark.parametrize("mem", ["1.5G", "lots", "G", "12X", "1G2"])
def test_capped_without_systemd_refuses_a_bad_limit(tmp_path, mem):
    r = _capped(tmp_path, ["true"], CAP_MEM=mem)
    assert r.returncode == 2 and "CAP_MEM" in r.stderr
    r = _capped(tmp_path, ["true"], CAP_MAPPED=mem)
    assert r.returncode == 2 and "CAP_MAPPED" in r.stderr


def test_capped_without_systemd_keeps_exit_status_and_timeout(tmp_path):
    assert _capped(tmp_path, ["sh", "-c", "exit 7"]).returncode == 7
    assert _capped(tmp_path, ["sleep", "5"], CAP_TIME="1s").returncode == 124


def test_capped_without_command_is_usage_error(tmp_path):
    r = _capped(tmp_path, [])
    assert r.returncode == 2 and "usage" in r.stderr


def test_ngspice_only_from_env_or_path(tmp_path, monkeypatch):
    """A ngspice in ~/.local/bin that is not on PATH is not used."""
    home = tmp_path / "home"
    (home / ".local" / "bin").mkdir(parents=True)
    exe = home / ".local" / "bin" / "ngspice"
    exe.write_text("#!/bin/sh\nexit 0\n")
    exe.chmod(0o755)
    empty = tmp_path / "empty"
    empty.mkdir()
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.setenv("PATH", str(empty))
    monkeypatch.delenv("NGSPICE", raising=False)
    assert spicecheck.ngspice_path() is None
    monkeypatch.setenv("PATH", str(exe.parent))
    assert spicecheck.ngspice_path() == str(exe)
    monkeypatch.setenv("PATH", str(empty))
    monkeypatch.setenv("NGSPICE", str(exe))
    assert spicecheck.ngspice_path() == str(exe)


def test_silk_only_from_env_or_current_interpreter(monkeypatch):
    """No default location next to the repository: without SILK_PYTHON, silk is used only if
    the current interpreter imports it."""
    assert not hasattr(silk_import, "DEFAULT_SILK_PYTHON")
    monkeypatch.delenv("SILK_PYTHON", raising=False)
    monkeypatch.setattr(silk_import.importlib.util, "find_spec", lambda name: None)
    with pytest.raises(silk_import.NetlistError, match="optional second deck reader, not published"):
        silk_import.silk_python()
    assert not silk_import.available()


def test_no_machine_paths_in_the_pipeline():
    """gen/, scripts/ and the front door name no home-directory or sibling-checkout path."""
    bad = re.compile(r"/home/|~/\.local|\.\./\.\./silk")
    files = [ROOT / "analog", ROOT / "requirements.txt",
             *sorted((ROOT / "gen").rglob("*.py")), *sorted((ROOT / "scripts").glob("*"))]
    hits = [f"{f.relative_to(ROOT)}:{i}" for f in files if f.is_file()
            for i, line in enumerate(f.read_text(errors="replace").splitlines(), 1)
            if bad.search(line) and f.name != "test_portability.py"]
    assert hits == []


def test_requirements_are_pinned():
    reqs = [l.strip() for l in (ROOT / "requirements.txt").read_text().splitlines()
            if l.strip() and not l.lstrip().startswith("#")]
    assert reqs and all(re.fullmatch(r"[A-Za-z0-9_.-]+==[0-9][0-9A-Za-z.]*", r) for r in reqs), reqs
