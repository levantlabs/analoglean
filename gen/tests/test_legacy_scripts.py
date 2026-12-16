"""The legacy scripts named in the README run; a script the documentation names
must not have rotted."""
import subprocess
import sys

import pytest

from conftest import ROOT

GEN = ROOT / "gen"


def run(args, cwd):
    return subprocess.run([sys.executable, *args], cwd=cwd, capture_output=True, text=True,
                          timeout=300)


def test_hand2_then_emit_reproduce_the_96_term_certificate(tmp_path):
    r = run([str(GEN / "hand2.py"), "900", "3"], tmp_path)
    assert r.returncode == 0, r.stderr
    assert "support 96" in r.stdout and "neg 0" in r.stdout
    r = run([str(GEN / "emit.py")], tmp_path)
    assert r.returncode == 0, r.stderr
    assert (tmp_path / "cert_body.lean").exists()


def test_hand2_and_emit_print_usage(tmp_path):
    r = run([str(GEN / "hand2.py")], tmp_path)
    assert r.returncode == 1 and "LEGACY" in r.stderr
    r = run([str(GEN / "emit.py")], tmp_path)
    assert r.returncode == 1 and "hand2.py" in r.stderr


@pytest.mark.slow
def test_solve_and_strongarm_scripts_run(tmp_path):
    for s in ("solve.py", "sa_check.py"):
        r = run([str(GEN / s)], tmp_path)
        assert r.returncode == 0, (s, r.stderr[-500:])
