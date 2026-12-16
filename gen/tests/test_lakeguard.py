"""The lake gate (gen/net/lakeguard.py): in a tree without the manifest's packages nothing may
start `lake` (it would clone them from the network); the callers refuse with a clear message."""
import re
import importlib.util
import json
import subprocess

import pytest

from conftest import ROOT
from net import lakeguard, signoff


class Spy:
    def __init__(self):
        self.calls = []

    def __call__(self, *a, **kw):
        self.calls.append(a[0] if a else kw.get("args"))
        raise AssertionError(f"a process was started: {self.calls[-1]}")


@pytest.fixture
def spy(monkeypatch):
    s = Spy()
    monkeypatch.setattr(subprocess, "run", s)
    monkeypatch.setattr(subprocess, "Popen", s)
    return s


def _tree(tmp_path, names, present):
    tmp_path.mkdir(parents=True, exist_ok=True)
    (tmp_path / "lake-manifest.json").write_text(json.dumps(
        {"version": 7, "packages": [{"name": n, "type": "git"} for n in names]}))
    for n in present:
        (tmp_path / ".lake" / "packages" / n).mkdir(parents=True)
    return tmp_path


def test_empty_dir_is_refused_and_lake_never_runs(tmp_path, spy):
    assert lakeguard.packages_missing(tmp_path) == ["lake-manifest.json"]
    with pytest.raises(lakeguard.LakeRefused, match="refusing to run lake here: packages are "
                       "not present \\(this would fetch from the network\\); run from the main "
                       "tree"):
        lakeguard.run(["build"], tmp_path)
    assert spy.calls == []


def test_partial_packages_are_refused(tmp_path, spy):
    t = _tree(tmp_path, ["mathlib", "batteries", "aesop"], ["mathlib", "aesop"])
    assert lakeguard.packages_missing(t) == ["batteries"]
    assert "batteries" in lakeguard.skip_reason(t)
    with pytest.raises(lakeguard.LakeRefused):
        lakeguard.run(["env", "lean", "x.lean"], t)
    # Mathlib is required even if a manifest forgot it
    t2 = _tree(tmp_path / "b", ["batteries"], ["batteries"])
    assert lakeguard.packages_missing(t2) == ["mathlib"]
    assert spy.calls == []


def test_complete_tree_runs_lake(tmp_path, monkeypatch):
    t = _tree(tmp_path, ["mathlib", "batteries"], ["mathlib", "batteries"])
    got = []
    monkeypatch.setattr(subprocess, "run", lambda args, **kw: got.append((args, kw["cwd"])))
    assert lakeguard.skip_reason(t) is None
    lakeguard.run(["build", "X"], t)
    assert got == [(["lake", "build", "X"], t)]


def test_the_main_tree_has_its_packages():
    """Where this test runs from the main tree the gate is open (in a fresh worktree it is
    closed and the lake tests skip)."""
    why = lakeguard.skip_reason(ROOT)
    if (ROOT / ".git").is_dir():                 # the main tree (a worktree has a .git file)
        assert why is None, why


def test_signoff_refuses_before_any_lake(tmp_path, monkeypatch, spy, capsys):
    monkeypatch.setattr(signoff, "ROOT", tmp_path)
    # a module of the (packageless) tree's library, so that signoff's library rule
    # (`library_problem`) passes and the lake guard is what refuses
    lib = tmp_path / "AnalogLeanCerts"
    lib.mkdir()
    mod = lib / "Ota5Unity.lean"
    mod.write_bytes((ROOT / "AnalogLeanCerts" / "Ota5Unity.lean").read_bytes())
    rc = signoff.main([str(mod), "--work", str(tmp_path / "w")])
    out = capsys.readouterr().out
    assert rc == 1 and "signoff FAILED: refusing to run lake here" in out, out
    assert spy.calls == []
    # the lower helpers refuse too
    with pytest.raises(signoff.SignoffError, match="refusing to run lake here"):
        signoff.lean_env()
    with pytest.raises(lakeguard.LakeRefused):
        signoff.run_measured(["lake", "build", "X"], None, tmp_path)
    assert spy.calls == []


def test_cert_axioms_refuses_before_any_lake(tmp_path, monkeypatch, spy):
    spec = importlib.util.spec_from_file_location("ca", ROOT / "scripts" / "check_cert_axioms.py")
    ca = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ca)
    monkeypatch.setattr(ca, "ROOT", tmp_path)
    out = ca.run_lean(["Ota5Unity"], {"Ota5Unity": ca.KINDS["dc"]})
    assert "refusing to run lake here" in out
    assert spy.calls == []


def test_acceptance_starts_with_the_gate():
    text = (ROOT / "scripts" / "acceptance.sh").read_text()
    gate = text.index("lakeguard.skip_reason('.')")
    # every lake call is inside a step, and the steps run only from the one `MODE=run …
    # run_steps` line (the earlier calls of run_steps only count or list them)
    runs = [m.start() for m in re.finditer(r"^MODE=run;.*run_steps$", text, re.M)]
    assert len(runs) == 1 and gate < runs[0]
