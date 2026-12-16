"""`./analog check` / the check after `./analog prove` (scripts/audit_one.py audit): the file's
shape and imports are checked before anything is built, a module the one-file audit does not
support is refused before any Lean runs (and told which audit does support it), and the whole
audit is one command, so the wrapper's memory and time cap covers the Python steps as well as
Lean, and Lean's output is never held in a shell variable."""
import os
import pathlib
import re
import subprocess
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1].parent
AUDIT = ROOT / "scripts" / "audit_one.py"
CERTS = ROOT / "AnalogLeanCerts"


@pytest.fixture
def lake_log(tmp_path):
    """PATH with a `lake` that logs every call and fails; the log path."""
    d = tmp_path / "bin"
    d.mkdir()
    log = tmp_path / "lake.log"
    (d / "lake").write_text(f"#!/bin/sh\necho \"lake $*\" >> {log}\nexit 1\n")
    (d / "lake").chmod(0o755)
    return d, log


def audit(path, lake_log):
    d, _ = lake_log
    env = {**os.environ, "PATH": f"{d}:{os.environ['PATH']}"}
    return subprocess.run([sys.executable, "-I", "-B", str(AUDIT), "audit", str(path)], env=env,
                          capture_output=True, text=True, timeout=120)


def copy(tmp_path, name, edit=lambda t: t):
    p = tmp_path / f"{name}.lean"
    p.write_text(edit((CERTS / f"{name}.lean").read_text()))
    return p


def test_bad_import_is_refused_before_anything_is_built(tmp_path, lake_log):
    p = copy(tmp_path, "Ota5Unity", lambda t: t.replace("import NetCheck\n",
                                                         "import NetCheck\nimport Evil.Module\n", 1))
    r = audit(p, lake_log)
    assert r.returncode == 1
    assert "AUDIT:" in r.stderr and "import Evil.Module" in r.stderr
    assert not lake_log[1].exists(), lake_log[1].read_text()


def test_file_that_is_not_a_generated_module_is_refused_before_anything_is_built(tmp_path,
                                                                                 lake_log):
    p = tmp_path / "Mine.lean"
    p.write_text("import NetCheck\nnamespace Mine\ntheorem dc : True := trivial\nend Mine\n")
    r = audit(p, lake_log)
    assert r.returncode == 1 and "not a generated theorem file" in r.stderr
    assert not lake_log[1].exists()


def test_sharded_module_is_refused_early_with_its_supported_audit(lake_log):
    r = audit(CERTS / "BetaMultStartupPdStates.lean", lake_log)
    assert r.returncode == 6               # not supported by this audit: not a problem found
    said = " ".join(r.stderr.split())
    assert "sharded" in said
    assert "lake build AnalogLeanCertsSharded" in said
    assert "scripts/check_cert_axioms.py" in said and "scripts/acceptance.sh" in said
    assert not lake_log[1].exists()


def test_committed_module_passes_the_text_checks_and_then_asks_lake(tmp_path, lake_log):
    """A well-formed module gets as far as the build of its imports (here refused: this tree
    may have no packages, or the stub lake fails), never further on a failed build."""
    r = audit(CERTS / "Ota5Unity.lean", lake_log)
    assert r.returncode == 5      # the imports did not build: Lean did not get the file
    assert "AUDIT: not a generated" not in r.stderr and "import " not in r.stderr.split("AUDIT:")[-1]
    assert "building what the file imports: NetCheck AnalogLean.Net.Sound" in r.stderr
    if lake_log[1].exists():                  # a tree with packages: only the build was asked
        assert lake_log[1].read_text().splitlines() == ["lake build NetCheck AnalogLean.Net.Sound"]


def test_wrapper_runs_the_whole_audit_inside_one_capped_command():
    text = (ROOT / "analog").read_text()
    body = text[text.index("lean_check() {"):text.index("# footer <file>")]
    code = "\n".join(ln for ln in body.splitlines() if not ln.strip().startswith("#"))
    assert re.search(r'run "\$PY" -I -B "\$ROOT/scripts/audit_one\.py" audit "\$1"', code)
    assert "$(" not in code, "Lean's output must not be held in a shell variable"
    assert "lake" not in code, "every lake call of the check is inside audit_one.py audit"


def test_every_committed_module_has_allowed_imports():
    import importlib.util
    spec = importlib.util.spec_from_file_location("audit_one", AUDIT)
    ao = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ao)
    # the one-file audit's modules: every committed one except the sharded module, which it
    # refuses before the import check (its final file imports its own parts)
    files = [f for f in sorted(CERTS.glob("*.lean")) if not (CERTS / f.stem).is_dir()]
    assert len(files) >= 50
    for f in files:
        text = f.read_text(encoding="utf-8")
        assert ao.import_problems(text[:text.index("\nnamespace ")]) == [], f


def test_isolated_python_never_writes_bytecode():
    """`-I` ignores PYTHONDONTWRITEBYTECODE, so an isolated run would leave .pyc files (with the
    checkout's absolute path inside) in the tree: every `-I` invocation of the wrapper, the
    scripts and the tests also passes `-B`."""
    hits = []
    for f in [ROOT / "analog", *(ROOT / "scripts").glob("*.sh"), *(ROOT / "scripts").glob("*.py"),
              *(ROOT / "gen").rglob("*.py")]:
        for i, ln in enumerate(f.read_text().splitlines(), 1):
            if re.search(r'(\$PY"?|python3?|executable,) +"?-I"?\b', ln) and \
                    not re.search(r'-I"?,? +"?-B\b', ln):
                hits.append(f"{f.relative_to(ROOT)}:{i}")
    assert hits == [], hits


def test_wrapper_writes_no_bytecode_into_the_tree():
    """Plain (non-isolated) Python runs of the wrapper honour PYTHONDONTWRITEBYTECODE: the wrapper
    sets it before any Python step, so a quick start leaves no __pycache__ (whose .pyc files hold
    the checkout's absolute path) in a tree someone may copy or share."""
    text = (ROOT / "analog").read_text()
    first_py = min(i for i in (text.find('"$PY"'), text.find("$PY ")) if i >= 0)
    at = text.find("export PYTHONDONTWRITEBYTECODE=1")
    assert 0 <= at < first_py


def test_wrapper_passes_the_search_time_cap():
    """`./analog prove --time-cap S` reaches `cli prove --time-cap S` (the failure example of
    docs/usage.md uses it: the full falsifier runs when the search stops), and the usage names it."""
    text = (ROOT / "analog").read_text()
    assert re.search(r'--time-cap\) extra\+=\(--time-cap "\$2"\); shift 2 ;;', text)
    assert text.count("[--time-cap S]") >= 2        # header and usage line


@pytest.mark.parametrize("step,rc,want", [(0, -9, 137), (1, -9, 137), (1, 137, 137), (1, 1, 4),
                                          (0, 1, 5)])
def test_a_killed_lake_is_no_verdict(step, rc, want, capsys, monkeypatch):
    """lake killed by a signal (the memory limit's kill) is not Lean rejecting the file: the
    audit ends with 137, which `./analog` reports as "did not finish"."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("audit_one", AUDIT)
    ao = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ao)
    calls = []

    def lake(args, out_path):
        pathlib.Path(out_path).write_text("")
        calls.append(args)
        return (rc if len(calls) == step + 1 else 0), ""
    monkeypatch.setattr(ao, "_lake", lake)
    assert ao.audit(CERTS / "Ota5Unity.lean") == want
    err = capsys.readouterr().err
    assert ("was killed before it finished" in err) == (want == 137), err
    assert ("Lean rejected the file" in err) == (want == 4), err


@pytest.mark.parametrize("pdk", ["unset", "empty"])
def test_a_module_whose_audit_needs_the_pdk_stops_before_lean_without_it(tmp_path, lake_log, pdk):
    """The process-box module's audit reads the foundry library. Without it the check stops in
    seconds with status 2 (cannot run), before lake is asked for anything: Lean takes about
    40 minutes on this module, and the audit refused only after that."""
    d, log = lake_log
    env = {k: v for k, v in os.environ.items() if k != "PDK_ROOT"}
    env["PATH"] = f"{d}:{env['PATH']}"
    if pdk == "empty":
        env["PDK_ROOT"] = str(tmp_path)
    r = subprocess.run([sys.executable, "-I", "-B", str(AUDIT), "audit",
                        str(CERTS / "Ota5UnityW7Pvt.lean")], env=env, capture_output=True,
                       text=True, timeout=120)
    assert r.returncode == 2, r.stderr
    assert not log.exists(), log.read_text()                    # lake was never called
    assert "cannot run, nothing was built or given to Lean" in r.stderr and "PDK_ROOT" in r.stderr
    assert ("is not set" if pdk == "unset" else "is missing under PDK_ROOT") in r.stderr
    assert "docs/usage.md" in r.stderr


def test_a_module_without_a_pvt_fit_file_needs_no_pdk():
    import importlib.util
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_cert_values as cv
    for name in ("Ota5Unity", "Ota5UnityFitGainTt27"):
        assert cv.pvt_pdk_missing((CERTS / f"{name}.lean").read_text()) == []


@pytest.mark.parametrize("name", ["Ota5UnityW7PvtGain", "BetaMultStartupPdStates"])
def test_check_of_a_multi_part_module_is_not_checked_not_failed(tmp_path, name):
    """`./analog check` on a committed multi-part module: the one-file audit does not support
    it. That is no verdict on the theorem: NOT CHECKED, exit 2, the supported commands named,
    and lake never started."""
    from tests.test_doctor import Setup
    s = Setup(tmp_path)
    r = s.run("check", str(CERTS / f"{name}.lean"))
    assert r.returncode == 2, r.stderr
    last = r.stderr.strip().splitlines()[-1]
    assert last.startswith("NOT CHECKED (exit 2): ./analog check does not support this file; "
                           "nothing was built"), r.stderr
    assert "FAILED" not in r.stderr and "rejected" not in r.stderr and "found a problem" not in r.stderr
    assert "lake build AnalogLeanCertsSharded" in " ".join(r.stderr.split())
    calls = s.lake_log.read_text().splitlines() if s.lake_log.exists() else []
    assert not [c for c in calls if " build" in c or " env" in c], calls


def test_a_multi_part_module_with_a_real_problem_is_still_a_problem(tmp_path, lake_log):
    p = copy(tmp_path, "Ota5UnityW7PvtGain", lambda t: t.replace("Generated by", "Written by", 1))
    r = audit(p, lake_log)
    assert r.returncode == 1 and "not a generated theorem file" in r.stderr
