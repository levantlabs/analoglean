"""Every `python -m gen.net.<module> …` line of scripts/acceptance.sh parses (an
argument-order slip in a late step was found only after 40 minutes of acceptance). Each line
is run in-process with every file argument replaced by a missing path: the command must fail on
the missing file, never on its own arguments (argparse's usage errors). Seconds, no Lean, no
ngspice. Also: --list prints the steps and runs nothing; the masked word grep."""
import contextlib
import importlib
import io
import pathlib
import re
import shlex
import os
import subprocess
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[2]
ACC = ROOT / "scripts" / "acceptance.sh"

USAGE = ("unrecognized arguments", "invalid choice", "the following arguments are required",
         "expected one argument", "not allowed with argument", "usage:", "unknown option")


def cli_lines():
    text = ACC.read_text(encoding="utf-8").replace("\\\n", " ")
    out = []
    for m in re.finditer(r'"\$PY" -m gen\.net\.(\w+) ([^|\n;]*)', text):
        # the arguments end at a redirection (` >file`, ` 2>&1`) or at the `)` of `$( … )`
        args = re.split(r" \d?>|\)", m.group(2))[0].strip()
        out.append((m.group(1), args))
    return out


def _argv(args, tmp):
    args = args.replace('"${ins[@]}"', "MISSING.sp MISSING.toml")
    out = []
    for a in shlex.split(args):
        if a in ("$f", "$k") or re.search(r"\.(sp|toml|lean)$", a) or a.startswith("$"):
            a = str(tmp / ("missing" + (pathlib.Path(a).suffix or ".lean")))
        out.append(a)
    return out


def test_acceptance_has_cli_lines():
    mods = {m for m, _ in cli_lines()}
    assert {"cli", "confine_xcheck"} <= mods, mods
    assert len(cli_lines()) >= 15
    # the sharded sample stays at 200 points (2000 took over 90 minutes)
    assert ("cli", 'states3 --lean-sample "$f" -n 200') in cli_lines()


@pytest.mark.parametrize("mod,args", cli_lines(), ids=lambda x: x if isinstance(x, str) else "")
def test_acceptance_cli_line_parses(mod, args, tmp_path, monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT / "gen"))
    monkeypatch.chdir(ROOT)
    argv = _argv(args, tmp_path)
    m = importlib.import_module(f"net.{mod}")
    err, out = io.StringIO(), io.StringIO()
    with contextlib.redirect_stderr(err), contextlib.redirect_stdout(out):
        try:
            rc = m.main(argv)
        except SystemExit as e:
            rc = e.code
        except Exception as e:           # failed on the missing file (any error): parsed
            rc = f"raised {type(e).__name__}"
    said = err.getvalue() + out.getvalue()
    assert rc not in (0, None), (mod, argv, said[-400:])
    assert not any(u in said for u in USAGE), (mod, argv, said[-400:])


def test_acceptance_list_runs_nothing():
    r = subprocess.run(["bash", str(ACC), "--list"], capture_output=True, text=True, timeout=60)
    assert r.returncode == 0, r.stdout + r.stderr
    steps = r.stdout.splitlines()
    assert steps[0].startswith("1. ") and len(steps) >= 20
    assert not any(s.startswith(("PASS", "FAIL")) for s in steps)
    # the cheap lint steps come before every build
    first_build = next(i for i, s in enumerate(steps) if "lake build" in s)
    assert any("AnalogLeanCerts" in s and "sorry" in s for s in steps[:first_build])


def test_acceptance_rejects_unknown_option():
    r = subprocess.run(["bash", str(ACC), "--bogus"], capture_output=True, text=True, timeout=60)
    assert r.returncode == 2 and "unknown option" in r.stdout


@pytest.mark.parametrize("args", [["--only", "999"], ["--only", "0"], ["--only", "abc"],
                                  ["--only", ""], ["--only", "1,,2"], ["--only", "3,"],
                                  ["--from-step", "99"], ["--from-step", "0"],
                                  ["--only", "3", "--from-step", "5"], ["--only"]])
def test_acceptance_rejects_bad_selection_before_running(args):
    # (`--only 999` used to run nothing and print "acceptance PASSED"): a selection outside
    # 1..N or one that selects nothing exits 2 at once, naming the valid range, runs no step
    r = subprocess.run(["bash", str(ACC), *args], capture_output=True, text=True, timeout=60)
    n = len(subprocess.run(["bash", str(ACC), "--list"], capture_output=True, text=True,
                           timeout=60).stdout.splitlines())
    assert r.returncode == 2, (args, r.stdout + r.stderr)
    assert "PASS" not in r.stdout and "PARTIAL" not in r.stdout, r.stdout
    if args != ["--only"]:
        assert f"(valid: 1..{n})" in r.stdout, r.stdout


def _fake_tree(tmp_path):
    # a copy of the script in a tree whose Python only answers the preflight questions (lake
    # guard: nothing to say; silk: yes; ngspice: /bin/true) and whose step 4 just passes
    (tmp_path / "scripts").mkdir()
    (tmp_path / ".venv" / "bin").mkdir(parents=True)
    (tmp_path / "scripts" / "acceptance.sh").write_text(ACC.read_text())
    py = tmp_path / ".venv" / "bin" / "python"
    py.write_text('#!/bin/sh\ncase "$*" in *lakeguard*) echo;; *silk_import*) echo yes;; '
                  '*spicecheck*) echo /bin/true;; *) exit 0;; esac\n')
    env_imports = tmp_path / "scripts" / "check_env_imports.sh"
    env_imports.write_text("#!/bin/sh\necho ok\n")
    py.chmod(0o755)
    env_imports.chmod(0o755)
    return tmp_path / "scripts" / "acceptance.sh"


def test_acceptance_selection_says_partial_not_passed(tmp_path):
    acc = _fake_tree(tmp_path)
    n = len(subprocess.run(["bash", str(ACC), "--list"], capture_output=True, text=True,
                           timeout=60).stdout.splitlines())
    r = subprocess.run(["bash", str(acc), "--only", "4"], capture_output=True, text=True,
                       timeout=60, env={**os.environ, "ANALOG_GATE": "lean",
                                        "PDK_ROOT": str(tmp_path)})
    assert r.returncode == 0, r.stdout + r.stderr
    assert "acceptance: gate: Lean checker executable (ANALOG_GATE=lean" in r.stdout
    last = r.stdout.splitlines()[-1]
    assert last == (f"acceptance PARTIAL: 1 of {n} steps run (steps 4), all passed — "
                    "not a full acceptance"), last
    assert "PASSED" not in r.stdout


def test_acceptance_runs_only_under_the_lean_gate(tmp_path):
    """Acceptance prints the gate it runs under and refuses any other: the deprecated Python
    gate with exit 7, any other value with exit 2."""
    acc = _fake_tree(tmp_path)
    r = subprocess.run(["bash", str(acc), "--only", "4"], capture_output=True, text=True,
                       timeout=60, env={**os.environ, "ANALOG_GATE": "python-reference"})
    assert r.returncode == 7
    assert "DEPRECATED" in r.stdout and "Lean checker executable" in r.stdout
    r = subprocess.run(["bash", str(acc), "--only", "4"], capture_output=True, text=True,
                       timeout=60, env={**os.environ, "ANALOG_GATE": "python"})
    assert r.returncode == 2
    assert "acceptance runs only under the Lean gate" in r.stdout
    r = subprocess.run(["bash", str(acc), "--only", "4"], capture_output=True, text=True,
                       timeout=60, env={**os.environ, "ANALOG_GATE": "lean",
                                        "NETCHECK_EXE_UNCHECKED": "1"})
    assert r.returncode == 2 and "NETCHECK_EXE_UNCHECKED is set" in r.stdout, r.stdout
    e = {k: v for k, v in os.environ.items()
         if k not in ("ANALOG_GATE", "NETCHECK_EXE_UNCHECKED")}       # unset: the Lean gate
    r = subprocess.run(["bash", str(acc), "--only", "4"], capture_output=True, text=True,
                       timeout=60, env=e)
    assert r.returncode == 0 and "gate: Lean checker executable" in r.stdout, r.stdout


def test_acceptance_passed_only_for_every_step():
    # the one PASSED line names all N steps and is printed only when the count run equals N
    text = ACC.read_text()
    lines = [l.strip() for l in text.splitlines() if "acceptance PASSED" in l
             and l.strip().startswith("echo")]
    assert lines == ['echo "acceptance PASSED (all $N steps, $SECONDS s)"'], lines
    i = text.index(lines[0])
    assert text[:i].rstrip().endswith('if [ "$K" -eq "$N" ]; then'), text[i - 200:i]
    assert 'if [ "$K" -eq 0 ]; then' in text and "no step was run (not a pass)\"; exit 1" in text


def test_word_grep_masks_comments_and_strings(tmp_path):
    sys.path.insert(0, str(ROOT / "scripts"))
    import word_grep
    f = tmp_path / "A.lean"
    f.write_text('/-- no sorry here -/\ndef s : String := "axiom"\n-- set_option x\ndef t := 1\n')
    assert word_grep.hits(["sorry", "axiom", "set_option"], [f]) == []
    f.write_text("theorem x : True := by sorry\ndef Nat.axiomx := 1\n")
    assert [h.split(":")[1] for h in word_grep.hits(["sorry", "axiom"], [f])] == ["1"]
    assert word_grep.main(["sorry", str(tmp_path / "nope")]) == 2
