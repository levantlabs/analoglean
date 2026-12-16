"""acceptance.sh's banned-word greps: a grep that could not look must fail the step, not pass
it, and the audited names are pinned in a second file."""
import re
import subprocess

import pytest

from conftest import ROOT


def _grep_none(tmp_path, *args):
    """Run acceptance.sh's grep_none (extracted from the script) with `args` in `tmp_path`."""
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    fn = re.search(r"^grep_none\(\) \{\n.*?^\}\n", script, re.M | re.S).group(0)
    return subprocess.run(["bash", "-c", fn + 'grep_none "$@"', "x", *args], cwd=tmp_path,
                          capture_output=True, text=True, timeout=60)


def test_grep_none_fails_on_grep_error(tmp_path):
    """A grep that cannot look (exit 2) is not a pass."""
    (tmp_path / "d").mkdir()
    (tmp_path / "d" / "a.lean").write_text("theorem t : True := trivial\n")
    assert _grep_none(tmp_path, "-rnw", "sorry", "d").returncode == 0           # nothing found
    r = _grep_none(tmp_path, "-rnw", "trivial", "d")
    assert r.returncode == 1 and "a.lean" in r.stdout                          # a hit
    r = _grep_none(tmp_path, "-rnw", "sorry", "missing_dir")
    assert r.returncode == 1 and "grep failed (exit 2)" in r.stdout            # an error


def test_acceptance_greps_use_grep_none_and_cover_kernel_bypass():
    """Every banned-word grep goes through grep_none (or checks exit 2),
    and AnalogLean is grepped for implemented_by, extern, debug.skipKernelTC and csimp."""
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    assert not re.search(r"^\s*if grep ", script, re.M)
    body = script.split("no_banned_words() {")[1].split("\n}\n")[0]
    assert "word_grep" in body
    for w in ("implemented_by", "extern", "debug.skipKernelTC", "csimp", "sorry", "axiom"):
        assert w in body
    assert "word_grep" in script.split("certs_no_banned_words()")[1].split("\n}\n")[0]


# ---------------------------------------------------------------- pinned axiom names (#23)

def _axioms(args, text):
    import sys
    return subprocess.run([sys.executable, str(ROOT / "scripts" / "check_axioms.py"), *args],
                          input=text, capture_output=True, text=True, timeout=60)


def test_pinned_axiom_list_equals_axioms_lean():
    """The audited names are pinned in a second file, equal both ways."""
    import sys
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_axioms
    names = re.findall(r"^#print axioms (\S+)$",
                       (ROOT / "AnalogLeanTests/Axioms.lean").read_text(), re.M)
    pinned = check_axioms.read_pinned(ROOT / "scripts/axiom_names.txt")
    assert check_axioms.pinned_problems(names, pinned) == []
    assert "--pinned scripts/axiom_names.txt" in (ROOT / "scripts/acceptance.sh").read_text()


def test_removed_audit_line_fails(tmp_path):
    pin = tmp_path / "pin.txt"
    pin.write_text("# c\nA\nB\n")
    out = ("'A' depends on axioms: [propext]\n")
    r = _axioms(["--names", "A", "--pinned", str(pin)], out)          # B's line was removed
    assert r.returncode == 1 and "pinned but not audited" in r.stdout and "B" in r.stdout
    r = _axioms(["--names", "A,B,C", "--pinned", str(pin)],
                out + "'B' depends on axioms: [propext]\n'C' depends on axioms: [propext]\n")
    assert r.returncode == 1 and "audited but not pinned: C" in r.stdout
    r = _axioms(["--names", "A,B", "--pinned", str(pin)], out + "'B' depends on axioms: [propext]\n")
    assert r.returncode == 0, r.stdout


# ---------------------------------------------------------------- tools present (silk, ngspice)

def _preflight(tmp_path, **env):
    """Run acceptance.sh's preflight_tools (extracted from the script) with `env`."""
    import os
    import sys
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    fn = re.search(r"^preflight_tools\(\) \{\n.*?^\}\n", script, re.M | re.S).group(0)
    e = {k: v for k, v in os.environ.items()
         if k not in ("SILK_PYTHON", "NGSPICE", "ACCEPT_REQUIRE_SILK", "PDK_ROOT")}
    if "PDK_ROOT" not in env and os.environ.get("PDK_ROOT"):
        e["PDK_ROOT"] = os.environ["PDK_ROOT"]
    e.update(PY=sys.executable, **env)
    return subprocess.run(["bash", "-c", fn + "preflight_tools"], cwd=ROOT, env=e,
                          capture_output=True, text=True, timeout=60)


def _exe(tmp_path, name):
    p = tmp_path / name
    p.write_text("#!/bin/sh\nexit 0\n")
    p.chmod(0o755)
    return str(p)


def _need_pdk():
    import sys
    sys.path.insert(0, str(ROOT / "gen"))
    from net import fitspice
    why = fitspice.pdk_problem()
    if why:
        pytest.skip(f"the Sky130 PDK is not available (PDK_ROOT): {why}")


def test_acceptance_without_silk_says_so(tmp_path):
    """silk is unpublished: without it acceptance runs and says in one line that the silk
    tests are skipped; ACCEPT_REQUIRE_SILK=1 stops before any step."""
    _need_pdk()
    ng = _exe(tmp_path, "ngspice")
    r = _preflight(tmp_path, SILK_PYTHON="none", NGSPICE=ng)
    lines = r.stdout.splitlines()
    assert r.returncode == 0 and len(lines) == 1, r.stdout
    assert "silk is not available" in lines[0] and "skipped" in lines[0]
    r = _preflight(tmp_path, SILK_PYTHON="none", NGSPICE=ng, ACCEPT_REQUIRE_SILK="1")
    assert r.returncode == 2 and "SILK_PYTHON" in r.stdout
    r = _preflight(tmp_path, SILK_PYTHON=_exe(tmp_path, "python"), NGSPICE=ng)
    assert r.returncode == 0 and r.stdout == "", r.stdout


def test_acceptance_fails_early_without_ngspice(tmp_path):
    r = _preflight(tmp_path, SILK_PYTHON=_exe(tmp_path, "python"),
                   NGSPICE=str(tmp_path / "missing"))
    assert r.returncode == 2 and "ngspice not found" in r.stdout


def test_acceptance_fails_early_without_the_pdk(tmp_path):
    """PDK_ROOT unset, or a PDK_ROOT without the recorded Sky130 library: exit 2 naming
    PDK_ROOT, before any step (the fitted modules' Sky130 tests would otherwise skip)."""
    ng, py = _exe(tmp_path, "ngspice"), _exe(tmp_path, "python")
    r = _preflight(tmp_path, SILK_PYTHON=py, NGSPICE=ng, PDK_ROOT="")
    assert r.returncode == 2 and "PDK_ROOT is not set" in r.stdout, r.stdout
    r = _preflight(tmp_path, SILK_PYTHON=py, NGSPICE=ng, PDK_ROOT=str(tmp_path))
    assert r.returncode == 2 and "does not exist" in r.stdout, r.stdout


def test_acceptance_runs_preflight_before_the_first_step():
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    calls = [m.start() for m in re.finditer(r"^.*preflight_tools \|\| exit 2$", script, re.M)]
    # the steps run from the one `MODE=run ... run_steps` line (the other calls only count or
    # list them); the preflight comes before it
    runs = [m.start() for m in re.finditer(r"^MODE=run;.*run_steps$", script, re.M)]
    assert len(calls) == 1 and len(runs) == 1 and calls[0] < runs[0]


# ---------------------------------------------------------------- cross-check dispatch by kind

def _fn(name):
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    return re.search(rf"^{name}\(\) \{{\n.*?^\}}\n", script, re.M | re.S).group(0)


def _xclass(kind):
    r = subprocess.run(["bash", "-c", _fn("xcheck_class") + 'xcheck_class "$1"', "x", kind],
                       capture_output=True, text=True, timeout=60)
    return r.stdout.strip()


def test_every_module_kind_has_a_cross_check():
    """The sampled and ngspice steps dispatch on the audit kind; every module on
    disk maps to a class, and a kind not listed fails both steps instead of being skipped."""
    import sys
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_cert_axioms as ca
    kinds = {m: ca.kind_of(ca.module_text(m)) for m in ca.modules_on_disk()}
    assert {m: k for m, k in kinds.items() if _xclass(k) == "unknown"} == {}
    assert _xclass("stab2") == _xclass("stab2_level1lin") == "stab"
    assert _xclass("gain_fit") == "point"            # fit: `sample`/`spicecheck --lean` (fitspice)
    assert _xclass("dcxw") == "dcxw"                 # window: offcheck through the same lines
    assert _xclass("dcx") == "point"
    assert _xclass("bw2") == _xclass("bw2_level1lin") == "bw"
    assert _xclass("gainx") == _xclass("gainx_loop") == "gainx"
    assert _xclass("no_such_kind") == "unknown"
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    for step in ("certs_sampled", "certs_spice"):
        body = _fn(step)
        assert "module_kind" in body and "*)" in body and "bad=1" in body.split("*)")[-1]
        assert "gen.net.stab_xcheck \"${ins[@]}\" -n 200" in body
    assert "stab_xcheck \"${ins[@]}\" -n 200 --spice" in _fn("certs_spice")
    for step, line in (("certs_sampled", 'gen.net.cli sample "${ins[@]}" -n 10000 --lean "$f"'),
                       ("certs_spice", 'gen.net.cli spicecheck "${ins[@]}" --lean "$f"')):
        for cls in ("dcxw", "gainx"):
            arm = _fn(step).split(f"      {cls})\n")[1].split(";;")[0]
            assert line in arm, (step, cls, arm)
    bw = {step: _fn(step).split("      bw)\n")[1].split(";;")[0]
          for step in ("certs_sampled", "certs_spice")}
    assert 'cli sample "${ins[@]}" -n 10000 --lean "$f"' in bw["certs_sampled"]
    assert 'stab_xcheck "${ins[@]}" -n 200 ||' in bw["certs_sampled"]
    assert 'bw_xcheck "${ins[@]}" --lean "$f" ||' in bw["certs_sampled"]
    assert 'cli spicecheck "${ins[@]}" --lean "$f"' in bw["certs_spice"]
    assert 'stab_xcheck "${ins[@]}" -n 200 --spice' in bw["certs_spice"]
    assert 'bw_xcheck "${ins[@]}" --lean "$f" --spice' in bw["certs_spice"]


def test_stab_xcheck_acceptance_arguments_parse(tmp_path, monkeypatch):
    """The stab_xcheck lines' arguments are the CLI's (a missing deck fails on the file, not on
    usage)."""
    import contextlib
    import io
    from net import stab_xcheck
    monkeypatch.chdir(ROOT)
    for extra in ([], ["--spice"]):
        err = io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
            try:
                stab_xcheck.main([str(tmp_path / "x.sp"), str(tmp_path / "x.toml"), "-n", "200",
                                  *extra])
            except SystemExit as e:
                assert e.code != 2 or "usage" not in err.getvalue(), err.getvalue()
            except Exception:               # failed on the missing file: parsed
                pass
        assert "unrecognized" not in err.getvalue()


def test_bw_xcheck_acceptance_arguments_parse(tmp_path, monkeypatch):
    """The bw_xcheck lines' arguments are the CLI's (a missing deck fails on the file, not on
    usage). Needs gen/net/bw_xcheck.py (xcheck-bw); the bw class lands with or after it."""
    import contextlib
    import io
    from net import bw_xcheck
    monkeypatch.chdir(ROOT)
    for extra in ([], ["--spice"]):
        err = io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
            try:
                bw_xcheck.main([str(tmp_path / "x.sp"), str(tmp_path / "x.toml"),
                                "--lean", str(tmp_path / "X.lean"), *extra])
            except SystemExit as e:
                assert e.code != 2 or "usage" not in err.getvalue(), err.getvalue()
            except Exception:               # failed on the missing file: parsed
                pass
        assert "unrecognized" not in err.getvalue()
