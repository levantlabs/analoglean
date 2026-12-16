import hashlib
import os
import pathlib
import re
import subprocess
import sys

import pytest

from conftest import DEFAULT_CONFIG, GEN, ROOT
from net import lakeguard

INSTANCE = GEN / "instance.py"
GENERATED = ROOT / "AnalogLean" / "Gen" / "FoldedCascodeRef.lean"
DECLS = ("def ranges", "theorem side", "theorem spec", "theorem witness")


def run(*args):
    return subprocess.run([sys.executable, str(INSTANCE), *map(str, args)],
                          capture_output=True, text=True, cwd=ROOT)


def variant(tmp_path, pattern, repl, name="cfg.toml"):
    """A copy of the default config with one line replaced (regex, multiline)."""
    text, n = re.subn(pattern, repl, DEFAULT_CONFIG.read_text(), count=1, flags=re.M)
    assert n == 1, pattern
    path = tmp_path / name
    path.write_text(text)
    return path


def generate(tmp_path, config):
    out = tmp_path / "FoldedCascodeRef.lean"
    r = run(config, "-o", out)
    return r, out


def test_default_config_generates(tmp_path):
    r, out = generate(tmp_path, DEFAULT_CONFIG)
    assert r.returncode == 0, r.stdout + r.stderr
    assert "largest provable gain" in r.stdout
    text = out.read_text()
    sha = hashlib.sha256(DEFAULT_CONFIG.read_bytes()).hexdigest()
    assert f"-- config-sha256: {sha}\n" in text
    for decl in DECLS:
        assert decl in text, decl
    assert "namespace FoldedCascodeRef" in text
    for banned in ("sorry", "axiom", "native_decide"):
        assert banned not in text


def test_check_detects_config_change(tmp_path):
    r, out = generate(tmp_path, DEFAULT_CONFIG)
    assert r.returncode == 0
    assert run("--check", DEFAULT_CONFIG, out).returncode == 0
    changed = tmp_path / "changed.toml"
    changed.write_text(DEFAULT_CONFIG.read_text() + "# a comment\n")
    r = run("--check", changed, out)
    assert r.returncode == 1
    assert r.stdout + r.stderr


def test_unreachable_gain_fails_without_output(tmp_path):
    cfg = variant(tmp_path, r"^gain_min = .*$", "gain_min = 5000")
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 1
    assert "FAILED" in r.stdout and "largest provable gain" in r.stdout
    assert not out.exists()


def test_wide_output_range_names_region_condition(tmp_path):
    cfg = variant(tmp_path, r"^vout = .*$", "vout = [0.2, 1.6]")
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 1
    failed = [l for l in r.stdout.splitlines() if l.startswith("FAILED")]
    assert any("head" in l and re.search(r"\bM(5|7|3|9)\b", l) for l in failed), r.stdout
    assert not out.exists()


def test_zero_lambda_fails_strict_gds_sign(tmp_path):
    cfg = variant(tmp_path, r"^lambda0 = 0.08 .*$", "lambda0 = 0")
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 1
    assert re.search(r"^FAILED rLo M7", r.stdout, flags=re.M), r.stdout
    assert not out.exists()


def test_failure_leaves_existing_output_alone(tmp_path):
    out = tmp_path / "FoldedCascodeRef.lean"
    out.write_text("previous\n")
    cfg = variant(tmp_path, r"^gain_min = .*$", "gain_min = 5000")
    assert run(cfg, "-o", out).returncode == 1
    assert out.read_text() == "previous\n"


def narrow_temperature(tmp_path):
    cfg = variant(tmp_path, r"^lo_c = .*$", "lo_c = 0")
    text = re.sub(r"^hi_c = .*$", "hi_c = 85", cfg.read_text(), count=1, flags=re.M)
    cfg.write_text(text)
    return cfg


def test_narrow_temperature_range_generates(tmp_path):
    r, out = generate(tmp_path, narrow_temperature(tmp_path))
    assert r.returncode == 0, r.stdout + r.stderr
    assert out.exists()


def test_zero_width_supply_generates(tmp_path):
    cfg = variant(tmp_path, r"^vdd = .*$", "vdd = [1.8, 1.8]")
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 0, r.stdout + r.stderr
    assert out.exists()


@pytest.mark.slow
@pytest.mark.skipif(lakeguard.skip_reason(ROOT) is not None,
                    reason=str(lakeguard.skip_reason(ROOT)))
def test_narrow_temperature_output_checks_in_lean(tmp_path):
    """The generated 0–85 °C instance, a file outside the tree, is checked by Lean against the
    built glue (`lake env lean`; needs a current `lake build`). No tracked file is touched."""
    r, out = generate(tmp_path, narrow_temperature(tmp_path))
    assert r.returncode == 0, r.stdout + r.stderr
    env = dict(os.environ, PATH=f"{pathlib.Path.home() / '.elan' / 'bin'}:{os.environ['PATH']}")
    b = lakeguard.run(["env", "lean", str(out)], ROOT, env=env, capture_output=True, text=True)
    assert b.returncode == 0, b.stdout[-4000:] + b.stderr[-4000:]


def test_narrow_gain_factor_range_needs_witness_bisection(tmp_path):
    # with mucox nearly fixed, the midpoint saturation voltages give k0 outside its range
    cfg = variant(tmp_path, r"^mucox = \[270, 330\].*$", "mucox = [300, 301]")
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 0, r.stdout + r.stderr
    assert "theorem witness" in out.read_text()


def test_zero_width_current_range_has_no_witness(tmp_path):
    # Hyp needs iLo < I < iHi; the side conditions still hold for i = [100, 100]
    head, sep, tail = DEFAULT_CONFIG.read_text().partition("[devices.M7]")
    tail, n = re.subn(r"^i = \[90, 110\]", "i = [100, 100]", tail, count=1, flags=re.M)
    assert sep and n == 1
    text = head + sep + tail
    cfg = tmp_path / "cfg.toml"
    cfg.write_text(text)
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 1
    assert re.search(r"^FAILED witness", r.stdout, flags=re.M), r.stdout
    assert "current of M7" in r.stdout and "non-zero width" in r.stdout, r.stdout
    assert not out.exists()


def test_unwritable_output_is_one_line_error(tmp_path):
    out = tmp_path / "missing" / "FoldedCascodeRef.lean"
    r = run(DEFAULT_CONFIG, "-o", out)
    assert r.returncode == 1
    assert "Traceback" not in r.stderr
    err = r.stderr.strip().splitlines()
    assert len(err) == 1 and str(out) in err[0], r.stderr


@pytest.mark.parametrize("stem", ["1Bad", "bad-name", "has space", "dotted.name"])
def test_output_stem_must_be_lean_identifier(tmp_path, stem):
    out = tmp_path / f"{stem}.lean"
    r = run(DEFAULT_CONFIG, "-o", out)
    assert r.returncode == 1
    assert "Traceback" not in r.stderr
    err = r.stderr.strip().splitlines()
    assert len(err) == 1 and "identifier" in err[0], r.stderr
    assert not out.exists()


def test_generated_file_independent_of_working_directory(tmp_path):
    """Run from another directory with an absolute config path: the output is byte-identical
    to the committed file, whose header names the config relative to the repository root."""
    out = tmp_path / "FoldedCascodeRef.lean"
    r = subprocess.run([sys.executable, str(INSTANCE), str(DEFAULT_CONFIG.resolve()), "-o",
                        str(out)], capture_output=True, text=True, cwd=tmp_path)
    assert r.returncode == 0, r.stdout + r.stderr
    text = out.read_text()
    assert text.startswith(
        "-- GENERATED by gen/instance.py from specs/folded_cascode.toml. Do not edit.\n")
    assert out.read_bytes() == GENERATED.read_bytes()


def test_config_outside_repository_keeps_given_path(tmp_path):
    cfg = tmp_path / "cfg.toml"
    cfg.write_text(DEFAULT_CONFIG.read_text())
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 0, r.stdout + r.stderr
    assert out.read_text().startswith(f"-- GENERATED by gen/instance.py from {cfg}. Do not edit.")


@pytest.mark.parametrize("config, generated", [
    ("specs/folded_cascode.toml", "AnalogLean/Gen/FoldedCascodeRef.lean"),
    ("specs/folded_cascode_mobdeg.toml", "AnalogLean/Gen/FoldedCascodeMobDeg.lean"),
])
def test_checked_in_instance_is_reproduced_byte_for_byte(tmp_path, config, generated):
    """Running the generator on a shipped config reproduces the checked-in Lean file."""
    checked_in = ROOT / generated
    out = tmp_path / checked_in.name
    r = run(config, "-o", out)
    assert r.returncode == 0, r.stdout + r.stderr
    assert out.read_bytes() == checked_in.read_bytes(), f"{generated} differs from the generator output"


def test_zero_gain_denominator_reports_failed_conditions(tmp_path):
    # gl = [0, 0] and lambda0 = 0 make gLHi + GupHi + GdnHi = 0; the generator must still
    # print its FAILED lines and exit 1, without a traceback
    text = DEFAULT_CONFIG.read_text()
    text, n1 = re.subn(r"^gl = \[0, 0.1\]", "gl = [0, 0]", text, flags=re.M)
    text, n2 = re.subn(r"^lambda0 = .*$", "lambda0 = 0", text, flags=re.M)
    assert n1 == 1 and n2 == 2
    cfg = tmp_path / "cfg.toml"
    cfg.write_text(text)
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 1
    assert "Traceback" not in r.stderr, r.stderr
    assert re.search(r"^FAILED rLo M7: 0 < 0 does not hold$", r.stdout, flags=re.M), r.stdout
    assert "largest provable gain: none (at reference temperature: none)" in r.stdout, r.stdout
    assert not out.exists()


def test_failed_line_shows_relation(tmp_path):
    cfg = variant(tmp_path, r"^gain_min = .*$", "gain_min = 700")
    r, out = generate(tmp_path, cfg)
    assert r.returncode == 1
    assert re.search(r"^FAILED gain_min: [0-9.]+ ≤ [0-9.]+ does not hold$", r.stdout,
                     flags=re.M), r.stdout
