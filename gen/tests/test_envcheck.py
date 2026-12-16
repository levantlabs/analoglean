import re

from conftest import DEFAULT_CONFIG
import envcheck


def test_config_error_exits_nonzero_naming_key(tmp_path, capsys):
    bad = tmp_path / "bad.toml"
    bad.write_text(re.sub(r"^vdd = .*$", "vdd = [1.85, 1.75]", DEFAULT_CONFIG.read_text(), flags=re.M))
    assert envcheck.main([str(bad)]) == 1
    assert "supply.vdd" in capsys.readouterr().err


def test_default_config_report(capsys):
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "200"]) == 0
    out = capsys.readouterr().out
    assert "largest provable gain" in out and "all side conditions hold" in out
    assert "share with every device in region: 100.00 %" in out


def test_reports_proven_gain_min_beside_numeric_worst_case(capsys):
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "100"]) == 0
    out = capsys.readouterr().out
    assert re.search(r"^proven gain_min: 600 .*numeric worst case", out, flags=re.M), out


def test_numeric_worst_case_below_proven_gain_exits_nonzero(monkeypatch, capsys):
    monkeypatch.setattr(envcheck.fcnum, "gain", lambda ss: 1.0)
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "20"]) == 1
    assert "below the proven gain_min" in capsys.readouterr().out


def test_side_conditions_are_the_generators(monkeypatch, capsys):
    """envcheck reports the model module's conditions (as gen/instance.py does), including
    the model's own Fits conditions that `fcenv` does not know about."""
    from fractions import Fraction
    from fcenv import Condition
    from models import level1t
    orig = level1t.fits_conditions
    monkeypatch.setattr(level1t, "fits_conditions", lambda cfg, consts: orig(cfg, consts) + [
        Condition("injected_fits", Fraction(1), Fraction(0), device="M3")])
    envcheck.main([str(DEFAULT_CONFIG), "--samples", "20"])
    out = capsys.readouterr().out
    assert "FAILED injected_fits M3" in out
    assert "all side conditions hold" not in out


def test_failed_side_condition_exits_nonzero(monkeypatch, capsys):
    from fractions import Fraction
    from fcenv import Condition
    from models import level1t
    orig = level1t.fits_conditions
    monkeypatch.setattr(level1t, "fits_conditions", lambda cfg, consts: orig(cfg, consts) + [
        Condition("injected_fits", Fraction(1), Fraction(0), device="M3")])
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "20"]) == 1
    err = capsys.readouterr().err
    assert "side condition" in err and len(err.strip().splitlines()) == 1, err


def test_no_sample_in_region_exits_nonzero(monkeypatch, capsys):
    # without an operating point nothing is in region; the gain check must not pass vacuously
    monkeypatch.setattr(envcheck.fcnum, "operating_point", lambda model, s: None)
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "20"]) == 1
    err = capsys.readouterr().err
    assert "no sample" in err and len(err.strip().splitlines()) == 1, err


def test_sample_meeting_hypotheses_out_of_region_exits_nonzero(monkeypatch, capsys):
    # every sample has an operating point with vds >= 0; declaring M7 out of region
    # contradicts the theorem, so envcheck must fail and print the sample
    orig = envcheck.fcnum.region_ok
    def region_ok(model, s, op, margin):
        ok = orig(model, s, op, margin)
        ok["M7"] = False
        return ok
    monkeypatch.setattr(envcheck.fcnum, "region_ok", region_ok)
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "20"]) == 1
    cap = capsys.readouterr()
    assert "contradicts the theorem" in cap.err and len(cap.err.strip().splitlines()) == 1, cap.err
    assert "out of region: M7" in cap.out and "vdd=" in cap.out, cap.out


def test_reverse_biased_sample_is_not_a_contradiction(monkeypatch, capsys):
    # a sample with some vds < 0 is outside the hypotheses: out of region is allowed there
    orig_op = envcheck.fcnum.operating_point
    def operating_point(model, s):
        op = orig_op(model, s)
        bias = dict(op.bias)
        vgs, vds, vsb = bias["M3"]
        bias["M3"] = (vgs, -0.1, vsb)
        return envcheck.fcnum.OpPoint(op.vP, op.vF, op.vX, bias)
    monkeypatch.setattr(envcheck.fcnum, "operating_point", operating_point)
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "20"]) == 1
    err = capsys.readouterr().err
    assert "contradicts" not in err and "no sample" in err, err


def test_samples_below_one_rejected(capsys):
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "0"]) == 1
    err = capsys.readouterr().err
    assert "--samples" in err and len(err.strip().splitlines()) == 1, err


def test_below_gain_min_reason_on_stderr(monkeypatch, capsys):
    monkeypatch.setattr(envcheck.fcnum, "gain", lambda ss: 1.0)
    assert envcheck.main([str(DEFAULT_CONFIG), "--samples", "20"]) == 1
    err = capsys.readouterr().err
    assert "below the proven gain_min" in err and len(err.strip().splitlines()) == 1, err


def test_zero_gain_denominator_reports_without_traceback(tmp_path, capsys):
    # gl = [0, 0] and lambda0 = 0: provable gain denominator 0, sampled gain infinite
    text = DEFAULT_CONFIG.read_text()
    text, n1 = re.subn(r"^gl = \[0, 0.1\]", "gl = [0, 0]", text, flags=re.M)
    text, n2 = re.subn(r"^lambda0 = .*$", "lambda0 = 0", text, flags=re.M)
    assert n1 == 1 and n2 == 2
    cfg = tmp_path / "cfg.toml"
    cfg.write_text(text)
    assert envcheck.main([str(cfg), "--samples", "10"]) == 1
    cap = capsys.readouterr()
    assert "FAILED rLo M7" in cap.out and "side condition" in cap.err
