"""`prove --tighten` (gen/net/tighten.py): bisection of one bound between the ranges file's value
and the float model's sampled worst case; the module records the bound through a ranges copy, so
`prove --check` stays byte-exact."""
import pathlib
import re
import shutil
import tomllib
from fractions import Fraction as Q

import pytest

from net import prove, ranges, tighten

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"


def test_round_down_never_rounds_up():
    assert tighten.round_down(Q("97.68"), "gain") == Q("97.6")
    assert tighten.round_down(Q(5769), "gain") == Q(5760)
    assert tighten.round_down(Q("15.93e6"), "ugf") == Q("15.9e6")
    assert tighten.round_down(Q("53.87"), "pm") == Q("53.8")
    for q in (Q(1, 3), Q("97.6999"), Q(123456789, 7)):
        assert tighten.round_down(q, "gain") <= q


def test_toml_number_is_exact():
    for q in (Q(65), Q("95.5"), Q("0.05"), Q("15900000"), Q("-2.25")):
        s = tighten.toml_number(q)
        assert tomllib.loads(f"v = {s}", parse_float=Q)["v"] == q


def test_rewrite_changes_one_line_only():
    text = ("[spec.gain]   # c\nbreak = \"M2.g\"\nmin = 65\n\n[spec.ugf]\nmin_hz = 13e6   # old\n"
            "[other]\nmin = 1\n")
    out = tighten.rewrite(text, "spec.gain", "min", "95.5", "note")
    assert out.splitlines()[2] == "min = 95.5  # note"
    assert [a for a, b in zip(text.splitlines(), out.splitlines()) if a != b] == ["min = 65"]
    assert len(out.splitlines()) == len(text.splitlines())
    out2 = tighten.rewrite(text, "spec.ugf", "min_hz", "15900000", "n2")
    assert "min_hz = 15900000   # n2\n" in out2
    with pytest.raises(tighten.TightenError):
        tighten.rewrite(text + "[spec.gain]\nmin = 3\n", "spec.gain", "min", "9", "x")
    with pytest.raises(tighten.TightenError):
        tighten.rewrite(text, "spec.pm", "min_deg", "9", "x")


def test_target_choice():
    rg = ranges.load(str(SPECS / "miller2_unity_pm_cox.toml"))
    assert tighten.target_of(rg) == "pm"
    assert tighten.target_of(rg, "gain") == "gain"
    rg = ranges.load(str(SPECS / "ota5_unity_gain.toml"))
    assert tighten.target_of(rg) == "gain"
    with pytest.raises(tighten.TightenError):
        tighten.target_of(rg, "ugf")
    with pytest.raises(tighten.TightenError):
        tighten.target_of(ranges.load(str(SPECS / "ota5_unity.toml")))


def test_flags_need_tighten(capsys):
    with pytest.raises(SystemExit):
        prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity_gain.toml"), "-o",
                    "X.lean", "--budget", "5"])


def test_tighten_ota_gain_end_to_end(tmp_path, capsys):
    """A short budget: the file's bound and at least one higher bound close; the module is the
    accepted probe's and `prove --check` regenerates it byte for byte from the ranges copy."""
    for f in ("ota5_unity.sp", "ota5_unity_gain.toml"):
        shutil.copy(SPECS / f, tmp_path / f)
    src = tmp_path / "ota5_unity_gain.toml"
    before = src.read_bytes()
    out = tmp_path / "Ota5UnityGain.lean"
    rc = prove.main([str(tmp_path / "ota5_unity.sp"), str(src), "-o", str(out), "--tighten",
                     "--budget", "6", "--jobs", "1", "--work", str(tmp_path / "w")])
    log = capsys.readouterr().out
    assert rc == 0, log
    assert src.read_bytes() == before                      # the input is never rewritten
    tight = tmp_path / "ota5_unity_gain.tight.toml"
    rg = ranges.load(str(tight))
    got = Q(*rg.gain.min)
    assert got >= 65                  # how far it gets in 6 s depends on the machine's load
    m = re.search(r"proven >= ([0-9.]+) .*sampled worst case ([0-9.]+) \(float, not proven\); "
                  r"ratio ([0-9.]+)", log)
    assert m and Q(m.group(1)) == got and float(m.group(2)) > float(got)
    text = out.read_text()
    assert "ota5_unity_gain.tight.toml sha256 " in text
    assert f"  min := ({got.numerator} / {got.denominator} : Rat)" in text
    assert prove.main(["--check", str(out)]) == 0
    assert prove.main(["--check", str(out)]) == 0
    # the original file's bound proves a different (stale) module: the header pins the copy
    tight.write_text(tight.read_text() + "\n")
    assert prove.main(["--check", str(out)]) == 1


def test_tighten_refuses_overwriting_input(tmp_path, capsys):
    rc = prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity_gain.toml"), "-o",
                     str(tmp_path / "X.lean"), "--tighten", "--write-ranges",
                     str(SPECS / "ota5_unity_gain.toml")])
    assert rc == 1
    assert "refusing to write the tightened ranges file" in capsys.readouterr().out


def test_bisection_keeps_the_highest_closing_bound(tmp_path, capsys, monkeypatch):
    """With a stand-in probe that closes iff the bound is <= 90 (no search, no time), the result
    is the highest written bound <= 90 reached by bisection, and the module is that probe's."""
    for f in ("ota5_unity.sp", "ota5_unity_gain.toml"):
        shutil.copy(SPECS / f, tmp_path / f)
    seen = []

    def fake(a, P, text, out_name, work, cap, verbose):
        q = Q(*ranges.parse(text, str(P)).gain.min)
        seen.append(q)
        pathlib.Path(P).write_text(text)
        ok = q <= 90
        mod = None
        if ok:
            pathlib.Path(work).mkdir(parents=True, exist_ok=True)
            mod = str(pathlib.Path(work) / out_name)
            pathlib.Path(mod).write_text(f"module at {q}\n")
        return tighten.Probe(Q(0), ok, 10 if ok else None, 0.0, "" if ok else "fake"), mod
    monkeypatch.setattr(tighten, "probe", fake)
    out = tmp_path / "Ota5UnityGain.lean"
    rc = prove.main([str(tmp_path / "ota5_unity.sp"), str(tmp_path / "ota5_unity_gain.toml"),
                     "-o", str(out), "--tighten", "--budget", "60"])
    assert rc == 0, capsys.readouterr().out
    best = max(q for q in seen if q <= 90)
    assert seen[0] == 65 and best > 89 and all(q > 90 for q in seen if q > best)
    assert out.read_text() == f"module at {best}\n"
    tight = tmp_path / "ota5_unity_gain.tight.toml"
    assert Q(*ranges.load(str(tight)).gain.min) == best
    assert "tightened by prove --tighten from 65" in tight.read_text()
