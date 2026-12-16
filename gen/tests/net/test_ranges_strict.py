"""Every table of a ranges file rejects a key it does not read (a misspelt key or sub-table
must be an error: a dropped [spec.gain] would state a weaker theorem than the one asked for).
One negative case per table, each made by adding a key to a committed ranges file; the user's
cases [spec.gian], [spec.offsetx], [spec.bwx] and a misspelt scalar inside [spec.gain]."""
import pathlib

import pytest

from gen.net import ranges

SPECS = pathlib.Path(__file__).resolve().parents[3] / "specs" / "net"


def _with(file, header, line):
    """The committed file's text with `line` inserted right after the `header` line."""
    text = (SPECS / file).read_text()
    h = f"[{header}]"
    i = text.index("\n" + h) + 1
    j = text.index("\n", i) + 1
    return text[:j] + line + "\n" + text[j:]


def _append(file, block):
    return (SPECS / file).read_text() + "\n" + block + "\n"


def _rejects(text, key):
    with pytest.raises(ranges.RangesError) as e:
        ranges.parse(text)
    assert key in str(e.value), str(e.value)


def test_user_cases_misspelt_spec_tables():
    gain = (SPECS / "ota5_unity_gain.toml").read_text()
    assert "[spec.gain]" in gain
    _rejects(gain.replace("[spec.gain]", "[spec.gian]"), "spec.gian")
    _rejects(_append("ota5_unity.toml", "[spec.offsetx]\na = \"OUT\"\nb = \"A\"\nmax_v = 0.1"),
             "spec.offsetx")
    _rejects(_append("ota5_unity.toml", "[spec.bwx]\nf_hz = 1e6"), "spec.bwx")


def test_misspelt_scalar_inside_spec_gain():
    gain = (SPECS / "ota5_unity_gain.toml").read_text()
    _rejects(_with("ota5_unity_gain.toml", "spec.gain", "inverted = true"), "spec.gain")
    _rejects(gain.replace("\nmin =", "\nmn ="), "spec.gain")


@pytest.mark.parametrize("file,header,line,key", [
    ("ota5_unity.toml", "spec", "marign = 0.02", "spec.marign"),
    ("ota5_unity.toml", "temperature", "lo = -40", "temperature.lo"),
    ("ota5_unity.toml", "process.n", "mu_cox = [1, 2]", "process.n"),
    ("ota5_unity_gain.toml", "spec.gain", "minimum = 3", "spec.gain"),
    ("miller2_unity_pm_cox.toml", "spec.ugf", "min_khz = 1", "spec.ugf"),
    ("miller2_unity_pm_cox_lin.toml", "spec.pm", "min_degree = 45", "spec.pm"),
    ("miller2_unity_xover_cox.toml", "spec.xover", "max_khz = 1", "spec.xover"),
    ("ota5_unity_bw_cox.toml", "spec.stab", "sigma = 1", "spec.stab"),
    ("ota5_unity_bw_cox.toml", "spec.bw", "peak = 1", "spec.bw"),
    ("ota5_unity_mm_base.toml", "spec.offset", "max_mv = 1", "spec.offset"),
    ("fc_open_lam.toml", "solve", "offset = 0.01", "solve"),
    ("beta_mult_startup_cold.toml", "states", "samples = 3", "states"),
    ("beta_mult_startup_pd_confine_t8.toml", "confine", "regions = 1", "confine"),
    ("beta_mult_startup_cold.toml", "sources.vdd", "val = [1, 2]", "sources.vdd"),
    ("ota5_unity_mm_base.toml", "mismatch", "kk = 3", "mismatch.kk"),
    ("ota5_unity_fit_tt27_gain.toml", "fit", "path = \"x\"", "fit"),
    ("ota5_unity_szg.toml", "sizing", "param = [\"s\"]", "sizing"),
    ("ota5_unity_off.toml", "devices.M1", "dvt = [0, 0.001]", "devices.M1.dvt"),
    ("ptat_diode.toml", "diodes.dq", "nn = 1", "diodes.dq"),
    ("ota5_unity.toml", "models", "junk = 1", "models.junk"),
])
def test_unknown_key_in_each_table_is_rejected(file, header, line, key):
    _rejects(_with(file, header, line), key)


@pytest.mark.parametrize("block,key", [
    ("[process.q]\nmucox = [1, 2]", "process.q"),
    ("[mismatch2]\nk = 3", "mismatch2"),
    ("[spec.gain2]\nmin = 3", "spec.gain2"),
])
def test_unknown_subtables_are_rejected(block, key):
    _rejects(_append("ota5_unity.toml", block), key)


def test_mismatch_polarity_tables_are_strict():
    text = (SPECS / "ota5_unity_mm_base.toml").read_text()
    _rejects(text.replace("avt_mv_um = { n = 5.0, p = 5.0 }",
                          "avt_mv_um = { n = 5.0, p = 5.0, q = 1.0 }"), "mismatch.avt_mv_um.q")


def test_every_committed_ranges_file_parses():
    """The stricter parser accepts every committed ranges file (a TOML file with a [spec]
    table; models.toml, fit files and sizing axes are other formats, refused at the top level
    as before)."""
    import tomllib
    n = 0
    for f in sorted(SPECS.glob("*.toml")):
        if "spec" not in tomllib.loads(f.read_text()):
            with pytest.raises(ranges.RangesError):
                ranges.load(f)
            continue
        ranges.load(f)
        n += 1
    assert n > 50
