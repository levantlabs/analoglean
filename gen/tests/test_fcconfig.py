import re
from fractions import Fraction

import pytest

from conftest import DEFAULT_CONFIG
import fcconfig
from fcconfig import ConfigError


def write_variant(tmp_path, edit):
    text = DEFAULT_CONFIG.read_text()
    new = edit(text)
    assert new != text, "edit did not change the config"
    p = tmp_path / "variant.toml"
    p.write_text(new)
    return str(p)


def sub(pattern, repl):
    return lambda text: re.sub(pattern, repl, text, count=1, flags=re.M)


def test_default_loads_with_exact_kelvin():
    cfg = fcconfig.load(str(DEFAULT_CONFIG))
    assert cfg.temperature.ref == Fraction(30015, 100)
    assert cfg.temperature.lo == Fraction(23315, 100)
    assert cfg.temperature.hi == Fraction(39815, 100)
    assert cfg.model == "level1t"
    assert cfg.supply.vdd == (Fraction(175, 100), Fraction(185, 100))
    assert cfg.devices["M3"].pol == "p"
    assert len(cfg.sha256) == 64


def test_device_ranges_exact():
    cfg = fcconfig.load(str(DEFAULT_CONFIG))
    r = cfg.device_ranges("M1")
    assert r.k0 == (Fraction(270 * 45), Fraction(330 * 55))
    assert r.lam == (Fraction(8, 100) / Fraction(55, 100), Fraction(8, 100) / Fraction(45, 100))
    assert r.vt0 == (Fraction(40, 100), Fraction(45, 100))
    assert r.kappa == Fraction(1, 1000)
    assert r.i == (Fraction(90), Fraction(110))
    assert cfg.device_ranges("M5").k0 == (Fraction(63 * 45), Fraction(77 * 55))


def test_reversed_range_names_key(tmp_path):
    path = write_variant(tmp_path, sub(r"^vdd = .*$", "vdd = [1.85, 1.75]"))
    with pytest.raises(ConfigError) as e:
        fcconfig.load(path)
    assert e.value.key == "supply.vdd"


def test_missing_device_names_key(tmp_path):
    def drop_m7(text):
        return re.sub(r"^\[devices\.M7\].*?(?=^\[devices\.M9\])", "", text, flags=re.M | re.S)
    path = write_variant(tmp_path, drop_m7)
    with pytest.raises(ConfigError) as e:
        fcconfig.load(path)
    assert e.value.key == "devices.M7"


def test_reference_outside_range(tmp_path):
    path = write_variant(tmp_path, sub(r"^ref_c = .*$", "ref_c = 150"))
    with pytest.raises(ConfigError) as e:
        fcconfig.load(path)
    assert e.value.key == "temperature.ref_c"


def test_temperature_below_absolute_zero(tmp_path):
    path = write_variant(tmp_path, sub(r"^lo_c = .*$", "lo_c = -300"))
    with pytest.raises(ConfigError) as e:
        fcconfig.load(path)
    assert e.value.key == "temperature.lo_c"


def test_string_where_number_expected(tmp_path):
    path = write_variant(tmp_path, sub(r"^margin = .*$", 'margin = "0.02"'))
    with pytest.raises(ConfigError) as e:
        fcconfig.load(path)
    assert e.value.key == "region.margin"
    assert "region.margin" in str(e.value)


def test_string_inside_range_names_key(tmp_path):
    path = write_variant(tmp_path, sub(r"^vcm = .*$", 'vcm = [1.05, "x"]'))
    with pytest.raises(ConfigError) as e:
        fcconfig.load(path)
    assert e.value.key == "bias.vcm"


def test_zero_width_range_loads(tmp_path):
    path = write_variant(tmp_path, sub(r"^vdd = .*$", "vdd = [1.8, 1.8]"))
    cfg = fcconfig.load(path)
    assert cfg.supply.vdd == (Fraction(18, 10), Fraction(18, 10))


def test_bias_range_tracks_temperature():
    cfg = fcconfig.load(str(DEFAULT_CONFIG))
    lo, hi, tc = cfg.bias.vb2
    T = cfg.temperature.ref + 10
    assert cfg.bias_at("vb2", T) == (lo + tc * 10, hi + tc * 10)


@pytest.mark.parametrize("edit, key", [
    (sub(r"^gain_min = .*$", "gain_mim = 5"), "spec.gain_mim"),
    (sub(r"^model = .*$", 'model = "level1t"\ngain_min = 600'), "gain_min"),
    (sub(r"^tc = 0.001 .*$", "tc = 0.001\ntcc = 0"), "bias.vb2.tcc"),
    (sub(r"^lambda0 = 0.08 .*$", "lambda0 = 0.08\nlamda0 = 0.1"), "process.n.lamda0"),
    (sub(r"^i = \[90, 110\]", "i = [90, 110]\nw = 1"), "devices.M1.w"),
    (lambda t: t + "\n[devices.M2]\npol = \"n\"\n", "devices.M2"),
])
def test_unknown_key_rejected(tmp_path, edit, key):
    path = write_variant(tmp_path, edit)
    with pytest.raises(ConfigError) as e:
        fcconfig.load(path)
    assert e.value.key == key and "unknown key" in e.value.message
