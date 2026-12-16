"""Sizing boxes: gen/net/sizing.py."""
from fractions import Fraction as F

import pytest

from gen.net import check, netlist, prove, ranges, sizing

DECK = "specs/net/ota5_unity.sp"
BASE = "specs/net/ota5_unity_sz_base.toml"
AXES = "specs/net/ota5_unity_sz_axes.toml"


def box():
    return {"s_in": (F(-1, 10), F(1, 5)), "s_mir": (F(0), F(0)), "iref": (F(18), F(22))}


def test_dec():
    assert sizing.dec(F(-1, 10)) == "-0.1" and sizing.dec(F(39, 2)) == "19.5"
    assert sizing.dec(F(0)) == "0"
    with pytest.raises(sizing.SizingError):
        sizing.dec(F(1, 3))


def test_render_parses_and_reads_every_variable():
    axes = sizing.load_axes(AXES)
    text = sizing.render(open(BASE).read(), axes, box(), "d.sp", "b.toml")
    rg = ranges.parse(text, "<t>")
    net = netlist.load(DECK, models=rg.models)
    netlist.validate_ranges(net, rg)
    assert rg.sources["iref"] == ((171, 10), (231, 10))          # 18·0.95, 22·1.05
    assert rg.dev_off[("M1", "dbeta")] == ("var", "s_in")
    assert rg.dev_off[("M4", "dbeta")] == ("var", "s_mir")
    assert prove.unread_params(rg) == [] and prove.x_path(net, rg)
    assert check.beta_off_ok(rg) == ""
    words = prove.mismatch_words(net, rg)
    assert "`M1` W ∈ [7.200, 9.600] µm" in words and "capacitances stay at the nominal W" in words
    assert rg.sizing == {"params": ["s_in", "s_mir"]}
    assert "σ" not in words


def test_axes_refuse_width_region_past_half(tmp_path):
    p = tmp_path / "a.toml"
    p.write_text(open(AXES).read().replace("region = [-0.5, 0.5]", "region = [-0.6, 0.5]", 1))
    with pytest.raises(sizing.SizingError):
        sizing.load_axes(str(p))


def test_oracle_accepts_centre_and_names_float_failure():
    axes = sizing.load_axes(AXES)
    base = open(BASE).read()
    small = {"s_in": (F(0), F(0)), "s_mir": (F(0), F(0)), "iref": (F(20), F(20))}
    ok, why, leaves, _ = sizing.oracle(DECK, base, axes, small, 120, ("d", "b"))
    assert ok and leaves > 0, why
    # a 1 mV window is below the systematic offset at some PVT corner: the float pre-screen
    # rejects it and names the window
    tight = base.replace("max_v = 0.01", "max_v = 0.001")
    ok, why, _, _ = sizing.oracle(DECK, tight, axes, small, 60, ("d", "b"))
    assert not ok and why.startswith("float: offset"), why


def test_loader_sizing_forms(tmp_path):
    axes = sizing.load_axes(AXES)
    text = sizing.render(open(BASE).read(), axes, box(), "d.sp", "b.toml")
    p = tmp_path / "r.toml"
    ok = text.replace('[params]                    # width variables of the sizing box',
                      '[params]                    # width variables of the sizing box\nd1 = [-0.01, 0.01]')
    p.write_text(ok.replace('[devices.M1]\ndbeta = "s_in"', '[devices.M1]\ndbeta = "s_in + d1 + s_in*d1"'))
    assert ranges.load(str(p)).dev_off[("M1", "dbeta")][0] == "add"
    p.write_text(ok.replace('[devices.M1]\ndbeta = "s_in"', '[devices.M1]\ndbeta = "s_in + d1"'))
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))
    p.write_text(ok.replace('[devices.M1]\ndbeta = "s_in"', '[devices.M1]\ndbeta = "s_in"\ndvt0 = "s_in"'))
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))
