"""[process.shared] (PVT box, spec §18.8): a model parameter read by both polarities is ONE
external parameter, placed in both model lists (audit rule A5 then pins which lists it may be in)."""
import pytest

from net import ranges

BASE = """device_model = "level1lin"
[temperature]
lo_c = 25
hi_c = 29
ref_c = 27
{shared}
[process.n]
mucox = [295, 305]
vt0 = [0.42, 0.43]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.08
{n_extra}
[process.p]
mucox = [63, 77]
vt0 = [0.50, 0.55]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.10
{p_extra}
[sources.vdd]
value = [1.79, 1.81]
[spec]
margin = 0.02
d_min = 0.02
triode_by_design = []
[models]
nfet_01v8 = {{ pol = "n" }}
pfet_01v8 = {{ pol = "p" }}
"""


def load(tmp_path, **kw):
    f = tmp_path / "r.toml"
    f.write_text(BASE.format(**{"shared": "", "n_extra": "", "p_extra": "", **kw}))
    return ranges.load(f)


def test_shared_is_one_external_in_both_lists(tmp_path):
    rg = load(tmp_path, shared="[process.shared]\nmu_slope = [0.001, 0.002]")
    assert "mu_slope" in rg.sources and "mu_slope_n" not in rg.sources and "mu_slope_p" not in rg.sources
    assert rg.model_param("n", 0) == ("ext", "mu_slope") == rg.model_param("p", 0)
    assert rg.sources["mu_slope"] == ((1, 1000), (1, 500))


def test_per_polarity_unchanged(tmp_path):
    rg = load(tmp_path, n_extra="mu_slope = [0.001, 0.002]", p_extra="mu_slope = 0.001")
    assert rg.model_param("n", 0) == ("ext", "mu_slope_n")
    assert rg.model_param("p", 0)[0] == "q"


def test_shared_and_per_polarity_refused(tmp_path):
    with pytest.raises(ranges.RangesError, match="set in \\[process.shared\\]"):
        load(tmp_path, shared="[process.shared]\nmu_slope = [0.001, 0.002]", n_extra="mu_slope = 0.001",
             p_extra="")


def test_shared_unknown_or_point_refused(tmp_path):
    with pytest.raises(ranges.RangesError, match="not a model parameter"):
        load(tmp_path, shared="[process.shared]\nfoo = [0, 1]")
    with pytest.raises(ranges.RangesError, match="proper range"):
        load(tmp_path, shared="[process.shared]\nmu_slope = [0.001, 0.001]")


def test_source_name_reserved(tmp_path):
    f = tmp_path / "r2.toml"
    f.write_text(BASE.format(shared="[process.shared]\nmu_slope = [0.001, 0.002]", n_extra="", p_extra="")
                 + "[sources.mu_slope]\nvalue = [0, 1]\n")
    with pytest.raises(ranges.RangesError, match="reserved"):
        ranges.load(f)
