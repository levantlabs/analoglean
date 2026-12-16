"""PVT-box fit tables in the Python reference (spec §18.8): a synthetic one-card fit whose
centre and coefficients move with T and one process coordinate; integer forms enclose the float
model, a search covers the box, and the table conditions refuse malformed entries."""
import numpy as np
import pytest

from net import cert, check, netlist, ranges, search
from net.devmodels import fitpvt

DECK = """* diode-connected nfet fed by a current source
M1 G G 0 0 nfet_01v8 W=7 L=1
vdd vdd 0 1.8
iref vdd G 20u
.end
"""

# I = a(s)·(1 + 40·x)  with x = vgs − g0(s): a = 20 + 1·tau + 2·xv,  g0 = 0.7 + 0.01·tau − 0.02·xv
FIT = """kind = "pvt-box"
[coords]
lv = {{ sigma = 1.0, read_by = "n", external = "lv_n" }}
dropped = []
[device.M1]
card = {{ model = "nfet_01v8", pol = "n", w = 7, l = 1, bin = 27 }}
coords = ["T", "lv"]
half = ["0.060000000000", "0.300000000000", "0.050000000000"]
g0 = [[[0, 0], "0.700000000000"], [[1, 0], "0.010000000000"], [[0, 1], "-0.020000000000"]]
d0 = [[[0, 0], "0.700000000000"], [[1, 0], "0.010000000000"], [[0, 1], "-0.020000000000"]]
b0 = [[[0, 0], "0.000000000000"]]
terms = [
  [[0, 0, 0], [[[0, 0], "20.000000000000"], [[1, 0], "1.000000000000"], [[0, 1], "2.000000000000"]]],
  [[1, 0, 0], [[[0, 0], "800.000000000000"], [[1, 0], "40.000000000000"], [[0, 1], "80.000000000000"]]],
  [[0, 1, 0], [[[0, 0], "{gds}"]]],
]
eps = ["0.010000000000", "0.500000000000", "0.010000000000", "0.010000000000"]
"""

RANGES = """device_model = "fitpvt"
[fit]
file = "{fit}"
[temperature]
lo_c = -40
hi_c = 125
ref_c = 27
[process.n]
mucox = [300, 300]
vt0 = [0.425, 0.425]
eta = [0.2, 0.2]
kappa = 0.001
lambda0 = 0.08
lv = [-1, 1]
[process.p]
mucox = [70, 70]
vt0 = [0.525, 0.525]
eta = [0.2, 0.2]
kappa = 0.001
lambda0 = 0.10
lv = 0
[sources.vdd]
value = [1.8, 1.8]
[sources.iref]
value = [19, 21]
[spec]
margin = 0.02
d_min = 0.02
triode_by_design = []
[models]
nfet_01v8 = {{ pol = "n" }}
pfet_01v8 = {{ pol = "p" }}
"""


def setup(tmp_path, gds="1.000000000000"):
    (tmp_path / "f.toml").write_text(FIT.format(gds=gds))
    (tmp_path / "d.sp").write_text(DECK)
    (tmp_path / "r.toml").write_text(RANGES.format(fit=tmp_path / "f.toml"))
    rg = ranges.load(tmp_path / "r.toml")
    return netlist.load(tmp_path / "d.sp", models=rg.models), rg


def test_params_come_from_the_fit_file(tmp_path):
    net, rg = setup(tmp_path)
    assert fitpvt.PARAMS == ("lv",)
    assert "lv_n" in rg.param_names
    assert fitpvt.problems(net) == ""


@pytest.mark.deprecated_pyref
def test_search_covers_and_check_accepts(tmp_path):
    net, rg = setup(tmp_path)
    path = tmp_path / "c.json"
    tree, st, _ = search.build(net, rg, jobs=1, log=lambda s: None, ckpt_dir=str(path) + ".parts",
                               t_cuts=search.t_cuts_fixed(["40"]))
    assert st.open_boxes == 0 and st.int_rejected == 0
    cr = cert.check_cover(net, rg, tree, check.Settings(), base=str(tmp_path))
    assert cr.ok, cr.failures


def test_float_model_is_the_fit_polynomial(tmp_path):
    """The float model evaluates the fit file's polynomial (centre and coefficients moving with T, lv)."""
    net, rg = setup(tmp_path)
    fitpvt.set_device("M1")
    pt = {"T": 350.0, "lv_n": 0.3}
    s = [(350.0 - 315.65) / 82.5, 0.3]
    g0 = 0.7 + 0.01 * s[0] - 0.02 * s[1]
    vgs = g0 + 0.01
    I, gm, gds, gsb = fitpvt.float_eval("M1", pt, vgs, g0, 0.0)
    a = 20 + s[0] + 2 * s[1]
    assert I == pytest.approx(a + (800 + 40 * s[0] + 80 * s[1]) * 0.01 + 1.0 * 0.0)
    assert gm == pytest.approx(800 + 40 * s[0] + 80 * s[1])
    assert gds == pytest.approx(1.0) and gsb == pytest.approx(0.0)


def test_malformed_tables_refused(tmp_path):
    net, rg = setup(tmp_path)
    F = fitpvt._T["dev"]["M1"]
    F["g0"].append(((1, 1), F["g0"][0][1]))            # degree 2 centre
    assert "affine" in fitpvt.problems(net)
    F["g0"].pop()
    F["terms"].append(F["terms"][0])                    # repeated monomial
    assert "repeated" in fitpvt.problems(net)
    F["terms"].pop()
    F["half"][0] = 0 * F["half"][0]
    assert "half-width" in fitpvt.problems(net)


def test_multiplier_refused(tmp_path):
    (tmp_path / "f.toml").write_text(FIT.format(gds="1.000000000000"))
    (tmp_path / "d.sp").write_text(DECK.replace("W=7 L=1", "W=7 L=1 m=2"))
    (tmp_path / "r.toml").write_text(RANGES.format(fit=tmp_path / "f.toml"))
    rg = ranges.load(tmp_path / "r.toml")
    net = netlist.load(tmp_path / "d.sp", models=rg.models)
    assert "m != 1" in fitpvt.problems(net)


def test_a5_pins_model_lists_to_readers(tmp_path):
    net, rg = setup(tmp_path)
    assert fitpvt.a5_problems(rg) == ""
    (tmp_path / "r2.toml").write_text(RANGES.format(fit=tmp_path / "f.toml").replace("lv = 0", "lv = [-1, 1]"))
    rg2 = ranges.load(tmp_path / "r2.toml")
    assert "not read by p" in fitpvt.a5_problems(rg2)
    (tmp_path / "r3.toml").write_text(RANGES.format(fit=tmp_path / "f.toml").replace("lv = [-1, 1]", "lv = 0"))
    rg3 = ranges.load(tmp_path / "r3.toml")
    assert "must be the external lv_n" in fitpvt.a5_problems(rg3)
