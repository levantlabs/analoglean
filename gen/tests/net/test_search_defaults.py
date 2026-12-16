"""Search defaults of the PVT box (spec §18.8; untrusted, search only): the secant predictor fallback,
the re-widened region split score, and the gain enclosure slack R_INFL = 1e-4."""
import os
import pathlib
import subprocess
import sys

import numpy as np
import pytest

from net import check, netlist, ranges, search

GEN = pathlib.Path(__file__).resolve().parents[2]

MIRROR = """* mirror with resistor load
MB1 VBN VBN 0 0 nfet_01v8 W=4 L=1
M2  OUT VBN 0 0 nfet_01v8 W=8 L=1
R1  vdd OUT 10k
vdd vdd 0 1.8
iref vdd VBN 20u
.end
"""

RANGES = """
[temperature]
lo_c = 25
hi_c = 29
ref_c = 27
[process.n]
mucox = [295, 305]
vt0 = [0.42, 0.43]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.08
[process.p]
mucox = [63, 77]
vt0 = [0.50, 0.55]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.10
[sources.vdd]
value = [1.79, 1.81]
[sources.iref]
value = [19.9, 20.1]
[spec]
margin = 0.02
d_min = 0.02
triode_by_design = []
[models]
nfet_01v8 = { pol = "n" }
pfet_01v8 = { pol = "p" }
"""


@pytest.fixture(scope="module")
def mirror(tmp_path_factory):
    d = tmp_path_factory.mktemp("mirror")
    (d / "m.sp").write_text(MIRROR)
    (d / "m.toml").write_text(RANGES)
    rg = ranges.load(d / "m.toml")
    return netlist.load(d / "m.sp", models=rg.models), rg


def test_defaults_without_environment():
    """With none of the opt-out variables set: two secant steps, region re-widening on,
    R_INFL = 1e-4."""
    env = {k: v for k, v in os.environ.items() if k not in ("SECANT", "REGION_REWIDTH", "GAIN_R_INFL")}
    code = ("from net import search, gain_search; "
            "print(search.SECANT_STEPS, search.REGION_REWIDTH, gain_search.R_INFL)")
    out = subprocess.run([sys.executable, "-c", code], cwd=GEN, env=env, capture_output=True,
                         text=True, check=True).stdout.split()
    assert out == ["2", "True", "0.0001"]


def test_opt_outs():
    env = {**os.environ, "SECANT": "0", "REGION_REWIDTH": "0", "GAIN_R_INFL": "1e-7"}
    code = ("from net import search, gain_search; "
            "print(search.SECANT_STEPS, search.REGION_REWIDTH, gain_search.R_INFL)")
    out = subprocess.run([sys.executable, "-c", code], cwd=GEN, env=env, capture_output=True,
                         text=True, check=True).stdout.split()
    assert out == ["0", "False", "1e-07"]


def test_secant_step_corrects_an_offset_centre(mirror):
    """From a centre 5 mV off the solution, one secant step on the check's own forms brings the
    centre residual down by more than 10x and keeps the shapes."""
    net, rg = mirror
    ctx = search.Ctx(net, rg, check.DEFAULT_RULE)
    box = check.root_box(net, rg)
    sb = search.setup_box(ctx, box, None)
    D = 10 ** 12
    c0 = [c + 5 * 10 ** 9 for c in search.quantize(sb["x0"])]
    S = [[int(round(v * D)) for v in row] for row in sb["S"]]
    C = [[int(round(v * D)) for v in row] for row in sb["C"]]
    rho0 = search.twin_F(ctx, box, c0, S, C, sb["regions"])[0]
    c1, S1 = search.secant_step(ctx, box, c0, S, C, sb["regions"])
    rho1 = search.twin_F(ctx, box, c1, S1, C, sb["regions"])[0]
    assert len(c1) == len(c0) and [len(r) for r in S1] == [len(r) for r in S]
    assert np.max(rho1) < 0.1 * np.max(rho0)


@pytest.mark.deprecated_pyref
def test_leaf_still_found_with_defaults(mirror):
    """The defaults change nothing that the integer check sees: the root leaf passes."""
    net, rg = mirror
    lf, info = search.make_leaf(net, rg, check.root_box(net, rg))
    assert lf is not None
    assert check.check_leaf(net, rg, lf).ok


@pytest.mark.deprecated_pyref
def test_forced_t_cuts_are_the_top_splits(mirror, tmp_path):
    """--t-cuts: the tree's first splits are on T at the cuts (balanced), each slice searched below
    them; the cover check accepts the tree as any other."""
    from net import cert
    net, rg = mirror
    cuts = search.t_cuts_fixed(["26", "27", "28"])
    assert cuts == (299150000000000, 300150000000000, 301150000000000)
    path = tmp_path / "c.json"
    tree, st, _ = search.build(net, rg, jobs=1, log=lambda s: None, ckpt_dir=str(path) + ".parts",
                               t_cuts=cuts)
    assert st.open_boxes == 0
    assert tree["split"] == {"param": "T", "at": cuts[1]}
    assert tree["lo"]["split"] == {"param": "T", "at": cuts[0]}
    assert tree["hi"]["split"] == {"param": "T", "at": cuts[2]}
    search.write_cert(path, net, rg, tree, check.Settings())
    cr = cert.check_cover(net, rg, tree, check.Settings(), base=str(tmp_path))
    assert cr.ok, cr.failures


def test_t_cuts_outside_range_refused(mirror):
    net, rg = mirror
    with pytest.raises(ValueError, match="strictly inside"):
        search.build(net, rg, jobs=1, log=lambda s: None, t_cuts=search.t_cuts_fixed(["30"]))
    with pytest.raises(ValueError, match="1e-12"):
        search.t_cuts_fixed(["26.0000000000001"])


def test_vector_settings_restore_the_defaults():
    from net import gain_search, search
    before = (search.SECANT_STEPS, search.REGION_REWIDTH, gain_search.R_INFL)
    with search.vector_settings():
        assert (search.SECANT_STEPS, search.REGION_REWIDTH, gain_search.R_INFL) == (0, False, 1e-7)
    assert (search.SECANT_STEPS, search.REGION_REWIDTH, gain_search.R_INFL) == before
