"""Gain cross-checks with offset/sizing variables: the gain-lowering corner per process point."""
import itertools

import numpy as np

from gen.net import numeric, numgain, offcheck, prove

DECK = "specs/net/ota5_unity.sp"


def test_gain_corner_is_the_minimum_over_all_corners_at_nominal():
    net, rg = prove.load_inputs(DECK, "specs/net/ota5_unity_gain_gx.toml")   # 4 variables
    model = numeric.Model(net, rg)
    g = rg.gain
    solve = offcheck._solver(net, rg, model, np.zeros(4), np.full(4, 2.0))
    procs = offcheck.process_points(rg)[:1]                                   # nominal
    (lab, q, x0), = offcheck.gain_corners(net, rg, model, g, solve, procs)
    gain = lambda q: numgain.signed(g, numgain.safe_gain(model, solve(q, x0), q, g))
    idx = offcheck.offset_indices(rg)
    allc = []
    for bits in itertools.product((0, 1), repeat=len(idx)):
        r = np.array(procs[0][1])
        for b, j in zip(bits, idx):
            r[j] = offcheck._ends(rg, j)[b]
        allc.append(gain(r))
    assert abs(gain(q) - min(allc)) < 1e-9
    assert gain(q) < gain(procs[0][1])
    assert all(q[j] in offcheck._ends(rg, j) for j in idx)
