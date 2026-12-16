"""Tian's double injection (Tian et al. 2001, eq. 30; silk/circuit/loop_gain.py `_combine`)
against the theorem's loop gain (`numfreq.loop_gain_at`, the definition of `Net.LoopGainAt`).

With the break device's own gate capacitances on the wire side of the probe (the device side
draws no current) Tian's T IS the theorem's T, at every point and frequency, with overlaps and
with Meyer capacitances: the ngspice probe deck (`ugfcheck.ugf_deck`) builds exactly this. With
the capacitances on the device side (a probe at the gate PIN of a real device) the cut is
bilateral and Tian's T differs: a different return ratio, not the theorem's (docs/theorems.md,
"Which loop gain is proven")."""
import math
from fractions import Fraction

import numpy as np
import pytest

from net import netlist, numeric, numfreq, ranges, spicecheck
from net_certs import SPECS

CASES = [("ota5_unity_cl", "ota5_unity_ugf"), ("ota5_unity_cl", "ota5_unity_ugf_cox"),
         ("miller2_unity", "miller2_unity_ugf"), ("miller2_unity", "miller2_unity_pm_cox")]


def _setup(deck, rgname):
    rg = ranges.load(SPECS / f"{rgname}.toml")
    net = netlist.load(str(SPECS / f"{deck}.sp"), models=rg.models)
    return net, rg, numeric.Model(net, rg), rg.gain.dev, float(Fraction(*rg.ugf.f))


@pytest.mark.parametrize("deck, rgname", CASES)
def test_tian_on_the_wire_is_the_theorem_T(deck, rgname):
    net, rg, model, dev, f = _setup(deck, rgname)
    w = 2 * math.pi * np.logspace(math.log10(f) - 6, math.log10(f) + 2, 41)
    for label, p in spicecheck.points(rg)[::8]:
        x = numeric.solve(net, rg, p, model=model)
        Jp, b, ig = numfreq.loop_system(model, x, p, dev)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        Td = numfreq.loop_gain_at(Jp, b, ig, C, w)
        Tt = numfreq.tian_loop_gain_at(net, rg, model, x, p, dev, w, "wire")
        assert np.max(np.abs(Tt - Td) / np.abs(Td)) < 1e-10, label   # measured 3e-14 / 1.5e-12


@pytest.mark.parametrize("deck, rgname, lo, hi", [
    ("ota5_unity_cl", "ota5_unity_ugf_cox", 5e-3, 5e-2),
    ("miller2_unity", "miller2_unity_pm_cox", 1e-3, 2e-2)])
def test_tian_at_the_pin_is_a_different_return_ratio(deck, rgname, lo, hi):
    """At the pin the two differ in the UGF band by the measured order (2.3e-2 and 3.5e-3 at
    the worst point); at ω → 0 they agree (the gate draws no DC current)."""
    net, rg, model, dev, f = _setup(deck, rgname)
    label, p = spicecheck.points(rg)[0]
    x = numeric.solve(net, rg, p, model=model)
    Jp, b, ig = numfreq.loop_system(model, x, p, dev)
    C = numfreq.cap_float_at(net, rg, model, x, p)
    w = np.concatenate([[0.0], 2 * math.pi * np.logspace(math.log10(f) - 6, math.log10(f), 31)])
    Td = numfreq.loop_gain_at(Jp, b, ig, C, w)
    Tp = numfreq.tian_loop_gain_at(net, rg, model, x, p, dev, w, "pin")
    rel = np.abs(Tp - Td) / np.abs(Td)
    assert rel[0] < 1e-9
    assert lo < rel.max() < hi


def test_tian_combine_unilateral():
    """With no current into the device side (a unilateral cut: the voltage run's branch
    current is 0 and the current run's injected 1 A all flows through the probe, e to f),
    Tian's T is the voltage-injection ratio −V_f/V_e, whatever V_e of the current run."""
    ve, vf = 0.25 + 0.1j, -0.75 + 0.1j            # v_e − v_f = 1
    T = numfreq.tian_combine((ve, vf, 0.0), (0.4 - 0.3j, 0.4 - 0.3j, 1.0))
    assert T == pytest.approx(-vf / ve, rel=1e-12)
