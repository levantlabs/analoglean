import math

import pytest

from models import level1t
from models.level1t import Params

P = Params(k0=15000.0, vt0=0.42, lam=0.16, eta=0.2, kappa=0.001, T0=300.15)
SAT_BIASES = [(0.6, 0.5, 0.0), (0.75, 0.45, 0.4), (0.55, 1.2, 0.8)]
TEMPS = [250.0, 380.0]


def fd(f, x, i, h=1e-6):
    xp = list(x); xm = list(x)
    xp[i] += h; xm[i] -= h
    return (f(tuple(xp)) - f(tuple(xm))) / (2 * h)


@pytest.mark.parametrize("T", TEMPS)
@pytest.mark.parametrize("bias", SAT_BIASES)
def test_small_signal_matches_finite_differences(T, bias):
    assert level1t.vdsat(P, T, bias) < bias[1], "bias must be in saturation"
    f = lambda b: level1t.current(P, T, b)
    gm, gds, gmb = level1t.small_signal(P, T, bias)
    for got, want in [(gm, fd(f, bias, 0)), (gds, fd(f, bias, 1)), (gmb, -fd(f, bias, 2))]:
        assert got == pytest.approx(want, rel=1e-6)


def test_current_continuous_at_vdsat():
    T = 330.0
    vgs, vsb = 0.7, 0.3
    d = level1t.vdsat(P, T, (vgs, 0.0, vsb))
    assert d > 0
    below = level1t.current(P, T, (vgs, d - 1e-12, vsb))
    at = level1t.current(P, T, (vgs, d, vsb))
    above = level1t.current(P, T, (vgs, d + 1e-12, vsb))
    assert below == pytest.approx(at, rel=1e-9)
    assert above == pytest.approx(at, rel=1e-9)


def test_cutoff_is_zero():
    assert level1t.current(P, 300.15, (0.1, 0.5, 0.0)) == 0.0


def test_theta_reference_is_one():
    assert level1t.theta(300.15, 300.15) == 1
    assert level1t.theta(300.15, 400.0) < 1 < level1t.theta(300.15, 240.0)


@pytest.mark.parametrize("T", TEMPS)
@pytest.mark.parametrize("I,vds,vsb", [(90.0, 0.5, 0.0), (110.0, 0.9, 0.6), (200.0, 0.4, 0.2)])
def test_solve_vgs_inverts_current(T, I, vds, vsb):
    vgs = level1t.solve_vgs(P, T, I, vds, vsb)
    assert level1t.current(P, T, (vgs, vds, vsb)) == pytest.approx(I, rel=1e-12)
    assert level1t.vdsat(P, T, (vgs, vds, vsb)) > 0
