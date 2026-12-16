"""The integer check's bounds against an INDEPENDENT model of the circuit.

numeric.Model evaluates the device currents and their analytic partials with its own code
(level1t formulas written separately, not circuit_forms), so a wrong device formula or a wrong
partial derivative in check.circuit_forms shows up here as a violated bound. On every accepted
leaf of the two frozen circuits, at corner and random parameter points:

  |C·F(c(p), p)| <= rho                    (residual along the centre, spec §6.5)
  |I − C·J(x, p)| <= B  for x in the tube  (spec §6.4)
  the true solution x(p) lies in the tube, every device is in its tagged region with vds > 0,
  and its true headroom and overdrive are >= the lower bounds the integer check reports
  (spec §6.7–6.8).
"""
import numpy as np
import pytest

from net import check, numeric
from net.fixed import D

from net_certs import fc_slice, leaves_of, ota5_full  # noqa: F401 (fixtures)

TOL = 1e-12          # float evaluation error allowance (V, or dimensionless for B)


def centre_volts(net, rg, lf, p_fx, theta_fx):
    """c(p) of spec §5.2 in volts, from fixed-point p and theta (exact ints, then /D)."""
    m = len(rg.param_names)
    p0 = [check.centre(lo, hi)[0] for lo, hi in lf.box]
    jT = rg.param_names.index("T")
    th_lo, th_hi = check.theta_bounds(lf.box[jT][0], lf.box[jT][1],
                                      check.from_ratio_dn(*rg.t0))
    thm = check.centre(th_lo, th_hi)[0]
    c = []
    for i in range(len(net.nodes)):
        v = lf.c0[i] * D + sum(lf.S[i][j] * (p_fx[j] - p0[j]) for j in range(m))
        v += lf.S[i][m] * (theta_fx - thm)
        c.append(v / D / D)
    return np.array(c)


def points(lf, rng, n_corner, n_rand):
    lo = np.array([b[0] for b in lf.box])
    hi = np.array([b[1] for b in lf.box])
    pts = [np.where(rng.random(len(lo)) < 0.5, lo, hi) for _ in range(n_corner)]
    pts += [lo + (rng.random(len(lo)) * (hi - lo)).astype(np.int64) for _ in range(n_rand)]
    return [[int(v) for v in p] for p in pts]


def run(c, n_corner, n_rand, seed):
    net, rg = c["net"], c["rg"]
    model = numeric.Model(net, rg)
    rng = np.random.default_rng(seed)
    jT = rg.param_names.index("T")
    n = len(net.nodes)
    eta = check.ETA[0] / check.ETA[1]
    diodes = [e.name for e in net.mos if e.terminals[0] == e.terminals[1]]
    assert diodes, "each frozen circuit has a diode-connected device (gate = drain)"
    checked = 0
    for lf in leaves_of(c):
        res = check.check_leaf(net, rg, lf)
        assert res.ok, res.reason
        rho = np.array(res.rho2, float) / D**2
        B = np.array(res.B2, float) / D**2
        Cf = np.array(lf.C, float) / D
        w = np.array(lf.w, float) / D
        for p_fx in points(lf, rng, n_corner, n_rand):
            p = np.array(p_fx, float) / D
            th = model.theta(p)
            th_fx = int(th * D)
            cp = centre_volts(net, rg, lf, p_fx, th_fx)
            # residual along the centre
            r = np.abs(Cf @ model.F(cp, p))
            assert np.all(r <= rho + TOL), (r - rho).max()
            # |I − C·J| over the tube (centre, a random point, a random tube corner)
            for y in (np.zeros(n), (2 * rng.random(n) - 1) * w,
                      np.where(rng.random(n) < 0.5, -w, w)):
                M = np.abs(np.eye(n) - Cf @ model.J(cp + y, p))
                assert np.all(M <= B + 1e-9), (M - B).max()
            # the true solution, its regions, vds > 0, and the proven specs
            x = numeric.newton(model, cp, p)
            assert x is not None
            assert np.all(np.abs(x - cp) <= (1 - eta) * w + TOL)
            _, _, regions, biases = model.eval(x, p, jac=False)
            for e in net.mos:
                vgs, vds, vsb, d = biases[e.name]
                assert regions[e.name] == lf.regions[e.name], e.name
                assert vds > 0, e.name
                assert vds - d >= res.headroom[e.name] / D - TOL, e.name
                assert d >= res.overdrive[e.name] / D - TOL, e.name
            checked += 1
    return checked


@pytest.mark.deprecated_pyref
def test_independent_model_ota5_full_range(ota5_full):
    assert run(ota5_full, n_corner=12, n_rand=12, seed=5) == 24 * ota5_full["leaves"]


@pytest.mark.deprecated_pyref
def test_independent_model_fc_slice(fc_slice):
    assert run(fc_slice, n_corner=60, n_rand=60, seed=7) == 120 * fc_slice["leaves"]


@pytest.mark.deprecated_pyref
def test_independent_model_catches_a_wrong_partial(ota5_full, monkeypatch):
    """Sanity of this test file: a wrong gds in the independent model violates B."""
    from net import devmodels
    dm = devmodels.level1t           # the OTA's model; numeric.Model calls its `partials`
    real = dm.partials

    def wrong(*a):
        I, gm, gds, gsb, reg = real(*a)
        return I, gm, 3 * gds + 50.0, gsb, reg

    monkeypatch.setattr(dm, "partials", wrong)
    with pytest.raises(AssertionError):
        run(ota5_full, n_corner=2, n_rand=2, seed=1)
