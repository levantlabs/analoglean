"""Float loop gain at a frequency (the definition of `Net.LoopGainAt`, spec §13.1), for the
sampling and ngspice cross-checks of a UGF module. Untrusted floats; nothing here is proven.

T(jω) = x_g of (J' + jωC)·x = b, where J' is the DC Jacobian with the break device's gate
column cut (the loop break of numgain.loop_gain: the gate-voltage-controlled current gm·v_g
moves to the test source, the device keeps −gm·v_s) and C the capacitance matrix of the
ORIGINAL netlist (µF; freq.cap_matrix: C cards and the overlaps cgso·W, cgdo·W, the break
device's gate caps on its original gate node). At ω = 0 it is numgain.loop_gain. Units: J in µS
(µA/V), ω in rad/s, C in µF, so ωC is in µS.
"""
import math

import numpy as np

from . import devmodels, freq, numgain


PHI_MEYER = 1e6       # ngspice cards' PHI in the cross-check (spicecheck.PHI): Meyer's cutoff φ


def cap_float(net, rg):
    """S1 capacitance (cards and overlaps), µF."""
    return np.array([[float(c) for c in row] for row in freq.cap_matrix(net, rg)])


def meyer(vov, vds, X, phi=PHI_MEYER):
    """(Cgs, Cgd, Cgb) of the reference model's float Meyer capacitances (F) at overdrive vov
    and vds ≥ 0 (`devmodels.level1t.float_meyer`; a netlist's own model: `model.dm`)."""
    return devmodels.level1t.float_meyer(vov, vds, X, phi)


def device_meyer(net, rg, model, x, p):
    """{device: (Cgs, Cgd, Cgb) F} at the float operating point (empty when cox = 0)."""
    from fractions import Fraction
    _, _, _, biases = model.eval(x, p, jac=False)
    out = {}
    for e in net.mos:
        cox = float(freq.cox_of(rg, e.pol))
        if not cox:
            continue
        X = cox * float(Fraction(*e.wl) * Fraction(*e.l) * Fraction(*e.l))
        vgs, vds, vsb, vov = biases[e.name]
        fm = model.dm.float_meyer                 # the device model's Meyer law
        if vds >= 0:
            out[e.name] = fm(vov, vds, X, PHI_MEYER)
            continue
        # source and drain trade roles (as chanCur): gate to the labelled drain is the new
        # gate-source voltage, vsb from the labelled drain; the model's own threshold
        dv = next(d for d in model.devs if d["name"] == e.name)
        vov2 = model.dm.overdrive(model.vt0(dv, p), p[dv["jeta"]], dv["kappa"], model.T0,
                                  p[model.jT], vgs - vds, vsb + vds, vds=-vds,
                                  mp=model.mp(dv, p))
        cgs2, cgd2, cgb = fm(vov2, -vds, X, PHI_MEYER)
        out[e.name] = (cgd2, cgs2, cgb)           # back to the labelled (g, s), (g, d)
    return out


def cap_float_at(net, rg, model, x, p):
    """Capacitance (µF) at the float operating point: S1 plus each device's Meyer caps at its
    bias (the point value of the S2 admissible set that ngspice MOS1 uses)."""
    C = cap_float(net, rg)
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    for name, caps in device_meyer(net, rg, model, x, p).items():
        d, g, s, b = net.element(name).terminals
        for other, c in zip((s, d, b), caps):
            if other == g or not c:
                continue
            cu = c * 1e6
            ia, ib = idx.get(g), idx.get(other)
            for i in (ia, ib):
                if i is not None:
                    C[i, i] += cu
            if ia is not None and ib is not None:
                C[ia, ib] -= cu
                C[ib, ia] -= cu
    return C


def loop_system(model, x, p, dev, th=None):
    """(J', b, ig) of the gate break at device `dev` (numgain.loop_gain's system)."""
    net = model.net
    j = [e.name for e in net.mos].index(dev)
    e = net.mos[j]
    gm = numgain.gm_of(model, x, p, j, th)
    b = np.zeros(model.n)
    for nd, sg in ((e.terminals[0], 1.0), (e.terminals[2], -1.0)):
        if nd in model.idx:
            b[model.idx[nd]] += sg * gm
    ig = model.idx[e.terminals[1]]
    Jp = model.J(x, p, th)
    Jp[:, ig] -= b
    return Jp, b, ig


def loop_gain_at(Jp, b, ig, C, w):
    """T at the angular frequencies `w` (array, rad/s): complex array."""
    w = np.atleast_1d(np.asarray(w, dtype=float))
    A = Jp[None, :, :] + 1j * w[:, None, None] * C[None, :, :]
    rhs = np.broadcast_to(b.astype(complex), (len(w), len(b)))[..., None]
    return np.linalg.solve(A, rhs)[:, ig, 0]


def grid(f_hz, pts=400):
    """ω grid on [0, 2πf]: 0, then log-spaced from 2πf·1e-9 to 2πf."""
    wm = 2 * math.pi * f_hz
    return np.concatenate([[0.0], np.logspace(math.log10(wm) - 9, math.log10(wm), pts)])


def first_crossing(fn, f_hint, it=60):
    """First frequency (Hz) where |T| drops below 1 for T = fn(ω array), searched on a log grid
    up to 100·f_hint and refined by bisection; inf if |T| ≥ 1 on the whole grid, 0 if
    |T(0)| < 1."""
    mag = lambda w: abs(fn(np.array([w]))[0])
    if mag(0.0) < 1:
        return 0.0
    wm = 2 * math.pi * f_hint
    ws = np.logspace(math.log10(wm) - 9, math.log10(wm) + 2, 600)
    m = np.abs(fn(ws))
    below = np.nonzero(m < 1)[0]
    if len(below) == 0:
        return math.inf
    k = below[0]
    lo, hi = (ws[k - 1] if k else 0.0), ws[k]
    for _ in range(it):
        mid = math.sqrt(lo * hi) if lo > 0 else hi / 2
        if mag(mid) >= 1:
            lo = mid
        else:
            hi = mid
    return lo / (2 * math.pi)


def ugf_hz(Jp, b, ig, C, f_hint, it=60):
    """First frequency (Hz) where the definition's |T| drops below 1 (`first_crossing`)."""
    return first_crossing(lambda w: loop_gain_at(Jp, b, ig, C, w), f_hint, it)


# ---- Tian's double injection (Tian et al., "Striving for small-signal stability", IEEE
# Circuits & Devices 2001, eq. 30; the combination and orientation of silk's
# silk/circuit/loop_gain.py `_combine`, method tian/v1). A probe in the break device's gate
# wire: node e on the device side, f the original gate node, a 0 V series source from e (+) to
# f (−) and a shunt current source into e; one closed-loop matrix, two right-hand sides
# (voltage injection: 1 V in the series source; current injection: 1 A into e).

def tian_combine(volt, cur):
    """T from the two injections, each (V_e, V_f, i) with i the series source's branch current
    (oriented e to f through the source): a, b = −i_cur, −i_volt; c, d = V_e,cur, V_e,volt;
    N = 2(ad − bc) − a + d; T = N / (1 − N)."""
    a, b = -cur[2], -volt[2]
    c, d = cur[0], volt[0]
    n = 2 * (a * d - b * c) - a + d
    return n / (1 - n)


def gate_caps(net, rg, model, x, p, dev):
    """[(other node, capacitance µF)] of the break device's gate: overlaps cgso·W to its source,
    cgdo·W to its drain, its Meyer (Cgs, Cgd, Cgb) at the point (as `cap_float_at`)."""
    from fractions import Fraction
    e = net.element(dev)
    d, g, s, bk = e.terminals
    W = float(Fraction(*e.wl) * Fraction(*e.l))
    so, do = (float(Fraction(*rg.process[e.pol].get(k, (0, 1)))) for k in ("cgso", "cgdo"))
    bm = device_meyer(net, rg, model, x, p).get(dev, (0.0, 0.0, 0.0))
    return [(o, c * 1e6) for o, c in ((s, so * W + bm[0]), (d, do * W + bm[1]), (bk, bm[2]))
            if o != g and c]


def tian_loop_gain_at(net, rg, model, x, p, dev, w, caps_on="wire"):
    """Tian's T at the angular frequencies `w` with the probe in `dev`'s gate wire. caps_on
    "wire": the device's own gate capacitances stay on the original gate node f (the device side
    draws no current; equal to `loop_gain_at`, the theorem's T, up to roundoff); "pin": they move
    with the gate pin to the device side e (what a probe at the pin of a real device reads; not
    the theorem's T: the cut is bilateral)."""
    Jp, b, ig = loop_system(model, x, p, dev)
    C = cap_float_at(net, rg, model, x, p)
    n = len(b)
    ie, ii = n, n + 1
    Cm = np.zeros((n, n))
    Ce = np.zeros((n + 1, n + 1))
    if caps_on == "pin":
        for o, c in gate_caps(net, rg, model, x, p, dev):
            io = model.idx.get(o)
            Cm[ig, ig] += c
            Ce[ie, ie] += c
            if io is not None:
                Cm[io, io] += c
                Cm[ig, io] -= c
                Cm[io, ig] -= c
                Ce[io, io] += c
                Ce[ie, io] -= c
                Ce[io, ie] -= c
    elif caps_on != "wire":
        raise ValueError(caps_on)
    out = []
    for wk in np.atleast_1d(np.asarray(w, dtype=float)):
        A = np.zeros((n + 2, n + 2), complex)
        A[:n, :n] = Jp + 1j * wk * (C - Cm)
        A[:n + 1, :n + 1] += 1j * wk * Ce
        A[:n, ie] += b                     # the device's gm·v_e into its drain and source rows
        A[ie, ii] += 1.0                   # the branch current leaves e into the source
        A[ig, ii] -= 1.0                   # and enters f
        A[ii, ie], A[ii, ig] = 1.0, -1.0   # v_e − v_f = the series source's value
        rhs = np.zeros((n + 2, 2), complex)
        rhs[ii, 0], rhs[ie, 1] = 1.0, 1.0  # voltage injection, current injection
        s = np.linalg.solve(A, rhs)
        out.append(tian_combine((s[ie, 0], s[ig, 0], s[ii, 0]), (s[ie, 1], s[ig, 1], s[ii, 1])))
    return np.array(out)
