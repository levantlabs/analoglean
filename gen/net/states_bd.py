"""States v2 device functions of `level1bd` (spec §14.14.9): corner current and per-terminal
slope intervals of the NMOS-normalised Level1BD channel current on a terminal box (integers at
scale D, outward rounded). Mirrors the Lean record `NetCheck.Dev.level1bdS`
(`NetCheck/Dev/Level1BDStates.lean`).

`dv` is the §14.5 per-MOS dict (`k`, `lam`, `vt`, `eta`, `K`) with `m` and `sig` (intervals at
scale D) added. With x = vds ≥ 0 and the DIBL overdrive a = vgs − vt0 + κ(T − T0) − η·vsb + σ·x:
    I = k/(2m)·(1 + λx)·(pos(a)² − pos(a − m·x)²).
"""
from .fixed import D, ceil_div, floor_div

KEYS = ("m", "sig")                  # the model parameters' leaf intervals, in PARAMS order

D2 = D * D
D3 = D ** 3
D5 = D ** 5


def ok(dv):
    """§14.3 item 6 for level1bd (the monotonicity and slope formulas need these)."""
    return (dv["k"][0] >= 0 and dv["lam"][0] >= 0 and dv["eta"][0] >= 0 and dv["sig"][0] >= 0
            and dv["m"][0] >= D)


def _pos(u):
    return max(u, 0)


def eta_u(dv, v, b):
    eL, eH = dv["eta"]
    uL, uH = v - b[1], v - b[0]
    pr = (eL * uL, eL * uH, eH * uL, eH * uH)
    return floor_div(min(pr), D), ceil_div(max(pr), D)


def ov_up(dv, g, v, x, b):
    return g[1] - v - dv["vt"][0] + dv["K"][1] - eta_u(dv, v, b)[0] + ceil_div(dv["sig"][1] * x, D)


def ov_dn(dv, g, v, x, b):
    return g[0] - v - dv["vt"][1] + dv["K"][0] - eta_u(dv, v, b)[1] + floor_div(dv["sig"][0] * x, D)


def _core(k, a, x, lam, m, up):
    rnd = ceil_div if up else floor_div
    if a <= 0:
        return 0
    if m * x < a * D:
        return rnd(k * (2 * a * x * D - m * x * x) * (D2 + lam * x), 2 * D5)
    return rnd(k * a * a * (D2 + lam * x), 2 * m * D3)


def corner(dv, d, g, s, b):
    """(lo, hi) of the NMOS-normalised channel current on the box."""
    kL, kH = dv["k"]
    lL, lH = dv["lam"]
    mL, mH = dv["m"]
    dL, dH = d
    sL, sH = s
    if sL <= dH:
        x = dH - sL
        hi = _core(kH, ov_up(dv, g, sL, x, b), x, lH, mL, True)
    else:
        x = sL - dH
        hi = -_core(kL, ov_dn(dv, g, dH, x, b), x, lL, mH, False)
    if sH <= dL:
        x = dL - sH
        lo = _core(kL, ov_dn(dv, g, sH, x, b), x, lL, mH, False)
    else:
        x = sH - dL
        lo = -_core(kH, ov_up(dv, g, dL, x, b), x, lH, mL, True)
    return lo, hi


def _g(dv, xL, xH, aL, aH, cL, cH):
    """([GmL, GmH], [GdL, GdH]): gate slope and drain slope (x-part plus σ·gm) bounds."""
    kL, kH = dv["k"]
    lL, lH = dv["lam"]
    mL, mH = dv["m"]
    sL, sH = dv["sig"]
    uL = _pos(min(floor_div(aL * D, mH), xL))           # pos(min(a/m, x))
    uH = _pos(min(ceil_div(aH * D, mL), xH))
    gm = (floor_div(kL * (D2 + lL * xL) * uL, D3), ceil_div(kH * (D2 + lH * xH) * uH, D3))
    ML = _pos(min(aL, floor_div(mL * xL, D)))            # pos(min(a, m·x))
    MH = _pos(min(aH, ceil_div(mH * xH, D)))
    qL, qH = _pos(cL), _pos(cH)
    gx = (floor_div(kL * (2 * (D2 + lL * xL) * qL * mH + lL * ML * (ML + 2 * qL) * D), 2 * mH * D3),
          ceil_div(kH * (2 * (D2 + lH * xH) * qH * mL + lH * MH * (MH + 2 * qH) * D), 2 * mL * D3))
    gd = (gx[0] + floor_div(sL * gm[0], D), gx[1] + ceil_div(sH * gm[1], D))
    return gm, gd


def _orient(dv, d, g, s, b):
    """(gm, gd, eL, eH) with source s, drain d (forward); the reverse calls it with d, s swapped."""
    dL, dH = d
    sL, sH = s
    tL, tH = dv["vt"]
    KL, KH = dv["K"]
    mL, mH = dv["m"]
    sgL, sgH = dv["sig"]
    xL, xH = max(0, dL - sH), dH - sL
    aH, aL = ov_up(dv, g, sL, xH, b), ov_dn(dv, g, sH, xL, b)
    # c = a − m·x = vg − vd − vt0 + κ(T − T0) − η·vsb + (1 + σ − m)·x (at m = 1, σ = 0: §14.8)
    pr = [f * x for f in (D + sgL - mH, D + sgH - mL) for x in (xL, xH)]
    cH = g[1] - dL - tL + KH - eta_u(dv, sL, b)[0] + ceil_div(max(pr), D)
    cL = g[0] - dH - tH + KL - eta_u(dv, sH, b)[1] + floor_div(min(pr), D)
    return _g(dv, xL, xH, aL, aH, cL, cH)


def mvt_fwd(dv, d, g, s, b):
    gm, gd = _orient(dv, d, g, s, b)
    eL, eH = dv["eta"]
    return [gd, gm, (-gd[1] - ceil_div((D + eH) * gm[1], D), -gd[0] - floor_div((D + eL) * gm[0], D))]


def mvt_rev(dv, d, g, s, b):
    gm, gd = _orient(dv, s, g, d, b)
    eL, eH = dv["eta"]
    return [(gd[0] + floor_div((D + eL) * gm[0], D), gd[1] + ceil_div((D + eH) * gm[1], D)),
            (-gm[1], -gm[0]), (-gd[1], -gd[0])]


def _hull(a, b):
    return (min(a[0], b[0]), max(a[1], b[1]))


def mvt_slopes(dv, d, g, s, b):
    out = None
    if s[0] <= d[1]:
        out = mvt_fwd(dv, d, g, s, b)
    if d[0] <= s[1]:
        rv = mvt_rev(dv, d, g, s, b)
        out = rv if out is None else [_hull(a, b_) for a, b_ in zip(out, rv)]
    return out
