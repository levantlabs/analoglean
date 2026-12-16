"""States v2 device functions of `level1lin` (spec §14.14.10): leaf numbers, corner current and
per-terminal slope intervals of the NMOS-normalised Level1Lin channel current on a terminal box
(integers at scale D, outward rounded). Mirrors the Lean record `NetCheck.Dev.level1linS`
(NetCheck/Dev/Level1LinS.lean) bit for bit; contract `NetSound.States.level1linContractS`.

With x = vds ≥ 0 and the overdrive a (Level1T's):
    I = k/2·(pos a² − pos(a − x)²) + k/2·λ·pos a²·pos(x − a),   k = µCox·W/L·(1 − s·(T − T0)).
"""
from .fixed import D, ceil_div, floor_div

KEYS = ("s",)                        # the mobility slope's leaf interval (scale D)


def leaf(dv, box, rg, e, t0):
    """`linNum`'s numbers that differ from Level1T's: f = 1 − s·(T − T0) by the corner products
    (scale D²), k = µCox·W/L·f (no θ)."""
    names = rg.param_names
    S = dv["s"]
    tlo, thi = box[names.index("T")]
    p = [S[0] * (tlo - t0), S[0] * (thi - t0), S[1] * (tlo - t0), S[1] * (thi - t0)]
    f = (floor_div(D * D - max(p), D), ceil_div(D * D - min(p), D))
    mu = box[names.index(f"{e.pol}.mucox")]
    wn, wd = e.wl
    dv["f"] = f
    dv["k"] = (floor_div(mu[0] * wn * f[0], wd * D), ceil_div(mu[1] * wn * f[1], wd * D))


def ok(dv):
    """§14.3 item 6 for level1lin (the record's `ok`): f, k, λ, η ≥ 0."""
    return dv["f"][0] >= 0 and dv["k"][0] >= 0 and dv["lam"][0] >= 0 and dv["eta"][0] >= 0

def _pos(u):
    return max(u, 0)


def _lam_term(k, lam, a, y, up):
    num = k * lam * (_pos(a) * _pos(a)) * _pos(y)
    return ceil_div(num, 2 * D ** 4) if up else floor_div(num, 2 * D ** 4)


def corner(dv, d, g, s, b):
    """`linCorner`: (lo, hi) of the NMOS-normalised channel current on the box: Level1T's core
    at λ = 0 at the orientation's corner plus the saturation term k/2·λ·pos a²·pos (x − a) by its
    factors' ends."""
    from .states import core_dn, core_up, ov_dn, ov_up
    kL, kH = dv["k"]
    lL, lH = dv["lam"]
    dL, dH = d
    sL, sH = s
    if sL <= dH:
        aH = ov_up(dv, g, sL, b)
        hi = core_up(kH, aH, dH - sL, 0) + _lam_term(kH, lH, aH, dH - sL - ov_dn(dv, g, sH, b), True)
    else:
        aL = ov_dn(dv, g, dH, b)
        hi = -(core_dn(kL, aL, sL - dH, 0) + _lam_term(kL, lL, aL, sL - dH - ov_up(dv, g, dL, b),
                                                       False))
    if sH <= dL:
        aL = ov_dn(dv, g, sH, b)
        lo = core_dn(kL, aL, dL - sH, 0) + _lam_term(kL, lL, aL, dL - sH - ov_up(dv, g, sL, b), False)
    else:
        aH = ov_up(dv, g, dL, b)
        lo = -(core_up(kH, aH, sH - dL, 0) + _lam_term(kH, lH, aH, sH - dL - ov_dn(dv, g, dH, b),
                                                       True))
    return lo, hi


def _gm_gd(dv, xL, xH, aL, aH, cL, cH):
    """`linGmGd`: (gm, gds) ranges of one orientation (triode and saturation pieces)."""
    kL, kH = dv["k"]
    lH = dv["lam"][1]
    D2, D3 = D * D, D ** 3
    mL, mH = _pos(min(aL, xL)), _pos(min(aH, xH))
    sat = cL <= 0
    gm = (floor_div(2 * kL * mL * D2 - (kH * lH * (mH * mH) if sat else 0), 2 * D3),
          ceil_div(kH * (mH * D2 + (lH * mH * _pos(-cL) if sat else 0)), D3))
    gd = (floor_div(kL * _pos(cL), D),
          ceil_div(kH * (2 * D2 * _pos(cH) + (lH * (mH * mH) if sat else 0)), 2 * D3))
    return gm, gd


def _eta_gm(eta, gm):
    p = [(D + e) * g for e in eta for g in gm]
    return floor_div(min(p), D), ceil_div(max(p), D)


def _fwd(dv, d, g, s, b):
    from .states import eta_u, ov_dn, ov_up
    dL, dH = d
    gL, gH = g
    sL, sH = s
    tL, tH = dv["vt"]
    KL, KH = dv["K"]
    cH = gH - dL - tL + KH - eta_u(dv, sL, b)[0]
    cL = gL - dH - tH + KL - eta_u(dv, sH, b)[1]
    gm, gd = _gm_gd(dv, max(0, dL - sH), dH - sL, ov_dn(dv, g, sH, b), ov_up(dv, g, sL, b), cL, cH)
    e = _eta_gm(dv["eta"], gm)
    return [gd, gm, (-gd[1] - e[1], -gd[0] - e[0])]


def _rev(dv, d, g, s, b):
    from .states import eta_u, ov_dn, ov_up
    dL, dH = d
    gL, gH = g
    sL, sH = s
    tL, tH = dv["vt"]
    KL, KH = dv["K"]
    cH = gH - sL - tL + KH - eta_u(dv, dL, b)[0]
    cL = gL - sH - tH + KL - eta_u(dv, dH, b)[1]
    gm, gd = _gm_gd(dv, max(0, sL - dH), sH - dL, ov_dn(dv, g, dH, b), ov_up(dv, g, dL, b), cL, cH)
    e = _eta_gm(dv["eta"], gm)
    return [(gd[0] + e[0], gd[1] + e[1]), (-gm[1], -gm[0]), (-gd[1], -gd[0])]


def mvt_slopes(dv, d, g, s, b):
    """`linMvt`: per-terminal (drain, gate, source) slope intervals, the hull over the possible
    orientations; None if neither is possible."""
    out = None
    if s[0] <= d[1]:
        out = _fwd(dv, d, g, s, b)
    if d[0] <= s[1]:
        rv = _rev(dv, d, g, s, b)
        out = rv if out is None else [(min(a[0], c[0]), max(a[1], c[1])) for a, c in zip(out, rv)]
    return out
