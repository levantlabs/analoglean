"""The third device model `Level1BD` (Lean: `Net.Dev.Level1BD.model`, `NetCheck.Dev.level1bd`,
`NetSound.level1bdContract`): Level1T with a bulk-charge factor and DIBL.

The swappability test of the device-model interface: the threshold, `vdsat`, region boundaries
and current law all differ from Level1T's. A square-law model, not a claim about silicon.

    vt    = vt0 − κ·(T − T0) + η·vsb − σ·vds      (DIBL: σ ≥ 0)
    d     = vgs − vt
    vdsat = d / m                                   (bulk-charge factor m ≥ 1)
    k     = µCox·(W/L)·θ,  θ = (T/T0)^(−3/2),  s = 1 + λ·vds
    cutoff d ≤ 0: 0;  triode vds < vdsat: k·(d·vds − m·vds²/2)·s;  saturation: k·d²/(2m)·s

Model parameters per polarity (`[process.<pol>]`, each a number or a range): `bulk_m` (m) and
`dibl_sigma` (σ). The checker's region forms are `(u, vds)` with `u = d·(1/m)`, vdsat itself
(a constant m: `scale(d, md, mn)`; a ranged one: `mul(d, una(recip 0, M))`), so the guards and
specs read `u` exactly as Level1T's read `d`: `u > 0` is `d > 0` (m > 0), and `vds − u` is the
headroom `vds − vdsat` of `Net.MeetsHeadroomM`. With `a = ∂I/∂d`: gm = a, gds = σ·a + ∂I/∂vds
at fixed d, gsb = −η·a. No ngspice model matches it (MOS1 has no DIBL or bulk-charge factor).
"""
from ..fixed import D
from . import level1t

NAME = "level1bd"
LEAN_MODEL = "Net.Dev.Level1BD.model"
LEAN_RECORD = "NetCheck.Dev.level1bd"
LEAN_TAG = '(.named "level1bd")'          # the MOS cards' `ModelId`
LEAN_CONTRACT = "NetSound.level1bdContract"
LEAN_IMPORTS = ["AnalogLean.Net.Dev.Leaf", "AnalogLean.Net.Dev.Level1BDContract"]
PARAMS = ("bulk_m", "dibl_sigma")              # model parameters per polarity, record order
DEAD_RULE = None                               # no dead-state check yet (vt depends on vds)
DEAD_RECORD = None
HAS_NGSPICE = False
from .. import states_bd as STATES_V2          # states v2 device functions (spec §14.14.9)
LEAN_STATES_RECORD = "NetCheck.Dev.level1bdS"
LEAN_STATES_CONTRACT = "NetSound.BDStates.level1bdContractS"
LEAN_STATES_IMPORTS = ["NetCheck.Dev.Level1BDStates", "AnalogLean.Net.Dev.Level1BDStates"]
DESCRIPTION = ("Level1T with a bulk-charge factor m (vdsat = (vgs - vt)/m) and DIBL "
               "(vt lowered by sigma*vds), m and sigma per polarity; a demonstration of the "
               "device-model interface, not a claim about silicon")

# regions, specs: Level1T's functions on the region forms (u, vds), u = vdsat
int_guards = level1t.int_guards
int_spec = level1t.int_spec
float_spec = level1t.float_spec
# S2 (Meyer) is refused for any model but level1t (prove); these are not read for level1bd
MEYER = level1t.MEYER
float_meyer = level1t.float_meyer


def ranges_problem(t_lo, t_hi, t0, mp):
    """m ≥ 1, σ ≥ 0 and σ < m over the ranges (`mp[pol][key] = (lo, hi)`), as (key, reason) or
    '' (for σ ≥ m the saturation region inverts: Level1BD.lean, "Range")."""
    for pol in ("n", "p"):
        if mp[pol]["bulk_m"][0] < 1:
            return (f"process.{pol}.bulk_m", "device_model level1bd: the bulk-charge factor m "
                    "must be at least 1")
        if mp[pol]["dibl_sigma"][0] < 0:
            return (f"process.{pol}.dibl_sigma", "device_model level1bd: the DIBL coefficient "
                    "sigma must not be negative")
        if mp[pol]["dibl_sigma"][1] >= mp[pol]["bulk_m"][0]:
            return (f"process.{pol}.dibl_sigma", "device_model level1bd: the DIBL coefficient "
                    "sigma must stay below the bulk-charge factor m (sigma_hi < m_lo)")
    return ""


def _times(ar, X, v):
    """`v·X` for a model parameter v = ("q", (n, d)) or ("f", F)."""
    return ar.scale(X, v[1][0], v[1][1]) if v[0] == "q" else ar.mul(v[1], X)


def _over(ar, X, v):
    """`X·(1/v)` (`bdOver`): `scale(X, d, n)` for a constant `n/d ≥ 1` (there `1/v` is the
    trusted `recip 0` exactly), `mul(X, una(recip 0, V))` for a form, and for a constant below 1
    (never from the ranges loader) `mul(X, una(recip 0, const_q(n, d)))`."""
    if v[0] == "q":
        n, d = v[1]
        if n >= d:
            return ar.scale(X, d, n)
        return ar.mul(X, ar.una(("recip", 0), ar.const_q(n, d)))
    return ar.mul(X, ar.una(("recip", 0), v[1]))


def int_d(ar, vgs, vsb, vt0, eta, Tm, kap, vds, mp):
    """`d = vgs − vt`, `vt = (vt0 − κ·Tm + η·vsb) − σ·vds`."""
    vt = ar.sub(ar.add(ar.add(vt0, ar.scale(Tm, -kap[0], kap[1])), ar.mul(eta, vsb)),
                _times(ar, vds, mp[1]))
    return ar.sub(vgs, vt)


def int_overdrive(ar, vgs, vsb, vt0, eta, Tm, kap, vds=None, mp=()):
    """The first region form `u = d·(1/m)` (vdsat), the record's `dv`."""
    return _over(ar, int_d(ar, vgs, vsb, vt0, eta, Tm, kap, vds, mp), mp[0])


def overdrive(vt0, eta, kappa, T0, T, vgs, vsb, vds=None, mp=()):
    """Float `u = (vgs − vt)/m`."""
    return (vgs - (vt0 - kappa * (T - T0) + eta * vsb - mp[1] * vds)) / mp[0]


def int_block(ar, tag, want, dv):
    """Current (`want == "F"`) or `(gm, gds, gsb)`; the operation order of
    NetCheck/Dev/Level1BD.lean."""
    mp, vds, u, lam, lamf = dv["mp"], dv["vds"], dv["d"], dv["lam"], dv["lamf"]
    d = int_d(ar, dv["vgs"], dv["vsb"], dv["vt0"], dv["eta"], dv["Tm"], dv["kap"], vds, mp)
    k = ar.scale(ar.mul(dv["mu"], dv["TH"]), dv["wl"][0], dv["wl"][1])   # k = µCox·(W/L)·θ
    s = ar.add_const(lamf(vds), D)                                       # 1 + λ·vds
    if tag == "sat":
        e2 = ar.mul(k, ar.mul(d, u))                                     # k·d²/m
        if want == "F":
            return ar.scale(ar.mul(e2, s), 1, 2)                         # k·d²/(2m)·s
        a = ar.mul(ar.mul(k, u), s)                                      # ∂I/∂d = k·(d/m)·s
        gl = (ar.scale(e2, lam[0], 2 * lam[1]) if lam is not None        # k·d²/(2m)·λ
              else ar.scale(lamf(e2), 1, 2))
    else:  # triode
        q = ar.sub(ar.mul(d, vds), ar.scale(_times(ar, ar.sqr(vds), mp[0]), 1, 2))  # d·vds − m·vds²/2
        if want == "F":
            return ar.mul(ar.mul(k, q), s)                               # k·q·s
        a = ar.mul(ar.mul(k, vds), s)                                    # ∂I/∂d = k·vds·s
        gl = ar.mul(k, ar.add(ar.mul(ar.sub(d, _times(ar, vds, mp[0])), s), lamf(q)))
    gds = ar.add(_times(ar, a, mp[1]), gl)                               # σ·a + ∂I/∂vds|d
    return a, gds, ar.neg(ar.mul(dv["eta"], a))                          # gsb = −η·a


def current(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb, mp=()):
    return partials(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb, mp)[0]


def partials(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb, mp=()):
    """(I, ∂I/∂vgs, ∂I/∂vds, ∂I/∂vsb, region); `mp = (m, σ)`."""
    m, sg = mp
    d = vgs - (vt0 - kappa * (T - T0) + eta * vsb - sg * vds)
    if d <= 0:
        return 0.0, 0.0, 0.0, 0.0, "cutoff"
    k = k0 * th
    s = 1 + lam * vds
    if vds < d / m:
        q = d * vds - m * vds * vds / 2
        a = k * vds * s
        return k * q * s, a, sg * a + k * ((d - m * vds) * s + q * lam), -eta * a, "triode"
    a = k * d / m * s
    return k * d * d / (2 * m) * s, a, sg * a + k * d * d / (2 * m) * lam, -eta * a, "sat"
