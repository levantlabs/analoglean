"""The reference device model `Level1T` (Lean: `Net.level1tModel`, `NetCheck.Dev.level1t`).

k = µCox·(W/L)·θ, θ = (T/T0)^(−3/2) (a leaf symbol in the checker); saturation
k/2·d²·(1 + λ·vds), triode k·(d·vds − vds²/2)·(1 + λ·vds); gsb = −η·gm.
"""
from fractions import Fraction

from ..fixed import D

NAME = "level1t"
LEAN_MODEL = "Net.level1tModel"
LEAN_RECORD = "NetCheck.Dev.level1t"
LEAN_TAG = ".level1t"                      # the MOS cards' `ModelId`
LEAN_CONTRACT = "NetSound.level1tContract"
LEAN_IMPORTS = ["AnalogLean.Net.Dev.Leaf", "AnalogLean.Net.Dev.Level1T"]
# capacitance model (`Net.CapModel`), its contract (`NetSound.ContractC`) and Lean module; the
# reference modules state S2/PM/crossover over the original definitions, so these are used only
# by tests and for symmetry with other models
LEAN_CAPMODEL = "Net.level1tCap"
LEAN_CONTRACTC = "NetSound.level1tContractC"
LEAN_CAP_IMPORTS = ["AnalogLean.Net.Dev.ContractC"]
CAP_DESCRIPTION = "Meyer's gate capacitances by region (`Net.level1tCap`)"


PARAMS = ()                    # model parameters per polarity (spec §5.4): none
# dead state (spec §15): the original check `NetCheck.Dead.checkDead` (`DEAD_RECORD` None) with
# the exact-zero off rule against the threshold's lower bound (`DEAD_RULE`, gen/net/dead.py)
DEAD_RULE = "vtlo"
DEAD_RECORD = None


def ranges_problem(t_lo, t_hi, t0, mp):
    """No restriction on the ranges beyond the loader's."""
    return ""


HAS_NGSPICE = True             # ngspice's level-1 MOSFET with these parameters matches it
DESCRIPTION = "the reference level-1 model"


def int_overdrive(ar, vgs, vsb, vt0, eta, Tm, kap, vds=None, mp=()):
    """The overdrive form `d = vgs − vt`, `vt = vt0 − κ·(T − T0) + η·vsb` (spec §5.4 step 2;
    `NetCheck.Dev.level1t`'s `dv`); `kap = (κn, κd)`. `vds` and the model parameters `mp` are
    part of the interface (a model whose threshold or vdsat depends on them) and unused here."""
    vt = ar.add(ar.add(vt0, ar.scale(Tm, -kap[0], kap[1])), ar.mul(eta, vsb))
    return ar.sub(vgs, vt)


def overdrive(vt0, eta, kappa, T0, T, vgs, vsb, vds=None, mp=()):
    """Float overdrive `vgs − vt` (`int_overdrive`; `vds`, `mp` unused)."""
    return vgs - (vt0 - kappa * (T - T0) + eta * vsb)


def int_guards(ar, tag, d, vds):
    """The region guards of tag `tag` on the tube-pass region forms `(d, vds)` (spec §6.3;
    the Lean record's `guards`), in check order: (guard name, form), each must have
    lo(form) > 0. sat: d, vds − d; triode: d, d − vds, vds; cutoff: −d, vds."""
    if tag == "sat":
        return (("d > 0", d), ("vds - d > 0", ar.sub(vds, d)))
    if tag == "triode":
        return (("d > 0", d), ("d - vds > 0", ar.sub(d, vds)), ("vds > 0", vds))
    return (("-d > 0", ar.neg(d)), ("vds > 0", vds))


def int_spec(ar, d, vds):
    """The spec forms (spec §6.7; the Lean record's `spec`): (overdrive, headroom) with
    overdrive `d` (must be ≥ d_min) and headroom `vds − vdsat = vds − d` (must be ≥ margin)."""
    return d, ar.sub(vds, d)


def float_spec(d, vds):
    """Float (overdrive, headroom) of a bias with overdrive `d` (`int_spec`)."""
    return d, vds - d


# S2 intrinsic (Meyer) gate capacitance per region tag (spec §13.10; the Lean record's `meyer`),
# as (centre, radius) multiples of X = cox·W·L for (g, s), (g, d), (g, b).
MEYER = {"sat": ((Fraction(2, 3), 0), (0, 0), (0, 0)),
         "triode": ((Fraction(7, 12), Fraction(1, 12)), (Fraction(1, 4), Fraction(1, 4)), (0, 0)),
         "cutoff": ((Fraction(1, 3), Fraction(1, 3)), (0, 0), (Fraction(1, 2), Fraction(1, 2)))}


def float_meyer(vov, vds, X, phi):
    """(Cgs, Cgd, Cgb) of ngspice MOS1's Meyer model (full capacitances, F) at overdrive
    vov = vgs − vt and vds ≥ 0, X = Cox·W·L, Meyer's cutoff φ = `phi` (spec §13.10 lists the
    formulas; the S2 checker encloses them by `MEYER`)."""
    if vov > 0:
        if vds >= vov:
            return 2 / 3 * X, 0.0, 0.0
        dd = (2 * vov - vds) ** 2
        return (2 / 3 * X * (1 - (vov - vds) ** 2 / dd), 2 / 3 * X * (1 - vov ** 2 / dd), 0.0)
    if vov <= -phi:
        return 0.0, 0.0, X
    if vov <= -phi / 2:
        return 0.0, 0.0, -vov / phi * X
    return 2 / 3 * X * (1 + 2 * vov / phi), 0.0, -vov / phi * X


def int_block(ar, tag, want, dv):
    """Current (`want == "F"`) or `(gm, gds, gsb)` of a conducting device (spec §5.4 steps 4–7)."""
    d, vds, lam, lamf = dv["d"], dv["vds"], dv["lam"], dv["lamf"]
    k = ar.scale(ar.mul(dv["mu"], dv["TH"]), dv["wl"][0], dv["wl"][1])   # k = µCox·(W/L)·θ
    s = ar.add_const(lamf(vds), D)                                       # 1 + λ·vds
    if tag == "sat":
        e2 = ar.mul(k, ar.sqr(d))                                        # k·d²
        if want == "F":
            return ar.scale(ar.mul(e2, s), 1, 2)                         # k/2·d²·(1 + λ·vds)
        gm = ar.mul(ar.mul(k, d), s)                                     # k·d·(1 + λ·vds)
        gds = (ar.scale(e2, lam[0], 2 * lam[1]) if lam is not None       # k/2·d²·λ
               else ar.scale(lamf(e2), 1, 2))
    else:  # triode
        q = ar.sub(ar.mul(d, vds), ar.scale(ar.sqr(vds), 1, 2))          # d·vds − vds²/2
        if want == "F":
            return ar.mul(ar.mul(k, q), s)                               # k·q·(1 + λ·vds)
        gm = ar.mul(ar.mul(k, vds), s)                                   # k·vds·(1 + λ·vds)
        gds = ar.mul(k, ar.add(ar.mul(ar.sub(d, vds), s), lamf(q)))
    return gm, gds, ar.neg(ar.mul(dv["eta"], gm))                        # gsb = −η·gm


def current(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb, mp=()):
    """Float current with k = k0·θ."""
    return partials(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb)[0]


def partials(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb, mp=()):
    """(I, ∂I/∂vgs, ∂I/∂vds, ∂I/∂vsb, region)."""
    d = overdrive(vt0, eta, kappa, T0, T, vgs, vsb)
    if d <= 0:
        return 0.0, 0.0, 0.0, 0.0, "cutoff"
    k = k0 * th
    s = 1 + lam * vds
    if vds < d:
        q = d * vds - vds * vds / 2
        gm = k * vds * s
        gds = k * ((d - vds) * s + q * lam)
        return k * q * s, gm, gds, -eta * gm, "triode"
    gm = k * d * s
    return k / 2 * d * d * s, gm, k / 2 * d * d * lam, -eta * gm, "sat"
