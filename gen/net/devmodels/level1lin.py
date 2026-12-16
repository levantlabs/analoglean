"""The second device model `Level1Lin` (Lean: `Net.Dev.Level1Lin.model`,
`NetCheck.Dev.level1lin`, `NetSound.level1linContract`).

A demonstration model for the device-model interface, not a claim about silicon: Level1T's
threshold, overdrive and regions with a different current law: k = µCox·(W/L)·(1 − s·(T − T0))
with the mobility slope s (1/K) a model parameter per polarity (`[process.<pol>] mu_slope`, a
number or a range; θ unused; k is not positive where s·(T − T0) ≥ 1, which the ranges must avoid:
`ranges_problem`), saturation k/2·d²·(1 + λ·(vds − d)), triode k·(d·vds − vds²/2)
without λ (continuous but not C¹ at vds = d); gsb = −η·gm. No ngspice model matches it.
"""
from ..fixed import D
from . import level1t

NAME = "level1lin"
LEAN_MODEL = "Net.Dev.Level1Lin.model"
LEAN_RECORD = "NetCheck.Dev.level1lin"
LEAN_TAG = '(.named "level1lin")'          # the MOS cards' `ModelId`
LEAN_CONTRACT = "NetSound.level1linContract"
LEAN_IMPORTS = ["AnalogLean.Net.Dev.Leaf", "AnalogLean.Net.Dev.Level1LinContract"]
# capacitance model (S2/PM/crossover over the model): `Net.CapModel` of the model, its contract
# with the record's Meyer table (`NetSound.ContractC`), their Lean module, and the sentence a
# generated module says about it
LEAN_CAPMODEL = "Net.Dev.Level1Lin.capModel"
LEAN_CONTRACTC = "NetSound.level1linContractC"
LEAN_CAP_IMPORTS = ["AnalogLean.Net.Dev.Level1LinContractC"]
CAP_DESCRIPTION = ("Level1T's Meyer gate capacitances (`Net.level1tCap`) on the model's base "
                   "record: the region of the overdrive vgs - vt and vds selects the box; the "
                   "mobility slope does not enter")
PARAMS = ("mu_slope",)                          # model parameters per polarity: the slope s
# dead state (spec §15): Level1T's threshold and exact-zero cutoff, so its off rule
# (`DEAD_RULE`, gen/net/dead.py); record, contract and their Lean modules
DEAD_RULE = "vtlo"
DEAD_RECORD = ("NetCheck.Dev.level1linD", "NetSound.level1linContractD",
               ["NetCheck.Dev.Level1LinDead", "AnalogLean.Net.Dev.Level1LinDead"])
HAS_NGSPICE = False                             # no ngspice model matches it
from .. import states_lin as STATES_V2          # states v2 device functions (spec §14.14.10)
LEAN_STATES_RECORD = "NetCheck.Dev.level1linS"
LEAN_STATES_CONTRACT = "NetSound.States.level1linContractS"
LEAN_STATES_IMPORTS = ["NetCheck.Dev.Level1LinS", "AnalogLean.Net.Dev.Level1LinStates"]
# what a generated module says about the model (header and `dc` docstring)
DESCRIPTION = ("a demonstration model of the device-model interface, not a claim about silicon; "
               "its mobility factor 1 - s*(T - T0) (s the per-polarity slope mu_slope) is "
               "positive only for s*(T - T0) < 1, which the ranges loader enforces")

# Level1T's threshold and overdrive (the Lean record shares `level1t`'s `dv`)
int_overdrive = level1t.int_overdrive
overdrive = level1t.overdrive
# Level1T's regions, vdsat (= d), specs and Meyer table (the Lean record shares them)
int_guards = level1t.int_guards
int_spec = level1t.int_spec
float_spec = level1t.float_spec
MEYER = level1t.MEYER
float_meyer = level1t.float_meyer


def ranges_problem(t_lo, t_hi, t0, mp):
    """Why the ranges (K, Fractions; `mp[pol]["mu_slope"] = (lo, hi)`) are not for this model, as
    (ranges-file key, reason), or '' (k > 0 needs 1 − s·(T − T0) > 0 over the box, checked at the four corners of the bilinear
    form; the Lean contract does not need k > 0, the model is only meaningful there)."""
    for pol in ("n", "p"):
        s_lo, s_hi = mp[pol]["mu_slope"]
        for s in (s_lo, s_hi):
            for T in (t_lo, t_hi):
                if s * (T - t0) >= 1:
                    return (f"process.{pol}.mu_slope",
                            f"device_model level1lin: the mobility factor 1 - s*(T - T0) of "
                            f"polarity {pol} is not positive at s = {float(s):g} 1/K, "
                            f"T - T0 = {float(T - t0):g} K (keep mu_slope*(T - T0) below 1)")
    return ""


def int_slope_tm(ar, Tm, sl):
    """`−s·Tm` (`llSTm`): `scale(Tm, −sn, sd)` for a constant slope, `neg(mul(Tm, S))` for a
    ranged one; `sl` is ("q", (sn, sd)) or ("f", S)."""
    if sl[0] == "q":
        return ar.scale(Tm, -sl[1][0], sl[1][1])
    return ar.neg(ar.mul(Tm, sl[1]))


def int_block(ar, tag, want, dv):
    """Current (`want == "F"`) or `(gm, gds, gsb)` of a conducting device; the operation order of
    NetCheck/Dev/Level1Lin.lean (`llK`, `llS`, `llCur`, `llDer`)."""
    d, vds, lam, lamf = dv["d"], dv["vds"], dv["lam"], dv["lamf"]
    k = ar.scale(ar.mul(dv["mu"], ar.add_const(int_slope_tm(ar, dv["Tm"], dv["mp"][0]), D)),
                 dv["wl"][0], dv["wl"][1])                               # µCox·(1 − s·Tm)·W/L
    if tag == "sat":
        s = ar.add_const(lamf(ar.sub(vds, d)), D)                        # 1 + λ·(vds − d)
        if want == "F":
            return ar.scale(ar.mul(ar.mul(k, ar.sqr(d)), s), 1, 2)       # k/2·d²·s
        e2 = ar.mul(k, ar.sqr(d))
        gds = (ar.scale(e2, lam[0], 2 * lam[1]) if lam is not None       # k·d²·λ/2
               else ar.scale(lamf(e2), 1, 2))
        gm = ar.sub(ar.mul(ar.mul(k, d), s), gds)                        # k·d·s − k·d²·λ/2
    else:  # triode
        if want == "F":
            q = ar.sub(ar.mul(d, vds), ar.scale(ar.sqr(vds), 1, 2))      # d·vds − vds²/2
            return ar.mul(k, q)
        gm = ar.mul(k, vds)
        gds = ar.mul(k, ar.sub(d, vds))
    return gm, gds, ar.neg(ar.mul(dv["eta"], gm))                        # gsb = −η·gm


def current(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb, mp=()):
    return partials(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb, mp)[0]


def partials(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb, mp=()):
    """(I, ∂I/∂vgs, ∂I/∂vds, ∂I/∂vsb, region); `th` is ignored; `mp = (s,)` the slope."""
    d = overdrive(vt0, eta, kappa, T0, T, vgs, vsb)
    if d <= 0:
        return 0.0, 0.0, 0.0, 0.0, "cutoff"
    k = k0 * (1 - mp[0] * (T - T0))
    if vds < d:
        gm = k * vds
        return k * (d * vds - vds * vds / 2), gm, k * (d - vds), -eta * gm, "triode"
    s = 1 + lam * (vds - d)
    gds = k * d * d * lam / 2
    gm = k * d * s - gds
    return k / 2 * d * d * s, gm, gds, -eta * gm, "sat"
