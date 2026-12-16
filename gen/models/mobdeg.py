"""Level-1 MOSFET with mobility degradation and temperature (second model, swap demonstration).

Sign-normalised bias `(vgs, vds, vsb)`; PMOS devices use the same equations with
source-referenced magnitudes. Units: µA, V, K; k0 in µA/V², theta_mob in 1/V.

    theta(T0, T) = (T/T0)^(-3/2),  kT = k0·theta
    vt = vt0 - kappa·(T - T0) + eta·vsb,  d = vgs - vt,  q = 1 + theta_mob·d
    id = 0                                     if d <= 0
       = kT·(d·vds - vds²/2)/q·(1 + lam·vds)   if vds < d
       = kT/2·d²/q·(1 + lam·vds)               otherwise

The envelope (`envelope_constants`) needs a cap `dMax` on `d` inside the region; it is the
smallest 4-digit rational with 2·iHi·(1 + theta_mobHi·dMax) <= k0Lo·thLo·dMax² (Lean
`MobDeg.Fits.dMax_fit`), which forces `d <= dMax` for every current up to iHi. With
qM = 1 + theta_mobHi·dMax:

    kLo = k0Lo·thLo/qM,   kHi = k0Hi·thHi·(1 + lamHi·vdsHi)
    a = 2·k0Lo·thLo/qM²,  b = 2·kHi
    rLo = lamLo/(1 + lamHi·vdsHi), rHi = lamHi, eLo = etaLo, eHi = etaHi

With theta_mob = [0, 0] every constant equals the reference model's (`level1t`).
"""
import math
from dataclasses import dataclass, field
from fractions import Fraction

import fcconfig
import fcenv
from fcenv import Condition, EnvConsts, outward
from models.level1t import theta, theta_bounds, lean_num, _record, _mid

# Lean glue for this model: the module a generated file imports and the namespace of its
# `Config`, `Side`, `Spec`, `Witness`, `composed` and `witness_at_ref`.
LEAN_IMPORT = "AnalogLean.FC.MobDeg"
LEAN_NAMESPACE = "FCMobDeg"

# Process keys a config for this model must give under every `[process.*]` table.
REQUIRED_PROCESS_KEYS = ("theta_mob",)


@dataclass(frozen=True)
class Params:
    k0: float
    vt0: float
    lam: float
    eta: float
    theta_mob: float
    kappa: float
    T0: float


def kT(p: Params, T):
    return p.k0 * theta(p.T0, T)


def vt(p: Params, T, vsb):
    return p.vt0 - p.kappa * (T - p.T0) + p.eta * vsb


def vdsat(p: Params, T, bias):
    vgs, _, vsb = bias
    return vgs - vt(p, T, vsb)


def current(p: Params, T, bias) -> float:
    _, vds, _ = bias
    d = vdsat(p, T, bias)
    if d <= 0:
        return 0.0
    k = kT(p, T)
    q = 1 + p.theta_mob * d
    if vds < d:
        return k * (d * vds - vds * vds / 2) / q * (1 + p.lam * vds)
    return k / 2 * d * d / q * (1 + p.lam * vds)


def small_signal(p: Params, T, bias):
    """(gm, gds, gmb) = (∂id/∂vgs, ∂id/∂vds, -∂id/∂vsb)."""
    _, vds, _ = bias
    d = vdsat(p, T, bias)
    if d <= 0:
        return (0.0, 0.0, 0.0)
    k = kT(p, T)
    t = p.theta_mob
    s = 1 + p.lam * vds
    q = 1 + t * d
    if vds < d:
        gm = k * s * (vds * q - t * (d * vds - vds * vds / 2)) / (q * q)
        gds = k / q * ((d - vds) * s + (d * vds - vds * vds / 2) * p.lam)
    else:
        gm = k * s * d * (2 + t * d) / (2 * q * q)
        gds = k / 2 * d * d / q * p.lam
    return (gm, gds, p.eta * gm)


def solve_vgs(p: Params, T, I, vds, vsb) -> float:
    """Gate voltage that carries current I on the saturation branch: the positive root of
    kT·s·d² - 2·I·theta_mob·d - 2·I = 0."""
    ks = kT(p, T) * (1 + p.lam * vds)
    t = p.theta_mob
    d = (2 * I * t + math.sqrt(4 * I * I * t * t + 8 * ks * I)) / (2 * ks)
    return vt(p, T, vsb) + d


def sample_params(cfg, name, draw) -> Params:
    """Draw one device's parameters; `draw(lo, hi)` picks a value in a closed range."""
    r = cfg.device_ranges(name)
    return Params(k0=draw(*r.k0), vt0=draw(*r.vt0), lam=draw(*r.lam), eta=draw(*r.eta),
                  theta_mob=draw(*r.theta_mob), kappa=float(r.kappa), T0=float(r.T0))


# ---------------------------------------------------------------- envelope constants

def dmax(cfg, name, th=None) -> Fraction:
    """Cap on the saturation voltage of device `name` in its region: a 4-digit rational
    dMax > 0 with 2·iHi·(1 + theta_mobHi·dMax) <= k0Lo·thLo·dMax² (Lean `Fits.dMax_fit`),
    near the positive root of k0Lo·thLo·x² - 2·iHi·theta_mobHi·x - 2·iHi."""
    thLo, _ = th if th is not None else theta_bounds(cfg)
    r = cfg.device_ranges(name)
    K, iHi, tH = r.k0[0] * thLo, r.i[1], r.theta_mob[1]
    root = (2 * float(iHi * tH) + math.sqrt(float(4 * iHi * iHi * tH * tH + 8 * K * iHi))) \
        / (2 * float(K))
    return outward(root, lambda x: x > 0 and 2 * iHi * (1 + tH * x) <= K * x * x, up=True)


def envelope_constants(cfg, name, th=None) -> EnvConsts:
    """Envelope of device `name` over the config's ranges (see the module docstring).
    `th = (thLo, thHi)`; computed from the temperature range when omitted."""
    th = th if th is not None else theta_bounds(cfg)
    thLo, thHi = th
    r = cfg.device_ranges(name)
    vdsHi = cfg.supply.vdd[1]
    s = 1 + r.lam[1] * vdsHi
    qM = 1 + r.theta_mob[1] * dmax(cfg, name, th)
    kLo = r.k0[0] * thLo / qM
    kHi = r.k0[1] * thHi * s
    # vt(T) = vt0 - kappa·(T - T0): affine in T, stored as (c0, c1) with vt = c0 + c1·T.
    return EnvConsts(
        iLo=r.i[0], iHi=r.i[1], vdsHi=vdsHi, vsbLo=Fraction(0), vsbHi=vdsHi,
        margin=cfg.region.margin,
        vtLo=(r.vt0[0] + r.kappa * r.T0, -r.kappa), vtHi=(r.vt0[1] + r.kappa * r.T0, -r.kappa),
        vtSlopeLo=r.eta[0], vtSlopeHi=r.eta[1],
        kLo=kLo, kHi=kHi, a=2 * r.k0[0] * thLo / (qM * qM), b=2 * kHi,
        rLo=r.lam[0] / s, rHi=r.lam[1], eLo=r.eta[0], eHi=r.eta[1],
        thLo=thLo, thHi=thHi)


# ---------------------------------------------------------------- generator interface

@dataclass
class Derived:
    """Derived rationals of one config, and every side condition of Lean
    `FCMobDeg.Config.Side` evaluated exactly on them."""
    thLo: Fraction
    thHi: Fraction
    dMax: dict               # device -> saturation-voltage cap of the envelope
    d: dict                  # device -> (dLo, dHi)
    blocks: dict             # gH, gm1L, XLo, GupHi, GdnHi, GmLo, gLHi
    consts: dict             # device -> EnvConsts (full temperature range)
    gain: Fraction           # largest provable gain, full temperature range
    gain_ref: Fraction       # same at the reference temperature alone
    conditions: list = field(default_factory=list)

    def failed(self) -> list:
        return [c for c in self.conditions if not c.ok]


def fits_conditions(cfg, consts) -> list:
    """The fields of Lean `MobDeg.Fits` per device, and `Side.T0_*`."""
    t = cfg.temperature
    conds = []
    for n in fcconfig.DEVICES:
        r, c = cfg.device_ranges(n), consts[n]
        dM = dmax(cfg, n, (c.thLo, c.thHi))
        tLo, tHi = r.theta_mob
        conds += [Condition("k0Lo_pos", 0, r.k0[0], strict=True, device=n),
                  Condition("lamLo_nonneg", 0, r.lam[0], device=n),
                  Condition("thetaMobLo_nonneg", 0, tLo, device=n),
                  Condition("T0_pos", 0, r.T0, strict=True, device=n),
                  Condition("Tlo_pos", 0, t.lo, strict=True, device=n),
                  Condition("margin_pos", 0, c.margin, strict=True, device=n),
                  Condition("thLo_pos", 0, c.thLo, strict=True, device=n),
                  Condition("thHi_nonneg", 0, c.thHi, device=n),
                  Condition("thLo_cube", c.thLo * c.thLo * t.hi ** 3, r.T0 ** 3, device=n),
                  Condition("thHi_cube", r.T0 ** 3, c.thHi * c.thHi * t.lo ** 3, device=n),
                  Condition("dMax_pos", 0, dM, strict=True, device=n),
                  Condition("dMax_fit", 2 * c.iHi * (1 + tHi * dM), r.k0[0] * c.thLo * dM * dM,
                            device=n),
                  Condition("T0", r.T0, t.ref, device=n),
                  Condition("T0", t.ref, r.T0, device=n)]
    return conds


def derived(cfg) -> Derived:
    """Theta bounds, saturation-voltage bounds and gain block constants (each computed in
    floating point, rounded outward to 4 significant digits and verified exactly), with every
    side condition."""
    th = theta_bounds(cfg)
    consts = {n: envelope_constants(cfg, n, th) for n in fcconfig.DEVICES}
    ref = cfg.at_reference()
    consts_ref = {n: envelope_constants(ref, n) for n in fcconfig.DEVICES}
    prov = fcenv.provable(cfg, consts, consts_ref)
    dM = {n: dmax(cfg, n, th) for n in fcconfig.DEVICES}
    return Derived(thLo=th[0], thHi=th[1], dMax=dM, d=prov.d, blocks=prov.blocks, consts=consts,
                   gain=prov.gain, gain_ref=prov.gain_ref,
                   conditions=prov.conditions + fits_conditions(cfg, consts))


def lean_config(cfg, der: Derived | None = None) -> str:
    """The Lean term of type `FCMobDeg.Config` holding every number of `cfg`."""
    der = der if der is not None else derived(cfg)
    t, b = cfg.temperature, cfg.bias
    lines = [f"  Tlo := {lean_num(t.lo)}", f"  Thi := {lean_num(t.hi)}",
             f"  T0 := {lean_num(t.ref)}"]
    for n in fcconfig.DEVICES:
        r = cfg.device_ranges(n)
        lines.append(f"  r{n[1:]} := " + _record([
            ("k0Lo", r.k0[0]), ("k0Hi", r.k0[1]), ("vt0Lo", r.vt0[0]), ("vt0Hi", r.vt0[1]),
            ("lamLo", r.lam[0]), ("lamHi", r.lam[1]), ("etaLo", r.eta[0]), ("etaHi", r.eta[1]),
            ("thetaMobLo", r.theta_mob[0]), ("thetaMobHi", r.theta_mob[1]),
            ("kappa", r.kappa), ("T0", r.T0)]))
    for n in fcconfig.DEVICES:
        c = der.consts[n]
        lines.append(f"  x{n[1:]} := " + _record([
            ("iLo", c.iLo), ("iHi", c.iHi), ("vdsHi", c.vdsHi), ("vsbHi", c.vsbHi),
            ("margin", c.margin), ("thLo", c.thLo), ("thHi", c.thHi),
            ("dMax", der.dMax[n])]))
    vb2, vb3 = b.vb2, b.vb3
    for k, v in [("vddLo", cfg.supply.vdd[0]), ("vddHi", cfg.supply.vdd[1]),
                 ("vcmLo", b.vcm[0]), ("vcmHi", b.vcm[1]),
                 ("voutLo", b.vout[0]), ("voutHi", b.vout[1]),
                 ("vb2Lo", vb2[0]), ("vb2Hi", vb2[1]), ("vb2Tc", vb2[2]),
                 ("vb3Lo", vb3[0]), ("vb3Hi", vb3[1]), ("vb3Tc", vb3[2])]:
        lines.append(f"  {k} := {lean_num(v)}")
    dB = []
    for n in fcconfig.DEVICES:
        dB += [(f"d{n[1:]}Lo", der.d[n][0]), (f"d{n[1:]}Hi", der.d[n][1])]
    lines.append("  dB := " + _record(dB))
    g = der.blocks
    lines.append("  G := " + _record([
        ("N", cfg.gain_min), ("gLHi", g["gLHi"]), ("GmLo", g["GmLo"]), ("GupHi", g["GupHi"]),
        ("GdnHi", g["GdnHi"]), ("gH", g["gH"]), ("gm1L", g["gm1L"]), ("XLo", g["XLo"])]))
    return "{\n" + ",\n".join(lines) + " }"


# ---------------------------------------------------------------- witness point

def witness(cfg, der: Derived | None = None) -> dict:
    """An operating point satisfying `FCMobDeg.Hyp` at `T = T0`, in exact rationals.

    Parameters `vt0`, `lam`, `eta`, `theta_mob`, the external voltages and the currents sit at the midpoints
    of their ranges; each saturation voltage `d` starts at the midpoint of `[dLo, dHi]`; the
    internal nodes follow from the wiring with the body effect solved exactly; each `k0` is
    solved from the saturation equation. A `k0` outside its range moves that device's `d` by
    bisection (rationals with denominators <= 10^4). Devices are solved in the order M5, M7
    (they set vF, vX), M1 (sets vP), then the free-gate devices.

    Returns `{"ok": True, "T", "params", "nodes", "d", "I", "bias", "lean"}` or
    `{"ok": False, "reason": ...}`; every field of `Hyp` is checked exactly before success.
    """
    der = der if der is not None else derived(cfg)
    T0 = cfg.temperature.ref
    rng = {n: cfg.device_ranges(n) for n in fcconfig.DEVICES}
    par = {n: {"vt0": _mid(r.vt0), "lam": _mid(r.lam), "eta": _mid(r.eta),
               "theta_mob": _mid(r.theta_mob)} for n, r in rng.items()}
    I = {n: _mid(r.i) for n, r in rng.items()}
    ext = {"vdd": _mid(cfg.supply.vdd), "vb2": _mid(cfg.bias.vb2[:2]),
           "vb3": _mid(cfg.bias.vb3[:2]), "vcm": _mid(cfg.bias.vcm),
           "vout": _mid(cfg.bias.vout)}
    nodes = dict(ext)
    d = {}

    # node set by d and vds as functions of d, per device (node name, node(d), vds(d))
    def node_of(n, dd):
        p = par[n]
        if n == "M5":
            return "vF", (ext["vb2"] + p["vt0"] + p["eta"] * ext["vdd"] + dd) / (1 + p["eta"])
        if n == "M7":
            return "vX", (ext["vb3"] - p["vt0"] - dd) / (1 + p["eta"])
        if n == "M1":
            return "vP", (ext["vcm"] - p["vt0"] - dd) / (1 + p["eta"])
        return None, None

    def vds_of(n, nd):
        return {"M1": lambda: nd["vF"] - nd["vP"], "M3": lambda: nd["vdd"] - nd["vF"],
                "M5": lambda: nd["vF"] - nd["vout"], "M7": lambda: nd["vout"] - nd["vX"],
                "M9": lambda: nd["vX"], "M11": lambda: nd["vP"]}[n]()

    def k0_of(n, dd):
        key, val = node_of(n, dd)
        nd = dict(nodes, **({key: val} if key else {}))
        vds = vds_of(n, nd)
        den = dd * dd * (1 + par[n]["lam"] * vds)
        num = 2 * I[n] * (1 + par[n]["theta_mob"] * dd)
        return (num / den if den > 0 else None), key, val

    for n in ("M5", "M7", "M1", "M3", "M9", "M11"):
        lo, hi = der.d[n]
        k0Lo, k0Hi = rng[n].k0
        dd = _mid((lo, hi))
        for _ in range(200):
            k0, key, val = k0_of(n, dd)
            if k0 is not None and dd > 0 and k0Lo <= k0 <= k0Hi:
                break
            if k0 is None or k0 > k0Hi:
                lo = dd          # current too large for the range: larger d
            else:
                hi = dd
            nxt = _mid((lo, hi)).limit_denominator(10 ** 4)
            if nxt == dd or not lo < nxt < hi:
                return {"ok": False, "reason": f"no saturation voltage of {n} gives k0 in range"}
            dd = nxt
        else:
            return {"ok": False, "reason": f"no saturation voltage of {n} gives k0 in range"}
        d[n] = dd
        par[n]["k0"] = k0
        if key:
            nodes[key] = val

    bias = {n: None for n in fcconfig.DEVICES}
    nd = nodes
    for n in fcconfig.DEVICES:
        p = par[n]
        vds = vds_of(n, nd)
        vsb = {"M1": nd["vP"], "M5": nd["vdd"] - nd["vF"], "M7": nd["vX"]}.get(n, Fraction(0))
        vgs = {"M1": nd["vcm"] - nd["vP"], "M5": nd["vF"] - nd["vb2"],
               "M7": nd["vb3"] - nd["vX"]}.get(n, p["vt0"] + d[n])
        bias[n] = (vgs, vds, vsb)
    reason = _check_witness(cfg, rng, par, nd, bias, I)
    if reason:
        return {"ok": False, "reason": reason}
    return {"ok": True, "T": T0, "params": par, "nodes": nd, "d": d, "I": I, "bias": bias,
            "lean": _lean_witness(par, nd, d, I)}


def _check_witness(cfg, rng, par, nd, bias, I) -> str:
    """The fields of `FCMobDeg.Hyp` at `T = T0`, exactly; the first violated one, or ""."""
    t = cfg.temperature
    if not t.lo <= t.ref <= t.hi:
        return "temperature"
    for n, r in rng.items():
        p = par[n]
        for k, (lo, hi) in (("k0", r.k0), ("vt0", r.vt0), ("lam", r.lam), ("eta", r.eta),
                            ("theta_mob", r.theta_mob)):
            if not lo <= p[k] <= hi:
                return f"{k} of {n}"
        if not r.i[0] < I[n] < r.i[1]:
            if r.i[0] == r.i[1]:
                return (f"current of {n}: the range [{float(r.i[0]):g}, {float(r.i[1]):g}] must"
                        f" have non-zero width (Hyp needs iLo < I < iHi)")
            return f"current of {n}"
        vgs, vds, vsb = bias[n]
        dd = vgs - (p["vt0"] + p["eta"] * vsb)
        if not dd > 0:
            return f"saturation voltage of {n}"
        if 2 * I[n] * (1 + p["theta_mob"] * dd) != p["k0"] * dd * dd * (1 + p["lam"] * vds):
            return f"saturation equation of {n}"
        if not vds >= 0:
            return f"vds of {n}"
    for k, (lo, hi) in (("vdd", cfg.supply.vdd), ("vb2", cfg.bias.vb2[:2]),
                        ("vb3", cfg.bias.vb3[:2]), ("vcm", cfg.bias.vcm),
                        ("vout", cfg.bias.vout)):
        if not lo <= nd[k] <= hi:
            return k
    return ""


def _lean_witness(par, nd, d, I) -> str:
    """The proof term of `FCMobDeg.Witness ranges` (argument order of
    `FCMobDeg.witness_at_ref`)."""
    L = lean_num
    args = []
    for n in fcconfig.DEVICES:
        p = par[n]
        args.append(" ".join(L(p[k]) for k in ("k0", "vt0", "lam", "eta", "theta_mob")))
    nodes = "{ " + ", ".join(f"{k} := {L(nd[k])}" for k in
                             ("vdd", "vb2", "vb3", "vcm", "vout", "vP", "vF", "vX")) + " }"
    free = " ".join(L(d[n]) for n in ("M3", "M9", "M11"))
    cur = " ".join(L(I[n]) for n in fcconfig.DEVICES)
    return (f"{LEAN_NAMESPACE}.witness_at_ref ranges side\n    "
            + "\n    ".join(args) + f"\n    {nodes}\n    {free}\n    {cur}\n    (by env_side)")
