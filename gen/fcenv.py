"""What the envelope side conditions can prove, evaluated exactly (model-independent).

This mirrors the Lean side structures (`RegionSide`, `GainSide`), not the true device model:
it is the pessimistic, interval reasoning a proof from the envelope constants can reach.

Region side. From each device's static relation
    vtLo(T) + eLo·vsb <= vgs - d <= vtHi(T) + eHi·vsb     (vsb >= 0)
and the wiring, the node voltages are bounded (multiplied through by 1 + slope):
    (1+eHi1)·vP >= vcm - d1 - vtHi1        (1+eLo1)·vP <= vcm - d1 - vtLo1
    (1+eLo5)·vF >= vb2 + d5 + vtLo5 + eLo5·vdd
    (1+eHi5)·vF <= vb2 + d5 + vtHi5 + eHi5·vdd
    (1+eHi7)·vX >= vb3 - d7 - vtHi7        (1+eLo7)·vX <= vb3 - d7 - vtLo7
Each `d` lies in [dLo, dHi] (from 2·iHi <= kLo·dHi², kHi·dLo² <= 2·iLo) and every external
voltage in its range (vb2, vb3 in their temperature-shifted range). Headroom `d + m < vds` is
evaluated at the worst corner of those intervals, with a device's own `d` the same variable in
its node voltage and its headroom. Everything is linear in T, so both temperature ends suffice.

Gain side: the block constants of the math reference, rounded outward and verified exactly.

Every field of the Lean structures `FCEnv.RegionSide` and `FCEnv.GainSide` has a `Condition`
here (named after the field, with the device when it is per device): the sign and region-box
fields, the saturation-voltage bounds, the six headroom fields and the gain fields. The headroom
conditions take the minimum over all corners of the relaxed variables, which is never looser
than the fixed corner of the Lean field (they agree when the slope signs hold). Model-specific
side conditions (such as `Level1T.Fits`, including its theta bounds) are added by the model
module.
"""
import itertools
import math
from dataclasses import dataclass, field
from fractions import Fraction

import fcconfig

SIG = 4   # significant digits of derived rationals (outward rounding), as in the generator


# ---------------------------------------------------------------- exact rounding

def round_sig(x, sig: int, up: bool) -> Fraction:
    """`x` rounded to `sig` significant decimal digits, up or down, as a Fraction."""
    x = Fraction(x)
    if x == 0:
        return Fraction(0)
    e = math.floor(math.log10(abs(float(x))))
    scale = Fraction(10) ** (sig - 1 - e)
    n = x * scale
    return Fraction(math.ceil(n) if up else math.floor(n)) / scale


def outward(approx, ok, up: bool, sig: int = SIG) -> Fraction:
    """A `sig`-digit rational near `approx` that satisfies the exact predicate `ok`, moving
    up (or down) one unit in the last digit at a time until it does."""
    r = round_sig(approx, sig, up)
    for _ in range(10000):
        if ok(r):
            return r
        e = math.floor(math.log10(abs(float(r)))) if r != 0 else 0
        step = Fraction(10) ** (e - sig + 1)
        r = r + step if up else r - step
    raise ArithmeticError(f"no {sig}-digit bound near {approx}")


def sqrt_lo(q: Fraction) -> Fraction:
    """r >= 0 with r² <= q."""
    return outward(math.sqrt(float(q)), lambda r: r >= 0 and r * r <= q, up=False)


def sqrt_hi(q: Fraction) -> Fraction:
    """r >= 0 with q <= r²."""
    return outward(math.sqrt(float(q)), lambda r: r >= 0 and q <= r * r, up=True)


# ---------------------------------------------------------------- envelope record

@dataclass(frozen=True)
class EnvConsts:
    """Mirror of Lean `Env.Envelope`, with the thresholds affine in T: vt = c0 + c1·T."""
    iLo: Fraction
    iHi: Fraction
    vdsHi: Fraction
    vsbLo: Fraction
    vsbHi: Fraction
    margin: Fraction
    vtLo: tuple[Fraction, Fraction]
    vtHi: tuple[Fraction, Fraction]
    vtSlopeLo: Fraction
    vtSlopeHi: Fraction
    kLo: Fraction
    kHi: Fraction
    a: Fraction
    b: Fraction
    rLo: Fraction
    rHi: Fraction
    eLo: Fraction
    eHi: Fraction
    thLo: Fraction
    thHi: Fraction

    def vt_lo(self, T) -> Fraction:
        return self.vtLo[0] + self.vtLo[1] * T

    def vt_hi(self, T) -> Fraction:
        return self.vtHi[0] + self.vtHi[1] * T


def d_bounds(c: EnvConsts) -> tuple[Fraction, Fraction]:
    """(dLo, dHi) with kHi·dLo² <= 2·iLo and 2·iHi <= kLo·dHi²."""
    dLo = outward(math.sqrt(float(2 * c.iLo / c.kHi)),
                  lambda d: d > 0 and c.kHi * d * d <= 2 * c.iLo, up=False)
    dHi = outward(math.sqrt(float(2 * c.iHi / c.kLo)),
                  lambda d: 2 * c.iHi <= c.kLo * d * d, up=True)
    return dLo, dHi


# ---------------------------------------------------------------- result records

@dataclass(frozen=True)
class Condition:
    """One side condition `lhs <= rhs` (or `lhs < rhs` when strict)."""
    name: str
    lhs: Fraction
    rhs: Fraction
    strict: bool = False
    device: str = ""
    where: str = ""

    @property
    def ok(self) -> bool:
        return self.lhs < self.rhs if self.strict else self.lhs <= self.rhs

    def label(self) -> str:
        parts = [self.name] + [x for x in (self.device, self.where) if x]
        return " ".join(parts)

    def failure(self) -> str:
        """The line printed for a failed condition, e.g. `FAILED rLo M7: 0 < 0 does not hold`."""
        rel = "<" if self.strict else "≤"
        return f"FAILED {self.label()}: {float(self.lhs):.6g} {rel} {float(self.rhs):.6g} does not hold"


@dataclass
class Provable:
    thLo: Fraction
    thHi: Fraction
    d: dict                      # name -> (dLo, dHi)
    slack: dict                  # name -> {"Tlo": Fraction, "Thi": Fraction}
    corner: dict                 # name -> {"Tlo": {...}, "Thi": {...}} worst corner
    vout_window: tuple           # (lo, hi): open window M5 and M7 headroom allow
    blocks: dict                 # gH, gm1L, XLo, GupHi, GdnHi, GmLo, gLHi
    gain: Fraction               # largest provable N, full temperature range
    gain_ref: Fraction           # same at the reference temperature alone
    conditions: list = field(default_factory=list)

    @property
    def min_slack(self) -> dict:
        return {n: min(s.values()) for n, s in self.slack.items()}

    def failed(self) -> list:
        return [c for c in self.conditions if not c.ok]

    @property
    def ok(self) -> bool:
        return not self.failed()


# ---------------------------------------------------------------- region side

def _worst(f, box: dict):
    """Minimum of f over the corners of `box` (name -> (lo, hi)); f is linear in each."""
    names = list(box)
    best = None
    for ends in itertools.product(*(box[n] for n in names)):
        v = dict(zip(names, ends))
        val = f(v)
        if best is None or val < best[0]:
            best = (val, v)
    return best


def _node_bounds(c1, c5, c7, T):
    """Node-voltage bounds as functions of the relaxed variables, at temperature T."""
    vP_lo = lambda v: (v["vcm"] - v["d1"] - c1.vt_hi(T)) / (1 + c1.eHi)
    vP_hi = lambda v: (v["vcm"] - v["d1"] - c1.vt_lo(T)) / (1 + c1.eLo)
    vF_lo = lambda v: (v["vb2"] + v["d5"] + c5.vt_lo(T) + c5.eLo * v["vdd"]) / (1 + c5.eLo)
    vF_hi = lambda v: (v["vb2"] + v["d5"] + c5.vt_hi(T) + c5.eHi * v["vdd"]) / (1 + c5.eHi)
    vX_lo = lambda v: (v["vb3"] - v["d7"] - c7.vt_hi(T)) / (1 + c7.eHi)
    vX_hi = lambda v: (v["vb3"] - v["d7"] - c7.vt_lo(T)) / (1 + c7.eLo)
    return vP_lo, vP_hi, vF_lo, vF_hi, vX_lo, vX_hi


def _region_signs(cfg, consts, d):
    """The sign and region-box fields of Lean `RegionSide` (temperature-independent)."""
    c = consts
    vddHi = cfg.supply.vdd[1]
    conds = []
    for n in ("M1", "M5", "M7"):
        conds += [Condition("vtSlopeLo", 0, c[n].vtSlopeLo, device=n),
                  Condition("vtSlopeHi", 0, c[n].vtSlopeHi, device=n)]
    conds += [Condition("margin", 0, c[n].margin, device=n) for n in ("M3", "M11")]
    for n in fcconfig.DEVICES:
        conds += [Condition("kLo", 0, c[n].kLo, device=n),
                  Condition("kHi", 0, c[n].kHi, device=n),
                  Condition("dHi_nonneg", 0, d[n][1], device=n),
                  Condition("vsbLo", c[n].vsbLo, 0, device=n),
                  Condition("vsbHi", vddHi, c[n].vsbHi, device=n),
                  Condition("vdsHi", vddHi, c[n].vdsHi, device=n)]
    return conds


def _region(cfg, consts, d):
    c = consts
    m = cfg.region.margin
    temps = {"Tlo": cfg.temperature.lo, "Thi": cfg.temperature.hi}
    slack = {n: {} for n in fcconfig.DEVICES}
    corner = {n: {} for n in fcconfig.DEVICES}
    conds = []
    win_lo, win_hi = None, None
    for tag, T in temps.items():
        vP_lo, vP_hi, vF_lo, vF_hi, vX_lo, vX_hi = _node_bounds(c["M1"], c["M5"], c["M7"], T)
        ext = {"vdd": cfg.supply.vdd, "vcm": cfg.bias.vcm, "vout": cfg.bias.vout,
               "vb2": cfg.bias_at("vb2", T), "vb3": cfg.bias_at("vb3", T)}
        dv = {f"d{n[1:]}": d[n] for n in fcconfig.DEVICES}
        # Each entry: device -> (vds lower bound, own d variable, variables involved)
        heads = {
            "M11": (vP_lo, "d11", ("vcm", "d1")),
            "M1": (lambda v: vF_lo(v) - vP_hi(v), "d1", ("vb2", "d5", "vdd", "vcm")),
            "M3": (lambda v: v["vdd"] - vF_hi(v), "d3", ("vb2", "d5", "vdd")),
            "M5": (lambda v: vF_lo(v) - v["vout"], "d5", ("vb2", "vdd", "vout")),
            "M7": (lambda v: v["vout"] - vX_hi(v), "d7", ("vb3", "vout")),
            "M9": (vX_lo, "d9", ("vb3", "d7")),
        }
        for n, (vds, own, names) in heads.items():
            box = {k: (ext[k] if k in ext else dv[k]) for k in names}
            box[own] = dv[own]
            val, v = _worst(lambda v: vds(v) - v[own] - m, box)
            slack[n][tag] = val
            corner[n][tag] = v
            conds.append(Condition("head", v[own] + m, val + v[own] + m, strict=True,
                                   device=n, where=f"T={tag}"))
        # Provable vout window: M7 needs vout > vX + d7 + m, M5 needs vout < vF - d5 - m.
        lo7, _ = _worst(lambda v: -(vX_hi(v) + v["d7"] + m), {"vb3": ext["vb3"], "d7": dv["d7"]})
        hi5, _ = _worst(lambda v: vF_lo(v) - v["d5"] - m,
                        {"vb2": ext["vb2"], "vdd": ext["vdd"], "d5": dv["d5"]})
        win_lo = -lo7 if win_lo is None else max(win_lo, -lo7)
        win_hi = hi5 if win_hi is None else min(win_hi, hi5)
    return slack, corner, (win_lo, win_hi), conds


# ---------------------------------------------------------------- gain side


def gain_text(g):
    """A provable gain for printing; 0 means the argument gives no bound (see the FAILED lines)."""
    return f"{float(g):.2f}" if g != 0 else "none"

def _gain(cfg, c):
    """Block constants and the largest provable gain N (math reference, "Gain")."""
    c1, c3, c5, c7, c9 = (c[n] for n in ("M1", "M3", "M5", "M7", "M9"))
    gLHi = cfg.load.gl[1]
    gH_exact = c1.rHi * c1.iHi + c3.rHi * c3.iHi
    gH = outward(float(gH_exact), lambda g: gH_exact <= g, up=True)
    gm1L = sqrt_lo(c1.a * c1.iLo)
    XLo = sqrt_lo((1 + c5.eLo) ** 2 * c5.a * c5.iLo)
    GupHi = sqrt_hi(c5.rHi ** 2 * c5.iHi * gH ** 2 / ((1 + c5.eLo) ** 2 * c5.a))
    GdnHi = sqrt_hi(c7.rHi ** 2 * c7.iHi * c9.rHi ** 2 * c9.iHi ** 2 / ((1 + c7.eLo) ** 2 * c7.a))
    GmLo = outward(float(gm1L * XLo / (XLo + gH)),
                   lambda g: g * (XLo + gH) <= gm1L * XLo, up=False)
    denom = gLHi + GupHi + GdnHi
    # A zero denominator (no load, no output conductance: e.g. gl = [0, 0], lambda0 = 0)
    # comes with failed conditions (rLo M7 > 0); the argument then proves no gain, reported 0.
    N = GmLo / denom if denom != 0 else Fraction(0)
    blocks = dict(gH=gH, gm1L=gm1L, XLo=XLo, GupHi=GupHi, GdnHi=GdnHi, GmLo=GmLo, gLHi=gLHi)
    conds = [Condition("iLo", 0, c[n].iLo, device=n) for n in ("M1", "M3", "M5", "M7", "M9")]
    conds += [Condition("rLo", 0, c[n].rLo, strict=n in ("M7", "M9"), device=n)
              for n in ("M1", "M3", "M5", "M7", "M9")]
    conds += [Condition("rHi", 0, c[n].rHi, device=n) for n in ("M1", "M3", "M9")]
    conds += [Condition("a", 0, c[n].a, device=n) for n in ("M1", "M5")]
    conds += [Condition("eLo", 0, 1 + c[n].eLo, device=n) for n in ("M5", "M7")]
    conds += [
        Condition("N_nonneg", 0, cfg.gain_min),
        Condition("GmLo_nonneg", 0, GmLo),
        Condition("GupHi_nonneg", 0, GupHi),
        Condition("GdnHi_nonneg", 0, GdnHi),
        Condition("XLo_pos", 0, XLo, strict=True),
        Condition("gH", gH_exact, gH),
        Condition("gm1L", gm1L * gm1L, c1.a * c1.iLo),
        Condition("XLo", XLo * XLo, (1 + c5.eLo) ** 2 * c5.a * c5.iLo),
        Condition("GupHi", c5.rHi ** 2 * c5.iHi * gH ** 2, GupHi ** 2 * (1 + c5.eLo) ** 2 * c5.a),
        Condition("GdnHi", c7.rHi ** 2 * c7.iHi * c9.rHi ** 2 * c9.iHi ** 2,
                  GdnHi ** 2 * (1 + c7.eLo) ** 2 * c7.a),
        Condition("GmLo", GmLo * (XLo + gH), gm1L * XLo),
        Condition("gain_min", cfg.gain_min * (gLHi + GupHi + GdnHi), GmLo),
    ]
    return blocks, N, conds


# ---------------------------------------------------------------- entry points

def provable(cfg, consts: dict, consts_ref: dict | None = None) -> Provable:
    """Evaluate the side conditions for envelope constants `consts` (device name -> EnvConsts,
    full temperature range). `consts_ref` (same at the reference temperature alone) gives the
    reference-temperature gain; when omitted it is built with the config's model."""
    if consts_ref is None:
        consts_ref = _constants(cfg.at_reference())
    c1 = consts["M1"]
    conds = []
    d = {}
    for n in fcconfig.DEVICES:
        c = consts[n]
        dLo, dHi = d_bounds(c)
        d[n] = (dLo, dHi)
        conds += [Condition("dLo", c.kHi * dLo * dLo, 2 * c.iLo, device=n),
                  Condition("dHi", 2 * c.iHi, c.kLo * dHi * dHi, device=n)]
    slack, corner, window, rconds = _region(cfg, consts, d)
    rconds = _region_signs(cfg, consts, d) + rconds
    blocks, N, gconds = _gain(cfg, consts)
    N_ref = _gain(cfg, consts_ref)[1]
    return Provable(thLo=c1.thLo, thHi=c1.thHi, d=d, slack=slack, corner=corner,
                    vout_window=window, blocks=blocks, gain=N, gain_ref=N_ref,
                    conditions=conds + rconds + gconds)


def _constants(cfg) -> dict:
    """Envelope constants of every device, from the config's model."""
    import models
    model = models.get(cfg.model)
    return {n: model.envelope_constants(cfg, n) for n in fcconfig.DEVICES}


def evaluate(cfg) -> Provable:
    """`provable` with the envelope constants of the config's model."""
    return provable(cfg, _constants(cfg))
