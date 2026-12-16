"""DEPRECATED Python integer checker for netlist DC certificates (user ruling 2026-12-14): it
decides nothing. The Lean checker executable (leanexe.py) is the gate of every command; the
functions registered in pyref.py run only in their own deprecated unit tests. What stays in use
here is the shared plumbing (data types, `root_box`, `circuit_forms` on the search's float twin,
claim helpers), which decides no result.

Written to docs/net-checker-spec.md:
affine forms over parameter symbols ε_j, one mobility-temperature symbol ε_θ and tube
symbols δ_i; every MOS in one verified region per leaf; contraction and self-map of
y ↦ y − C·F(c(p) + y, p) on the w-weighted tube; headroom specs on the tube.

Only Python ints are used here. The circuit evaluation `circuit_forms` is written against a
small arithmetic interface (`IntAr` below); the certificate search passes a float twin of
it to choose leaves. No leaf is accepted here: the executable decides.
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
from dataclasses import dataclass, field

import math
from fractions import Fraction

from . import affine, devmodels, pexpr
from .affine import AF

from .fixed import D, ceil_div, from_ratio_dn, from_ratio_up, isqrt_up, to_str

REGIONS = ("cutoff", "triode", "sat")
Q = (9, 10)        # contraction factor q, a constant of the check (spec §6.6)
ETA = (1, 10)      # self-map slack η, a constant of the check (spec §6.6)
NORMATIVE = ("tight", True, True)   # (rule, aux, quad) of the normative check (spec §10)
DEFAULT_RULE = NORMATIVE[0]


# ------------------------------------------------------------------ data

@dataclass
class Leaf:
    box: list                 # [(lo, hi)] per parameter, fixed ints (from the cover tree)
    c0: list                  # n
    S: list                   # n rows of m + 1 entries (parameters, then theta)
    C: list                   # n × n
    w: list                   # n, > 0
    regions: dict             # MOS name -> 'cutoff' | 'triode' | 'sat'
    gain: object = None       # gain.GainData with a gain spec (spec §9.7), else None


@dataclass
class Settings:
    """Variant of the check. The default is the normative check (spec §10); the others are
    kept for measurements only."""
    rule: str = NORMATIVE[0]
    aux: bool = NORMATIVE[1]  # device remainders as their own symbols (spec §5.4)
    quad: bool = NORMATIVE[2]  # residual pass with explicit quadratic symbols (spec §3.8, §6.5)


@dataclass
class Claim:
    """Spec values the theorem states per unknown node (spec §4.4), exact rationals in volts:
    windows[node] = ((num, den), (num, den)) for [lo, hi], isolation[node] = (num, den)."""
    windows: dict
    isolation: dict


@dataclass
class LeafResult:
    ok: bool
    reason: str = ""
    ops: int = 0
    failed: str = ""                          # 'structure' | 'region' | 'contraction' | 'self-map' | 'spec'
    headroom: dict = field(default_factory=dict)    # MOS -> lower bound of vds − d
    overdrive: dict = field(default_factory=dict)   # MOS -> lower bound of d
    windows: dict = field(default_factory=dict)     # node -> (lo, hi) over the tube
    isolation: dict = field(default_factory=dict)   # node -> η·w_i
    B2: list = None                                 # |M| bound, scale D²
    rho2: list = None                               # residual bound, scale D²
    detail: dict = field(default_factory=dict)
    gain_bound: int = None                          # with a gain spec: s·σ·xg_o − wg_o (§9.5)
    offset: tuple = None                            # with [solve]: (lo, hi) of u − u_ref (§12.6)


@dataclass
class CoverResult:
    ok: bool
    leaves: int = 0
    ops: int = 0
    windows: dict = field(default_factory=dict)
    isolation: dict = field(default_factory=dict)
    headroom: dict = field(default_factory=dict)
    overdrive: dict = field(default_factory=dict)
    failures: list = field(default_factory=list)
    gain_bound: int = None                          # min over leaves (spec §9.8)
    offset: tuple = None                            # with [solve]: hull of the leaves' offsets


# ------------------------------------------------------------------ theta certificate

def theta_cert_ok(lo: int, hi: int, t_lo: int, t_hi: int, t0: int) -> bool:
    """lo ≤ θ(T) ≤ hi for all T in [t_lo, t_hi], θ = (T/T0)^(−3/2), via θ²·(T/T0)³ = 1:
    lo²·t_hi³ ≤ t0³·D² and hi²·t_lo³ ≥ t0³·D² (θ is decreasing in T)."""
    if not (0 < t_lo <= t_hi and 0 < t0 and 0 <= lo <= hi):
        return False
    X = t0 ** 3 * D * D
    return lo * lo * t_hi ** 3 <= X and hi * hi * t_lo ** 3 >= X


def theta_bounds(t_lo: int, t_hi: int, t0: int) -> tuple:
    """Tightest fixed-point (lo, hi) that pass `theta_cert_ok`."""
    X = t0 ** 3 * D * D
    if not (0 < t_lo <= t_hi and 0 < t0):
        raise ValueError("theta bounds need 0 < t_lo <= t_hi and 0 < t0")
    lo = math.isqrt(X // t_hi ** 3)
    hi = isqrt_up(ceil_div(X, t_lo ** 3))
    if not theta_cert_ok(lo, hi, t_lo, t_hi, t0):
        raise ValueError("theta bounds failed their own certificate")
    return lo, hi


# ------------------------------------------------------------------ boxes

def root_box(net, rg) -> list:
    """Parameter box of the ranges file in fixed ints, rounded outward."""
    box = []
    for name in rg.param_names:
        (ln, ld), (hn, hd) = rg.box_range(name)
        box.append((from_ratio_dn(ln, ld), from_ratio_up(hn, hd)))
    return box


def centre(lo: int, hi: int) -> tuple:
    """(p0, rad) with p0 = floor((lo + hi)/2), rad = hi − p0, so [p0 − rad, p0 + rad] ⊇ [lo, hi]."""
    p0 = (lo + hi) // 2
    return p0, hi - p0


# ------------------------------------------------------------------ arithmetic interface

class IntAr:
    """Integer backend of the arithmetic interface used by `circuit_forms`."""

    def __init__(self, N: int, rule: str, naux: int = 0):
        self.N = N
        self.Nt = N + naux
        self.rule = rule

    def const_q(self, num: int, den: int, total: bool = False) -> AF:
        """The rational num/den as a form: nearest fixed value, error in r."""
        (c,), e = affine._round_list([num * D], den)
        return AF(c, [0] * (self.Nt if total else self.N), ceil_div(e, den))

    def combo(self, c: int, terms: list, r: int = 0) -> AF:
        """c + Σ (f·g / D)·ε_s for terms (s, f, g); each coefficient rounded to nearest."""
        nums = [0] * self.N
        for s, f, g in terms:
            nums[s] += f * g
        a, e = affine._round_list(nums, D)
        affine.OPS[0] += len(terms) + 2
        return AF(c, a, r + ceil_div(e, D))

    add = staticmethod(affine.add)
    sub = staticmethod(affine.sub)
    neg = staticmethod(affine.neg)
    add_const = staticmethod(affine.add_const)
    scale = staticmethod(affine.scale)
    lo = staticmethod(affine.lo)
    hi = staticmethod(affine.hi)

    def mul(self, A, B):
        return affine.mul(A, B, self.rule)

    def sqr(self, A):
        return affine.sqr(A, self.rule)

    def lift(self, A, k=None):
        return affine.lift(A, self.Nt, k)

    def zero(self, total: bool = False):
        return AF(0, [0] * (self.Nt if total else self.N), 0)

    def una(self, f, A):
        """Unary function f lifted to A (spec §3.9; gen/net/unary.py)."""
        from . import unary
        return unary.form_una(f, A)


class QIntAr:
    """Integer backend with quadratic forms (residual pass with explicit quadratic symbols,
    spec §3.8). Symbols 0..K−1 (parameters and θ) may enter products; symbols K.. are the
    linear-only device remainder symbols (aux)."""

    def __init__(self, K: int, naux: int = 0):
        self.N = K
        self.Nt = K + naux
        self.K = K
        self.nb = K * (K + 1) // 2

    def const_q(self, num: int, den: int, total: bool = False):
        (c,), e = affine._round_list([num * D], den)
        return affine.QF(c, [0] * (self.Nt if total else self.N), [0] * self.nb, ceil_div(e, den))

    def combo(self, c: int, terms: list, r: int = 0):
        nums = [0] * self.N
        for s, f, g in terms:
            nums[s] += f * g
        a, e = affine._round_list(nums, D)
        affine.OPS[0] += len(terms) + 2
        return affine.QF(c, a, [0] * self.nb, r + ceil_div(e, D))

    add = staticmethod(affine.q_add)
    sub = staticmethod(affine.q_sub)
    neg = staticmethod(affine.q_neg)
    add_const = staticmethod(affine.q_add_const)
    scale = staticmethod(affine.q_scale)

    def mul(self, A, B):
        return affine.q_mul(A, B, self.K)

    def sqr(self, A):
        return affine.q_mul(A, A, self.K)

    def lift(self, A, k=None):
        return affine.q_lift(A, self.Nt, k)

    def una(self, f, A):
        """Unary function f lifted to A (spec §3.9; gen/net/unary.py)."""
        from . import unary
        return unary.qform_una(self.K, f, A)

    def lo(self, A):
        return affine.q_bounds(A, self.K)[0]

    def hi(self, A):
        return affine.q_bounds(A, self.K)[1]

    def zero(self, total: bool = False):
        return affine.QF(0, [0] * (self.Nt if total else self.N), [0] * self.nb, 0)


# ------------------------------------------------------------------ circuit evaluation

def _ratio_div(a: tuple, b: tuple) -> tuple:
    return (a[0] * b[1], a[1] * b[0])


def device_constants(net, rg):
    """Per MOS: (σ, W/L, λ) with ratios as (num, den) ints; λ = λ0/L for a constant λ0, None for
    a ranged one (spec §5.4)."""
    out = {}
    for e in net.mos:
        lam0 = rg.process[e.pol]["lambda0"]
        lam = _ratio_div(lam0, e.l) if lam0 is not None else None
        out[e.name] = (1 if e.pol == "n" else -1, e.wl, lam)
    return out


Q_OVER_K = Fraction(16021766340, 1380649)     # q/k_B in K/V, exact from the SI definitions


def diode_constants(net, rg):
    """Per diode, in deck order (spec §17.1): (element, xn, c, ceg, lnA, lnIs) with xn = XTI/N,
    c = q/(N·k_B), ceg = c·EG/T0, lnA = ln(area) at 1/D (nearest), all as Fractions, and lnIs
    a Fraction (constant) or the external parameter's name (ranged)."""
    from .ranges import ln_at_d, lnis_name
    t0 = Fraction(*rg.t0)
    out = []
    for e in net.diodes:
        dm = rg.diodes[e.model]
        n, xti, eg = Fraction(*dm.n), Fraction(*dm.xti), Fraction(*dm.eg)
        c = Q_OVER_K / n
        lnis = Fraction(*dm.lnis) if dm.lnis is not None else lnis_name(e.model)
        out.append((e, xti / n, c, c * eg / t0, ln_at_d(Fraction(*e.value), "near"), lnis))
    return out


def diode_branches(ar, net, rg, X, P, Tm, dev, want):
    """The diodes as branches a → b (spec §17.3, §17.4), in deck order: [(a, b, form)] with the
    lifted current (want 'F'; aux symbol N + nM + j) or the lifted conductance ∂I/∂V ('J'; aux
    symbol N + 3·nM + j); the shape of the ranged conductances' branches. Records φ and T in
    `dev` for the guards (§17.5)."""
    aux = ar.Nt > ar.N
    nM = len(net.mos)
    t0n, t0d = rg.t0
    out = []
    for j, (e, xn, c, ceg, lnA, lnis) in enumerate(diode_constants(net, rg)):
        a, b = e.terminals
        tau = ar.scale(P["T"], t0d, t0n)                           # T/T0
        lt = ar.una(("ln", 0), tau)
        rt = ar.una(("recip", 0), P["T"])
        psi = ar.add(ar.scale(lt, xn.numerator, xn.denominator),
                     ar.scale(ar.mul(Tm, rt), ceg.numerator, ceg.denominator))
        S = P[lnis] if isinstance(lnis, str) else ar.const_q(lnis.numerator, lnis.denominator)
        psi = ar.add(ar.add(psi, S), ar.const_q(lnA.numerator, lnA.denominator))
        phi = ar.add(psi, ar.scale(ar.mul(ar.sub(X[a], X[b]), rt), c.numerator, c.denominator))
        dev[e.name] = {"phi": phi, "T": P["T"]}
        if want == "F":
            I = ar.sub(ar.una(("exp",), phi), ar.una(("exp",), psi))
            out.append((a, b, ar.lift(I, ar.N + nM + j if aux else None)))
        else:
            g = ar.scale(ar.mul(ar.una(("exp",), phi), rt), c.numerator, c.denominator)
            out.append((a, b, ar.lift(g, ar.N + 3 * nM + j if aux else None)))
    return out


def pform(ar, P, e):
    """Form of a parameter expression (spec §16.2): const -> const_q, var -> its parameter
    form, add/sub/mul in order, the left operand first."""
    k = e[0]
    if k == "const":
        q = e[1]
        return ar.const_q(q.numerator, q.denominator)
    if k == "var":
        return P[e[1]]
    a = pform(ar, P, e[1])
    b = pform(ar, P, e[2])
    return ar.add(a, b) if k == "add" else ar.sub(a, b) if k == "sub" else ar.mul(a, b)


def is_zero_literal(e):
    return e is None or (e[0] == "const" and e[1] == 0)


BETA_MAX = Fraction(1, 2)     # betaOffOk: every δβ interval over the root box inside [−1/2, 1/2]
# device models with a proven `Net.DevModel.Slot0Gain` (slot 0 is a pure gain factor):
# `Net.level1tModel_slot0Gain`, `level1lin_slot0Gain`, `level1bd_slot0Gain`
SLOT0_GAIN = ("level1t", "level1lin", "level1bd")


def beta_off_ok(rg) -> str:
    """'' when every gain factor δβ ([devices.<MOS>] dbeta) has its exact interval over the
    root box inside [−BETA_MAX, BETA_MAX] (Lean `betaOffOk`), else the reason."""
    def rng(nm):
        lo, hi = rg.param_range(nm)
        return Fraction(*lo), Fraction(*hi)
    for (dev, k), e in sorted(getattr(rg, "dev_off", {}).items()):
        if k != "dbeta" or is_zero_literal(e):
            continue
        if getattr(rg, "device_model", "level1t") not in SLOT0_GAIN:
            return (f"{dev}: a gain factor dbeta needs a device model with a proven "
                    f"Slot0Gain ({', '.join(SLOT0_GAIN)}), not {rg.device_model}")
        lo, hi = pexpr.interval(e, rng)
        if lo < -BETA_MAX or hi > BETA_MAX:
            return (f"{dev}: gain factor dbeta in [{float(lo):g}, {float(hi):g}] leaves "
                    f"|dbeta| <= {BETA_MAX}")
    return ""


def gain_x_vals(net, rg) -> str:
    """'' when the gain check with offsets (spec §16.9, Lean `checkCoverGainX`) takes the netlist
    and ranges: no diode, no ranged resistor (vt0 and gain-factor offsets allowed), and a
    transfer gain's source read by no offset expression (`gainOffOk`); else the reason."""
    if net.diodes:
        return "diodes (spec §17) are in the DC check only, not in the gain check"
    if getattr(rg, "elem_g", None):
        return "ranged resistors (spec §16.4) are not in the gain check with offsets"
    g = rg.gain
    if g.kind != "loop":
        for (dev, k), e in sorted(getattr(rg, "dev_off", {}).items()):
            if g.src in pexpr.names(e):
                return (f"gain: the transfer source {g.src} occurs in the offset {dev}.{k} "
                        "(gainOffOk)")
    return ""


def plain_vals(net, rg):
    """'' when the netlist and ranges use no ranged element value, no vt0 offset and no diode
    (spec §16.6, §17.6: every check other than the DC one requires this), else the reason."""
    if net.diodes:
        return "diodes (spec §17) are in the DC check only, not in this check"
    if getattr(rg, "elem_g", None) or any(not is_zero_literal(e)
                                         for e in getattr(rg, "dev_off", {}).values()):
        return ("ranged element values, vt0 offsets or gain factors (spec §16) are in the DC "
                "check only, not in this check")
    return ""


def resx_branches(ar, net, rg, X, P, want):
    """The ranged resistors as extra branches (spec §16.4), in deck order (Lean `branchesF` /
    `branchesJ` over `Netlist.resx`): [(a, b, form)] with form the current
    lift(mul(sub(Xa, Xb), pform(g))) for want 'F', the conductance lift(pform(g)) for 'J'."""
    out = []
    for e in net.elements:
        ge = getattr(rg, "elem_g", {}).get(e.name) if e.kind == "R" else None
        if ge is None:
            continue
        a, b = e.terminals[0], e.terminals[1]
        Gf = pform(ar, P, ge)
        form = ar.lift(ar.mul(ar.sub(X[a], X[b]), Gf)) if want == "F" else ar.lift(Gf)
        out.append((a, b, form))
    return out


def stamp_branches(ar, idx, F, jadd, branches, want):
    """Stamps of extra branches (spec §16.4; Lean `branchStampsF` / `branchStampsJ`): 'F': +i at
    a, -i at b; 'J': gd at [a][a], -gd at [a][b], gd at [b][b], -gd at [b][a] (unknown nodes
    only, in that order)."""
    for a, b, form in branches:
        ia, ib = idx.get(a), idx.get(b)
        if want == "F":
            if ia is not None:
                F[ia] = ar.add(F[ia], form)
            if ib is not None:
                F[ib] = ar.sub(F[ib], form)
        else:
            mg = ar.neg(form)
            jadd(ia, ia, form); jadd(ia, ib, mg); jadd(ib, ib, form); jadd(ib, ia, mg)


def circuit_forms(ar, net, rg, X: dict, P: dict, TH, regions: dict, want: str):
    """Evaluate the circuit on affine forms.

    X: node name -> form (unknown and fixed nodes, '0' included); P: parameter name -> form;
    TH: theta form; want: 'F' (currents; residual pass) or 'J' (partials; tube pass).
    If ar.Nt > ar.N, device remainders become their own symbols (spec §5.4): in the F pass
    symbol N + j for the current of the j-th MOS, in the J pass N + 3j, N + 3j + 1,
    N + 3j + 2 for its gm, gds, gsb.
    Returns (F list | None, J dict (i, k) -> form | None, dev dict name -> forms).
    Evaluation order is normative (spec §5)."""
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    n = len(net.nodes)
    aux = ar.Nt > ar.N
    F = [ar.zero(True) for _ in range(n)] if want == "F" else None
    J = {} if want == "J" else None
    t0 = from_ratio_dn(*rg.t0)
    if t0 * rg.t0[1] != rg.t0[0] * D:
        raise ValueError("ref_c must be exact at D")
    Tm = ar.add_const(P["T"], -t0)                        # T − T0
    dev = {}
    consts = device_constants(net, rg)
    dm = devmodels.get(rg.device_model)                 # the device law (devmodels/)

    def jadd(i, k, form):
        if i is None or k is None:
            return
        J[(i, k)] = ar.add(J[(i, k)], form) if (i, k) in J else form

    offs = getattr(rg, "dev_off", {})
    for j, e in enumerate(net.mos):
        sg, wl, lam = consts[e.name]
        d_, g_, s_, b_ = e.terminals
        pol = e.pol
        mu, vt0, eta = P[f"{pol}.mucox"], P[f"{pol}.vt0"], P[f"{pol}.eta"]
        off = offs.get((e.name, "dvt0"))
        if not is_zero_literal(off):                         # vt0 offset (spec §16.3)
            vt0 = ar.add(vt0, pform(ar, P, off))
        offb = offs.get((e.name, "dbeta"))
        if not is_zero_literal(offb):                        # gain factor µCox·(1 + δβ)
            mu = ar.mul(mu, ar.add_const(pform(ar, P, offb), D))
        kap = rg.process[pol]["kappa"]
        if sg > 0:
            vgs, vds, vsb = ar.sub(X[g_], X[s_]), ar.sub(X[d_], X[s_]), ar.sub(X[s_], X[b_])
        else:
            vgs, vds, vsb = ar.sub(X[s_], X[g_]), ar.sub(X[s_], X[d_]), ar.sub(X[b_], X[s_])
        mp = [(lambda q: q if q[0] == "q" else ("f", P[q[1]]))(rg.model_param(pol, i))
              for i in range(len(dm.PARAMS))]                      # spec §5.4 model parameters
        # the model's first region form (Level1T: d = vgs − vt; in general the form its guards
        # and specs read, e.g. vdsat)
        d = dm.int_overdrive(ar, vgs, vsb, vt0, eta, Tm, kap, vds=vds, mp=mp)
        tag = regions[e.name]
        rec = {"vgs": vgs, "vds": vds, "vsb": vsb, "d": d, "dm": dm, "P": P}
        dev[e.name] = rec
        if tag == "cutoff":
            continue
        if lam is not None:                                  # constant λ0: λ = λ0/L exact
            lamf = lambda A: ar.scale(A, lam[0], lam[1])
        else:                                                # ranged λ0 (spec §5.4)
            LAM = ar.scale(P[rg.lambda_name(pol)], e.l[1], e.l[0])   # λ0/L as a form
            lamf = lambda A: ar.mul(A, LAM)
        out = dm.int_block(ar, tag, want, dict(name=e.name, mu=mu, eta=eta, TH=TH, Tm=Tm, d=d, vds=vds,
                                               wl=wl, lam=lam, lamf=lamf, mp=mp, vgs=vgs,
                                               vsb=vsb, vt0=vt0, kap=kap, P=P))
        if want == "F":
            I = out
            rec["I"] = I
            I = ar.lift(I, ar.N + j if aux else None)
            sI = I if sg > 0 else ar.neg(I)
            if d_ in idx:
                F[idx[d_]] = ar.add(F[idx[d_]], sI)
            if s_ in idx:
                F[idx[s_]] = ar.sub(F[idx[s_]], sI)
        else:
            gm, gds, gsb = out
            rec.update(gm=gm, gds=gds, gsb=gsb)
            b0 = ar.N + 3 * j
            gm = ar.lift(gm, b0 if aux else None)
            gds = ar.lift(gds, b0 + 1 if aux else None)
            gsb = ar.lift(gsb, b0 + 2 if aux else None)
            js = ar.sub(gsb, ar.add(gm, gds))                # ∂F_d/∂x_s
            i_d, i_s, i_g = idx.get(d_), idx.get(s_), idx.get(g_)
            for i, sign in ((i_d, 1), (i_s, -1)):
                if i is None:
                    continue
                for k_, form in ((i_g, gm), (i_d, gds), (i_s, js)):
                    if k_ is not None:
                        jadd(i, k_, form if sign > 0 else ar.neg(form))

    for e in net.elements:
        a, b = e.terminals[0], e.terminals[1]
        ia, ib = idx.get(a), idx.get(b)
        ge = getattr(rg, "elem_g", {}).get(e.name) if e.kind == "R" else None
        if ge is not None:                 # ranged resistor: stamped after the elements, below
            continue
        elif e.kind == "R":
            G = e.value
            if want == "F":
                cur = ar.lift(ar.scale(ar.sub(X[a], X[b]), G[0], G[1]))
                if ia is not None:
                    F[ia] = ar.add(F[ia], cur)
                if ib is not None:
                    F[ib] = ar.sub(F[ib], cur)
            else:
                g = ar.const_q(G[0], G[1], True)
                mg = ar.neg(g)
                jadd(ia, ia, g); jadd(ia, ib, mg); jadd(ib, ib, g); jadd(ib, ia, mg)
        elif e.kind == "I" and want == "F":
            cur = ar.lift(P[e.name] if e.name in P else ar.const_q(*e.value))
            if ia is not None:
                F[ia] = ar.add(F[ia], cur)
            if ib is not None:
                F[ib] = ar.sub(F[ib], cur)
    # extra two-terminal branches (spec §16.4), after the elements, in family order: the ranged
    # resistors, then the diodes (spec §17.3-4)
    stamp_branches(ar, idx, F, jadd, resx_branches(ar, net, rg, X, P, want)
                   + diode_branches(ar, net, rg, X, P, Tm, dev, want), want)
    return F, J, dev


def leaf_symbols(net, rg, box):
    """(m, N, p0/rad per parameter, theta (lo, hi, mid, rad))."""
    m = len(rg.param_names)
    n = len(net.nodes)
    pr = [centre(lo, hi) for lo, hi in box]
    jT = rg.param_names.index("T")
    th_lo, th_hi = theta_bounds(box[jT][0], box[jT][1], from_ratio_dn(*rg.t0))
    thm, thr = centre(th_lo, th_hi)
    return m, m + 1 + n, pr, (th_lo, th_hi, thm, thr)


def make_inputs(ar, net, rg, box, c0, S, w, pr, th):
    """Parameter forms, theta form, and node forms (with tube w; w = None for the w = 0 pass)."""
    m = len(rg.param_names)
    P = {}
    for j, name in enumerate(rg.param_names):
        P[name] = ar.combo(pr[j][0], [(j, pr[j][1], D)])
    TH = ar.combo(th[2], [(m, th[3], D)])
    X = {"0": ar.zero()}
    for e in net.elements:
        if e.kind == "V":
            X[e.terminals[0]] = P[e.name] if e.name in P else ar.const_q(*e.value)
    for i, nd in enumerate(net.nodes):
        terms = [(j, S[i][j], pr[j][1]) for j in range(m) if S[i][j] and pr[j][1]]
        if S[i][m] and th[3]:
            terms.append((m, S[i][m], th[3]))
        if w is not None:
            terms.append((m + 1 + i, w[i], D))
        X[nd] = ar.combo(c0[i], terms)
    return P, TH, X


def leaf_inputs(ar, net, rg, box, c0, S, w, pr, th):
    """The input forms of a leaf: make_inputs, or with [solve] the forced problem's (spec
    §12.4)."""
    if rg.solve is not None:
        from . import forced
        return forced.inputs(ar, net, rg, box, c0, S, w, pr, th)
    return make_inputs(ar, net, rg, box, c0, S, w, pr, th)


def dc_jacobian(ar, net, rg, J, dev):
    """The Jacobian the DC stages use: J, or with [solve] J_s (spec §12.5)."""
    if rg.solve is not None:
        from . import forced
        return forced.swapped_J(ar, net, rg, J, dev)
    return J


def unknown_names(net, rg):
    """Names of the unknowns in index order (spec §12: the forced node replaced by the free
    source)."""
    if rg.solve is not None:
        from . import forced
        return forced.unknown_names(net, rg)
    return list(net.nodes)


# ------------------------------------------------------------------ the leaf check

def ratio_str(num: int, den: int) -> str:
    """num/den to three decimals, rounded down (for messages)."""
    r = num * 1000 // den
    return f"{r // 1000}.{r % 1000:03d}"


def _fail(stage, reason, ops, **kw):
    return LeafResult(ok=False, reason=reason, ops=ops, failed=stage, **kw)


def _rat_ok(x) -> bool:
    return (type(x) is tuple and len(x) == 2 and type(x[0]) is int and type(x[1]) is int
            and x[1] > 0)


def claim_names(net, rg=None):
    """(window names, isolation names) of a claim: the unknown nodes; with [solve] (spec
    §12.6) windows for every node (node o's is the forced swing) and radii for the forced
    unknowns (index o: the free source)."""
    if rg is not None and rg.solve is not None:
        return list(net.nodes), unknown_names(net, rg)
    return list(net.nodes), list(net.nodes)


def claim_structure(net, claim: Claim, rg=None) -> str:
    """'' if the claim is well formed (spec §4.3 item 8, §12.6), else the reason."""
    wn, iname = claim_names(net, rg)
    if type(claim.windows) is not dict or set(claim.windows) != set(wn):
        return "claim: windows must name exactly the unknown nodes"
    if type(claim.isolation) is not dict or set(claim.isolation) != set(iname):
        return "claim: isolation radii must name exactly the unknown nodes"
    for nd in wn:
        win = claim.windows[nd]
        if type(win) is not tuple or len(win) != 2 or not all(_rat_ok(v) for v in win):
            return f"claim: {nd}: window must be two rationals (num, den > 0)"
        (a, b), (c, e) = win
        if a * e > c * b:
            return f"claim: {nd}: window lo > hi"
    for nd in iname:
        r = claim.isolation[nd]
        if not _rat_ok(r):
            return f"claim: {nd}: radius must be a rational (num, den > 0)"
        if r[0] < 0:
            return f"claim: {nd}: isolation radius must be >= 0"
    return ""


def spec_signs(net, claim: Claim, rg) -> str:
    """'' if the spec values mean what the theorem says (spec §7, spec signs; the first
    conjuncts of every theorem-stating Lean cover: `NetCheck.specSignsOk`, then
    `0 < G.min` for a gain check), else the reason. Only with a claim (Lean always has one)."""
    if rg.margin[0] < 0:
        return "spec-signs: margin < 0"
    if rg.d_min[0] <= 0:
        return "spec-signs: d_min <= 0"
    if any(r[0] <= 0 for r in claim.isolation.values()):
        return "spec-signs: an isolation radius <= 0"
    mos = [e.name for e in net.mos]
    if mos and all(m in rg.triode_by_design for m in mos):
        return "spec-signs: every MOS is in triode_by_design"
    if rg.gain is not None and rg.gain.min[0] <= 0:
        return "spec-signs: gain min <= 0"
    return ""


def rat_str(x) -> str:
    """Exact decimal for a power-of-ten denominator, else 12 decimals rounded toward 0."""
    num, den = x
    sign, num = ("-" if num < 0 else ""), abs(num)
    k, d = 0, den
    while d % 10 == 0:
        d //= 10
        k += 1
    if d != 1:
        num, k = num * 10**12 // den, 12
    if k == 0:
        return f"{sign}{num}"
    return f"{sign}{num // 10**k}.{num % 10**k:0{k}d}"


def region_guards(ar, net, dev, regions):
    """The region guards of spec §6.3 in check order: (device, tag, guard name, form) for each
    MOS in netlist order, from the device model (`int_guards`; Level1T: sat: d, vds − d;
    triode: d, d − vds, vds; cutoff: −d, vds). Every form must have lo(form) > 0. A device's
    guard forms are all built before its first guard is yielded, and the next device's only
    after its last (this fixes the ops of a failing leaf, spec §6.10)."""
    for e in net.mos:
        rec, tag = dev[e.name], regions[e.name]
        guards = (rec["dm"].int_guards_rec(ar, tag, rec, e.name) if hasattr(rec["dm"], "int_guards_rec")
                  else rec["dm"].int_guards(ar, tag, rec["d"], rec["vds"]))
        for gname, gform in guards:
            yield e.name, tag, gname, gform
    for e in net.diodes:                       # spec §17.5: the tube in the smooth domains
        rec = dev[e.name]
        guards = (("128 - phi > 0", ar.add_const(ar.neg(rec["phi"]), 128 * D)),
                  ("T - 1 > 0", ar.add_const(rec["T"], -D)))
        for gname, gform in guards:
            yield e.name, "diode", gname, gform


def leaf_structure(net, rg, leaf: Leaf, st: Settings, claim: Claim = None, eta: bool = True):
    """Spec §4.3 structure checks in order, including the θ certificate (item 6).
    Returns (reason, None) on failure, else ("", (N, pr, th))."""
    n, m = len(net.nodes), len(rg.param_names)
    ints = lambda xs: all(type(x) is int for x in xs)
    if (len(leaf.box) != m or not all(len(b) == 2 and ints(b) and b[0] <= b[1] for b in leaf.box)
            or len(leaf.c0) != n or not ints(leaf.c0) or len(leaf.w) != n or not ints(leaf.w)
            or len(leaf.S) != n or any(len(r) != m + 1 or not ints(r) for r in leaf.S)
            or len(leaf.C) != n or any(len(r) != n or not ints(r) for r in leaf.C)):
        return "leaf data has the wrong shape or non-integer entries", None
    if any(x <= 0 for x in leaf.w):
        return "tube half-widths must be positive", None
    for e in net.mos:
        if leaf.regions.get(e.name) not in REGIONS:
            return f"{e.name}: missing or unknown region tag", None
    extra = sorted(set(leaf.regions) - {e.name for e in net.mos})
    if extra:
        return f"region tags for names that are not MOS devices: {', '.join(extra)}", None
    for j, name in enumerate(rg.param_names):          # item 4 (eta=False: the v3 box passes, no etaOk)
        if eta and name.endswith(".eta") and leaf.box[j][0] < 0:
            return f"{name}: body-effect coefficient must be >= 0", None
    if (type(st.rule) is not str or st.rule not in affine.RULES or type(st.aux) is not bool
            or type(st.quad) is not bool):
        return "settings: rule must be plain or tight, aux and quad booleans", None
    try:
        _, N, pr, th = leaf_symbols(net, rg, leaf.box)
    except ValueError as e:
        return f"theta certificate: {e}", None
    # netlist facts the Lean semantics relies on (spec §4.3 item 7)
    names = [e.name for e in net.mos]
    if len(set(names)) != len(names):
        return "MOS names must be pairwise distinct", None
    fixed_nodes = {"0"} | {e.terminals[0] for e in net.elements if e.kind == "V"}
    for e in net.mos:
        if not (e.l[1] > 0 and e.l[0] > 0 and e.wl[1] > 0 and e.wl[0] > 0):
            return f"{e.name}: needs l > 0 and W/L > 0", None
        if e.terminals[3] not in fixed_nodes:
            return (f"{e.name}: bulk {e.terminals[3]} must be a fixed node "
                    "(ground or a voltage-source node)"), None
    t0 = from_ratio_dn(*rg.t0)
    if not (rg.t0[1] > 0 and t0 > 0 and t0 * rg.t0[1] == rg.t0[0] * D):
        return "T0 must be > 0 and exact at D", None
    if leaf.box[rg.param_names.index("T")][0] <= 0:
        return "the leaf's lowest temperature must be > 0 K", None
    # the claim (spec §4.3 item 8)
    if claim is not None:
        why = claim_structure(net, claim, rg)
        if why:
            return why, None
    # ranged element values and vt0 offsets (spec §16.6 item 13; item 14 holds by the loader:
    # every expression names parameters of the ranges file)
    kinds = {e.name: e.kind for e in net.elements}
    for (dev, _k) in getattr(rg, "dev_off", {}):
        if kinds.get(dev) != "M":
            return f"{dev}: a vt0 offset on an element that is not a MOS", None
    why = beta_off_ok(rg)
    if why:
        return why, None
    for name in getattr(rg, "elem_g", {}):
        if kinds.get(name) != "R":
            return f"{name}: a ranged conductance on an element that is not a resistor", None
    if rg.solve is not None:
        why = plain_vals(net, rg)
        if why:
            return why, None
    if rg.gain is not None:                      # spec §16.9: offsets allowed, nothing else
        why = gain_x_vals(net, rg)
        if why:
            return why, None
    # the output-forced solve (spec §12.2)
    if rg.solve is not None:
        from . import forced
        why = forced.structure(net, rg)
        if why:
            return why, None
    # the gain data and gain spec (spec §9.6, items 9-12)
    if rg.gain is not None or getattr(leaf, "gain", None) is not None:
        from . import gain
        why = gain.data_structure(net, rg, leaf)
        if why:
            return why, None
    return "", (N, pr, th)


def tube_pass(net, rg, leaf: Leaf, st: Settings, N, pr, th):
    """Spec §6.2: (ar, X, J, dev) of the tube pass (forms with w)."""
    ar, _, X, J, dev = tube_pass_p(net, rg, leaf, st, N, pr, th)
    return ar, X, J, dev


def tube_pass_p(net, rg, leaf: Leaf, st: Settings, N, pr, th):
    """tube_pass, also returning the parameter forms P: (ar, P, X, J, dev)."""
    ar = IntAr(N, st.rule, 3 * len(net.mos) + len(net.diodes) if st.aux else 0)
    P, TH, X = leaf_inputs(ar, net, rg, leaf.box, leaf.c0, leaf.S, leaf.w, pr, th)
    _, J, dev = circuit_forms(ar, net, rg, X, P, TH, leaf.regions, "J")
    return ar, P, X, J, dev


def bound_B(ar, J, C, n):
    """Spec §6.4: (B2 at scale D², matrix ops)."""
    ops = 0
    cols = {}
    for (l, k), form in J.items():
        cols.setdefault(l, []).append((k, form))
    DD = D * D
    Nt = ar.Nt
    B2 = []
    for i in range(n):
        Ci = C[i]
        acc_c = [0] * n
        acc_a = [[0] * Nt for _ in range(n)]
        acc_r = [0] * n
        for l in range(n):
            cil = Ci[l]
            if cil == 0 or l not in cols:
                continue
            ac = abs(cil)
            for k, form in cols[l]:
                ops += Nt + 2
                acc_c[k] += cil * form.c
                row = acc_a[k]
                for s_, v in enumerate(form.a):
                    if v:
                        row[s_] += cil * v
                acc_r[k] += ac * form.r
        B2.append([abs((DD if i == k else 0) - acc_c[k]) + sum(abs(v) for v in acc_a[k]) + acc_r[k]
                   for k in range(n)])
        ops += n * (Nt + 2)
    return B2, ops


def residual_rho(net, rg, leaf: Leaf, st: Settings, N, pr, th):
    """Spec §6.5: (rho2 at scale D², matrix ops) from the w = 0 pass."""
    n, nmos = len(net.nodes), len(net.mos) + len(net.diodes)    # aux symbols: MOS, then diodes
    ops = 0
    if st.quad:
        K = len(rg.param_names) + 1
        arF = QIntAr(K, nmos if st.aux else 0)
        diag = set(affine.diag_index(K))
    else:
        arF = IntAr(N, st.rule, nmos if st.aux else 0)
    Nt = arF.Nt
    P0, TH0, X0 = leaf_inputs(arF, net, rg, leaf.box, leaf.c0, leaf.S, None, pr, th)
    F, _, _ = circuit_forms(arF, net, rg, X0, P0, TH0, leaf.regions, "F")
    rho2 = []
    for i in range(n):
        Ci = leaf.C[i]
        c_, a_, r_ = 0, [0] * Nt, 0
        b_ = [0] * arF.nb if st.quad else None
        for l in range(n):
            cil = Ci[l]
            if cil == 0:
                continue
            f = F[l]
            ops += Nt + 2
            c_ += cil * f.c
            for s_, v in enumerate(f.a):
                if v:
                    a_[s_] += cil * v
            if st.quad:
                ops += arF.nb
                for s_, v in enumerate(f.b):
                    if v:
                        b_[s_] += cil * v
            r_ += abs(cil) * f.r
        if st.quad:
            # diagonal terms b_ss·ε_s² with ε_s² ∈ [0, 1] combined with the constant
            pp = sum(v for k, v in enumerate(b_) if k in diag and v > 0)
            pn = sum(v for k, v in enumerate(b_) if k in diag and v < 0)
            off = sum(abs(v) for k, v in enumerate(b_) if k not in diag)
            rho2.append(max(abs(c_ + pp), abs(c_ + pn)) + sum(abs(v) for v in a_) + off + r_)
        else:
            rho2.append(abs(c_) + sum(abs(v) for v in a_) + r_)
    return rho2, ops


def bw3_row(B2, w, i):
    """(B·w)_i at scale D³ (spec §6.6)."""
    return sum(B2[i][k] * w[k] for k in range(len(w)))


def spec_bounds(ar, net, dev):
    """Spec §6.7, lazily per MOS in netlist order: (device, dlo, hlo), the lower bounds of the
    device model's overdrive and headroom forms (`int_spec`; Level1T: d and vds − d) on the
    tube pass."""
    for e in net.mos:
        rec = dev[e.name]
        over, head = rec["dm"].int_spec(ar, rec["d"], rec["vds"])
        yield e.name, ar.lo(over), ar.lo(head)


@_pyref_entry
def check_leaf(net, rg, leaf: Leaf, settings: Settings = None, claim: Claim = None) -> LeafResult:
    st = settings or Settings()
    affine.OPS[0] = 0
    n = len(net.nodes)
    # -- structure (spec §4.3), including the theta certificate
    why, syms = leaf_structure(net, rg, leaf, st, claim)
    if why:
        return _fail("structure", why, 0)
    N, pr, th = syms
    qn, qd = Q
    en, ed = ETA

    # -- 2.-3. tube pass: forms with w, region guards, partials
    ar, P, X, J, dev = tube_pass_p(net, rg, leaf, st, N, pr, th)
    for name, tag, gname, gform in region_guards(ar, net, dev, leaf.regions):
        lo = ar.lo(gform)
        if lo <= 0:
            return _fail("region", f"{name}: region {tag} guard {gname} not verified "
                         f"(lower bound {to_str(lo)} V)", affine.OPS[0],
                         detail={"device": name, "guard": gname, "lo": lo})

    # -- 4. B = bound of |I − C·J| (scale D²); with [solve] J_s (spec §12.5)
    B2, ops = bound_B(ar, dc_jacobian(ar, net, rg, J, dev), leaf.C, n)
    names = unknown_names(net, rg)
    DD = D * D

    # -- 5. residual along the centre (w = 0 pass)
    rho2, ops5 = residual_rho(net, rg, leaf, st, N, pr, th)
    ops += ops5

    # -- 6. contraction and self-map (exact, scale D³)
    w = leaf.w
    for i in range(n):
        bw3 = bw3_row(B2, w, i)
        ops += n
        if bw3 * qd > qn * w[i] * DD:
            return _fail("contraction", f"contraction fails at node {names[i]}: "
                         f"(B·w)_i/w_i = {ratio_str(bw3, w[i] * DD)} > q",
                         affine.OPS[0] + ops, B2=B2, rho2=rho2, detail={"node": i})
        if (rho2[i] * D + bw3) * ed > (ed - en) * w[i] * DD:
            return _fail("self-map", f"self-map fails at node {names[i]}: "
                         f"(rho + B·w)_i/w_i = {ratio_str(rho2[i] * D + bw3, w[i] * DD)} "
                         f"> 1 - eta", affine.OPS[0] + ops, B2=B2, rho2=rho2,
                         detail={"node": i})

    # -- 7. specs on the tube
    margin = from_ratio_up(*rg.margin)
    dmin = from_ratio_up(*rg.d_min)
    headroom, overdrive = {}, {}
    for name, dlo, hlo in spec_bounds(ar, net, dev):
        overdrive[name], headroom[name] = dlo, hlo
        if name in rg.triode_by_design:
            continue
        if dlo < dmin:
            return _fail("spec", f"{name}: overdrive d >= d_min not proven (lower bound "
                         f"{to_str(dlo)} V)", affine.OPS[0] + ops, headroom=headroom,
                         overdrive=overdrive, detail={"device": name, "spec": "d_min"})
        if hlo < margin:
            return _fail("spec", f"{name}: headroom vds - d >= margin not proven (lower "
                         f"bound {to_str(hlo)} V)", affine.OPS[0] + ops, headroom=headroom,
                         overdrive=overdrive, detail={"device": name, "spec": "margin"})
    # -- 7b. the offset (spec §12.6), with [solve]
    offset = None
    if rg.solve is not None:
        from . import forced
        dlt = forced.offset_form(ar, rg, P)
        offset = (ar.lo(dlt), ar.hi(dlt))
        if not forced.offset_ok(offset[0], offset[1], rg.solve.offset_max):
            return _fail("offset", f"offset |{rg.solve.free} - {rg.solve.ref}| <= "
                         f"{rat_str(rg.solve.offset_max)} not proven (forms in "
                         f"[{to_str(offset[0])}, {to_str(offset[1])}])", affine.OPS[0] + ops,
                         headroom=headroom, overdrive=overdrive, detail={"offset": offset})
    # -- 7c. the offset window: |V(node) − source| <= max on the tube forms
    if getattr(rg, "offset", None) is not None:
        from . import forced
        o = rg.offset
        dlt = ar.sub(X[o.a], X[o.b])                   # Lean diffForm: sub of node forms
        offset = (ar.lo(dlt), ar.hi(dlt))
        if not forced.offset_ok(offset[0], offset[1], o.max):
            return _fail("offset", f"offset |V({o.a}) - V({o.b})| <= {rat_str(o.max)} not "
                         f"proven (forms in [{to_str(offset[0])}, {to_str(offset[1])}])",
                         affine.OPS[0] + ops, headroom=headroom, overdrive=overdrive,
                         detail={"offset": offset})
    windows = node_windows(ar, net, X)
    if rg.solve is not None:
        windows[rg.solve.free] = (ar.lo(P[rg.solve.free]), ar.hi(P[rg.solve.free]))
    isolation = {nd: w[i] * en // ed for i, nd in enumerate(names)}
    # -- 8. the claim (spec §6.8): exact comparisons, not counted in ops
    if claim is not None:
        # unknown index i: the window of node i, then the radius of unknown i (with [solve],
        # index o's radius is the free source's, spec §12.6)
        for i, nd in enumerate(net.nodes):
            L, H = windows[nd]
            (a, b), (c, e) = claim.windows[nd]
            if not (a * D <= L * b and H * e <= c * D):
                return _fail("claim", f"{nd}: window [{rat_str((a, b))}, {rat_str((c, e))}] not "
                             f"verified (tube [{to_str(L)}, {to_str(H)}])",
                             affine.OPS[0] + ops, headroom=headroom, overdrive=overdrive,
                             detail={"node": nd, "claim": "window"})
            nd = names[i]
            r, s_ = claim.isolation[nd]
            if not (r * D * ed <= w[i] * en * s_):
                return _fail("claim", f"{nd}: isolation radius {rat_str((r, s_))} exceeds eta·w "
                             f"({to_str(w[i] * en // ed)} V)", affine.OPS[0] + ops,
                             headroom=headroom, overdrive=overdrive,
                             detail={"node": nd, "claim": "isolation"})
    ops_dc = affine.OPS[0] + ops
    # -- 9. the gain stage (spec §9.5), not counted in ops
    gb = None
    if rg.gain is not None:
        from . import gain
        g = gain.gain_stage(net, rg, leaf, ar, J, dev, pr, th)
        if g.failed:
            return _fail(g.failed, g.reason, ops_dc, headroom=headroom, overdrive=overdrive,
                         B2=B2, rho2=rho2, detail=dict(g.detail, gb=g.gb))
        gb = g.gb
    return LeafResult(ok=True, ops=ops_dc, headroom=headroom, overdrive=overdrive,
                      windows=windows, isolation=isolation, B2=B2, rho2=rho2, gain_bound=gb,
                      offset=offset)


def node_windows(ar, net, X):
    """Spec §6.9: (lo(X_i), hi(X_i)) of the tube-pass node forms."""
    return {nd: (ar.lo(X[nd]), ar.hi(X[nd])) for nd in net.nodes}


def leaf_stages(net, rg, leaf: Leaf, settings: Settings = None, verdict=True) -> dict:
    """Every stage quantity of the leaf check, whatever the verdict (for conformance tests
    of other implementations). Computed by the same helpers check_leaf uses; nothing stops
    at a failing comparison. If the structure checks fail: {"structure": reason}. Else:
      theta (lo, hi); guards [(device, tag, guard_name, lo)] for every guard of every MOS;
      B2, rho2 (scale D²); bw3 [(B·w)_i] (scale D³); overdrive, headroom {device: lo};
      windows {node: (lo, hi)}; isolation {node: η·w_i floored}; verdict (failed stage or "";
      with verdict=False not computed: signoff reads only stage values, never the deprecated
      Python checker's verdict)."""
    st = settings or Settings()
    why, syms = leaf_structure(net, rg, leaf, st)
    if why:
        return {"structure": why}
    N, pr, th = syms
    ar, X, J, dev = tube_pass(net, rg, leaf, st, N, pr, th)
    guards = [(name, tag, gname, ar.lo(f)) for name, tag, gname, f in
              region_guards(ar, net, dev, leaf.regions)]
    B2, _ = bound_B(ar, dc_jacobian(ar, net, rg, J, dev), leaf.C, len(net.nodes))
    rho2, _ = residual_rho(net, rg, leaf, st, N, pr, th)
    overdrive, headroom = {}, {}
    for name, dlo, hlo in spec_bounds(ar, net, dev):
        overdrive[name], headroom[name] = dlo, hlo
    en, ed = ETA
    out = {"theta": (th[0], th[1]), "guards": guards, "B2": B2, "rho2": rho2,
           "bw3": [bw3_row(B2, leaf.w, i) for i in range(len(net.nodes))],
           "overdrive": overdrive, "headroom": headroom, "windows": node_windows(ar, net, X),
           "isolation": {nd: leaf.w[i] * en // ed for i, nd in enumerate(net.nodes)}}
    if verdict:
        out["verdict"] = check_leaf(net, rg, leaf, st).failed
    return out


# ------------------------------------------------------------------ the cover check

def iter_leaves(rg, tree, box, path=""):
    """Yield (path, box, leaf) for every leaf, or (path, None, reason) for a bad split."""
    if "leaf" in tree:
        yield path, box, tree["leaf"]
        return
    if "open" in tree:
        yield path, None, "box not covered (search stopped)"
        return
    sp = tree.get("split")
    if not sp or sp.get("param") not in rg.param_names or "lo" not in tree or "hi" not in tree:
        yield path, None, "malformed tree node"
        return
    j = rg.param_names.index(sp["param"])
    at = sp["at"]
    lo, hi = box[j]
    if type(at) is not int or not lo < at < hi:
        yield path, None, f"split of {sp['param']} at {at} is not strictly inside [{lo}, {hi}]"
        return
    b1 = list(box); b1[j] = (lo, at)
    b2 = list(box); b2[j] = (at, hi)
    yield from iter_leaves(rg, tree["lo"], b1, path + "0")
    yield from iter_leaves(rg, tree["hi"], b2, path + "1")


def merge_leaf_result(cr: CoverResult, res: LeafResult):
    cr.leaves += 1
    cr.ops += res.ops
    for nd, (lo, hi) in res.windows.items():
        a, b = cr.windows.get(nd, (lo, hi))
        cr.windows[nd] = (min(a, lo), max(b, hi))
    for nd, r in res.isolation.items():
        cr.isolation[nd] = min(cr.isolation.get(nd, r), r)
    for dv, h in res.headroom.items():
        cr.headroom[dv] = min(cr.headroom.get(dv, h), h)
    for dv, h in res.overdrive.items():
        cr.overdrive[dv] = min(cr.overdrive.get(dv, h), h)
    if res.gain_bound is not None:
        cr.gain_bound = res.gain_bound if cr.gain_bound is None else min(cr.gain_bound,
                                                                         res.gain_bound)
    if res.offset is not None:
        cr.offset = res.offset if cr.offset is None else (min(cr.offset[0], res.offset[0]),
                                                          max(cr.offset[1], res.offset[1]))


@_pyref_entry
def check_cover(net, rg, tree, settings: Settings = None, root=None, base=None) -> CoverResult:
    """Check every leaf of a binary cover tree of the root box (closed boxes sharing faces);
    `part` nodes are read from files relative to `base` (cert.check_cover)."""
    from . import cert
    return cert.check_cover(net, rg, tree, settings, root, base)
