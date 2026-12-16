"""Frequency stage S1 of the DEPRECATED Python integer checker (decides nothing; the Lean checker
executable is the gate, pyref.py): unity-gain frequency (docs/net-checker-spec.md
§13). Integers only, bit-exact with the Lean checker `NetCheck/Freq.lean` (conformance vectors
`NetCheckTests/Freq.lean`).

A leaf of a UGF cover is a gain-cover leaf (spec §9.7: DC data and gain data for the loop break
of [spec.gain]) plus its slice list `0 = ω_0 < ω_1 < … < ω_m` (integers, rad/s). Per slice the
real 2n system [[M, −ωC], [ωC, M]]·[xr; xi] = [r; 0] (M, r the form-1 gain system of §9.3, C the
capacitance matrix in µF, ω one more affine symbol) is enclosed by method A with a preconditioner
the checker computes itself (fixed-point Gauss–Jordan), and |T|² ≥ 1 is checked on the box of
T = σ·(x_o + j·x_{n+o}). T is the return ratio of the break device's gate-voltage-controlled
current gm·v_g (the §9.3 break; the device keeps its −gm·v_s), not Bode's return ratio of its
gm·v_gs: 1 + T = det(J + jωC)/det(J' + jωC).

Public: `cap_matrix`, `structure`, `slices_ok`, `gauss_jordan`, `slice_system`, `slice_check`,
`check_ugf_leaf`, `check_ugf_cover`, `ugf_stages` (conformance hook), the `NC4` text writer and
reader (`to_lean_ugf_text`, `parse_ugf_text`), and the slice JSON (`write_slices`,
`read_slices`).
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import dataclasses
import json
from dataclasses import dataclass, field
from fractions import Fraction

from . import affine, check, devmodels, gain as _gain
from .affine import AF
from .fixed import D, rnd, ceil_div

QN, QD = 9, 10                 # contraction q (as §9.5)
INFL = (65, 64)                # tube iteration inflation (§13.6)
MAXIT = 400                    # tube iteration rounds (§13.6)
PI_HI = (31416, 10000)         # rational upper bound of π (§13.3)
PI_LO = (31415, 10000)         # rational lower bound of π (§13.13, Real.pi_gt_d4)
UMAGIC = "NC4"
PMAGIC = "NC5"                 # §13.11: the NC4 leaf followed by "U" k μ_1 … μ_k


# ---------------------------------------------------------------- inputs (§13.2)

# S2 intrinsic (Meyer) gate capacitance per region tag (spec §13.10): the device model's table
# (`MEYER` of gen/net/devmodels/<model>.py), (centre, radius) multiples of X = cox·W·L for
# (g, s), (g, d), (g, b). The reference model's, for callers without a ranges file:
MEYER = devmodels.level1t.MEYER


def cox_of(rg, pol) -> Fraction:
    return Fraction(*rg.process[pol].get("cox", (0, 1)))


def two_terminal_caps(net, rg, regions=None):
    """[(a, b, c, r)] (F, Fractions: centre c, radius r) in element order: a C card (c, 0); a MOS
    (g, s, cgso·W), (g, d, cgdo·W) and, S2 (§13.10), its intrinsic (g, s), (g, d), (g, b) by
    its region tag in `regions` (name -> 'sat' | 'triode' | 'cutoff'). Without `regions`, or with
    cox = 0, the intrinsic entries are 0 (S1)."""
    out = []
    for e in net.elements:
        if e.kind == "C":
            out.append((e.terminals[0], e.terminals[1], Fraction(*e.value), Fraction(0)))
        elif e.kind == "M":
            d, g, s, bk = e.terminals
            W = Fraction(*e.wl) * Fraction(*e.l)
            pr = rg.process[e.pol]
            out.append((g, s, Fraction(*pr.get("cgso", (0, 1))) * W, Fraction(0)))
            out.append((g, d, Fraction(*pr.get("cgdo", (0, 1))) * W, Fraction(0)))
            X = cox_of(rg, e.pol) * W * Fraction(*e.l)
            tab = (devmodels.get(rg.device_model).MEYER[regions[e.name]]
                   if (regions is not None and X) else ((0, 0),) * 3)
            for other, (cm, rm) in zip((s, d, bk), tab):
                out.append((g, other, cm * X, rm * X))
    return out


def cap_pair(net, rg, regions=None):
    """(Cc, Cr): centre and radius matrices (n × n, exact µF Fractions), spec §13.2, §13.10.
    A capacitor with a = b is skipped (it contributes 0 at every value)."""
    n = len(net.nodes)
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    C = [[Fraction(0)] * n for _ in range(n)]
    R = [[Fraction(0)] * n for _ in range(n)]
    for a, b, c, r in two_terminal_caps(net, rg, regions):
        if a == b:
            continue
        cu, ru = c * 10**6, r * 10**6
        ia, ib = idx.get(a), idx.get(b)
        for i in (ia, ib):
            if i is not None:
                C[i][i] += cu
                R[i][i] += ru
        if ia is not None and ib is not None:
            C[ia][ib] -= cu
            C[ib][ia] -= cu
            R[ia][ib] += ru
            R[ib][ia] += ru
    return C, R


def cap_matrix(net, rg, regions=None):
    """C (n × n, exact µF Fractions), spec §13.2 (the centre with S2 intrinsic caps)."""
    return cap_pair(net, rg, regions)[0]


def structure(net, rg) -> str:
    """'' or the reason: the spec and the capacitances (§13.2)."""
    u = rg.ugf
    if u is None:
        return "no [spec.ugf]"
    g = rg.gain
    if g is None or g.kind != "loop" or g.dev != u.dev or g.inverting:
        return "[spec.ugf] needs [spec.gain] with the same break"
    if u.f[0] <= 0 or u.f[1] <= 0:
        return "min_hz must be positive"
    return cap_fields(net, rg)


def cap_fields(net, rg) -> str:
    """'' or the reason: the overlap and cox fields themselves and every capacitance >= 0."""
    for pol in ("n", "p"):                       # the overlap and cox fields themselves
        for k in ("cgso", "cgdo", "cox"):
            if rg.process[pol].get(k, (0, 1))[0] < 0:
                return f"overlap {pol}.{k} is negative"
    for a, b, c, _ in two_terminal_caps(net, rg):
        if c < 0:
            return "a capacitance is negative"
    return ""


def slices_ok(slices, f) -> str:
    """'' or the reason (§13.3). slices = [ω_1, …, ω_m] (ω_0 = 0 implicit)."""
    if not isinstance(slices, list) or not slices:
        return "no slices"
    prev = 0
    for w in slices:
        if type(w) is not int or w <= prev:
            return "slice endpoints must be integers rising from 0"
        prev = w
    fn, fd = f
    if prev * PI_HI[1] * fd < 2 * PI_HI[0] * fn:
        return "the last slice ends below 2·3.1416·f"
    return ""


# ---------------------------------------------------------------- the slice system (§13.4)

def _lift1(A, Nt):
    return AF(A.c, list(A.a) + [0] * (Nt - len(A.a)), A.r)


def _qc(v: Fraction, Nt):
    q, e = rnd(v.numerator * D, v.denominator)
    return AF(q, [0] * Nt, 1 if e else 0)


def _qw(v: Fraction, slot, Nt):
    q, e = rnd(v.numerator * D, v.denominator)
    a = [0] * Nt
    a[slot] = q
    return AF(0, a, 1 if e else 0)


def slice_system(M, r, C, n, Lt, wa, wb, Cr=None):
    """(A, b, Nt): the 2n forms of §13.4 for the slice [wa, wb] (ints, rad/s); with the radius
    matrix Cr (S2, §13.10) every ωC entry's remainder grows by ceil(wb·Cr·D)."""
    Nt = Lt + 1
    wc, wr = Fraction(wa + wb, 2), Fraction(wb - wa, 2)
    A = {}
    for (i, k), f in M.items():
        g = _lift1(f, Nt)
        A[(i, k)] = g
        A[(n + i, n + k)] = g
    for i in range(n):
        for k in range(n):
            c = C[i][k]
            cr = Cr[i][k] if Cr is not None else 0
            if c or cr:
                W = affine.add(_qc(wc * c, Nt), _qw(wr * c, Lt, Nt))
                if cr:
                    cr = Fraction(cr)
                    W = AF(W.c, W.a, W.r + ceil_div(wb * cr.numerator * D, cr.denominator))
                A[(n + i, k)] = W
                A[(i, n + k)] = affine.neg(W)
    b = [_lift1(f, Nt) for f in r] + [affine.const(0, Nt) for _ in range(n)]
    return A, b, Nt


# ---------------------------------------------------------------- the preconditioner (§13.5)

def gauss_jordan(Ac):
    """Fixed-point inverse (scale D) of the integer matrix Ac (scale D), spec §13.5; None when a
    pivot is 0."""
    m = len(Ac)
    a = [list(row) + [D if i == j else 0 for j in range(m)] for i, row in enumerate(Ac)]
    for j in range(m):
        p = j
        for i in range(j + 1, m):
            if abs(a[i][j]) > abs(a[p][j]):
                p = i
        if a[p][j] == 0:
            return None
        a[j], a[p] = a[p], a[j]
        piv = a[j][j]
        s = 1 if piv > 0 else -1
        a[j] = [rnd(s * x * D, abs(piv))[0] for x in a[j]]
        rj = a[j]
        for i in range(m):
            if i != j and a[i][j]:
                f = a[i][j]
                ri = a[i]
                a[i] = [ri[k] - rnd(f * rj[k], D)[0] for k in range(2 * m)]
    return [row[m:] for row in a]


# ---------------------------------------------------------------- one slice (§13.6)

@dataclass
class SliceResult:
    ok: bool
    failed: str = ""              # '' | freq-singular | freq-w | freq-contraction |
                                  # freq-enclosure | freq-ugf
    K: list = None
    x: list = None                # x̃ (2n, scale D)
    B2: list = None
    R3: list = None
    u: list = None                # the tube (2n, scale D)
    its: int = 0
    t2lo: int = None              # lower bound of |T|² over the box, scale D²


class _Ar:
    def __init__(self, Nt):
        self.Nt = Nt


def tube(B2, R3, m2):
    """(u, rounds) by the monotone iteration of §13.6, or (None, MAXIT)."""
    D2 = D * D
    num, den = QD * INFL[0], QN * INFL[1] * D2
    u = [ceil_div(R3[i] * num, den) + 1 for i in range(m2)]
    for it in range(MAXIT):
        bw = [sum(B2[i][k] * u[k] for k in range(m2)) for i in range(m2)]
        nu = [ceil_div((bw[i] + R3[i]) * num, den) + 1 for i in range(m2)]
        if all(nu[i] <= u[i] for i in range(m2)):
            return u, it
        u = [max(u[i], nu[i]) for i in range(m2)]
    return None, MAXIT


def _dist(c, w):
    lo, hi = c - w, c + w
    return 0 if lo <= 0 <= hi else min(abs(lo), abs(hi))


def slice_check(M, r, sigma, o, C, n, Lt, wa, wb, Cr=None) -> SliceResult:
    A, b, Nt = slice_system(M, r, C, n, Lt, wa, wb, Cr)
    res = enclose(A, b, Nt, 2 * n)
    if res.failed:
        return res
    u, x, D2 = res.u, res.x, D * D
    dr, di = _dist(sigma * x[o], u[o]), _dist(sigma * x[n + o], u[n + o])
    res.t2lo = dr * dr + di * di
    if res.t2lo < D2:
        res.failed = "freq-ugf"
        return res
    res.ok = True
    return res


def enclose(A, b, Nt, m2) -> SliceResult:
    """§13.5–§13.6 on a 2n system (A, b): preconditioner, x̃, B2, R3, the tube u and the row
    comparisons; `failed` is '' when they pass (the verdict is the caller's: UGF or PM)."""
    Ac = [[A[(i, k)].c if (i, k) in A else 0 for k in range(m2)] for i in range(m2)]
    K = gauss_jordan(Ac)
    if K is None:
        return SliceResult(False, "freq-singular")
    x = [rnd(sum(K[i][k] * b[k].c for k in range(m2)), D)[0] for i in range(m2)]
    B2, _ = check.bound_B(_Ar(Nt), A, K, m2)
    R3 = _gain.bound_Rg(A, b, K, x, m2, Nt)
    res = SliceResult(False, "", K, x, B2, R3)
    u, its = tube(B2, R3, m2)
    res.its = its
    if u is None:
        res.failed = "freq-w"
        return res
    res.u = u
    if any(ui < 1 for ui in u):          # explicit (spec §13.6); the iteration always gives it
        res.failed = "freq-w"
        return res
    D2 = D * D
    for i in range(m2):
        bw = sum(B2[i][k] * u[k] for k in range(m2))
        if bw * QD > QN * u[i] * D2:
            res.failed = "freq-contraction"
            return res
        if bw + R3[i] > u[i] * D2:
            res.failed = "freq-enclosure"
            return res
    return res


# ---------------------------------------------------------------- S3: phase margin (§13.11)

MU_SCALE = 10**15            # μ slice ends are integers in units of 1e-15 s (§13.11)


def _mul_mu(F: AF, Nt, mc: Fraction, mr: Fraction) -> AF:
    """μ·F (§13.11, `muMulF`) with μ = mc + mr·ε_μ, ε_μ at symbol Nt − 1: scale(lift1 F, mc)
    (§3 scale), the ε_μ coefficient rnd(mr·F.c) (+1 if inexact), remainder + ⌈mr·(Σ|F.a| + F.r)⌉."""
    P = affine.scale(_lift1(F, Nt), mc.numerator, mc.denominator)
    v, e = rnd(mr.numerator * F.c, mr.denominator)
    a = list(P.a)
    a[Nt - 1] = v
    extra = ceil_div(mr.numerator * (sum(abs(x) for x in F.a) + F.r), mr.denominator)
    return AF(P.c, a, P.r + (1 if e else 0) + extra)


def mu_slice_system(M, r, C, n, Lt, ma, mb, Cr=None):
    """(A, b, Nt): [[C, μM], [−μM, C]]·[xr; xi] = [0; −μ·r] for μ in [ma, mb]·1e-15 s."""
    Nt = Lt + 1
    mc, mr = Fraction(ma + mb, 2 * MU_SCALE), Fraction(mb - ma, 2 * MU_SCALE)
    A = {}
    for i in range(n):
        for k in range(n):
            c = C[i][k]
            cr = Fraction(Cr[i][k]) if Cr is not None else Fraction(0)
            if c or cr:
                W = _qc(Fraction(c), Nt)
                if cr:
                    W = AF(W.c, W.a, W.r + ceil_div(cr.numerator * D, cr.denominator))
                A[(i, k)] = W
                A[(n + i, n + k)] = W
    for (i, k), F in M.items():
        G = _mul_mu(F, Nt, mc, mr)
        A[(i, n + k)] = G
        A[(n + i, k)] = affine.neg(G)
    b = [affine.const(0, Nt) for _ in range(n)] + [affine.neg(_mul_mu(f, Nt, mc, mr))
                                                   for f in r]
    return A, b, Nt


ROT_R = 10**4                # §13.11 rotated verdict: a, b = rnd(R·T̃/g); 0 disables (measurements)


def _imul(F, k):
    """k·F for an integer k: exact (centre and coefficients times k, remainder times |k|)."""
    return AF(k * F.c, [k * v for v in F.a], abs(k) * F.r)


def rot_ab(sigma, o, n, x):
    """(a, b) of the rotated verdict (§13.11): with T̃ = (σ·x̃_o, σ·x̃_{n+o}) and g = max(|T̃r|,
    |T̃i|) > 0, a = rnd(R·T̃r, g).q, b = rnd(R·T̃i, g).q (so max(|a|, |b|) = R); None if g = 0."""
    Tr, Ti = sigma * x[o], sigma * x[n + o]
    g = max(abs(Tr), abs(Ti))
    if g == 0 or not ROT_R:
        return None
    return rnd(ROT_R * Tr, g)[0], rnd(ROT_R * Ti, g)[0]


def rot_rhs(b, n, a, bq):
    """`rotB`: (a − jb)·z for the right-hand side z = b_re + j·b_im, exact (smul)."""
    br, bi = b[:n], b[n:]
    return [affine.add(_imul(br[i], a), _imul(bi[i], bq)) for i in range(n)] + \
           [affine.add(_imul(bi[i], a), _imul(br[i], -bq)) for i in range(n)]


def pm_encl(A, b, Nt, m2, K, B2):
    """`pmEncl`: (x̃, u) of right-hand side b with the given K and B2 (§13.5–13.6), or None."""
    x = [rnd(sum(K[i][k] * b[k].c for k in range(m2)), D)[0] for i in range(m2)]
    R3 = _gain.bound_Rg(A, b, K, x, m2, Nt)
    u, _ = tube(B2, R3, m2)
    if u is None or any(ui < 1 for ui in u):
        return None
    D2 = D * D
    for i in range(m2):
        bw = sum(B2[i][k] * u[k] for k in range(m2))
        if bw * QD > QN * u[i] * D2 or bw + R3[i] > u[i] * D2:
            return None
    return x, u


def rot_box(A, b, Nt, n, sigma, o, res):
    """(a, b, lr, hr, li, hi) of the rotated enclosure of rot_verdict (T''s box, scale D), or
    None when (a, b) is undefined or the rotated tube or a row comparison fails."""
    ab = rot_ab(sigma, o, n, res.x)
    if ab is None:
        return None
    a, bq = ab
    e = pm_encl(A, rot_rhs(b, n, a, bq), Nt, 2 * n, res.K, res.B2)
    if e is None:
        return None
    x, u = e
    yr, yi = sigma * x[o], sigma * x[n + o]
    return a, bq, yr - u[o], yr + u[o], yi - u[n + o], yi + u[n + o]


def rot_verdict(A, b, Nt, n, sigma, o, res, t) -> bool:
    """§13.11 rotated verdict, after the axis verdict failed on the enclosure `res`
    (same A, K, B2): y = (a − jb)·x solves the same matrix with the right-hand side (a − jb)·z,
    z = b_re + j·b_im (b_re = b[:n], b_im = b[n:]): b'_i = a·b_i + b·b_{n+i},
    b'_{n+i} = a·b_{n+i} − b·b_i (exact). x̃' = K·b'.c (rounded as §13.5), R3' (§13.6) with b',
    the tube u' (same iteration and row checks, B2 unchanged). With T' = σ·y_o = (a − jb)·T:
    pass if max(lr², hr²) + max(li², hi²) < (a² + b²)·D² on T''s box, or if all four corners
    (X, Y) of T''s box give (a·X − b·Y, a·Y + b·X) (= (a² + b²)·T) in one sector half-plane."""
    bx = rot_box(A, b, Nt, n, sigma, o, res)
    if bx is None:
        return False
    return rot_ok(*bx, t)


def rot_ok(a, bq, lr, hr, li, hi, t) -> bool:
    """`pmRotOk` on T''s box [lr, hr] × [li, hi] (scale D): the magnitude test against
    (a² + b²)·D², or one sector condition at all four corners rotated back by (a + jb)."""
    if max(lr * lr, hr * hr) + max(li * li, hi * hi) < (a * a + bq * bq) * D * D:
        return True
    tn, td = t
    Tc = [(a * X - bq * Y, a * Y + bq * X) for X in (lr, hr) for Y in (li, hi)]
    return all(X * tn + Y * td > 0 for X, Y in Tc) or all(X * tn - Y * td > 0 for X, Y in Tc)


def pm_verdict(sigma, o, n, x, u, t) -> bool:
    """PMVerdict t on the box of T = σ·x̃ ± u (§13.11), integers: |T|²_hi < 1 or the sector."""
    tn, td = t
    Tr, Ti = sigma * x[o], sigma * x[n + o]
    lr, hr, li, hi = Tr - u[o], Tr + u[o], Ti - u[n + o], Ti + u[n + o]
    if max(lr * lr, hr * hr) + max(li * li, hi * hi) < D * D:
        return True
    return lr * tn + li * td > 0 or lr * tn - hi * td > 0


def below_ok(A, b, Nt, n, sigma, o, res) -> bool:
    """§13.13 "below 1" on an enclosed slice: the magnitude branch of the axis verdict
    (max(lr², hr²) + max(li², hi²) < D²), or, when the rotated enclosure exists, of the rotated
    verdict (< (a² + b²)·D²). Then |T| < 1 at every ω of the slice."""
    Tr, Ti = sigma * res.x[o], sigma * res.x[n + o]
    lr, hr, li, hi = Tr - res.u[o], Tr + res.u[o], Ti - res.u[n + o], Ti + res.u[n + o]
    if max(lr * lr, hr * hr) + max(li * li, hi * hi) < D * D:
        return True
    bx = rot_box(A, b, Nt, n, sigma, o, res)
    if bx is None:
        return False
    a, bq, lr, hr, li, hi = bx
    return max(lr * lr, hr * hr) + max(li * li, hi * hi) < (a * a + bq * bq) * D * D


def in_tail(rg, wb) -> bool:
    """§13.13: the ω slice ending at wb is a tail slice (wb·10000·fhi_d > 2·31415·fhi_n, i.e. its
    upper end above 2·3.1415·fhi); False without [spec.xover]."""
    xo = getattr(rg, "xover", None)
    if xo is None:
        return False
    fn, fd = xo.fhi
    return wb * PI_LO[1] * fd > 2 * PI_LO[0] * fn


def tail_stop(rg):
    """⌊2·3.1415·fhi⌋: the producer's breakpoint (the slice ending there is not a tail slice)."""
    fn, fd = rg.xover.fhi
    return (2 * PI_LO[0] * fn) // (PI_LO[1] * fd)


def pm_slice_check(M, r, sigma, o, C, n, Lt, a, b, kind, t, Cr=None, tail=False) -> SliceResult:
    """One PM slice (§13.11): kind 'omega' ([a, b] rad/s, §13.4) or 'mu' ([a, b]·1e-15 s); with
    `tail` (§13.13) the slice must also pass below 1 (failure `xover-tail`)."""
    sysf = slice_system if kind == "omega" else mu_slice_system
    A, bb, Nt = sysf(M, r, C, n, Lt, a, b, Cr)
    res = enclose(A, bb, Nt, 2 * n)
    if res.failed:
        return res
    if tail and not below_ok(A, bb, Nt, n, sigma, o, res):
        res.failed = "xover-tail"
        return res
    if not pm_verdict(sigma, o, n, res.x, res.u, t) and \
            not rot_verdict(A, bb, Nt, n, sigma, o, res, t):
        res.failed = "pm-verdict"
        return res
    res.ok = True
    return res


def pm_slices_ok(ws, mus) -> str:
    """'' or the reason (§13.11 list checks): both lists rising from 0, non-empty,
    μ_k·ω_m ≥ 1e15."""
    for name, s in (("omega", ws), ("mu", mus)):
        if not isinstance(s, list) or not s:
            return f"no {name} slices"
        prev = 0
        for w in s:
            if type(w) is not int or w <= prev:
                return f"{name} slice endpoints must be integers rising from 0"
            prev = w
    if mus[-1] * ws[-1] < MU_SCALE:
        return "mu_k·omega_m < 1e15 (the mu slices do not reach 1/omega_m)"
    return ""


# ---------------------------------------------------------------- leaf and cover

@dataclass
class UgfLeafResult:
    ok: bool
    failed: str = ""              # check_leaf's stage, freq-slices, or a slice's failure
    reason: str = ""
    slice: int = None             # index of the failing slice
    slices: int = 0


def leaf_system(net, rg, leaf, settings=None):
    """(M, r, σ, o, Lt) of the leaf's form-1 gain system, or a str reason (structure)."""
    st = settings or check.Settings()
    why, syms = check.leaf_structure(net, rg, leaf, st)
    if why:
        return why
    N, pr, th = syms
    ar, X, J, dev = check.tube_pass(net, rg, leaf, st, N, pr, th)
    M, r, sigma, o = _gain.leaf_system(net, rg, leaf, ar, J, dev, pr, th)
    return M, r, sigma, o, ar.Nt


def leaf_caps(net, rg, leaf):
    """(Cc, Cr) of a leaf: S1 caps plus, S2, the intrinsic caps of its region tags (§13.10)."""
    return cap_pair(net, rg, leaf.regions)


@_pyref_entry
def check_ugf_leaf(net, rg, leaf, slices, C=None, settings=None, claim=None) -> UgfLeafResult:
    """§13.6: every stage of §6 and §9.5 (check.check_leaf, with the claim if given, as the
    Lean leaf check with its spec), then the slice list (§13.3) and every slice in order.
    `C`: the leaf's (Cc, Cr) if already computed (else leaf_caps)."""
    why = structure(net, rg)
    if why:
        return UgfLeafResult(False, "structure", why)
    res = check.check_leaf(net, rg, leaf, settings or check.Settings(), claim=claim)
    if not res.ok:
        return UgfLeafResult(False, res.failed, res.reason)
    why = slices_ok(slices, rg.ugf.f)
    if why:
        return UgfLeafResult(False, "freq-slices", why)
    Cc, Cr = leaf_caps(net, rg, leaf) if C is None else C
    M, r, sigma, o, Lt = leaf_system(net, rg, leaf, settings)
    ends = [0] + list(slices)
    for k, (wa, wb) in enumerate(zip(ends, ends[1:])):
        sr = slice_check(M, r, sigma, o, Cc, len(net.nodes), Lt, wa, wb, Cr)
        if not sr.ok:
            return UgfLeafResult(False, sr.failed, f"slice [{wa}, {wb}] rad/s", k, len(slices))
    return UgfLeafResult(True, slices=len(slices))


@_pyref_entry
def check_ugf_cover(net, rg, tree, slices_by_path, base=None, settings=None, claim=None):
    """(ok, leaves, slices, failures): the gain cover's leaves (cert.iter_leaves) each with
    its slice list from `slices_by_path` (leaf path -> [ω_1, …])."""
    from . import cert
    ok, nl, ns, fails = True, 0, 0, []
    why = check.spec_signs(net, claim, rg) if claim is not None else ""
    if why:
        return False, 0, 0, [("", "spec-signs", why)]
    for path, box, lf in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base):
        if box is None:
            ok = False
            fails.append((path, "cover", lf))
            continue
        leaf = dataclasses.replace(lf, box=box)
        res = check_ugf_leaf(net, rg, leaf, slices_by_path.get(path), None, settings, claim)
        nl += 1
        ns += res.slices
        if not res.ok:
            ok = False
            fails.append((path, res.failed, res.reason))
    return ok, nl, ns, fails


def ugf_stages(net, rg, leaf, wa, wb, settings=None) -> dict:
    """Conformance hook: every quantity of one slice whatever its verdict: K, x̃, B2, R3, u,
    t2lo, rounds, verdict."""
    sysd = leaf_system(net, rg, leaf, settings)
    if isinstance(sysd, str):
        return {"structure": sysd}
    M, r, sigma, o, Lt = sysd
    Cc, Cr = leaf_caps(net, rg, leaf)
    sr = slice_check(M, r, sigma, o, Cc, len(net.nodes), Lt, wa, wb, Cr)
    return {"K": sr.K, "x": sr.x, "B2": sr.B2, "R3": sr.R3, "u": sr.u, "t2lo": sr.t2lo,
            "rounds": sr.its, "verdict": sr.failed}


# ---------------------------------------------------------------- slices JSON and NC4 text

def write_slices(path, slices_by_path):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        json.dump({"format": "ugf-slices-1",
                   "slices": {p: [str(w) for w in s] for p, s in sorted(slices_by_path.items())}},
                  f, indent=1, sort_keys=True)
        f.write("\n")


def read_slices(path):
    with open(path, encoding="utf-8") as f:
        doc = json.load(f)
    if not isinstance(doc, dict) or doc.get("format") != "ugf-slices-1":
        raise ValueError("not a slice file (format ugf-slices-1)")
    out = {}
    for p, s in doc["slices"].items():
        if not isinstance(s, list) or not all(isinstance(x, str) and x.isdigit() for x in s):
            raise ValueError(f"{p}: slices must be decimal strings")
        out[p] = [int(x) for x in s]
    return out


def to_lean_ugf_text(tree, slices_by_path, net, rg, base=None) -> str:
    """`NC4` (§13.8): the `NC2` leaf of each leaf followed by "W k ω_1 … ω_k"."""
    from . import vectors
    t = vectors.gain_plain(tree, net, rg, base)
    out = [UMAGIC, str(len(net.nodes)), str(len(rg.param_names)), str(len(net.mos))]

    def walk(t, path):
        if t[0] == "split":
            out.extend(["S", str(t[1]), str(t[2])])
            walk(t[3], path + "0")
            walk(t[4], path + "1")
            return
        _, c0, S, Cl, w, regions, Cg, xg, wg = t
        out.append("L")
        for part in (c0, *S, *Cl, w, regions, *Cg, xg, wg):
            out.extend(str(x) for x in part)
        s = slices_by_path[path]
        out.extend(["W", str(len(s))] + [str(x) for x in s])

    walk(t, "")
    return " ".join(out)


def parse_ugf_text(s: str):
    """(plain gain tree as vectors.parse_gain_text returns it, slices by leaf path) of an `NC4`
    text, or None if malformed."""
    from . import vectors
    toks = [t for t in "".join(" " if ch in vectors.WHITESPACE else ch for ch in s).split(" ")
            if t]                                # space, tab, LF, CR only (as parse_gain_text)
    if len(toks) < 4 or toks[0] != UMAGIC:
        return None
    dims = [vectors._dec(x, nat=True) for x in toks[1:4]]
    if None in dims:
        return None
    n, m, nmos = dims
    leaf_len = n + n * (m + 1) + n * n + n + nmos + n * n + 2 * n
    out, slices, pos = [], {}, [4]

    def walk(path):
        if pos[0] >= len(toks):
            return False
        t = toks[pos[0]]
        if t == "S":
            out.extend(toks[pos[0]:pos[0] + 3])
            pos[0] += 3
            return walk(path + "0") and walk(path + "1")
        if t != "L" or pos[0] + 1 + leaf_len + 2 > len(toks):
            return False
        out.extend(toks[pos[0]:pos[0] + 1 + leaf_len])
        pos[0] += 1 + leaf_len
        k = vectors._dec(toks[pos[0] + 1], nat=True)   # numbers as §8.1 (no sign, no 0-prefix)
        if toks[pos[0]] != "W" or k is None:
            return False
        ws = [vectors._dec(w, nat=True) for w in toks[pos[0] + 2:pos[0] + 2 + k]]
        if len(ws) != k or None in ws:
            return False
        slices[path] = ws
        pos[0] += 2 + k
        return True

    if not walk("") or pos[0] != len(toks):
        return None
    t = vectors.parse_gain_text(" ".join([vectors.GMAGIC] + toks[1:4] + out))
    return None if t is None else (t, slices)


# ---------------------------------------------------------------- S3 leaf and cover

def pm_structure(net, rg) -> str:
    """'' or the reason (§13.11): [spec.pm] with a form-1, non-inverting [spec.gain] at the same
    break, t > 0, gain min ≥ 1; with [spec.ugf] also §13.2's structure; the capacitance fields."""
    pm = rg.pm
    if pm is None:
        return "no [spec.pm]"
    g = rg.gain
    if g is None or g.kind != "loop" or g.dev != pm.dev or g.inverting:
        return "[spec.pm] needs [spec.gain] with the same break"
    if pm.t[0] <= 0 or pm.t[1] <= 0:
        return "t must be positive"
    if g.min[0] < g.min[1]:                  # pmStructureOk2: G.min.den ≤ G.min.num (min ≥ 1)
        return "[spec.gain] min must be at least 1 with [spec.pm]"
    xo = getattr(rg, "xover", None)
    if xo is not None:                      # §13.13: pmxStructureOk
        from . import degrees
        if rg.ugf is None or xo.dev != pm.dev:
            return "[spec.xover] needs [spec.ugf] and [spec.pm] with the same break"
        if Fraction(*xo.fhi) < Fraction(*rg.ugf.f):
            return "[spec.xover] max_hz must be at least [spec.ugf] min_hz"
        if not degrees.deg_ok(Fraction(*pm.t), Fraction(*xo.deg),
                              [Fraction(*u) for u in xo.us]):
            return "degOk fails (spec §13.13)"
    if rg.ugf is not None:
        return structure(net, rg)
    return cap_fields(net, rg)


def _in_ugf_prefix(rg, wa) -> bool:
    """The ω slice starting at wa gets the UGF test (§13.11: the prefix of slices starting below
    2·3.1416·f); False without [spec.ugf]."""
    if rg.ugf is None:
        return False
    fn, fd = rg.ugf.f
    return wa * PI_HI[1] * fd < 2 * PI_HI[0] * fn


def pm_omega_slice(M, r, sigma, o, C, n, Lt, wa, wb, t, ugf_test, Cr=None,
                   tail=False) -> SliceResult:
    """One ω slice of the PM check: §13.5–13.6, then the UGF test if `ugf_test`, then below 1 if
    `tail` (§13.13), then the PM verdict (one enclosure for all)."""
    A, b, Nt = slice_system(M, r, C, n, Lt, wa, wb, Cr)
    res = enclose(A, b, Nt, 2 * n)
    if res.failed:
        return res
    if ugf_test:
        dr = _dist(sigma * res.x[o], res.u[o])
        di = _dist(sigma * res.x[n + o], res.u[n + o])
        res.t2lo = dr * dr + di * di
        if res.t2lo < D * D:
            res.failed = "freq-ugf"
            return res
    if tail and not below_ok(A, b, Nt, n, sigma, o, res):
        res.failed = "xover-tail"
        return res
    if not pm_verdict(sigma, o, n, res.x, res.u, t) and \
            not rot_verdict(A, b, Nt, n, sigma, o, res, t):
        res.failed = "pm-verdict"
        return res
    res.ok = True
    return res


@_pyref_entry
def check_pm_leaf(net, rg, leaf, ws, mus, settings=None, claim=None) -> UgfLeafResult:
    """§13.11: every stage of §6 and §9.5 (check.check_leaf with the claim), the list checks
    (and §13.3's with [spec.ugf]), every ω slice (UGF test on the prefix, PM verdict) and every
    μ slice (PM verdict)."""
    why = pm_structure(net, rg)
    if why:
        return UgfLeafResult(False, "structure", why)
    res = check.check_leaf(net, rg, leaf, settings or check.Settings(), claim=claim)
    if not res.ok:
        return UgfLeafResult(False, res.failed, res.reason)
    why = pm_slices_ok(ws, mus)
    if not why and rg.ugf is not None:
        why = slices_ok(ws, rg.ugf.f)
    if why:
        return UgfLeafResult(False, "pm-slices", why)
    Cc, Cr = leaf_caps(net, rg, leaf)
    M, r, sigma, o, Lt = leaf_system(net, rg, leaf, settings)
    n, t = len(net.nodes), rg.pm.t
    ends = [0] + list(ws)
    for k, (wa, wb) in enumerate(zip(ends, ends[1:])):
        sr = pm_omega_slice(M, r, sigma, o, Cc, n, Lt, wa, wb, t, _in_ugf_prefix(rg, wa), Cr,
                            in_tail(rg, wb))
        if not sr.ok:
            return UgfLeafResult(False, sr.failed, f"omega slice [{wa}, {wb}] rad/s", k,
                                 len(ws) + len(mus))
    ends = [0] + list(mus)
    for k, (ma, mb) in enumerate(zip(ends, ends[1:])):
        sr = pm_slice_check(M, r, sigma, o, Cc, n, Lt, ma, mb, "mu", t, Cr,
                            getattr(rg, "xover", None) is not None)
        if not sr.ok:
            return UgfLeafResult(False, sr.failed, f"mu slice [{ma}, {mb}]·1e-15 s", len(ws) + k,
                                 len(ws) + len(mus))
    return UgfLeafResult(True, slices=len(ws) + len(mus))


@_pyref_entry
def check_pm_cover(net, rg, tree, slices_by_path, base=None, settings=None, claim=None):
    """(ok, leaves, slices, failures): the gain cover's leaves each with its (ω, μ) lists."""
    from . import cert
    ok, nl, ns, fails = True, 0, 0, []
    why = check.spec_signs(net, claim, rg) if claim is not None else ""
    if why:
        return False, 0, 0, [("", "spec-signs", why)]
    for path, box, lf in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base):
        if box is None:
            ok = False
            fails.append((path, "cover", lf))
            continue
        leaf = dataclasses.replace(lf, box=box)
        ws, mus = slices_by_path.get(path, (None, None))
        res = check_pm_leaf(net, rg, leaf, ws, mus, settings, claim)
        nl += 1
        ns += res.slices
        if not res.ok:
            ok = False
            fails.append((path, res.failed, res.reason))
    return ok, nl, ns, fails


def to_lean_pm_text(tree, slices_by_path, net, rg, base=None) -> str:
    """`NC5` (§13.11): the `NC4` leaf of each leaf ("W" k ω…) followed by "U" k μ_1 … μ_k."""
    from . import vectors
    t = vectors.gain_plain(tree, net, rg, base)
    out = [PMAGIC, str(len(net.nodes)), str(len(rg.param_names)), str(len(net.mos))]

    def walk(t, path):
        if t[0] == "split":
            out.extend(["S", str(t[1]), str(t[2])])
            walk(t[3], path + "0")
            walk(t[4], path + "1")
            return
        _, c0, S, Cl, w, regions, Cg, xg, wg = t
        out.append("L")
        for part in (c0, *S, *Cl, w, regions, *Cg, xg, wg):
            out.extend(str(x) for x in part)
        ws, mus = slices_by_path[path]
        out.extend(["W", str(len(ws))] + [str(x) for x in ws])
        out.extend(["U", str(len(mus))] + [str(x) for x in mus])

    walk(t, "")
    return " ".join(out)


def parse_pm_text(s: str):
    """(plain gain tree, (ω, μ) lists by leaf path) of an `NC5` text, or None if malformed."""
    from . import vectors
    toks = [t for t in "".join(" " if ch in vectors.WHITESPACE else ch for ch in s).split(" ")
            if t]
    if len(toks) < 4 or toks[0] != PMAGIC:
        return None
    dims = [vectors._dec(x, nat=True) for x in toks[1:4]]
    if None in dims:
        return None
    n, m, nmos = dims
    leaf_len = n + n * (m + 1) + n * n + n + nmos + n * n + 2 * n
    out, slices, pos = [], {}, [4]

    def nums(tag):
        if pos[0] + 2 > len(toks) or toks[pos[0]] != tag:
            return None
        k = vectors._dec(toks[pos[0] + 1], nat=True)
        if k is None:
            return None
        xs = [vectors._dec(w, nat=True) for w in toks[pos[0] + 2:pos[0] + 2 + k]]
        if len(xs) != k or None in xs:
            return None
        pos[0] += 2 + k
        return xs

    def walk(path):
        if pos[0] >= len(toks):
            return False
        t = toks[pos[0]]
        if t == "S":
            out.extend(toks[pos[0]:pos[0] + 3])
            pos[0] += 3
            return walk(path + "0") and walk(path + "1")
        if t != "L" or pos[0] + 1 + leaf_len > len(toks):
            return False
        out.extend(toks[pos[0]:pos[0] + 1 + leaf_len])
        pos[0] += 1 + leaf_len
        ws = nums("W")
        if ws is None:
            return False
        mus = nums("U")
        if mus is None:
            return False
        slices[path] = (ws, mus)
        return True

    if not walk("") or pos[0] != len(toks):
        return None
    t = vectors.parse_gain_text(" ".join([vectors.GMAGIC] + toks[1:4] + out))
    return None if t is None else (t, slices)
