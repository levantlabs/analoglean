"""Unary functions on fixed-point numbers and forms (spec §3.9), bit-exact with
NetCheck/Unary.lean: the same integers at every step.

`exp` is clamped at 128 (meaning exp(min(x, 128)); below −128 the enclosure is (0, 1) at D), so
no evaluation needs numbers of unbounded size.

Tags: ("exp",), ("ln", e), ("recip", e); `ln e` and `recip e` clamp their argument at
eps = (e + 1)/D. Meaning (AnalogLean/Net/Sound/Unary.lean): exp(min(x, 128)), log(max(x, eps)),
1/max(x, eps). Scalar enclosures return (lo, hi) with lo <= D·f(x/D) <= hi.
"""
from .fixed import D, ceil_div

Q = D * D
LN2D = 693147180560          # Newton start only (not trusted)
N_TERMS = 24                 # Taylor terms t^j/j!, j = 0..24


def _log2(n: int) -> int:
    """Lean's Nat.log2 (log2 0 = 0)."""
    return n.bit_length() - 1 if n > 0 else 0


def mul_q(a1, a2, b1, b2):
    ps = (a1 * b1, a1 * b2, a2 * b1, a2 * b2)
    return min(ps) // Q, ceil_div(max(ps), Q)


def horner(t1, t2, n, s):
    for i in range(n, 0, -1):
        p = mul_q(t1, t2, s[0], s[1])
        s = (Q + p[0] // i, Q + ceil_div(p[1], i))
    return s


def sq_iter(k, s):
    for _ in range(k):
        l = max(s[0], 0)
        s = (l * l // Q, ceil_div(s[1] * s[1], Q))
    return s


def shift(c: int) -> int:
    return _log2(max(abs(c) // D, 0)) + 2


def exp_q(c: int):
    k = shift(c)
    den = D * 2 ** k
    s = horner((c * Q) // den, ceil_div(c * Q, den), N_TERMS, (Q, Q))
    return sq_iter(k, (s[0] - 1, s[1] + 1))


EXP_CAP = 128 * D


def exp_d(c: int):
    if c < -EXP_CAP:
        return 0, 1
    e = exp_q(min(c, EXP_CAP))
    return e[0] // D, ceil_div(e[1], D)


def newton(x, n, y):
    for _ in range(n):
        e = exp_q(y)
        m = (e[0] + e[1]) // 2
        if m <= 0:
            return y
        y = y + (x * Q) // m - D
    return y


def ln_d(x: int):
    if x <= 0:
        return 0, 0
    y = newton(x, 6, (_log2(x) - 39) * LN2D)
    if exp_q(y - 2)[1] <= x * D <= exp_q(y + 2)[0]:
        return y - 2, y + 2
    return D - ceil_div(D * D, x), x - D


def ln_certified(x: int) -> bool:
    """True when `ln_d` takes the certified path (not the 1 − 1/x, x − 1 fallback)."""
    y = newton(x, 6, (_log2(x) - 39) * LN2D)
    return exp_q(y - 2)[1] <= x * D <= exp_q(y + 2)[0]


def recip_d(x: int):
    return (D * D) // x, ceil_div(D * D, x)


def val_d(f, x: int):
    if f[0] == "exp":
        return exp_d(x)
    if f[0] == "ln":
        return ln_d(max(x, f[1] + 1))
    return recip_d(max(x, f[1] + 1))


def der_d(f, x: int):
    if f[0] == "exp":
        return exp_d(x)
    if f[0] == "ln":
        return recip_d(x)
    return -ceil_div(D ** 3, x * x), -((D ** 3) // (x * x))


def smooth(f, lo: int, hi: int) -> bool:
    return hi <= EXP_CAP if f[0] == "exp" else f[1] + 1 <= lo


def hull(a, b):
    return min(a[0], b[0]), max(a[1], b[1])


def der_of(f, x: int, v):
    """derD(f, x) with v = valD(f, x) reused for exp (exp' = exp)."""
    return v if f[0] == "exp" else der_d(f, x)


def convex(f) -> bool:
    """exp and recip are convex on the smooth domain, ln is concave."""
    return f[0] != "ln"


def plan(f, lo: int, hi: int):
    """(point, slope num, slope den, constant, radius) of the lift on [lo, hi] (spec §3.9.3):
    chord through the end values; band from the gap bound L·(f'(hi) − f'(lo))/4."""
    if lo < hi and smooth(f, lo, hi):
        a, b = val_d(f, lo), val_d(f, hi)
        fa, fb = (a[0] + a[1]) // 2, (b[0] + b[1]) // 2
        m = max(a[1] - fa, b[1] - fb)
        d = hull(der_of(f, lo, a), der_of(f, hi, b))
        L = hi - lo
        g = ceil_div(L * (d[1] - d[0]), 4 * D)
        h = g // 2
        c = fa - h if convex(f) else fa + h
        return lo, fb - fa, L, c, m + (g - h)
    v = hull(val_d(f, lo), val_d(f, hi))
    fm = (v[0] + v[1]) // 2
    return 0, 0, 1, fm, v[1] - fm


def form_una(f, A):
    """Form.una on an affine form `affine.AF`."""
    from . import affine
    pl = plan(f, affine.lo(A), affine.hi(A))
    B = affine.add_const(affine.scale(affine.add_const(A, -pl[0]), pl[1], pl[2]), pl[3])
    return affine.AF(B.c, list(B.a), B.r + pl[4])


def qform_una(K, f, A):
    """QForm.una on a quadratic form `affine.QF` over K product symbols."""
    from . import affine
    lo, hi = affine.q_bounds(A, K)
    pl = plan(f, lo, hi)
    B = affine.q_add_const(affine.q_scale(affine.q_add_const(A, -pl[0]), pl[1], pl[2]), pl[3])
    return affine.QF(B.c, list(B.a), list(B.b), B.r + pl[4])


# ------------------------------------------------------------------ float twin (search only)

def float_val_der(f, x: float):
    """(f(x/D)·D, f'(x/D)) in floats, with the clamps (untrusted, for the search)."""
    import math
    v = x / D
    if f[0] == "exp":
        e = math.exp(min(v, 128.0))
        return D * e, (e if v < 128.0 else 0.0)
    eps = (f[1] + 1) / D
    if v <= eps:
        return D * (math.log(eps) if f[0] == "ln" else 1.0 / eps), 0.0
    return (D * math.log(v), 1.0 / v) if f[0] == "ln" else (D / v, -1.0 / (v * v))


def float_una(f, A):
    """Float twin of Form.una / QForm.una (search only, untrusted), with plan()'s two modes over
    A's range [c − rad, c + rad] (spec §3.9.3):
    - smooth domain (exp: hi ≤ 128; ln, recip: lo ≥ ε): the tangent at c, f(c) + f'(c)·(A − c),
      plus the mean-value bound of its error rad·max(|f'(hi) − f'(c)|, |f'(c) − f'(lo)|) in r
      (f' is monotone there). Without it the search fits tubes to residuals the check does not
      see: with T in a recip lift (spec §17) the band times c·V ≈ 8000 is most of a diode's
      residual;
    - at a clamp (hull mode): the constant midpoint of [f(lo), f(hi)] with radius the half range.
    A point form (rad = 0) is f(c) exactly, with r scaled by |f'(c)|."""
    from . import affine
    val, der = float_val_der(f, A.c)
    isq = isinstance(A, affine.QF)
    rad = sum(abs(a) for a in A.a) + A.r + (sum(abs(b) for b in A.b) if isq else 0.0)
    if rad > 0:
        lo, hi = A.c - rad, A.c + rad
        (vlo, dlo), (vhi, dhi) = float_val_der(f, lo), float_val_der(f, hi)
        if not (hi <= EXP_CAP if f[0] == "exp" else lo >= f[1] + 1):
            mid, half = (vlo + vhi) / 2, abs(vhi - vlo) / 2
            if isq:
                return affine.QF(mid, [0.0] * len(A.a), [0.0] * len(A.b), half)
            return affine.AF(mid, [0.0] * len(A.a), half)
        band = rad * max(abs(dhi - der), abs(der - dlo))
    else:
        band = 0.0
    if isq:
        return affine.QF(val, [der * a for a in A.a], [der * b for b in A.b],
                         abs(der) * A.r + band)
    return affine.AF(val, [der * a for a in A.a], abs(der) * A.r + band)
