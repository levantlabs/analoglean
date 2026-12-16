"""Affine forms over fixed-point ints: a0 + Σ a_s·ε_s ± r, every ε_s ∈ [−1, 1], r ≥ 0.

All numbers are ints at scale D (fixed.D). Every operation computes its exact result at
scale D² (or 2·D², or den) and rounds once, adding the exact rounding error to r. The rules
are written out in docs/net-checker-spec.md §3; this file must stay identical to them.
Only Python ints.
"""
from .fixed import D

OPS = [0]                 # elementary integer operations, see spec §3.7
RULES = ("plain", "tight")


class AF:
    __slots__ = ("c", "a", "r")

    def __init__(self, c: int, a: list, r: int = 0):
        self.c = c
        self.a = a
        self.r = r

    def __repr__(self):
        return f"AF({self.c}, {self.a}, {self.r})"


def const(c: int, N: int) -> AF:
    return AF(c, [0] * N, 0)


def lo(A: AF) -> int:
    """Lower bound c − Σ|a_s| − r (exact)."""
    OPS[0] += len(A.a) + 2
    return A.c - sum(abs(x) for x in A.a) - A.r


def hi(A: AF) -> int:
    """Upper bound c + Σ|a_s| + r (exact)."""
    OPS[0] += len(A.a) + 2
    return A.c + sum(abs(x) for x in A.a) + A.r


def add(A: AF, B: AF) -> AF:
    OPS[0] += len(A.a) + 2
    return AF(A.c + B.c, [x + y for x, y in zip(A.a, B.a)], A.r + B.r)


def sub(A: AF, B: AF) -> AF:
    OPS[0] += len(A.a) + 2
    return AF(A.c - B.c, [x - y for x, y in zip(A.a, B.a)], A.r + B.r)


def neg(A: AF) -> AF:
    OPS[0] += len(A.a) + 2
    return AF(-A.c, [-x for x in A.a], A.r)


def add_const(A: AF, k: int) -> AF:
    OPS[0] += 1
    return AF(A.c + k, list(A.a), A.r)


def _round_list(nums, den):
    """Round each num/den to nearest (fixed.rnd); return (values, Σ exact errors·den)."""
    out, err = [], 0
    h2 = 2 * den
    for x in nums:
        if x == 0:
            out.append(0)
            continue
        q = (2 * x + den) // h2
        out.append(q)
        err += abs(x - q * den)
    return out, err


def scale(A: AF, num: int, den: int) -> AF:
    """A·(num/den), den > 0. Exact products c·num, a_s·num rounded to nearest after /den;
    r' = ceil((|num|·r + Σ errors) / den)."""
    OPS[0] += len(A.a) + 2
    (c,), e0 = _round_list([A.c * num], den)
    a, e1 = _round_list([x * num for x in A.a], den)
    r = -((-(abs(num) * A.r + e0 + e1)) // den)
    return AF(c, a, r)


def mul(A: AF, B: AF, rule: str = "plain") -> AF:
    """Product. 'plain': nonlinear part bounded by rad(A)·rad(B) with rad = Σ|a_s| + r.
    'tight': the squares ε_s² ∈ [0, 1] are kept apart (centre shifted by Σ a_s·b_s/2)."""
    a0, b0, aa, bb, ra, rb = A.c, B.c, A.a, B.a, A.r, B.r
    N = len(aa)
    sa = sum(abs(x) for x in aa)
    sb = sum(abs(x) for x in bb)
    cross = [a0 * y + b0 * x for x, y in zip(aa, bb)]
    if rule == "plain":
        OPS[0] += 2 * N + 4
        rem = abs(a0) * rb + abs(b0) * ra + (sa + ra) * (sb + rb)
        (c,), e0 = _round_list([a0 * b0], D)
        a, e1 = _round_list(cross, D)
        r = -((-(rem + e0 + e1)) // D)
        return AF(c, a, r)
    if rule == "tight":
        OPS[0] += 3 * N + 6
        t = [x * y for x, y in zip(aa, bb)]
        P = sum(v for v in t if v > 0)
        Nn = sum(v for v in t if v < 0)
        st = P - Nn
        rem2 = 2 * (abs(a0) * rb + abs(b0) * ra + sa * sb - st + sa * rb + sb * ra + ra * rb) + st
        (c,), e0 = _round_list([2 * a0 * b0 + P + Nn], 2 * D)
        a, e1 = _round_list(cross, D)
        r = -((-(rem2 + e0 + 2 * e1)) // (2 * D))
        return AF(c, a, r)
    raise ValueError(f"unknown product rule {rule!r}")


def sqr(A: AF, rule: str = "plain") -> AF:
    """A². 'plain': mul(A, A, 'plain'). 'tight': with L = Σ a_s·ε_s and e the remainder value,
    A² = a0² + 2·a0·L + 2·a0·e + (L + e)², and (L + e)² ∈ [0, R²] with R = Σ|a_s| + r, so
    centre a0² + R²/2, coefficients 2·a0·a_s, remainder 2·|a0|·r + R²/2 (exact at scale 2·D²)."""
    if rule != "tight":
        return mul(A, A, rule)
    a0, aa, ra = A.c, A.a, A.r
    OPS[0] += len(aa) + 4
    R = sum(abs(x) for x in aa) + ra
    (c,), e0 = _round_list([2 * a0 * a0 + R * R], 2 * D)
    a, e1 = _round_list([2 * a0 * x for x in aa], D)
    r = -((-(4 * abs(a0) * ra + R * R + e0 + 2 * e1)) // (2 * D))
    return AF(c, a, r)


def lift(A: AF, Nt: int, k: int = None) -> AF:
    """A as a form over Nt ≥ len(A.a) symbols. If k is given, the remainder becomes the
    coefficient of symbol k (exact: the remainder's value e ∈ [−r, r] is r·ε_k)."""
    a = A.a + [0] * (Nt - len(A.a))
    OPS[0] += 1
    if k is None:
        return AF(A.c, a, A.r)
    a[k] = A.r
    return AF(A.c, a, 0)


# ------------------------------------------------------------------ quadratic forms
#
# QF(c, a, b, r) = c + Σ_s a[s]·ε_s + Σ_{s ≤ t < K} b[(s,t)]·ε_s·ε_t ± r, all ε ∈ [−1, 1].
# The linear part a may be longer than K (symbols ≥ K enter only linearly, e.g. the device
# remainder symbols of the residual pass); the quadratic part b has K·(K+1)/2 entries in the
# order (0,0), (0,1), ..., (0,K−1), (1,1), ..., (K−1,K−1). Rules: docs/net-checker-spec.md §3.8.


class QF:
    __slots__ = ("c", "a", "b", "r")

    def __init__(self, c: int, a: list, b: list, r: int = 0):
        self.c = c
        self.a = a
        self.b = b
        self.r = r

    def __repr__(self):
        return f"QF({self.c}, {self.a}, {self.b}, {self.r})"


def pairs(K: int) -> list:
    """(s, t) for s ≤ t < K in the order of QF.b."""
    return [(s, t) for s in range(K) for t in range(s, K)]


def diag_index(K: int) -> list:
    """Positions of (s, s) in QF.b."""
    out, k = [], 0
    for s in range(K):
        out.append(k)
        k += K - s
    return out


def q_from_af(A: AF, nb: int) -> QF:
    return QF(A.c, list(A.a), [0] * nb, A.r)


def q_bounds(Q: QF, K: int) -> tuple:
    """(lo, hi): with P+ = Σ max(b_ss, 0), P− = Σ min(b_ss, 0) over the diagonal (ε² ∈ [0, 1]),
    S = Σ|a| + Σ_{s<t}|b_st| + r: lo = c + P− − S, hi = c + P+ + S. Exact."""
    OPS[0] += len(Q.a) + len(Q.b) + 2
    di = set(diag_index(K))
    pp = sum(v for k, v in enumerate(Q.b) if k in di and v > 0)
    pn = sum(v for k, v in enumerate(Q.b) if k in di and v < 0)
    S = sum(abs(x) for x in Q.a) + sum(abs(v) for k, v in enumerate(Q.b) if k not in di) + Q.r
    return Q.c + pn - S, Q.c + pp + S


def q_add(A: QF, B: QF) -> QF:
    OPS[0] += len(A.a) + len(A.b) + 2
    return QF(A.c + B.c, [x + y for x, y in zip(A.a, B.a)], [x + y for x, y in zip(A.b, B.b)],
              A.r + B.r)


def q_sub(A: QF, B: QF) -> QF:
    OPS[0] += len(A.a) + len(A.b) + 2
    return QF(A.c - B.c, [x - y for x, y in zip(A.a, B.a)], [x - y for x, y in zip(A.b, B.b)],
              A.r + B.r)


def q_neg(A: QF) -> QF:
    OPS[0] += len(A.a) + len(A.b) + 2
    return QF(-A.c, [-x for x in A.a], [-x for x in A.b], A.r)


def q_add_const(A: QF, k: int) -> QF:
    OPS[0] += 1
    return QF(A.c + k, list(A.a), list(A.b), A.r)


def q_scale(A: QF, num: int, den: int) -> QF:
    """A·(num/den), den > 0: every coefficient rounded to nearest after the exact product;
    r' = ceil((|num|·r + Σ errors) / den)."""
    OPS[0] += len(A.a) + len(A.b) + 2
    (c,), e0 = _round_list([A.c * num], den)
    a, e1 = _round_list([x * num for x in A.a], den)
    b, e2 = _round_list([x * num for x in A.b], den)
    r = -((-(abs(num) * A.r + e0 + e1 + e2)) // den)
    return QF(c, a, b, r)


def q_mul(A: QF, B: QF, K: int) -> QF:
    """Product, exact up to degree 2 (at scale D², rounded once per coefficient):
    c = cA·cB; a_s = cA·aB_s + cB·aA_s; b_st = cA·bB_st + cB·bA_st + aA_s·aB_t + aA_t·aB_s
    (s < t), b_ss = cA·bB_ss + cB·bA_ss + aA_s·aB_s (the products aA·aB use the first K linear
    coefficients; both operands must have no linear symbol ≥ K). Degree 3 and 4 and the
    remainders: rem = SaA·SbB + SbA·SaB + SbA·SbB + MA·rB + MB·rA + rA·rB with Sa = Σ|a|,
    Sb = Σ|b|, M = |c| + Sa + Sb."""
    if any(A.a[K:]) or any(B.a[K:]):
        raise ValueError("q_mul: operands have linear-only symbols")
    nb = len(A.b)
    OPS[0] += K * K + 2 * len(A.a) + 2 * nb + 8
    cA, cB, aA, aB, bA, bB, rA, rB = A.c, B.c, A.a, B.a, A.b, B.b, A.r, B.r
    lin = [cA * y + cB * x for x, y in zip(aA, aB)]
    quad = [cA * y + cB * x for x, y in zip(bA, bB)]
    k = 0
    for s in range(K):
        xs, ys = aA[s], aB[s]
        quad[k] += xs * ys
        k += 1
        if xs or ys:
            for t in range(s + 1, K):
                quad[k] += xs * aB[t] + aA[t] * ys
                k += 1
        else:
            k += K - s - 1
    SaA = sum(abs(x) for x in aA); SaB = sum(abs(x) for x in aB)
    SbA = sum(abs(x) for x in bA); SbB = sum(abs(x) for x in bB)
    MA = abs(cA) + SaA + SbA
    MB = abs(cB) + SaB + SbB
    rem = SaA * SbB + SbA * SaB + SbA * SbB + MA * rB + MB * rA + rA * rB
    (c,), e0 = _round_list([cA * cB], D)
    a, e1 = _round_list(lin, D)
    b, e2 = _round_list(quad, D)
    r = -((-(rem + e0 + e1 + e2)) // D)
    return QF(c, a, b, r)


def q_lift(A: QF, Lt: int, k: int = None) -> QF:
    """Pad the linear part to length Lt; if k is given, the remainder becomes the linear
    coefficient of symbol k (as lift)."""
    a = A.a + [0] * (Lt - len(A.a))
    OPS[0] += 1
    if k is None:
        return QF(A.c, a, list(A.b), A.r)
    a[k] = A.r
    return QF(A.c, a, list(A.b), 0)
