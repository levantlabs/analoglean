"""Unary functions (spec §3.9, gen/net/unary.py, bit-exact with NetCheck/Unary.lean):
enclosures against high-precision values, the ln certificate, and the lift on forms."""
import random
from fractions import Fraction

import mpmath
import pytest

from net import unary, unary_vectors
from net.affine import AF, QF
from net.fixed import D

mpmath.mp.dps = 90
ROOT = __import__("pathlib").Path(__file__).resolve().parents[3]


def mp(v):
    """mpmath value of an mpf, an int or an exact Fraction."""
    if isinstance(v, Fraction):
        return mpmath.mpf(v.numerator) / v.denominator
    return mpmath.mpf(v) if isinstance(v, int) else v


def exact(f, x):
    """D·f(x/D) with the clamp, high precision (x an int, float or Fraction)."""
    if f[0] == "exp":
        return D * mpmath.e ** min(mp(Fraction(x)) / D, 128)
    if f[0] == "ln":
        return D * mpmath.log(max(mp(Fraction(x)) / D, mpmath.mpf(f[1] + 1) / D))
    return D / max(Fraction(x) / D, Fraction(f[1] + 1, D))         # exact


def exact_der(f, x):
    if f[0] == "exp":
        return D * mpmath.e ** (mpmath.mpf(x) / D)
    v = Fraction(x) / D                                             # exact
    return D / v if f[0] == "ln" else -D / v ** 2


def test_exp_encloses():
    rnd = random.Random(1)
    pts = [rnd.randint(-100 * D, 100 * D) for _ in range(150)] + unary_vectors.EXP_POINTS
    for c in pts:
        lo, hi = unary.exp_d(c)
        e = exact(("exp",), c)
        assert lo <= e <= hi, c
        assert hi - lo <= max(2, int(e * mpmath.mpf(10) ** -20) + 2), (c, hi - lo)


def test_ln_encloses_and_is_certified():
    rnd = random.Random(2)
    pts = [int(10 ** rnd.uniform(0, 30)) + 1 for _ in range(100)] + unary_vectors.LN_POINTS
    for x in pts:
        lo, hi = unary.ln_d(x)
        assert lo <= exact(("ln", 0), x) <= hi, x
        assert unary.ln_certified(x) and hi - lo == 4, x


def test_exp_clamp_bounds_the_cost():
    import time
    t = time.time()
    for c in [10 ** 20, -10 ** 20, 10 ** 40, -10 ** 40]:
        lo, hi = unary.exp_d(c)
        assert lo <= exact(("exp",), c) <= hi
    assert unary.exp_d(-10 ** 40) == (0, 1)
    assert unary.exp_d(10 ** 40) == unary.exp_d(128 * D)
    # a wide form range: the hull mode at the clamp, cheap
    B = unary.form_una(("exp",), AF(0, [10 ** 30], 0))
    assert B.a == [0] and time.time() - t < 1


def test_ln_fallback_is_sound():
    # the fallback 1 − 1/x ≤ ln x ≤ x − 1 (force it by checking the formula itself)
    for x in [1, 10 ** 6, D, 3 * D, 10 ** 15]:
        lo, hi = D - (-((-(D * D)) // x)), x - D
        assert lo <= exact(("ln", 0), x) <= hi


def test_recip_and_derivatives_enclose():
    for f in [("exp",), ("ln", 0), ("ln", 999999), ("recip", 0), ("recip", 999999)]:
        for x in [-5 * D, -1, 0, 1, 1000000, D // 3, D, 5 * D, 10 ** 20]:
            lo, hi = unary.val_d(f, x)
            assert lo <= exact(f, x) <= hi, (f, x)
        for x in [1000000, D // 3, D, 5 * D, 10 ** 15]:
            if f[0] == "exp" and x > 50 * D:
                continue
            lo, hi = unary.der_d(f, x)
            assert lo <= exact_der(f, x) <= hi, (f, x)


def _eval(A, eps):
    """Exact value of an affine form at symbol values (floats taken exactly)."""
    return A.c + sum(a * Fraction(e) for a, e in zip(A.a, eps))


@pytest.mark.parametrize("case", range(11))
def test_form_lift_encloses(case):
    f, A = unary_vectors.forms()[case]
    B = unary.form_una(f, A)
    rnd = random.Random(case)
    for _ in range(100):
        eps = [rnd.choice([-1, 1, rnd.uniform(-1, 1)]) for _ in A.a]
        for e in (-A.r, 0, A.r):
            x = _eval(A, eps) + e
            assert abs(mp(exact(f, x)) - mp(_eval(B, eps))) <= B.r + mpmath.mpf("1e-6"), (f, x)


@pytest.mark.parametrize("case", range(5))
def test_qform_lift_encloses(case):
    K, f, A = unary_vectors.qforms()[case]
    B = unary.qform_una(K, f, A)
    rnd = random.Random(case)

    def ev(Q, eps):
        eps = [Fraction(e) for e in eps]
        tri = [eps[s] * eps[t] for s in range(K) for t in range(s, K)]
        return Q.c + sum(a * e for a, e in zip(Q.a, eps)) + sum(b * p for b, p in zip(Q.b, tri))
    for _ in range(100):
        eps = [rnd.choice([-1, 1, rnd.uniform(-1, 1)]) for _ in range(K)]
        for e in (-A.r, 0, A.r):
            x = ev(A, eps) + e
            assert abs(mp(exact(f, x)) - mp(ev(B, eps))) <= B.r + mpmath.mpf("1e-6"), (f, x)


def test_vectors_file_is_current():
    assert (ROOT / "NetCheckTests" / "Unary.lean").read_text() == unary_vectors.write()


def test_toy_exponential_device_closes():
    """A diode (I = exp((v − 0.7)/0.0259) mA, the saturation current folded into the exponent)
    fed from 1.8 V through 1 kΩ: on a box of half-width h around the float solution, the lifted
    residual and derivative forms give an interval Newton contraction factor
    q = max |1 − J(box)/J(v0)| well below 1, and the residual at the centre is small, so a
    leaf of that width would close. Units: V, mA, kΩ."""
    from net import affine
    import math
    vt, vo = 0.0259, 0.7
    # float solution of (1.8 − v)/1 = exp((v − vo)/vt)
    v = 0.7
    for _ in range(60):
        f = (1.8 - v) - math.exp((v - vo) / vt)
        v -= f / (-1 - math.exp((v - vo) / vt) / vt)
    c0 = round(v * D)
    for h in (10 ** 9, 10 ** 8):                      # 1 mV and 0.1 mV half-widths
        X = affine.AF(c0, [h], 0)
        U = affine.scale(affine.add_const(X, -round(vo * D)), D, round(vt * D))   # (v − vo)/vt
        E = unary.form_una(("exp",), U)                                           # mA
        F = affine.sub(affine.add_const(affine.neg(X), round(1.8 * D)), E)        # residual
        J = affine.add_const(affine.neg(affine.scale(E, D, round(vt * D))), -D)    # dF/dv
        jlo, jhi = affine.lo(J), affine.hi(J)
        jc = J.c
        q = max(abs(1 - jlo / jc), abs(1 - jhi / jc))
        assert q < 0.1 * (h / 10 ** 8) + 0.01, (h, q)
        # centre residual within a few ulps plus the lift's own remainder
        Fc = unary.form_una(("exp",), affine.AF(U.c, [0], 0))
        assert abs((round(1.8 * D) - c0) - Fc.c) <= Fc.r + 10 ** 6, (h, Fc)
