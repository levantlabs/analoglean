"""Fixed-point rounding, affine-form soundness (exact rationals) and the theta certificate."""
import random
from fractions import Fraction as Q

import pytest

from net import affine, check, fixed
from net.affine import AF

D = fixed.D


def test_fixed_rounding_directions():
    rng = random.Random(3)
    for _ in range(2000):
        a = rng.randint(-10**15, 10**15)
        b = rng.randint(-10**15, 10**15) or 1
        exact = Q(a * b, D)
        assert fixed.mul_dn(a, b) <= exact <= fixed.mul_up(a, b)
        assert fixed.mul_up(a, b) - fixed.mul_dn(a, b) <= 1
        q = Q(a * D, b)
        assert fixed.div_dn(a, b) <= q <= fixed.div_up(a, b)
        assert fixed.div_up(a, b) - fixed.div_dn(a, b) <= 1
    assert fixed.mul_dn(-1, 1) == -1 and fixed.mul_up(-1, 1) == 0
    assert fixed.div_dn(1, 3 * D) == 0 and fixed.div_up(1, 3 * D) == 1


def rand_form(rng, N, scale):
    c = rng.randint(-scale, scale)
    a = [rng.choice([0, rng.randint(-scale // 10, scale // 10)]) for _ in range(N)]
    r = rng.choice([0, rng.randint(0, scale // 100)])
    return AF(c, a, r)


def value(A, eps, e):
    """Exact rational value of the represented quantity for symbol values eps and the
    remainder's own value e in [-1, 1]."""
    return Q(A.c + sum(ai * x for ai, x in zip(A.a, eps)), 1) / D + Q(A.r, D) * e


def inside(A, eps, v):
    centre = Q(A.c + sum(ai * x for ai, x in zip(A.a, eps)), 1) / D
    return abs(v - centre) <= Q(A.r, D)


def rand_point(rng, N):
    def x():
        return rng.choice([Q(-1), Q(1), Q(rng.randint(-1000, 1000), 1000)])
    return [x() for _ in range(N)], x(), x()


@pytest.mark.parametrize("seed", range(4))
def test_affine_operations_are_sound(seed):
    rng = random.Random(seed)
    N = 7
    for _ in range(300):
        scale = rng.choice([10**6, 10**12, 10**15])
        A, B = rand_form(rng, N, scale), rand_form(rng, N, scale)
        eps, ea, eb = rand_point(rng, N)
        va, vb = value(A, eps, ea), value(B, eps, eb)
        assert inside(affine.add(A, B), eps, va + vb)
        assert inside(affine.sub(A, B), eps, va - vb)
        assert inside(affine.neg(A), eps, -va)
        k = rng.randint(-10**13, 10**13)
        assert inside(affine.add_const(A, k), eps, va + Q(k, D))
        num, den = rng.randint(-50, 50), rng.randint(1, 37)
        assert inside(affine.scale(A, num, den), eps, va * Q(num, den))
        for rule in affine.RULES:
            P = affine.mul(A, B, rule)
            assert inside(P, eps, va * vb), rule
            S = affine.mul(A, A, rule)
            assert inside(S, eps, va * va), rule
            S2 = affine.sqr(A, rule)
            assert inside(S2, eps, va * va), rule
        # lift: the remainder becomes symbol N + 1, whose value is ea
        L = affine.lift(A, N + 2, N + 1)
        assert L.r == 0 and inside(L, eps + [Q(0), ea], va)
        assert inside(affine.lift(A, N + 2), eps + [Q(0), Q(0)], va)
        lo, hi = affine.lo(A), affine.hi(A)
        assert Q(lo, D) <= va <= Q(hi, D)


def test_tight_rule_never_wider():
    rng = random.Random(9)
    for _ in range(200):
        A, B = rand_form(rng, 5, 10**12), rand_form(rng, 5, 10**12)
        p, t = affine.mul(A, B, "plain"), affine.mul(A, B, "tight")
        assert affine.hi(t) - affine.lo(t) <= affine.hi(p) - affine.lo(p) + 4


@pytest.mark.parametrize("tlo_c,thi_c", [(-40, 125), (25, 29), (27, 27), (100, 125)])
def test_theta_bounds_enclose_and_are_tight(tlo_c, thi_c):
    t0 = 300150000000000          # 300.15 K at D = 10**12
    tlo = (tlo_c * 10**12) + 273150000000000
    thi = (thi_c * 10**12) + 273150000000000
    lo, hi = check.theta_bounds(tlo, thi, t0)
    th_min = (thi / t0) ** -1.5
    th_max = (tlo / t0) ** -1.5
    assert lo / D <= th_min * (1 + 1e-12) and hi / D >= th_max * (1 - 1e-12)
    assert check.theta_cert_ok(lo, hi, tlo, thi, t0)
    assert not check.theta_cert_ok(lo + 1, hi, tlo, thi, t0)
    assert not check.theta_cert_ok(lo, hi - 1, tlo, thi, t0)


def rand_qf(rng, K, nb, scale, extra=0):
    c = rng.randint(-scale, scale)
    a = [rng.choice([0, rng.randint(-scale // 10, scale // 10)]) for _ in range(K)] + [0] * extra
    b = [rng.choice([0, rng.randint(-scale // 50, scale // 50)]) for _ in range(nb)]
    r = rng.choice([0, rng.randint(0, scale // 100)])
    return affine.QF(c, a, b, r)


def qcentre(A, eps, K):
    v = A.c + sum(x * e for x, e in zip(A.a, eps))
    v += sum(bv * eps[s] * eps[t] for bv, (s, t) in zip(A.b, affine.pairs(K)))
    return Q(v, 1) / D


def qinside(A, eps, K, v):
    return abs(v - qcentre(A, eps, K)) <= Q(A.r, D)


@pytest.mark.parametrize("seed", range(3))
def test_quadratic_forms_are_sound(seed):
    """Every quadratic-form operation contains the exact rational result (spec §3.8)."""
    rng = random.Random(100 + seed)
    K = 4
    nb = K * (K + 1) // 2
    for _ in range(200):
        scale = rng.choice([10**6, 10**12, 10**14])
        A, B = rand_qf(rng, K, nb, scale), rand_qf(rng, K, nb, scale)
        eps = [rng.choice([Q(-1), Q(1), Q(rng.randint(-1000, 1000), 1000)]) for _ in range(K)]
        ea, eb = (rng.choice([Q(-1), Q(1), Q(rng.randint(-100, 100), 100)]) for _ in range(2))
        va = qcentre(A, eps, K) + Q(A.r, D) * ea
        vb = qcentre(B, eps, K) + Q(B.r, D) * eb
        assert qinside(affine.q_add(A, B), eps, K, va + vb)
        assert qinside(affine.q_sub(A, B), eps, K, va - vb)
        assert qinside(affine.q_neg(A), eps, K, -va)
        num, den = rng.randint(-50, 50), rng.randint(1, 37)
        assert qinside(affine.q_scale(A, num, den), eps, K, va * Q(num, den))
        assert qinside(affine.q_mul(A, B, K), eps, K, va * vb)
        assert qinside(affine.q_mul(A, A, K), eps, K, va * va)
        lo, hi = affine.q_bounds(A, K)
        assert Q(lo, D) <= va <= Q(hi, D)
        L = affine.q_lift(A, K + 2, K + 1)
        assert L.r == 0 and qinside(L, eps + [Q(0), ea], K, va)


def test_quadratic_product_keeps_second_order_exact():
    """(x0 + x1·ε)² keeps x1²·ε² as a coefficient (no remainder) — the point of §3.8."""
    K = 2
    A = affine.QF(3 * D, [D // 2, 0], [0, 0, 0], 0)
    P = affine.q_mul(A, A, K)
    assert P.c == 9 * D and P.a == [3 * D, 0] and P.b == [D // 4, 0, 0] and P.r == 0
