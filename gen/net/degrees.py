"""Phase margin in degrees (spec §13.13): the rational check `degOk t θ us` that proves
θ·π/180 ≤ arctan t in Lean, and the untrusted witnesses for it.

`deg_ok` is the reference (exact `Fraction`s, bit-exact with the Lean `NetCheck.degOk`): with
x_0 = t, for each witness u_i: 0 ≤ u_i < 1 and 2·u_i ≤ x_{i−1}·(1 − u_i²) (so
2·arctan u_i ≤ arctan x_{i−1}), x_i = u_i; finally θ·3141593 ≤ 180·10⁶·2^k·P(x_k) with
P(x) = x − x³/3 + x⁵/5 − x⁷/7 ≤ arctan x (x ≥ 0) and π < 3.141593.
"""
from fractions import Fraction

PI_HI6 = Fraction(3141593, 10**6)     # Real.pi_lt_d6
HALVINGS = 3
WIT_DEN = 10**12


def series(x: Fraction) -> Fraction:
    """P(x) = x − x³/3 + x⁵/5 − x⁷/7 (a lower bound of arctan x for x ≥ 0)."""
    x2 = x * x
    return x * (1 - x2 * (Fraction(1, 3) - x2 * (Fraction(1, 5) - x2 / 7)))


def deg_ok(t: Fraction, theta: Fraction, us) -> bool:
    """`degOk t θ us` (spec §13.13): θ > 0, the halving conditions, the final comparison."""
    t, theta = Fraction(t), Fraction(theta)
    if theta <= 0:
        return False
    x = t
    for u in us:
        u = Fraction(u)
        if not (0 <= u < 1) or 2 * u > x * (1 - u * u):
            return False
        x = u
    return x >= 0 and theta * PI_HI6 <= 180 * 2 ** len(us) * series(x)


def deg_witness(t: Fraction, k: int = HALVINGS):
    """Witnesses u_1 … u_k (denominator 10¹²) for t: u_i a little below tan(arctan(x_{i−1})/2)
    in 50-digit arithmetic; untrusted (deg_ok decides). Each u_i is checked against the exact
    halving condition and lowered by 10⁻¹² until it holds."""
    import mpmath
    out, x = [], Fraction(t)
    with mpmath.workdps(50):
        for _ in range(k):
            h = mpmath.tan(mpmath.atan(mpmath.mpf(x.numerator) / x.denominator) / 2)
            n = int(mpmath.floor(h * WIT_DEN)) - 1
            u = Fraction(max(n, 0), WIT_DEN)
            while u > 0 and 2 * u > x * (1 - u * u):
                u -= Fraction(1, WIT_DEN)
            out.append(u)
            x = u
    return out


def xover_t(theta: Fraction, t0: Fraction, step=Fraction(1, 10**4), tries=60):
    """(t, us): the first t = t0 + (2^j − 1)·step (j = 0, 1, …) whose witnesses pass deg_ok, or
    None. Near 90° one step of 10⁻⁴ moves arctan t by about 10⁻⁴/t², hence the doubling."""
    for j in range(tries):
        t = Fraction(t0) + (2 ** j - 1) * step
        us = deg_witness(t)
        if deg_ok(t, theta, us):
            return t, us
    return None
