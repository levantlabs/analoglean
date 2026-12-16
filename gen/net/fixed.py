"""Fixed-point numbers for the netlist checker: a value v is the Python int round(v·D).

Only Python ints. Every function states its rounding; see docs/net-checker-spec.md §2.
"""
import math

D = 10**12
HALF = D // 2


def floor_div(a: int, b: int) -> int:
    """floor(a / b) for b > 0."""
    return a // b


def ceil_div(a: int, b: int) -> int:
    """ceil(a / b) for b > 0."""
    return -((-a) // b)


def mul_dn(a: int, b: int) -> int:
    """floor(a·b / D): the fixed-point product rounded toward −∞."""
    return (a * b) // D


def mul_up(a: int, b: int) -> int:
    """ceil(a·b / D): the fixed-point product rounded toward +∞."""
    return -((-(a * b)) // D)


def div_dn(a: int, b: int) -> int:
    """floor(a·D / b): the fixed-point quotient a/b rounded toward −∞ (b ≠ 0)."""
    if b < 0:
        a, b = -a, -b
    return (a * D) // b


def div_up(a: int, b: int) -> int:
    """ceil(a·D / b): the fixed-point quotient a/b rounded toward +∞ (b ≠ 0)."""
    if b < 0:
        a, b = -a, -b
    return -((-(a * D)) // b)


def rnd(num: int, den: int) -> tuple[int, int]:
    """Round num/den to the nearest int, ties toward +∞ (den > 0).

    Returns (q, e) with q = floor((2·num + den) / (2·den)) and e = |num − q·den| ≤ den/2,
    the exact error times den."""
    q = (2 * num + den) // (2 * den)
    return q, abs(num - q * den)


def from_ratio_dn(num: int, den: int) -> int:
    """floor(num·D / den): the rational num/den as a fixed number rounded down (den > 0)."""
    return (num * D) // den


def from_ratio_up(num: int, den: int) -> int:
    """ceil(num·D / den): rounded up (den > 0)."""
    return -((-(num * D)) // den)


def isqrt_up(n: int) -> int:
    """Smallest s ≥ 0 with s·s ≥ n (n ≥ 0)."""
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def to_str(a: int) -> str:
    """Decimal rendering for messages (exact, no float)."""
    sign = "-" if a < 0 else ""
    a = abs(a)
    return f"{sign}{a // D}.{a % D:012d}"
