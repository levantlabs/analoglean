/-!
# Netlist checker: fixed-point numbers (spec §2)

A number `v` is stored as the integer `V` with `v = V / D`, `D = 10^12`
(`docs/net-checker-spec.md` §2; Python reference `gen/net/fixed.py`). Every function here is an
exact integer operation; every divisor named `den`/`b` must be positive (the checker only
calls them so). Lean's `Int` division `/` rounds so that the remainder is non-negative, which
for a positive divisor is the floor, i.e. Python's `//`.
-/

namespace NetCheck

/-- A fixed-point number: the integer `V` standing for `V / D`. -/
abbrev Fx := Int

/-- The fixed denominator `D = 10^12`. -/
def D : Int := 1000000000000

/-- Absolute value. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

/-- `⌊a / b⌋` for `b > 0` (Python `a // b`). -/
def floorDiv (a b : Int) : Int := a / b

/-- `⌈a / b⌉` for `b > 0`: `−((−a) // b)`. -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

/-- Round `num / den` to the nearest integer, ties toward `+∞` (`den > 0`): the quotient
`q = (2·num + den) // (2·den)` and the exact error `e = |num − q·den|` (`0 ≤ e ≤ den/2`). -/
def rnd (num den : Int) : Int × Int :=
  let q := (2 * num + den) / (2 * den)
  (q, iabs (num - q * den))

/-- `⌊n·D / d⌋` (`d > 0`): the rational `n/d` rounded down. -/
def fromRatioDn (n d : Int) : Fx := (n * D) / d

/-- `⌈n·D / d⌉` (`d > 0`): the rational `n/d` rounded up. -/
def fromRatioUp (n d : Int) : Fx := ceilDiv (n * D) d

/-- `⌊a·b / D⌋`: the fixed-point product rounded down. -/
def mulDn (a b : Fx) : Fx := (a * b) / D

/-- `⌈a·b / D⌉`: the fixed-point product rounded up. -/
def mulUp (a b : Fx) : Fx := ceilDiv (a * b) D

/-- `⌊a·D / b⌋` (`b ≠ 0`; signs normalised so that the divisor is positive). -/
def divDn (a b : Fx) : Fx :=
  if b < 0 then ((-a) * D) / (-b) else (a * D) / b

/-- `⌈a·D / b⌉` (`b ≠ 0`; signs normalised so that the divisor is positive). -/
def divUp (a b : Fx) : Fx :=
  if b < 0 then ceilDiv ((-a) * D) (-b) else ceilDiv (a * D) b

/-- Bit-by-bit square root: starting from `s`, try the bits `2^(k-1), …, 2^0` from the top,
keeping each bit whose addition keeps `(s + bit)² ≤ n`. Structural on `k`. -/
def isqrtBits (n : Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s =>
    let t := s + 2 ^ k
    isqrtBits n k (if t * t ≤ n then t else s)

/-- `isqrt n`: the largest `s ≥ 0` with `s² ≤ n`. The root has at most `log2 n / 2 + 1` bits. -/
def isqrt (n : Nat) : Nat := isqrtBits n (Nat.log2 n / 2 + 1) 0

/-- `isqrtUp n`: the smallest `s ≥ 0` with `s² ≥ n`. -/
def isqrtUp (n : Nat) : Nat :=
  let s := isqrt n
  if s * s = n then s else s + 1

end NetCheck
