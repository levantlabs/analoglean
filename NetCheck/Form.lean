import NetCheck.Fixed

/-!
# Netlist checker: affine forms (spec §3.1–§3.6)

A form `(c, a[0..L−1], r)` with `r ≥ 0` stands for every real number
`c/D + Σ_s (a[s]/D)·ε_s + e/D` with all `ε_s ∈ [−1, 1]` and `|e| ≤ r`
(`docs/net-checker-spec.md` §3; Python reference `gen/net/affine.py`). Each operation is the
exact integer rule of the spec: products are formed exactly at scale `D²` (or `2·D²`, or
`den`), each coefficient is rounded once to nearest (`rnd`), and the exact rounding errors are
summed and rounded up once into the remainder.

Domain of every operation (as in the Python reference, which never calls them otherwise):
operands of a binary operation have the same length (`List.zipWith` stops at the shorter
one, like Python's `zip`); every divisor is positive. The operation count `ops` of §3.7 is a
cost measure of the Python reference and is not computed here.
-/

namespace NetCheck

/-- An affine form: centre `c`, symbol coefficients `a`, remainder radius `r ≥ 0`, all at
scale `D`. -/
structure Form where
  c : Int
  a : List Int
  r : Int
  deriving DecidableEq, Repr, Inhabited

/-- Product rule (spec §3.3, §3.4). The normative check uses `tight`. -/
inductive Rule
  | plain
  | tight
  deriving DecidableEq, Repr, Inhabited

/-- `Σ |x|`. -/
def sumAbs : List Int → Int
  | [] => 0
  | x :: xs => iabs x + sumAbs xs

/-- Sum of the positive entries. -/
def sumPos : List Int → Int
  | [] => 0
  | x :: xs => (if 0 < x then x else 0) + sumPos xs

/-- Sum of the negative entries. -/
def sumNeg : List Int → Int
  | [] => 0
  | x :: xs => (if x < 0 then x else 0) + sumNeg xs

/-- Round every `x / den` to nearest (`rnd`); the rounded values and the sum of the exact
errors (`Σ |x − q·den|`). -/
def roundList (den : Int) : List Int → List Int × Int
  | [] => ([], 0)
  | x :: xs =>
    let qe := rnd x den
    let rest := roundList den xs
    (qe.1 :: rest.1, qe.2 + rest.2)

/-- Multiply every entry by `k`. -/
def mulList (k : Int) (xs : List Int) : List Int := xs.map (k * ·)

namespace Form

/-- The constant `c` over `L` symbols. -/
def const (c : Int) (L : Nat) : Form := ⟨c, List.replicate L 0, 0⟩

/-- Lower bound `c − Σ|a[s]| − r` (exact). -/
def lo (A : Form) : Int := A.c - sumAbs A.a - A.r

/-- Upper bound `c + Σ|a[s]| + r` (exact). -/
def hi (A : Form) : Int := A.c + sumAbs A.a + A.r

/-- `A + B` (exact). -/
def add (A B : Form) : Form := ⟨A.c + B.c, List.zipWith (· + ·) A.a B.a, A.r + B.r⟩

/-- `A − B` (exact). -/
def sub (A B : Form) : Form := ⟨A.c - B.c, List.zipWith (· - ·) A.a B.a, A.r + B.r⟩

/-- `−A` (exact). -/
def neg (A : Form) : Form := ⟨-A.c, A.a.map (- ·), A.r⟩

/-- `A + k` for a fixed-point constant `k` (exact). -/
def addConst (A : Form) (k : Int) : Form := ⟨A.c + k, A.a, A.r⟩

/-- `A·(num/den)`, `den > 0` (spec §3.2): `(c', e0) = rnd(c·num, den)`,
`(a'[s], e_s) = rnd(a[s]·num, den)`, `r' = ⌈(|num|·r + e0 + Σ e_s) / den⌉`. -/
def scale (A : Form) (num den : Int) : Form :=
  let c := rnd (A.c * num) den
  let a := roundList den (mulList num A.a)
  ⟨c.1, a.1, ceilDiv (iabs num * A.r + c.2 + a.2) den⟩

/-- `cA·aB[s] + cB·aA[s]` for every `s`. -/
def cross (A B : Form) : List Int := List.zipWith (fun x y => A.c * y + B.c * x) A.a B.a

/-- Product `A·B` (spec §3.3 `plain`, §3.4 `tight`). -/
def mul (A B : Form) : Rule → Form
  | .plain =>
    let sa := sumAbs A.a
    let sb := sumAbs B.a
    let rem := iabs A.c * B.r + iabs B.c * A.r + (sa + A.r) * (sb + B.r)
    let c := rnd (A.c * B.c) D
    let a := roundList D (cross A B)
    ⟨c.1, a.1, ceilDiv (rem + c.2 + a.2) D⟩
  | .tight =>
    let sa := sumAbs A.a
    let sb := sumAbs B.a
    let t := List.zipWith (· * ·) A.a B.a
    let pp := sumPos t
    let pn := sumNeg t
    let st := pp - pn
    let rem2 := 2 * (iabs A.c * B.r + iabs B.c * A.r + sa * sb - st + sa * B.r + sb * A.r
      + A.r * B.r) + st
    let c := rnd (2 * A.c * B.c + pp + pn) (2 * D)
    let a := roundList D (cross A B)
    ⟨c.1, a.1, ceilDiv (rem2 + c.2 + 2 * a.2) (2 * D)⟩

/-- Square `A²` (spec §3.5): `plain` is `mul A A .plain`; `tight` keeps `(L + e)² ∈ [0, R²]`
with `R = Σ|a[s]| + r`: `(c, e0) = rnd(2·c² + R², 2·D)`, `(a'[s], e_s) = rnd(2·c·a[s], D)`,
`r' = ⌈(4·|c|·r + R² + e0 + 2·Σ e_s) / (2·D)⌉`. -/
def sqr (A : Form) : Rule → Form
  | .plain => mul A A .plain
  | .tight =>
    let R := sumAbs A.a + A.r
    let c := rnd (2 * A.c * A.c + R * R) (2 * D)
    let a := roundList D (mulList (2 * A.c) A.a)
    ⟨c.1, a.1, ceilDiv (4 * iabs A.c * A.r + R * R + c.2 + 2 * a.2) (2 * D)⟩

/-- `lift A Lt k` (spec §3.6): pads `a` with zeros to length `Lt` (no change if `a` is
already that long). With `k = some j`, `j < Lt`, sets `a[j] = r` and `r = 0` (the remainder's
value written as `r·ε_j`; sound when symbol `j` is used by no other quantity). With `j` out of
range (never done by the checker; Python raises) the remainder stays in `r`. -/
def lift (A : Form) (Lt : Nat) (k : Option Nat) : Form :=
  let a := A.a ++ List.replicate (Lt - A.a.length) 0
  match k with
  | none => ⟨A.c, a, A.r⟩
  | some j => if j < a.length then ⟨A.c, a.set j A.r, 0⟩ else ⟨A.c, a, A.r⟩

end Form

end NetCheck
