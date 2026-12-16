import NetCheck.QForm

/-!
# Netlist checker: unary functions on fixed-point numbers and forms (spec §3.9)

The functions are total (Mathlib meaning in `AnalogLean/Net/Sound/Unary.lean`):
`exp ↦ x ↦ Real.exp (min x 128)`, `ln e ↦ x ↦ Real.log (max x ε)`, `recip e ↦ x ↦ 1 / max x ε`,
with `ε = (e + 1)/D > 0` (fixed point `e + 1`). A finite range of the argument therefore always
has a finite enclosure, and no operation fails; the clamp of `exp` at 128 bounds the cost (an
unclamped `exp` of a wide range would need numbers of unbounded size), and below `−128` the
enclosure is `(0, 1)` at scale `D`.

* Scalar layer (`expQ`, `expD`, `lnD`, `recipD`, `derD`, `valD`): enclosures `(lo, hi)` at an
  integer point, `lo ≤ D·f(x/D) ≤ hi`. `exp`: `k` halvings so that `|t| ≤ 1/2`, Horner over the
  terms `t^j/j!`, `j = 0..24`, at scale `Q = D²` with every step rounded outward, one ulp for
  the Taylor remainder, then `k` outward squarings. `ln`: six Newton steps from a bit-length
  start, certified by `exp` (`expQ (y − 2) ≤ x·D ≤ expQ (y + 2)` at scale `Q`), else the
  always-true bound `1 − 1/x ≤ ln x ≤ x − 1`. `recip`: one floor and one ceiling division.
* Lift (`Form.una`, `QForm.una`): with `[lo, hi]` the form's range, inside the smooth domain
  (`(−∞, 128]` for `exp`, `[ε, ∞)` for `ln`/`recip`) and `lo < hi` the chord rule: the line
  through the end values, shifted towards the curve by half of the gap bound
  `L·(f'(hi) − f'(lo))/4` (`f` convex or concave there, `f'` monotone and enclosed by the hull
  of its enclosures at the ends); otherwise the monotone hull of `f` at the clamped ends, a
  constant with a radius. Python reference: `gen/net/unary.py`, bit-exact.
Structural recursion only.
-/

namespace NetCheck

/-- A unary function of the checker. `ln e` and `recip e` clamp their argument at
`ε = (e + 1)/D`. -/
inductive UFun
  | exp
  | ln (e : Nat)
  | recip (e : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Unary

/-- Internal scale `Q = D²`. -/
def Q : Int := D * D

/-- `D·ln 2` rounded (only a Newton start; not trusted). -/
def ln2D : Int := 693147180560

/-- `min`/`max` of four integers. -/
def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

/-- Interval product of `[a1, a2]·[b1, b2]` at scale `Q`, rounded outward. -/
def mulQ (a1 a2 b1 b2 : Int) : Int × Int :=
  (floorDiv (min4 (a1 * b1) (a1 * b2) (a2 * b1) (a2 * b2)) Q,
   ceilDiv (max4 (a1 * b1) (a1 * b2) (a2 * b1) (a2 * b2)) Q)

/-- Horner over `[t1, t2]` at scale `Q`: from `s`, for `i = n, …, 1`, `s ← 1 + t·s/i`. -/
def horner (t1 t2 : Int) : Nat → Int × Int → Int × Int
  | 0, s => s
  | i + 1, s =>
    let p := mulQ t1 t2 s.1 s.2
    let j : Int := (i + 1 : Nat)
    horner t1 t2 i (Q + floorDiv p.1 j, Q + ceilDiv p.2 j)

/-- `k` outward squarings of a positive interval at scale `Q` (a negative lower end is raised
to 0 first; the value squared is positive). -/
def sqIter : Nat → Int × Int → Int × Int
  | 0, s => s
  | k + 1, s =>
    let l := max s.1 0
    sqIter k (floorDiv (l * l) Q, ceilDiv (s.2 * s.2) Q)

/-- Halvings for `exp(c/D)`: `k = log2 ⌊|c|/D⌋ + 2`, so `|c|/D < 2^(k−1)`. -/
def shift (c : Int) : Nat := Nat.log2 (iabs c / D).toNat + 2

/-- Terms of the Taylor polynomial minus one (`t^j/j!`, `j = 0..24`). -/
def nTerms : Nat := 24

/-- Enclosure of `Q·exp(c/D)`. -/
def expQ (c : Int) : Int × Int :=
  let k := shift c
  let den := D * ((2 ^ k : Nat) : Int)
  let s := horner (floorDiv (c * Q) den) (ceilDiv (c * Q) den) nTerms (Q, Q)
  sqIter k (s.1 - 1, s.2 + 1)

/-- The clamp of `exp`: `128·D`. -/
def expCap : Int := 128 * D

/-- Enclosure of `D·exp(min (c/D) 128)`: `(0, 1)` below `−128`. -/
def expD (c : Int) : Int × Int :=
  if c < -expCap then (0, 1) else
  let e := expQ (min c expCap)
  (floorDiv e.1 D, ceilDiv e.2 D)

/-- Newton for `y ≈ D·ln(x/D)`: `y ← y + ⌊x·Q / m⌋ − D` with `m` the midpoint of `expQ y`
(`n` steps; stops if `m ≤ 0`). -/
def newton (x : Int) : Nat → Int → Int
  | 0, y => y
  | n + 1, y =>
    let e := expQ y
    let m := floorDiv (e.1 + e.2) 2
    if m ≤ 0 then y else newton x n (y + floorDiv (x * Q) m - D)

/-- Enclosure of `D·ln(x/D)` for `x > 0` (for `x ≤ 0`: `(0, 0)`, never used). -/
def lnD (x : Int) : Int × Int :=
  if x ≤ 0 then (0, 0) else
  let y := newton x 6 ((((Nat.log2 x.toNat : Nat) : Int) - 39) * ln2D)
  if (expQ (y - 2)).2 ≤ x * D ∧ x * D ≤ (expQ (y + 2)).1 then (y - 2, y + 2)
  else (D - ceilDiv (D * D) x, x - D)

/-- Enclosure of `D·(D/x)` for `x > 0`. -/
def recipD (x : Int) : Int × Int := (floorDiv (D * D) x, ceilDiv (D * D) x)

/-- Enclosure of `D·f(x/D)` (the clamp applied). -/
def valD : UFun → Int → Int × Int
  | .exp, x => expD x
  | .ln e, x => lnD (max x ((e : Int) + 1))
  | .recip e, x => recipD (max x ((e : Int) + 1))

/-- Enclosure of `D·f'(x/D)` for `x` in the smooth domain (`x ≤ 128·D` for `exp`, `x ≥ ε` for
`ln`/`recip`):
`exp' = exp`, `ln' = 1/x`, `recip' = −1/x²`. -/
def derD : UFun → Int → Int × Int
  | .exp, x => expD x
  | .ln _, x => recipD x
  | .recip _, x => (-ceilDiv (D * D * D) (x * x), -floorDiv (D * D * D) (x * x))

/-- `[lo, hi]` lies in the smooth domain of `f` (`exp`: `hi ≤ 128·D`; `ln`/`recip`: `ε ≤ lo`). -/
def smooth : UFun → Int → Int → Bool
  | .exp, _, hi => decide (hi ≤ expCap)
  | .ln e, lo, _ => decide ((e : Int) + 1 ≤ lo)
  | .recip e, lo, _ => decide ((e : Int) + 1 ≤ lo)

/-- The hull of two enclosures. -/
def hull (a b : Int × Int) : Int × Int := (min a.1 b.1, max a.2 b.2)

/-- `derD f x` with `v = valD f x` reused for `exp` (`exp' = exp`). -/
def derOf : UFun → Int → Int × Int → Int × Int
  | .exp, _, v => v
  | f, x, _ => derD f x

/-- `exp` and `recip` are convex on the smooth domain, `ln` is concave. -/
def convex : UFun → Bool
  | .ln _ => false
  | _ => true

/-- The lift's plan on a range `[lo, hi]`: `(expansion point, slope numerator, slope
denominator, constant, radius)`, the output being `slope·(x − point) + constant ± radius`.
Chord mode (`lo < hi`, smooth domain): the line through the midpoints of the end enclosures,
shifted by half the gap bound `g ≥ L·(f'(hi) − f'(lo))/4` towards the curve. Hull mode
otherwise: a constant (zero slope). -/
def plan (f : UFun) (lo hi : Int) : Int × Int × Int × Int × Int :=
  if lo < hi ∧ smooth f lo hi = true then
    let a := valD f lo
    let b := valD f hi
    let fa := floorDiv (a.1 + a.2) 2
    let fb := floorDiv (b.1 + b.2) 2
    let m := max (a.2 - fa) (b.2 - fb)
    let d := hull (derOf f lo a) (derOf f hi b)
    let L := hi - lo
    let g := ceilDiv (L * (d.2 - d.1)) (4 * D)
    let h := floorDiv g 2
    (lo, fb - fa, L, (if convex f then fa - h else fa + h), m + (g - h))
  else
    let v := hull (valD f lo) (valD f hi)
    let fm := floorDiv (v.1 + v.2) 2
    (0, 0, 1, fm, v.2 - fm)

end Unary

namespace Form

/-- `A` with its remainder radius widened by `k ≥ 0`. -/
def widen (A : Form) (k : Int) : Form := ⟨A.c, A.a, A.r + k⟩

/-- `f` lifted to an affine form (spec §3.9). -/
def una (f : UFun) (A : Form) : Form :=
  let pl := Unary.plan f A.lo A.hi
  widen (addConst (scale (addConst A (-pl.1)) pl.2.1 pl.2.2.1) pl.2.2.2.1) pl.2.2.2.2

end Form

namespace QForm

/-- `A` with its remainder radius widened by `k ≥ 0`. -/
def widen (A : QForm) (k : Int) : QForm := ⟨A.c, A.a, A.b, A.r + k⟩

/-- `f` lifted to a quadratic form over `K` product symbols (spec §3.9). -/
def una (K : Nat) (f : UFun) (A : QForm) : QForm :=
  let bd := bounds K A
  let pl := Unary.plan f bd.1 bd.2
  widen (addConst (scale (addConst A (-pl.1)) pl.2.1 pl.2.2.1) pl.2.2.2.1) pl.2.2.2.2

end QForm

end NetCheck
