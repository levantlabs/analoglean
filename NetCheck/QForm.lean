import NetCheck.Form

/-!
# Netlist checker: quadratic forms (spec §3.8)

`Q = (c, a[0..L−1], b[0..nb−1], r)` over `K ≤ L` product symbols stands for every real number
`c/D + Σ_s (a[s]/D)·ε_s + Σ_{s ≤ t < K} (b[(s,t)]/D)·ε_s·ε_t + e/D`, `|e| ≤ r`, all
`ε ∈ [−1, 1]` (`docs/net-checker-spec.md` §3.8; Python reference `gen/net/affine.py`, `QF`).
`nb = K·(K+1)/2`; `b` is ordered `(0,0), (0,1), …, (0,K−1), (1,1), …, (K−1,K−1)`. Symbols
`s ≥ K` occur only linearly.

Domain (as in the Python reference, which never calls them otherwise): operands of a binary
operation have the same lengths; `b` has `nb` entries; `mul` operands have at least `K` linear
coefficients and none nonzero at `s ≥ K` (Python raises otherwise; the checker builds its
product operands with exactly `K` linear coefficients); every divisor is positive.
-/

namespace NetCheck

/-- A quadratic form: centre `c`, linear coefficients `a`, quadratic coefficients `b` (upper
triangle, row by row), remainder radius `r ≥ 0`, all at scale `D`. -/
structure QForm where
  c : Int
  a : List Int
  b : List Int
  r : Int
  deriving DecidableEq, Repr, Inhabited

/-- Row `s` of the product triangle after its diagonal: `x·y_t + x_t·y` over the tails
`x_t`, `y_t` (`t > s`), where `x = aA[s]`, `y = aB[s]`. -/
def triRow (x y : Int) : List Int → List Int → List Int
  | t1 :: ts1, t2 :: ts2 => (x * t2 + t1 * y) :: triRow x y ts1 ts2
  | _, _ => []

/-- The degree-2 part of `(Σ aA[s]·ε_s)·(Σ aB[s]·ε_s)` in the order of `b`:
`(s,s) ↦ aA[s]·aB[s]`, `(s,t) ↦ aA[s]·aB[t] + aA[t]·aB[s]` (`s < t`). -/
def prodTri : List Int → List Int → List Int
  | x :: xs, y :: ys => (x * y) :: (triRow x y xs ys ++ prodTri xs ys)
  | _, _ => []

/-- Split `b` into its diagonal entries and its off-diagonal entries, for rows of lengths
`k, k−1, …, 1` (the first entry of each row is the diagonal). Entries after the triangle (none
in the domain) count as off-diagonal, as in the Python reference. -/
def splitDiag : Nat → List Int → List Int × List Int
  | 0, rest => ([], rest)
  | _ + 1, [] => ([], [])
  | k + 1, x :: rest =>
    let sub := splitDiag k (rest.drop k)
    (x :: sub.1, rest.take k ++ sub.2)

namespace QForm

/-- An affine form as a quadratic form with `nb` zero quadratic coefficients. -/
def ofForm (A : Form) (nb : Nat) : QForm := ⟨A.c, A.a, List.replicate nb 0, A.r⟩

/-- Exact bounds `(lo, hi)` over all symbol values: with `P+`/`P−` the sums of the
positive/negative diagonal coefficients (`ε_s² ∈ [0, 1]`) and
`Soff = Σ|a| + Σ_{s<t} |b[(s,t)]| + r`: `lo = c + P− − Soff`, `hi = c + P+ + Soff`. -/
def bounds (K : Nat) (Q : QForm) : Int × Int :=
  let dg := splitDiag K Q.b
  let soff := sumAbs Q.a + sumAbs dg.2 + Q.r
  (Q.c + sumNeg dg.1 - soff, Q.c + sumPos dg.1 + soff)

/-- `A + B` (exact, elementwise; remainders add). -/
def add (A B : QForm) : QForm :=
  ⟨A.c + B.c, List.zipWith (· + ·) A.a B.a, List.zipWith (· + ·) A.b B.b, A.r + B.r⟩

/-- `A − B` (exact, elementwise; remainders add). -/
def sub (A B : QForm) : QForm :=
  ⟨A.c - B.c, List.zipWith (· - ·) A.a B.a, List.zipWith (· - ·) A.b B.b, A.r + B.r⟩

/-- `−A` (exact). -/
def neg (A : QForm) : QForm := ⟨-A.c, A.a.map (- ·), A.b.map (- ·), A.r⟩

/-- `A + k` (exact). -/
def addConst (A : QForm) (k : Int) : QForm := ⟨A.c + k, A.a, A.b, A.r⟩

/-- `A·(num/den)`, `den > 0`: every coefficient `x` (c, each a, each b) becomes
`rnd(x·num, den)`; `r' = ⌈(|num|·r + Σ errors) / den⌉`. -/
def scale (A : QForm) (num den : Int) : QForm :=
  let c := rnd (A.c * num) den
  let a := roundList den (mulList num A.a)
  let b := roundList den (mulList num A.b)
  ⟨c.1, a.1, b.1, ceilDiv (iabs num * A.r + c.2 + a.2 + b.2) den⟩

/-- Product `A·B` over `K` product symbols, exact up to degree 2 at scale `D²` and rounded
once per coefficient: `c = cA·cB`; `a[s] = cA·aB[s] + cB·aA[s]`;
`b[(s,s)] = cA·bB[(s,s)] + cB·bA[(s,s)] + aA[s]·aB[s]`;
`b[(s,t)] = cA·bB[(s,t)] + cB·bA[(s,t)] + aA[s]·aB[t] + aA[t]·aB[s]` (`s < t`). The degree 3
and 4 terms and the remainders go to
`rem = SaA·SbB + SbA·SaB + SbA·SbB + MA·rB + MB·rA + rA·rB` with `Sa = Σ|a|`, `Sb = Σ|b|`,
`M = |c| + Sa + Sb`; `r = ⌈(rem + Σ errors) / D⌉`. A square is `mul K A A`. -/
def mul (K : Nat) (A B : QForm) : QForm :=
  let lin := List.zipWith (fun x y => A.c * y + B.c * x) A.a B.a
  let quad := List.zipWith (· + ·)
    (List.zipWith (fun x y => A.c * y + B.c * x) A.b B.b) (prodTri (A.a.take K) (B.a.take K))
  let saA := sumAbs A.a
  let saB := sumAbs B.a
  let sbA := sumAbs A.b
  let sbB := sumAbs B.b
  let mA := iabs A.c + saA + sbA
  let mB := iabs B.c + saB + sbB
  let rem := saA * sbB + sbA * saB + sbA * sbB + mA * B.r + mB * A.r + A.r * B.r
  let c := rnd (A.c * B.c) D
  let a := roundList D lin
  let b := roundList D quad
  ⟨c.1, a.1, b.1, ceilDiv (rem + c.2 + a.2 + b.2) D⟩

/-- As `Form.lift` on the linear part; `b` unchanged. -/
def lift (A : QForm) (Lt : Nat) (k : Option Nat) : QForm :=
  let F := Form.lift ⟨A.c, A.a, A.r⟩ Lt k
  ⟨F.c, F.a, A.b, F.r⟩

end QForm

end NetCheck
