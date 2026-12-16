import NetCheck.Dev.Freq

/-!
# Closed-loop stability check (spec §19) over a device record

Per leaf: the §6 DC leaf check (with the claim), the `Y` shapes, then in exact rationals (core
`Rat`, no rounding, so no operation order is normative):

1. the §6.2 tube pass's Jacobian forms summed per entry, read as `Jc`, `J_s`, `Jr`, `Jabs`, and
   the S2 capacitance box `(Cc, Cr) = capCR C N L.regions` (§13.10);
2. `X` from `Y` (symmetric integer matrix) and `pdOk X LX`;
3. `Qc`, `R`, `M = Qc − diag(d)` (§19.4) and `pdOk M LQ`.

`pdOk M L`: `K = L·M·Lᵀ` with `K_ii > Σ_{j≠i} (|K_ij| + |K_ji|)/2` for every `i`.

Matrices are `n × n` lists built by `Stab.tab` (row `i`, column `k`, read back by `Stab.ent`).
Certificate text `NC6` (§19.5). Python reference: `gen/net/stab.py`. Soundness:
`AnalogLean/Net/Dev/StabSound.lean`.
-/

namespace NetCheck

/-- The Lyapunov data of a leaf (§19.5): `X` upper triangle row-major (integers), `LX` and `LQ`
strict lower triangles row-major (integers at scale `D`). -/
structure YData where
  X : List Int
  LX : List Int
  LQ : List Int
  deriving Repr, Inhabited, DecidableEq

/-- The stability spec (`[spec.stab]`, spec §19.2): the decay margin `σ` (rad/s, exact). -/
structure StabSpec where
  sigma : Rat
  deriving Repr, Inhabited, DecidableEq

/-- A stability certificate tree: the §8.1 tree with `Y` data at every leaf. -/
inductive YTree
  | split (dim : Nat) (cut : Int) (lo hi : YTree)
  | leaf (d : LeafData) (y : YData)

namespace Stab

/-- `|x|` on `Rat`. -/
def qabs (x : Rat) : Rat := if x < 0 then -x else x

/-- Entry `(i, k)` of a row-major list matrix (`0` outside). -/
def ent (A : List (List Rat)) (i k : Nat) : Rat := (A.getD i []).getD k 0

/-- The `n × n` list matrix with entries `f i k`. -/
def tab (n : Nat) (f : Nat → Nat → Rat) : List (List Rat) :=
  (List.range n).map fun i => (List.range n).map fun k => f i k

/-- `Σ_{l < n} f l`. -/
def sumN (n : Nat) (f : Nat → Rat) : Rat := ((List.range n).map f).foldr (· + ·) 0

def mm (n : Nat) (A B : List (List Rat)) : List (List Rat) :=
  tab n fun i k => sumN n fun l => ent A i l * ent B l k

def tr (n : Nat) (A : List (List Rat)) : List (List Rat) := tab n fun i k => ent A k i

def absM (n : Nat) (A : List (List Rat)) : List (List Rat) := tab n fun i k => qabs (ent A i k)

def addM (n : Nat) (A B : List (List Rat)) : List (List Rat) :=
  tab n fun i k => ent A i k + ent B i k

def smul (n : Nat) (c : Rat) (A : List (List Rat)) : List (List Rat) :=
  tab n fun i k => c * ent A i k

/-- `A + Aᵀ`. -/
def symM (n : Nat) (A : List (List Rat)) : List (List Rat) := tab n fun i k => ent A i k + ent A k i

/-- The unit lower-triangular matrix whose strict lower entries (row-major, `i > k`) are
`ints` at scale `D`. -/
def unitLower (n : Nat) (ints : List Int) : List (List Rat) :=
  tab n fun i k =>
    if i = k then 1
    else if k < i then ((ints.getD (i * (i - 1) / 2 + k) 0 : Int) : Rat) / (D : Rat) else 0

/-- The symmetric integer matrix whose upper triangle (row-major, `i ≤ k`) is `ints`. -/
def symUpper (n : Nat) (ints : List Int) : List (List Rat) :=
  tab n fun i k =>
    let a := min i k
    let b := max i k
    ((ints.getD (a * n - a * (a - 1) / 2 + (b - a)) 0 : Int) : Rat)

/-- Every row strictly diagonally dominant in the symmetrised sense:
`K_ii > Σ_{j≠i} (|K_ij| + |K_ji|)/2`. -/
def dominant (n : Nat) (K : List (List Rat)) : Bool :=
  (List.range n).all fun i =>
    decide (sumN n (fun j => if j = i then 0 else qabs (ent K i j) + qabs (ent K j i)) / 2 <
      ent K i i)

/-- `M ≻ 0` by the congruence `L·M·Lᵀ` (`L` unit lower triangular). -/
def pdOk (n : Nat) (M L : List (List Rat)) : Bool := dominant n (mm n (mm n L M) (tr n L))

/-- The tube pass's `J` entries at `(i, k)` summed (from the zero form of length `Lt`). -/
def jsum (Lt : Nat) (i k : Nat) : List (Nat × Nat × Form) → Form
  | [] => Form.const 0 Lt
  | e :: es => if e.1 = i ∧ e.2.1 = k then Form.add e.2.2 (jsum Lt i k es) else jsum Lt i k es

/-- The summed Jacobian forms as an `n × n` table. -/
def jforms (n Lt : Nat) (jac : List (Nat × Nat × Form)) : List (List Form) :=
  (List.range n).map fun i => (List.range n).map fun k => jsum Lt i k jac

/-- Entry `(i, k)` of the form table. -/
def fent (F : List (List Form)) (i k : Nat) : Form := (F.getD i []).getD k (Form.const 0 0)

/-- `Jc = c/D`. -/
def jc (n : Nat) (F : List (List Form)) : List (List Rat) :=
  tab n fun i k => ((fent F i k).c : Rat) / (D : Rat)

/-- `J_s = a_s/D`. -/
def js (n : Nat) (F : List (List Form)) (s : Nat) : List (List Rat) :=
  tab n fun i k => (((fent F i k).a.getD s 0 : Int) : Rat) / (D : Rat)

/-- `Jr = r/D`. -/
def jr (n : Nat) (F : List (List Form)) : List (List Rat) :=
  tab n fun i k => ((fent F i k).r : Rat) / (D : Rat)

/-- `Jabs = (|c| + Σ_s |a_s| + r)/D`. -/
def jabs (n : Nat) (F : List (List Form)) : List (List Rat) :=
  tab n fun i k =>
    ((iabs (fent F i k).c + sumAbs (fent F i k).a + (fent F i k).r : Int) : Rat) / (D : Rat)

/-- `Σ_{s < Lt} |(CX·J_s)⁺|`. -/
def symTerms (n : Nat) (CX : List (List Rat)) (F : List (List Form)) :
    Nat → List (List Rat)
  | 0 => tab n fun _ _ => 0
  | s + 1 => addM n (symTerms n CX F s) (absM n (symM n (mm n CX (js n F s))))

/-- `Qc = (CX·Jc)⁺ − 2σ·CX·Cc` (§19.4). -/
def qc (n : Nat) (sg : Rat) (F : List (List Form)) (Cc X : List (List Rat)) :
    List (List Rat) :=
  let CX := mm n (tr n Cc) X
  addM n (symM n (mm n CX (jc n F))) (smul n (-2 * sg) (mm n CX Cc))

/-- `R` (§19.4). -/
def qr (n Lt : Nat) (sg : Rat) (F : List (List Form)) (Cc Cr X : List (List Rat)) :
    List (List Rat) :=
  let CX := mm n (tr n Cc) X
  let aCX := absM n CX
  let aX := absM n X
  let CrX := mm n (tr n Cr) aX
  addM n
    (addM n (addM n (symTerms n CX F Lt) (symM n (mm n aCX (jr n F))))
      (symM n (mm n CrX (jabs n F))))
    (smul n (2 * sg)
      (addM n (addM n (mm n (tr n Cr) (absM n (mm n X Cc))) (mm n aCX Cr)) (mm n CrX Cr)))

/-- `M = Qc − diag(d)`, `d_i = Σ_k (R_ik + R_ki)/2`. -/
def qm (n : Nat) (Q R : List (List Rat)) : List (List Rat) :=
  tab n fun i k => ent Q i k - (if i = k then sumN n (fun l => ent R i l + ent R l i) / 2 else 0)

/-- The `Y` shapes (§19.5). -/
def yShapeOk (n : Nat) (y : YData) : Bool :=
  y.X.length == n * (n + 1) / 2 && y.LX.length == n * (n - 1) / 2 &&
    y.LQ.length == n * (n - 1) / 2

/-- Steps 4 and 5 of §19.4 on the forms `F` and the box `(Cc, Cr)`. -/
def yOk (n Lt : Nat) (sg : Rat) (F : List (List Form)) (Cc Cr : List (List Rat)) (y : YData) :
    Bool :=
  let X := symUpper n y.X
  pdOk n X (unitLower n y.LX) &&
    pdOk n (qm n (qc n sg F Cc X) (qr n Lt sg F Cc Cr X)) (unitLower n y.LQ)

end Stab

namespace Dev

section
variable (C : DevCheck)

open Stab in
/-- The stability stage of a leaf (§19.4, steps 2–5). -/
def stabLeafOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (sg : Rat)
    (y : YData) : Bool :=
  let CR := capCR C N L.regions
  yShapeOk n y &&
    yOk n (tubeLt N) sg (jforms n (tubeLt N) (circuitForms C N B L).jac) CR.1 CR.2 y

/-- The stability leaf check (§19.4). -/
def checkStabLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (sg : Rat) (y : YData) : Bool :=
  checkLeaf C N B L Sp && stabLeafOk C N B L sg y

/-- A stability tree. -/
def checkYTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (sg : Rat) :
    Nat → YTree → Box → Bool
  | _, .leaf d y, B => checkStabLeaf C N B d Sp sg y
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkYTree N Sp sg k lo (lowerBox B dim cut) &&
      checkYTree N Sp sg k hi (upperBox B dim cut)

/-- The stability cover check (§19): the DC cover's conditions, `0 < n`, `0 ≤ σ`,
`0 ≤ coxN`, `0 ≤ coxP`, and every leaf. -/
def checkCoverStab {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (sg : Rat)
    (t : YTree) : Bool :=
  specSignsOk N Sp && N.plainVals && layoutOk C N && rangesOk R && decide (0 < n) &&
    decide (0 ≤ sg) && decide (0 ≤ N.coxN) && decide (0 ≤ N.coxP) &&
    checkYTree C N Sp sg Parse.maxSplits t (rootBox R)

end

end Dev

/-! ## Certificate text `NC6` (§19.5)

    cert := "NC6" n m nmos tree
    tree := "S" dim cut tree tree
          | "L" <the §8.1 leaf> "Y" X[n(n+1)/2] LX[n(n−1)/2] LQ[n(n−1)/2]
-/

namespace Parse

def magicStab : Tok := [78, 67, 54]

/-- The `Y` data of a leaf. -/
def ydata (n : Nat) (ts : List Tok) : Option (YData × List Tok) :=
  match ts with
  | t :: rest =>
    if t == [89] then  -- "Y"
      match takeInts (n * (n + 1) / 2) rest [] with
      | none => none
      | some (X, rest) =>
        match takeInts (n * (n - 1) / 2) rest [] with
        | none => none
        | some (LX, rest) =>
          match takeInts (n * (n - 1) / 2) rest [] with
          | none => none
          | some (LQ, rest) => some (⟨X, LX, LQ⟩, rest)
    else none
  | [] => none

/-- One stability tree in prefix order and the remaining tokens (as `tree`). -/
def ytree (n m nmos : Nat) : Nat → List Tok → Option (YTree × List Tok)
  | _, [] => none
  | k, t :: ts =>
    if t == [76] then  -- "L"
      match leaf n m nmos ts with
      | none => none
      | some (d, rest) =>
        match ydata n rest with
        | some (y, rest) => some (.leaf d y, rest)
        | none => none
    else if t == [83] then  -- "S"
      match k, ts with
      | k + 1, td :: tc :: rest =>
        match natTok td, intTok tc with
        | some dim, some cut =>
          match ytree n m nmos k rest with
          | none => none
          | some (lo, rest) =>
            match ytree n m nmos k rest with
            | none => none
            | some (hi, rest) => some (.split dim cut lo hi, rest)
        | _, _ => none
      | _, _ => none
    else none

end Parse

/-- Parse the UTF-8 bytes of a stability certificate (`NC6`); `none` on any malformed input. -/
def parseYBytes (bs : List UInt8) : Option YTree :=
  match Parse.tokenize bs [] [] with
  | magic :: tn :: tm :: tk :: rest =>
    if magic == Parse.magicStab then
      match Parse.natTok tn, Parse.natTok tm, Parse.natTok tk with
      | some n, some m, some nmos =>
        match Parse.ytree n m nmos Parse.maxSplits rest with
        | some (t, []) => some t
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- Parse a stability certificate text (`NC6`). -/
def parseYCert (s : String) : Option YTree := parseYBytes s.toByteArray.data.toList

namespace Dev

/-- Parse and check a stability certificate; a text that does not parse fails. -/
def checkStabCert (C : DevCheck) {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (sg : Rat) (s : String) : Bool :=
  match parseYCert s with
  | some t => checkCoverStab C N R Sp sg t
  | none => false

end Dev

end NetCheck
