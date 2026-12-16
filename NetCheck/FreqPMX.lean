import NetCheck.FreqPM
import NetCheck.Degrees

/-!
# Netlist checker: crossover bracket and phase margin in degrees (spec §13.13)

`checkPMXCert N R Sp G P X s` (Python reference `gen/net/freq.py`, §13.13): §13.11's combined
UGF + PM check (`P.f = some f`) plus
* the structure: `f ≤ X.fhi` and `degOk P.t X.deg X.us` (`NetCheck/Degrees.lean`);
* the tail rule: every `ω` slice whose upper end `ω_j` has `ω_j·10000·fhi.den > 2·31415·fhi.num`
  (above `2·3.1415·fhi`) and every `μ` slice passes "below 1": the magnitude branch of the axis
  verdict on the axis box, or of the rotated verdict on the rotated box (`belowOk`).

One preconditioner, one `B2`, one axis enclosure and at most one rotated enclosure per slice,
shared by the UGF test, the tail test and the PM verdict (`pmxSliceOk`); with `tail = false` it
is `pmSliceOk`'s verdict. The certificate text is `NC5` (§13.11), unchanged: the tail rule and
`degOk` read no certificate data. The §13.11 path (`checkPMCert2`) is untouched.

Not imported by `NetCheck.lean`.
-/

namespace NetCheck

/-- The crossover spec (§13.13): the bracket's upper end `fhi` (Hz), the margin `deg` (degrees)
and the halving witnesses `us` of `degOk`. -/
structure XSpec where
  fhi : Rat
  deg : Rat
  us : List Rat
  deriving DecidableEq, Repr

/-- The `ω` slice ending at `wb` is a tail slice: `wb·10000·fhi.den > 2·31415·fhi.num`. -/
def inTail (fhi : Rat) (wb : Nat) : Bool :=
  decide (2 * 31415 * fhi.num < (wb : Int) * 10000 * (fhi.den : Int))

/-- `|T|²_hi < D²` on the axis box of `T = σ·x̃ ± u`. -/
def belowAxis (n o : Nat) (σ : Int) (x u : List Int) : Bool :=
  let Tr := σ * x.getD o 0
  let Ti := σ * x.getD (n + o) 0
  decide (sqHi (Tr - u.getD o 0) (Tr + u.getD o 0) + sqHi (Ti - u.getD (n + o) 0)
    (Ti + u.getD (n + o) 0) < D * D)

/-- `|T'|²_hi < (a² + b²)·D²` on the rotated box of `T' = σ·ỹ ± v = (a − jb)·T`. -/
def belowRot (n o : Nat) (σ a b : Int) (y v : List Int) : Bool :=
  let Tr := σ * y.getD o 0
  let Ti := σ * y.getD (n + o) 0
  decide (sqHi (Tr - v.getD o 0) (Tr + v.getD o 0) + sqHi (Ti - v.getD (n + o) 0)
    (Ti + v.getD (n + o) 0) < (a * a + b * b) * (D * D))

/-- One slice with the tail test: `pmSliceOk`'s enclosures computed once; the UGF test when
`ugf`, below 1 (axis or rotated box) when `tail`, then the PM verdict (axis or rotated). -/
def pmxSliceOk (n Lt o : Nat) (σ : Int) (t : Rat) (ugf tail : Bool)
    (A : List (Nat × Nat × Form)) (b : List (Nat × Form)) : Bool :=
  let m := n + n
  match gaussJordan m (centreMat m A) with
  | none => false
  | some K =>
    let B2 := boundBOf m (Lt + 1) K A
    match pmEncl m Lt K B2 A b with
    | none => false
    | some (x, u) =>
      let ab := rotPair n o σ x
      let rot : Option (List Int × List Int) :=
        if decide (0 < ab.1 * ab.1 + ab.2 * ab.2) then pmEncl m Lt K B2 A (rotB n ab.1 ab.2 b)
        else none
      (!ugf || ugfOk n o σ x u) &&
        (!tail || belowAxis n o σ x u ||
          (match rot with | some (y, v) => belowRot n o σ ab.1 ab.2 y v | none => false)) &&
        (pmAxisOk n o σ t x u ||
          (match rot with | some (y, v) => pmRotOk n o σ ab.1 ab.2 t y v | none => false))

/-- Every `ω` slice from `ω_0 = prev`: UGF test on the prefix, tail test past `2·3.1415·fhi`. -/
def omegaPassX (n Lt o : Nat) (σ : Int) (f : Rat) (P : PMSpec) (X : XSpec)
    (M : List (Nat × Nat × Form)) (r : List (Nat × Form)) (Cc Cr : List (List Rat)) :
    Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws =>
    pmxSliceOk n Lt o σ P.t (inUgfPrefix f p) (inTail X.fhi w)
        (sliceA2 n Lt M Cc Cr p w) (sliceB Lt r) &&
      omegaPassX n Lt o σ f P X M r Cc Cr w ws

/-- Every `μ` slice from `μ_0 = prev`, each a tail slice. -/
def muPassX (n Lt o : Nat) (σ : Int) (t : Rat) (M : List (Nat × Nat × Form))
    (r : List (Nat × Form)) (Cc Cr : List (List Rat)) : Nat → List Nat → Bool
  | _, [] => true
  | p, w :: ws =>
    pmxSliceOk n Lt o σ t false true (muA2 n Lt M Cc Cr p w) (muB n Lt r p w) &&
      muPassX n Lt o σ t M r Cc Cr w ws

/-- The structure (§13.13): §13.11's with `P.f = some f`, `f ≤ fhi`, `degOk t deg us`. -/
def pmxStructureOk {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (P : PMSpec)
    (X : XSpec) : Bool :=
  match P.f with
  | some f => pmStructureOk2 N G P && decide (f ≤ X.fhi) && degOk P.t X.deg X.us
  | none => false

/-- The PM stage of a leaf with the tail rule (`P.f = some f`). -/
def pmxLeafOk {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (P : PMSpec) (X : XSpec)
    (B : Box) (L : LeafData) (ws mus : List Nat) : Bool :=
  let CR := capCR N L.regions
  match P.f with
  | none => false
  | some f =>
    pmSlicesOk ws mus && slicesOk f ws &&
      omegaPassX n (tubeLt N) (gainOut N G) (gainSg G) f P X (gainM N G B L) (gainR N G B L)
        CR.1 CR.2 0 ws &&
      muPassX n (tubeLt N) (gainOut N G) (gainSg G) P.t (gainM N G B L) (gainR N G B L)
        CR.1 CR.2 0 mus

/-- The leaf check: the DC leaf check, the gain stage, the PM stage with the tail rule. -/
def checkPMXLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (g : GainData) (ws mus : List Nat) : Bool :=
  checkGLeaf N B L Sp G g && pmxLeafOk N G P X B L ws mus

/-- A PM tree over box `B` with at most `k` more splits on the path, with the tail rule. -/
def checkPXTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (P : PMSpec) (X : XSpec) : Nat → PTree → Box → Bool
  | _, .leaf d g ws mus, B => checkPMXLeaf N B d Sp G P X g ws mus
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkPXTree N Sp G P X k lo (lowerBox B dim cut) &&
      checkPXTree N Sp G P X k hi (upperBox B dim cut)

/-- The cover check: structure, ranges, the tree from the root box. -/
def checkCoverPMX {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (t : PTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && pmxStructureOk N G P X && rangesOk R &&
    checkPXTree N Sp G P X Parse.maxSplits t (rootBox R)

/-- Parse (`NC5`) and check; a text that does not parse fails. -/
def checkPMXCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (s : String) : Bool :=
  match parsePMCert s with
  | some t => checkCoverPMX N R Sp G P X t
  | none => false

end NetCheck
