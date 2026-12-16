import NetCheck.Dev.DCX

/-!
# The DC check with difference windows (`Net.MeetsDiff`)

`NetCheck.Dev.checkCertXW C Dc N R Sp W s` is `checkCertX C Dc` with, at every leaf, every
difference window `lo ≤ V a − V b ≤ hi` of `W` checked on the leaf's tube: the tube-pass form of
`V a − V b` (`sub` of the two terminals' node forms on the tube inputs of `circuitFormsX`) lies
in `[lo, hi]` (`windowAt`). The cover check also asks for a non-empty list of proper windows
(`a ≠ b`, a free terminal) with `lo ≤ hi`.
-/

namespace NetCheck

/-- A free-node terminal. -/
def Node.isFree {n r : Nat} : Node n r → Bool
  | .free _ => true
  | _ => false

/-- A difference window the cover accepts: two different terminals, one of them free, and
`lo ≤ hi`. -/
def diffWinOk {n r : Nat} (w : DiffWin n r) : Bool :=
  w.a != w.b && (w.a.isFree || w.b.isFree) && decide (w.lo ≤ w.hi)

namespace Dev

/-- The tube-pass form of `V a − V b` on a leaf (the inputs of `circuitFormsX`). -/
def diffForm {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (w : DiffWin n r) :
    Form :=
  let L0 := tubeL0 n nx
  let ar := tubeAr L0 (tubeLtX N)
  let I := mkInputs ar N L0 (7 + nx) (leafSyms N B) L
    (fun i => unitNums n i (L.w.getD i 0 * D))
  ar.sub (nodeForm ar N I w.a) (nodeForm ar N I w.b)

/-- Every difference window holds on the leaf's tube. -/
def diffsOk {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData)
    (W : List (DiffWin n r)) : Bool :=
  W.all fun w => windowAt ⟨w.lo, w.hi⟩ (diffForm N B L w)

section
variable (C : DevCheck) (Dc : DioCheck)

/-- The leaf check with difference windows. -/
def checkLeafXW {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (W : List (DiffWin n r)) : Bool :=
  checkLeafX C N B L Sp && diffsOk N B L W

/-- Check a tree (spec §7) with difference windows. -/
def checkTreeXW {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (W : List (DiffWin n r)) :
    Nat → Tree → Box → Bool
  | _, .leaf d, B => checkLeafXW C N B d Sp W
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkTreeXW N Sp W k lo (lowerBox B dim cut) &&
      checkTreeXW N Sp W k hi (upperBox B dim cut)

/-- The cover check with difference windows. -/
def checkCoverXW {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (W : List (DiffWin n r)) (t : Tree) : Bool :=
  !W.isEmpty && W.all diffWinOk &&
    specSignsOk N Sp && vtOffOk N && betaOffOk N R && N.diodes.all (fun d => Dc.valsOk d.vals) && layoutOk C N &&
    rangesOk R && checkTreeXW C N Sp W Parse.maxSplits t (rootBox R)

/-- Parse a certificate text (spec §8.1) and check it with difference windows. -/
def checkCertXW {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (W : List (DiffWin n r)) (s : String) : Bool :=
  match parseCert s with
  | some t => checkCoverXW C Dc N R Sp W t
  | none => false

end

end Dev

end NetCheck
