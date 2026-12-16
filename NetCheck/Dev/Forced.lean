import NetCheck.Dev.Gain
import NetCheck.Forced

/-!
# The generic forced check (spec §12 over a device record)

`NetCheck.Dev.checkFCert C` is `NetCheck.checkFCert` with every device formula taken from `C`
(definitions that reach a device restated, same names, record first). Bridge:
`Dev/BridgeForced.lean`.
-/

namespace NetCheck.Dev

section
variable (C : DevCheck)

/-- The forced tube pass. -/
def fTube {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    TubeOut :=
  let I := fTubeInputs N S B L
  { X := I.X
    dev := devForms C (tubeAr (tubeL0 n nx) (tubeLt N)) N I
    jac := jacOf C N (tubeL0 n nx) (tubeLt N) I L.regions }

/-- `r = −∂F/∂u` entries of the free source on the forced tube pass. -/
def fR {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    List (Nat × Form) :=
  let I := fTubeInputs N S B L
  extR C N I (tubeL0 n nx) (tubeLt N) (devForms C (tubeAr (tubeL0 n nx) (tubeLt N)) N I)
    L.regions S.free

/-- The residual pass of `N₀` on inputs `I`. -/
def resPassOf {n r nx : Nat} (N₀ : Netlist n r nx) (K Lt : Nat) (I : Inputs QForm)
    (regs : List Region) : List (Nat × QForm) :=
  mosFs C (resAr K Lt) N₀ I K 0 N₀.mosList (devForms C (resAr K Lt) N₀ I) regs ++
    N₀.elems.flatMap (elemF (resAr K Lt) N₀ I)

/-- `ρ2` of the forced problem. -/
def fRho {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    List Int :=
  residualRhoOf n (resK nx) (resK nx + N.mosList.length) L.C
    (resPassOf C N (resK nx) (resK nx + N.mosList.length) (fResInputs N S B L) L.regions)

/-- `B2` of the forced problem. -/
def fB {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box) (L : LeafData) :
    List (List Int) :=
  boundBOf n (tubeLt N) L.C (swapJ S.node.val (fTube C N S B L).jac (fR C N S B L))

/-- The forced leaf check (spec §12). -/
def checkForcedLeaf {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (B : Box) (L : LeafData) (g : GainData) : Bool :=
  let T := fTube C N S B L
  let B2 := fB C N S B L
  let rho := fRho C N S B L
  let Bg2 := gainBg n (tubeLt N) g T.jac
  let Rg := gainRg n (tubeLt N) g T.jac (fR C N S B L)
  forcedStructureOk N Sp G S B L g && guardsOk C L T && contractionOk n B2 L.w &&
    selfMapOk n B2 rho L.w && specsOk C N Sp T && offsetOk S (offsetForm N S B L) &&
    claimOk Sp T.X L.w && gainRowsOk n Bg2 Rg g.w &&
    gainMinOk G (gainBound (gainSg G) g.x g.w S.node.val)

/-- Check a forced tree. -/
def checkFTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) : Nat → GTree → Box → Bool
  | _, .leaf d g, B => checkForcedLeaf C N Sp G S B d g
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkFTree N Sp G S k lo (lowerBox B dim cut) &&
      checkFTree N Sp G S k hi (upperBox B dim cut)

/-- The forced cover check (spec §12). -/
def checkCoverForced {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (t : GTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && layoutOk C N && modelFree C N S.free && modelFree C N S.ref && rangesOk R &&
    forcedSpecOk N G S && checkFTree C N Sp G S Parse.maxSplits t (forcedRoot R S)

/-- Parse a forced certificate text (`NC3`) and check it. -/
def checkFCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (s : String) : Bool :=
  match parseFCert s with
  | some t => checkCoverForced C N R Sp G S t
  | none => false

end

end NetCheck.Dev
