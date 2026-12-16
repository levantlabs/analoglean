import NetCheck.Dev.FreqPM
import NetCheck.FreqPMX

/-!
# The generic crossover / degrees check (spec §13.13 over a device record)

`NetCheck.Dev.checkPMXCert C` is `NetCheck.checkPMXCert` with the gain system and the S2
capacitances taken from `C`, and `layoutOk C N && gainModelOk C N G` added as in every generic
cover (after `specSignsOk N Sp && decide (0 < G.min.num)`, first in every theorem-stating cover,
as in `NetCheck.checkCoverPMX`). The slice tests (`omegaPassX`, `muPassX`), `pmxStructureOk` and the parser are the
model-free ones. Bridge: `checkPMXCert_level1t` (`NetCheck/Dev/BridgeFreqX.lean`).

Not imported by `NetCheck.lean`.
-/

namespace NetCheck.Dev

section
variable (C : DevCheck)

/-- The PM stage of a leaf with the tail rule (`P.f = some f`). -/
def pmxLeafOk {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (P : PMSpec) (X : XSpec)
    (B : Box) (L : LeafData) (ws mus : List Nat) : Bool :=
  let CR := capCR C N L.regions
  match P.f with
  | none => false
  | some f =>
    pmSlicesOk ws mus && slicesOk f ws &&
      omegaPassX n (tubeLt N) (gainOut N G) (gainSg G) f P X (gainM C N G B L) (gainR C N G B L)
        CR.1 CR.2 0 ws &&
      muPassX n (tubeLt N) (gainOut N G) (gainSg G) P.t (gainM C N G B L) (gainR C N G B L)
        CR.1 CR.2 0 mus

/-- The leaf check: the DC leaf check, the gain stage, the PM stage with the tail rule. -/
def checkPMXLeaf {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (g : GainData) (ws mus : List Nat) : Bool :=
  checkGLeaf C N B L Sp G g && pmxLeafOk C N G P X B L ws mus

/-- A PM tree with the tail rule. -/
def checkPXTree {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (P : PMSpec) (X : XSpec) : Nat → PTree → Box → Bool
  | _, .leaf d g ws mus, B => checkPMXLeaf C N B d Sp G P X g ws mus
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkPXTree N Sp G P X k lo (lowerBox B dim cut) &&
      checkPXTree N Sp G P X k hi (upperBox B dim cut)

/-- The cover check. -/
def checkCoverPMX {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (t : PTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && layoutOk C N &&
    gainModelOk C N G && pmxStructureOk N G P X && rangesOk R &&
    checkPXTree C N Sp G P X Parse.maxSplits t (rootBox R)

/-- Parse (`NC5`) and check. -/
def checkPMXCert {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (s : String) : Bool :=
  match parsePMCert s with
  | some t => checkCoverPMX C N R Sp G P X t
  | none => false

end

end NetCheck.Dev
