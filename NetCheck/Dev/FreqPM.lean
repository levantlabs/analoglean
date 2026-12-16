import NetCheck.Dev.Freq
import NetCheck.FreqPM

/-!
# The generic phase-margin check, stage S3 (spec §13.11 over a device record)

`NetCheck.Dev.checkPMCert2 C` is `NetCheck.checkPMCert2` with the gain system and the S2
capacitances taken from `C`. Bridge: `Dev/BridgeFreq.lean`.
-/

namespace NetCheck.Dev

section
variable (C : DevCheck)

/-- The PM stage of a leaf. -/
def pmLeafOk2 {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (P : PMSpec) (B : Box)
    (L : LeafData) (ws mus : List Nat) : Bool :=
  let CR := capCR C N L.regions
  pmSlicesOk ws mus && (match P.f with | some f => slicesOk f ws | none => true) &&
    omegaPass2 n (tubeLt N) (gainOut N G) (gainSg G) P (gainM C N G B L) (gainR C N G B L)
      CR.1 CR.2 0 ws &&
    muPass2 n (tubeLt N) (gainOut N G) (gainSg G) P.t (gainM C N G B L) (gainR C N G B L)
      CR.1 CR.2 0 mus

/-- The leaf check with the PM. -/
def checkPMLeaf2 {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (g : GainData) (ws mus : List Nat) : Bool :=
  checkGLeaf C N B L Sp G g && pmLeafOk2 C N G P B L ws mus

/-- A PM tree. -/
def checkPTree2 {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (P : PMSpec) : Nat → PTree → Box → Bool
  | _, .leaf d g ws mus, B => checkPMLeaf2 C N B d Sp G P g ws mus
  | 0, .split _ _ _ _, _ => false
  | k + 1, .split dim cut lo hi, B =>
    splitOk B dim cut && checkPTree2 N Sp G P k lo (lowerBox B dim cut) &&
      checkPTree2 N Sp G P k hi (upperBox B dim cut)

/-- The PM cover check. -/
def checkCoverPM2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (t : PTree) : Bool :=
  specSignsOk N Sp && decide (0 < G.min.num) && N.plainVals && layoutOk C N && gainModelOk C N G && pmStructureOk2 N G P && rangesOk R && checkPTree2 C N Sp G P Parse.maxSplits t (rootBox R)

/-- Parse and check a PM certificate. -/
def checkPMCert2 {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (s : String) : Bool :=
  match parsePMCert s with
  | some t => checkCoverPM2 C N R Sp G P t
  | none => false

end

end NetCheck.Dev
