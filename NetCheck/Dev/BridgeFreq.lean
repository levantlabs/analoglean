import NetCheck.Dev.BridgeGain
import NetCheck.Dev.FreqPM

/-! # Bridges, frequency entry points: `checkUCert`, `checkUCert2`, `checkPMCert2` at `level1t` -/

namespace NetCheck.Dev

theorem checkGLeaf_level1t {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData)
    (Sp : Spec n) (G : GainSpec n) (g : GainData) :
    checkGLeaf level1t N B L Sp G g = NetCheck.checkGLeaf N B L Sp G g := by
  simp only [checkGLeaf, NetCheck.checkGLeaf, checkLeaf_level1t, checkGainLeaf_level1t]

theorem checkUTree_level1t {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) : ∀ k t B, checkUTree level1t N Sp G U k t B = NetCheck.checkUTree N Sp G U k t B
  | _, .leaf d g ws, B => by
    simp only [checkUTree, NetCheck.checkUTree, checkULeaf, NetCheck.checkULeaf,
      checkGLeaf_level1t, checkUgfLeaf, NetCheck.checkUgfLeaf, gainM_level1t, gainR_level1t]
  | 0, .split .., _ => rfl
  | k + 1, .split dim cut lo hi, B => by
    simp only [checkUTree, NetCheck.checkUTree, checkUTree_level1t N Sp G U k lo,
      checkUTree_level1t N Sp G U k hi]

/-- Bridge, UGF entry point (S1). -/
theorem checkUCert_level1t {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (s : String) :
    checkUCert level1t N R Sp G U s = NetCheck.checkUCert N R Sp G U s := by
  unfold checkUCert NetCheck.checkUCert
  cases parseUCert s <;> simp only [checkCoverUgf, NetCheck.checkCoverUgf, checkUTree_level1t,
    layoutOk_level1t, gainModelOk_level1t, Bool.true_and, Bool.and_true]

theorem elemCapsR_level1t {n r nx : Nat} (N : Netlist n r nx) (e : Elem n r nx) (t : Region) :
    elemCapsR level1t N e t = NetCheck.elemCapsR N e t := by
  cases e <;> rfl

theorem capsR_level1t {n r nx : Nat} (N : Netlist n r nx) :
    ∀ es ts, capsR level1t N es ts = NetCheck.capsR N es ts
  | [], _ => rfl
  | e :: es, ts => by
    cases e <;> simp only [capsR, NetCheck.capsR, elemCapsR_level1t, capsR_level1t N es]

theorem capCR_level1t {n r nx : Nat} (N : Netlist n r nx) (regs : List Region) :
    capCR level1t N regs = NetCheck.capCR N regs := by
  simp only [capCR, NetCheck.capCR, capsR_level1t]

theorem checkUTree2_level1t {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (U : UgfSpec) :
    ∀ k t B, checkUTree2 level1t N Sp G U k t B = NetCheck.checkUTree2 N Sp G U k t B
  | _, .leaf d g ws, B => by
    simp only [checkUTree2, NetCheck.checkUTree2, checkULeaf2, NetCheck.checkULeaf2,
      checkGLeaf_level1t, checkUgfLeaf2, NetCheck.checkUgfLeaf2, gainM_level1t, gainR_level1t,
      capCR_level1t]
  | 0, .split .., _ => rfl
  | k + 1, .split dim cut lo hi, B => by
    simp only [checkUTree2, NetCheck.checkUTree2, checkUTree2_level1t N Sp G U k lo,
      checkUTree2_level1t N Sp G U k hi]

/-- Bridge, UGF entry point (S2). -/
theorem checkUCert2_level1t {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (s : String) :
    checkUCert2 level1t N R Sp G U s = NetCheck.checkUCert2 N R Sp G U s := by
  unfold checkUCert2 NetCheck.checkUCert2
  cases parseUCert s <;> simp only [checkCoverUgf2, NetCheck.checkCoverUgf2, checkUTree2_level1t,
    layoutOk_level1t, gainModelOk_level1t, Bool.true_and, Bool.and_true]

theorem checkPTree2_level1t {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (P : PMSpec) :
    ∀ k t B, checkPTree2 level1t N Sp G P k t B = NetCheck.checkPTree2 N Sp G P k t B
  | _, .leaf d g ws mus, B => by
    simp only [checkPTree2, NetCheck.checkPTree2, checkPMLeaf2, NetCheck.checkPMLeaf2,
      checkGLeaf_level1t, pmLeafOk2, NetCheck.pmLeafOk2, gainM_level1t, gainR_level1t,
      capCR_level1t] <;> rfl
  | 0, .split .., _ => rfl
  | k + 1, .split dim cut lo hi, B => by
    simp only [checkPTree2, NetCheck.checkPTree2, checkPTree2_level1t N Sp G P k lo,
      checkPTree2_level1t N Sp G P k hi]

/-- Bridge, phase-margin entry point (S3). -/
theorem checkPMCert2_level1t {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (s : String) :
    checkPMCert2 level1t N R Sp G P s = NetCheck.checkPMCert2 N R Sp G P s := by
  unfold checkPMCert2 NetCheck.checkPMCert2
  cases parsePMCert s <;> simp only [checkCoverPM2, NetCheck.checkCoverPM2, checkPTree2_level1t,
    layoutOk_level1t, gainModelOk_level1t, Bool.true_and, Bool.and_true]

end NetCheck.Dev
