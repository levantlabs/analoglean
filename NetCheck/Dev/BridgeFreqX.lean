import NetCheck.Dev.BridgeFreq
import NetCheck.Dev.FreqPMX

/-! # Bridge, crossover entry point: `checkPMXCert` at `level1t` -/

namespace NetCheck.Dev

theorem checkPXTree_level1t {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (P : PMSpec) (X : XSpec) :
    ∀ k t B, checkPXTree level1t N Sp G P X k t B = NetCheck.checkPXTree N Sp G P X k t B
  | _, .leaf d g ws mus, B => by
    simp only [checkPXTree, NetCheck.checkPXTree, checkPMXLeaf, NetCheck.checkPMXLeaf,
      checkGLeaf_level1t, pmxLeafOk, NetCheck.pmxLeafOk, gainM_level1t, gainR_level1t,
      capCR_level1t] <;> rfl
  | 0, .split .., _ => rfl
  | k + 1, .split dim cut lo hi, B => by
    simp only [checkPXTree, NetCheck.checkPXTree, checkPXTree_level1t N Sp G P X k lo,
      checkPXTree_level1t N Sp G P X k hi]

/-- Bridge, crossover entry point (§13.13). -/
theorem checkPMXCert_level1t {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (P : PMSpec) (X : XSpec) (s : String) :
    checkPMXCert level1t N R Sp G P X s = NetCheck.checkPMXCert N R Sp G P X s := by
  unfold checkPMXCert NetCheck.checkPMXCert
  cases parsePMCert s <;> simp only [checkCoverPMX, NetCheck.checkCoverPMX, checkPXTree_level1t,
    layoutOk_level1t, gainModelOk_level1t, Bool.and_true]

end NetCheck.Dev
