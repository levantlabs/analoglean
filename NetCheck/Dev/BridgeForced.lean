import NetCheck.Dev.BridgeGain
import NetCheck.Dev.Forced

/-! # Bridge, forced entry point: `Dev.checkFCert level1t = NetCheck.checkFCert` -/

namespace NetCheck.Dev

theorem fTube_level1t {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box)
    (L : LeafData) : fTube level1t N S B L = NetCheck.fTube N S B L := by
  simp only [fTube, NetCheck.fTube, NetCheck.devOf, devForms_level1t, jacOf_level1t]

theorem fR_level1t {n r nx : Nat} (N : Netlist n r nx) (S : SolveSpec n) (B : Box)
    (L : LeafData) : fR level1t N S B L = NetCheck.fR N S B L := by
  simp only [fR, NetCheck.fR, NetCheck.devOf, devForms_level1t, extR_level1t]

theorem resPassOf_level1t {n r nx : Nat} (N₀ : Netlist n r nx) (K Lt : Nat) (I : Inputs QForm)
    (regs : List Region) : resPassOf level1t N₀ K Lt I regs = NetCheck.resPassOf N₀ K Lt I regs := by
  simp only [resPassOf, NetCheck.resPassOf, devForms_level1t, mosFs_level1t]

theorem checkForcedLeaf_level1t {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (B : Box) (L : LeafData) (g : GainData) :
    checkForcedLeaf level1t N Sp G S B L g = NetCheck.checkForcedLeaf N Sp G S B L g := by
  simp only [checkForcedLeaf, NetCheck.checkForcedLeaf, fTube_level1t, fR_level1t, fB,
    NetCheck.fB, fRho, NetCheck.fRho, resPassOf_level1t, guardsOk, NetCheck.guardsOk,
    regionGuards_level1t, specsOk, NetCheck.specsOk, specsAll_level1t]

theorem checkFTree_level1t {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) :
    ∀ k t B, checkFTree level1t N Sp G S k t B = NetCheck.checkFTree N Sp G S k t B
  | _, .leaf d g, B => by
    simp only [checkFTree, NetCheck.checkFTree, checkForcedLeaf_level1t]
  | 0, .split .., _ => rfl
  | k + 1, .split dim cut lo hi, B => by
    simp only [checkFTree, NetCheck.checkFTree, checkFTree_level1t N Sp G S k lo,
      checkFTree_level1t N Sp G S k hi]

/-- Bridge, forced entry point. -/
theorem checkFCert_level1t {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (s : String) :
    checkFCert level1t N R Sp G S s = NetCheck.checkFCert N R Sp G S s := by
  unfold checkFCert NetCheck.checkFCert
  cases parseFCert s <;>
    simp only [checkCoverForced, NetCheck.checkCoverForced, checkFTree_level1t,
      layoutOk_level1t, modelFree_level1t, Bool.true_and, Bool.and_true]

end NetCheck.Dev
