import NetCheck.Dev.Bridge
import NetCheck.Dev.Gain

/-! # Bridge, gain entry point: `Dev.checkGCert level1t = NetCheck.checkGCert` -/

namespace NetCheck.Dev

theorem jacOf_level1t {n r nx : Nat} (N₀ : Netlist n r nx) (L0 Lt : Nat) (I : Inputs Form)
    (regs : List Region) : jacOf level1t N₀ L0 Lt I regs = NetCheck.jacOf N₀ L0 Lt I regs := by
  simp only [jacOf, NetCheck.jacOf, devForms_level1t, mosJs_level1t]

theorem mosParts_level1t {n r nx : Nat} (N : Netlist n r nx) (I : Inputs Form) (L0 Lt j : Nat)
    (M : Mos n r) (dv : Form × Form) (tag : Region) :
    mosParts level1t N I L0 Lt j M dv tag = NetCheck.mosParts N I L0 Lt j M dv tag := by
  have hl := fun C => l1lam_devIn C (tubeAr L0 Lt) N I M
  obtain ⟨name, pol, d, g, s, b, wl, l⟩ := M
  cases tag <;> cases pol <;>
    simp (config := {failIfUnchanged := false}) only [mosParts, NetCheck.mosParts, level1t,
      l1der, hl] <;> rfl

theorem mosRs_level1t {n r nx : Nat} (N : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat)
    (v : Node n r) : ∀ j ms dvs ts,
    mosRs level1t N I L0 Lt v j ms dvs ts = NetCheck.mosRs N I L0 Lt v j ms dvs ts
  | j, M :: ms, dv :: dvs, t :: ts => by
    simp only [mosRs, NetCheck.mosRs, mosParts_level1t, mosRs_level1t N I L0 Lt v (j + 1) ms dvs ts]
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | _, _ :: _, _ :: _, [] => rfl

theorem extR_level1t {n r nx : Nat} (N₀ : Netlist n r nx) (I : Inputs Form) (L0 Lt : Nat)
    (dev : List (Form × Form)) (regs : List Region) (k : Nat) :
    extR level1t N₀ I L0 Lt dev regs k = NetCheck.extR N₀ I L0 Lt dev regs k := by
  simp only [extR, NetCheck.extR, nodeR, NetCheck.nodeR, mosRs_level1t]

theorem gainM_level1t {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box)
    (L : LeafData) : gainM level1t N G B L = NetCheck.gainM N G B L := by
  unfold gainM NetCheck.gainM
  cases G.kind with
  | loop dev =>
    rcases h : N.brkGate dev with _ | g <;> simp only [h, brkJac, NetCheck.brkJac, jacOf_level1t]
  | transfer _ _ => simp only [circuitForms_level1t]

theorem gainR_level1t {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box)
    (L : LeafData) : gainR level1t N G B L = NetCheck.gainR N G B L := by
  unfold gainR NetCheck.gainR
  cases G.kind with
  | loop dev =>
    rcases h : N.brkGate dev with _ | g <;>
      simp only [h, brkR, NetCheck.brkR, devForms_level1t, extR_level1t]
  | transfer _ _ => simp only [srcR, NetCheck.srcR, circuitForms_level1t, extR_level1t]

theorem checkGainLeaf_level1t {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) (B : Box)
    (L : LeafData) (g : GainData) :
    checkGainLeaf level1t N G B L g = NetCheck.checkGainLeaf N G B L g := by
  simp only [checkGainLeaf, NetCheck.checkGainLeaf, gainM_level1t, gainR_level1t]

theorem checkGTree_level1t {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) :
    ∀ k t B, checkGTree level1t N Sp G k t B = NetCheck.checkGTree N Sp G k t B
  | _, .leaf d g, B => by
    simp only [checkGTree, NetCheck.checkGTree, checkGLeaf, NetCheck.checkGLeaf,
      checkLeaf_level1t, checkGainLeaf_level1t]
  | 0, .split .., _ => rfl
  | k + 1, .split dim cut lo hi, B => by
    simp only [checkGTree, NetCheck.checkGTree, checkGTree_level1t N Sp G k lo,
      checkGTree_level1t N Sp G k hi]

theorem modelFree_level1t {n r nx : Nat} (N : Netlist n r nx) (k : Nat) :
    modelFree level1t N k = true := rfl

theorem gainModelOk_level1t {n r nx : Nat} (N : Netlist n r nx) (G : GainSpec n) :
    gainModelOk level1t N G = true := by
  unfold gainModelOk; split <;> rfl

/-- Bridge, gain entry point. -/
theorem checkGCert_level1t {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (s : String) : checkGCert level1t N R Sp G s = NetCheck.checkGCert N R Sp G s := by
  unfold checkGCert NetCheck.checkGCert
  cases parseGCert s <;> simp only [checkCoverGain, NetCheck.checkCoverGain, checkGTree_level1t,
    layoutOk_level1t, gainModelOk_level1t, Bool.true_and, Bool.and_true]

end NetCheck.Dev
