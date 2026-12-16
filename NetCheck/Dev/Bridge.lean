import NetCheck.Dev.Level1T
import NetCheck.Dev.DC

/-!
# Bridges: the generic checker at `level1t` is the original checker

One equation per entry point, proven in Lean core (structural induction on the device and tree
lists; per device, case splits on polarity, region tag and `λ0`). With them a generated module
may state its check over `NetCheck.Dev.*` at `level1t` and still use the soundness proofs of the
original definitions, and the original definitions can be retired after every module has moved.
-/

namespace NetCheck.Dev

theorem dv_level1t {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (M : Mos n r) : level1t.dv ar (devIn level1t ar N I M) = devDV ar N I M := by
  obtain ⟨name, pol, d, g, s, b, wl, l⟩ := M
  cases pol <;> rfl

theorem l1lam_devIn {α : Type} {n r nx : Nat} (C : DevCheck) (ar : Ar α) (N : Netlist n r nx)
    (I : Inputs α) (M : Mos n r) : l1lam ar (devIn C ar N I M) = lamOf ar N I M := by
  obtain ⟨name, pol, d, g, s, b, wl, l⟩ := M
  simp only [l1lam, devIn, lamOf]
  cases (N.tech pol).lambda0 <;> rfl

theorem devForms_level1t {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx)
    (I : Inputs α) : devForms level1t ar N I = N.mosList.map (devDV ar N I) := by
  simp only [devForms, dv_level1t]

theorem mosJ_level1t {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (L0 j : Nat) (M : Mos n r) (dv : α × α) (tag : Region) :
    mosJ level1t ar N I L0 j M dv tag = NetCheck.mosJ ar N I L0 j M dv tag := by
  have hl := fun C => l1lam_devIn C ar N I M
  obtain ⟨name, pol, d, g, s, b, wl, l⟩ := M
  cases tag <;> cases pol <;>
    simp (config := {failIfUnchanged := false}) only [mosJ, NetCheck.mosJ, level1t, l1der, hl] <;>
    rfl

theorem mosF_level1t {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (K j : Nat) (M : Mos n r) (dv : α × α) (tag : Region) :
    mosF level1t ar N I K j M dv tag = NetCheck.mosF ar N I K j M dv tag := by
  have hl := fun C => l1lam_devIn C ar N I M
  obtain ⟨name, pol, d, g, s, b, wl, l⟩ := M
  cases tag <;> cases pol <;>
    simp (config := {failIfUnchanged := false}) only [mosF, NetCheck.mosF, level1t, l1cur, hl] <;>
    rfl

theorem mosJs_level1t {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (L0 : Nat) : ∀ j ms dvs ts,
    mosJs level1t ar N I L0 j ms dvs ts = NetCheck.mosJs ar N I L0 j ms dvs ts
  | j, M :: ms, dv :: dvs, t :: ts => by
    simp only [mosJs, NetCheck.mosJs, mosJ_level1t, mosJs_level1t ar N I L0 (j + 1) ms dvs ts]
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | _, _ :: _, _ :: _, [] => rfl

theorem mosFs_level1t {α : Type} {n r nx : Nat} (ar : Ar α) (N : Netlist n r nx) (I : Inputs α)
    (K : Nat) : ∀ j ms dvs ts,
    mosFs level1t ar N I K j ms dvs ts = NetCheck.mosFs ar N I K j ms dvs ts
  | j, M :: ms, dv :: dvs, t :: ts => by
    simp only [mosFs, NetCheck.mosFs, mosF_level1t, mosFs_level1t ar N I K (j + 1) ms dvs ts]
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | _, _ :: _, _ :: _, [] => rfl

theorem circuitForms_level1t {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    circuitForms level1t N B L = NetCheck.circuitForms N B L := by
  simp only [circuitForms, NetCheck.circuitForms, devForms_level1t, mosJs_level1t]

theorem residualForms_level1t {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    residualForms level1t N B L = NetCheck.residualForms N B L := by
  simp only [residualForms, NetCheck.residualForms, devForms_level1t, mosFs_level1t]

theorem regionGuards_level1t : ∀ ts dvs,
    regionGuards level1t ts dvs = NetCheck.regionGuards ts dvs
  | t :: ts, dv :: dvs => by
    simp only [regionGuards, NetCheck.regionGuards, regionGuards_level1t ts dvs]; rfl
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem specsAll_level1t {n r : Nat} (exempt : List String) (dmin margin : Int) :
    ∀ (ms : List (Mos n r)) dvs,
    specsAll level1t exempt dmin margin ms dvs = NetCheck.specsAll exempt dmin margin ms dvs
  | M :: ms, dv :: dvs => by
    simp only [specsAll, NetCheck.specsAll, specsAll_level1t exempt dmin margin ms dvs]; rfl
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem boundB_level1t {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    boundB level1t N B L = NetCheck.boundB N B L := by
  simp only [boundB, NetCheck.boundB, circuitForms_level1t]

theorem residualRho_level1t {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    residualRho level1t N B L = NetCheck.residualRho N B L := by
  simp only [residualRho, NetCheck.residualRho, residualForms_level1t]

theorem nodeBounds_level1t {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData) :
    nodeBounds level1t N B L = NetCheck.nodeBounds N B L := by
  simp only [nodeBounds, NetCheck.nodeBounds, circuitForms_level1t]

theorem checkLeaf_level1t {n r nx : Nat} (N : Netlist n r nx) (B : Box) (L : LeafData)
    (Sp : Spec n) : checkLeaf level1t N B L Sp = NetCheck.checkLeaf N B L Sp := by
  simp only [checkLeaf, NetCheck.checkLeaf, leafStagesOk, NetCheck.leafStagesOk,
    circuitForms_level1t, residualRho_level1t, guardsOk, NetCheck.guardsOk, regionGuards_level1t,
    specsOk, NetCheck.specsOk, specsAll_level1t]

theorem checkTree_level1t {n r nx : Nat} (N : Netlist n r nx) (Sp : Spec n) :
    ∀ k t B, checkTree level1t N Sp k t B = NetCheck.checkTree N Sp k t B
  | _, .leaf d, B => by simp only [checkTree, NetCheck.checkTree, checkLeaf_level1t]
  | 0, .split .., _ => rfl
  | k + 1, .split dim cut lo hi, B => by
    simp only [checkTree, NetCheck.checkTree, checkTree_level1t N Sp k lo,
      checkTree_level1t N Sp k hi]

theorem layoutOk_level1t {n r nx : Nat} (N : Netlist n r nx) : layoutOk level1t N = true := rfl

theorem checkCover_level1t {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (t : Tree) : checkCover level1t N R Sp t = NetCheck.checkCover N R Sp t := by
  simp only [checkCover, NetCheck.checkCover, checkTree_level1t, layoutOk_level1t, Bool.and_true]

/-- Bridge, DC entry point (both checks require `plainVals`, spec §16.6). -/
theorem checkCert_level1t {n r nx : Nat} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (s : String) : checkCert level1t N R Sp s = NetCheck.checkCert N R Sp s := by
  unfold checkCert NetCheck.checkCert
  cases parseCert s <;> simp only [checkCover_level1t]

end NetCheck.Dev
