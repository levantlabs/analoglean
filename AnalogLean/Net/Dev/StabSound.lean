import AnalogLean.Net.Dev.StabLeaf
import AnalogLean.Net.Dev.FreqS2Sound

/-!
# The closed-loop stability check (spec §19) is sound

Over a device contract `Kt : Contract Md Cd` and a capacitance contract `Kc : ContractC Kt Mc`:
a passing `NetCheck.Dev.checkStabCert Cd N R Sp σ s` gives, for every parameter point of the
ranges, the DC solution `v` of the §6 leaf containing it (with the spec and the isolation of the
DC theorem) and `Net.StableAt2M Md Mc N p v σ`.

Per leaf: the tube pass's Jacobian forms enclose `J = DF(v)` at one symbol vector
(`jacParts_enclM`), every admissible `C` lies in the box `capCR` (`capAdmM_boxM`, `capCR_okM`),
and `Stab.yOk_sound` turns the verdict into `PencilStable J C σ`.
-/

namespace NetSound

open NetCheck Net Matrix NetCheck.Dev NetSound.Stab

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck} (Kt : Contract Md Cd) {Mc : CapModel Md}
  (Kc : ContractC Kt Mc)

/-- Every leaf of a stability tree over box `B` satisfies `ok`. -/
def YTree.AllLeaves {m : ℕ} (ok : IBox m → LeafData → YData → Prop) : YTree → IBox m → Prop
  | .leaf d y, B => ok B d y
  | .split dim cut lo hi, B =>
      dim < m ∧ YTree.AllLeaves ok lo (B.lower dim cut) ∧ YTree.AllLeaves ok hi (B.upper dim cut)

/-- Cover: every point of the root box lies in the box of some leaf satisfying `ok`. -/
theorem YTree.cover {m : ℕ} (ok : IBox m → LeafData → YData → Prop) (tr : YTree) :
    ∀ (B : IBox m), YTree.AllLeaves ok tr B → ∀ x, B.toBox.Mem x →
      ∃ B' d y, ok B' d y ∧ B'.toBox.Mem x := by
  induction tr with
  | leaf d y => intro B h x hx; exact ⟨B, d, y, h, hx⟩
  | split dim cut l h ihl ihh =>
    intro B hB x hx
    obtain ⟨hdim, hl, hh⟩ := hB
    rcases le_total (x ⟨dim, hdim⟩) (ofFx cut) with hxt | hxt
    · refine ihl _ hl x fun k => ?_
      by_cases hk : k.val = dim
      · have hk' : k = ⟨dim, hdim⟩ := Fin.ext hk
        subst hk'
        simp only [IBox.toBox, IBox.lower]
        exact ⟨(hx _).1, hxt⟩
      · simp only [IBox.toBox, IBox.lower, hk, ↓reduceIte]
        exact hx k
    · refine ihh _ hh x fun k => ?_
      by_cases hk : k.val = dim
      · have hk' : k = ⟨dim, hdim⟩ := Fin.ext hk
        subst hk'
        simp only [IBox.toBox, IBox.upper]
        exact ⟨hxt, (hx _).2⟩
      · simp only [IBox.toBox, IBox.upper, hk, ↓reduceIte]
        exact hx k

theorem checkYTree_allLeaves (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n) (sg : ℚ) :
    ∀ (k : ℕ) (t : YTree) (B : NetCheck.Box), Dev.checkYTree Cd N Sp sg k t B = true →
      B.length = 7 + nx →
      YTree.AllLeaves (fun IB d y => Dev.checkStabLeaf Cd N (boxOf IB) d Sp sg y = true) t
        (ibox (7 + nx) B)
  | _, .leaf d y, B, h, hl => by
    simp only [YTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkYTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkYTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkYTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkYTree_allLeaves Cd N Sp sg k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkYTree_allLeaves Cd N Sp sg k hi _ hhi (by rw [upperBox_length, hl])

include Kc in
/-- **The stability stage of a leaf is sound**: at every point of the tube where the guards
hold, the tagged Jacobian is pencil-stable with every admissible capacitance matrix. -/
theorem stabLeafOk_soundM {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {sg : ℚ}
    {y : YData} (hL : LeafOK N B L) (hsg : 0 ≤ sg) (h : Dev.stabLeafOk Cd N B L sg y = true)
    {p : Params nx} (hp : InBox B p) {y' : Fin n → ℝ} (hy : y' ∈ tube (leafCert N B L).w)
    (hG : GuardsM Kt N p L.regions ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y'))
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : CapAdmM Md Mc N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y') C) :
    PencilStable (jacMM Kt N p L.regions ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y'))
      C sg := by
  simp only [Dev.stabLeafOk, Bool.and_eq_true] at h
  obtain ⟨-, hy'⟩ := h
  obtain ⟨σ', hσ', -, hJ, -⟩ := jacParts_enclM Kt hL hp hy
  obtain ⟨hP, hJa⟩ := jforms_decomp hσ' hJ
  have hbox := capAdmM_boxM Kc N p L.regions _ hG C hC
  have hCR := capCR_okM Kc N L.regions
  have hC' : Dom (C - rm n (Dev.capCR Cd N L.regions).1) (rm n (Dev.capCR Cd N L.regions).2) := by
    intro i k
    simp only [Matrix.sub_apply, rm, Stab.ent, (hCR i k).1, (hCR i k).2]
    exact hbox i k
  exact yOk_sound hsg hy' _ C σ' (fun s => hσ' s) hP hJa hC'

include Kt Kc in
/-- **The stability checker is sound** (cover form). -/
theorem checkCoverStab_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (sg : ℚ)
    (t : YTree) (h : Dev.checkCoverStab Cd N R Sp sg t = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      StableAt2M Md Mc N p v sg := by
  simp only [Dev.checkCoverStab, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hR⟩, hn⟩, hsg⟩, hcn⟩, hcp⟩, ht⟩ := h
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨IB, d, y, hc, hmem⟩ := YTree.cover _ t _
    (checkYTree_allLeaves Cd N Sp sg _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  simp only [Dev.checkStabLeaf, Bool.and_eq_true] at hc
  obtain ⟨hlf, hst⟩ := hc
  have hst' : structureOk N (boxOf IB) d Sp = true := by
    simp only [Dev.checkLeaf, Bool.and_eq_true] at hlf; exact hlf.1
  have hL := LeafOK.of_structureOk hst'
  have hX := xNonneg_of_leaf hL hcn hcp
  have hS := checkLeaf_soundM Kt hlf
  have hmem' : (ibox (7 + nx) (boxOf IB)).toBox.Mem p.toVec := by rw [ibox_boxOf]; exact hmem
  have hp' : InBox (boxOf IB) p := hmem'
  obtain ⟨yv, hy, hsol, hin, huniq⟩ := leaf_unique_in_tubeM Kt N Sp _ _ hS p hmem'
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := hS
  have hty := (hall p hmem').2 yv hy
  set L := leafCert N (boxOf IB) d
  refine ⟨L.centre N.T0 p + yv, hsol, hty.2.1, fun v' hv' hnear => ?_,
    hn, hsg, hsol, capAdmM_nonemptyM Kc N p _ hX,
    fderiv ℝ (residualTagM Kt N p d.regions) (L.centre N.T0 p + yv),
    residualM_hasFDerivAt Kt N p d.regions _ hty.1,
    fun C hC => stabLeafOk_soundM Kt Kc hL hsg hst hp' hy hty.1 C hC⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w yv (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - yv i| = |v' i - (L.centre N.T0 p i + yv i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := by simpa using this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using hv')
  rw [← this]; simp

include Kt Kc in
/-- **The stability checker is sound** (certificate text `NC6`). -/
theorem checkStabCert_soundM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (sg : ℚ)
    (s : String) (h : Dev.checkStabCert Cd N R Sp sg s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      StableAt2M Md Mc N p v sg := by
  unfold Dev.checkStabCert at h
  split at h
  · exact checkCoverStab_soundM Kt Kc N R Sp sg _ h
  · exact absurd h (by simp)

/-- **The stability checker is sound**, reference model (`Net.StableAt2`). -/
theorem checkStabCert_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (sg : ℚ)
    (s : String) (h : Dev.checkStabCert Dev.level1t N R Sp sg s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      StableAt2 N p v sg := by
  obtain ⟨hne, hall⟩ := checkStabCert_soundM level1tContract level1tContractC N R Sp sg s h
  refine ⟨hne, fun p hp => ?_⟩
  obtain ⟨v, h1, h2, h3, h4⟩ := hall p hp
  exact ⟨v, h1, h2, h3, (stableAt2M_level1t N p v sg).1 h4⟩

end NetSound
