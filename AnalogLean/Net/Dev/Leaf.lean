import AnalogLean.Net.Dev.Jacobian
import AnalogLean.Net.Dev.Theorems
import AnalogLean.Net.Sound.Leaf
import AnalogLean.Net.Sound.Nonempty

/-!
# The generic DC check is sound under a device contract

`checkCert_soundM Kt`: for any device model `Md`, checker record `Cd` and contract
`Kt : Contract Md Cd`, a passing
`NetCheck.Dev.checkCert Cd` gives, at every parameter point of the ranges, a DC solution under
`Md` that meets the specs under `Md` and is the only one within `Sp.rad` of it. The proof is
`Sound/Leaf.lean`'s with the contract's lemmas in place of `Level1T`'s; the matrix stages,
windows, radius and cover are the original lemmas.
-/

namespace NetSound

open NetCheck Net NetCheck.Dev Matrix

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

theorem regionGuards_memD (f : Mos n r → NetCheck.Form × NetCheck.Form) :
    ∀ (ms : List (Mos n r)) (ts : List Region) (M : Mos n r) (t : Region), (M, t) ∈ ms.zip ts →
      ∀ x ∈ Cd.guards t (f M), x ∈ Dev.regionGuards Cd ts (ms.map f)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | M' :: ms, t' :: ts, M, t, h => by
    intro x hx
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.map_cons, Dev.regionGuards, List.mem_append]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inl hx
    · exact Or.inr (regionGuards_memD f ms ts M t h x hx)

theorem specsAll_memD (ex : List String) (dm mg : ℤ)
    (f : Mos n r → NetCheck.Form × NetCheck.Form) :
    ∀ ms : List (Mos n r), Dev.specsAll Cd ex dm mg ms (ms.map f) = true →
      ∀ M ∈ ms, Dev.specAt Cd ex dm mg M (f M) = true
  | [], _ => by simp
  | M :: ms, h => by
    simp only [List.map_cons, Dev.specsAll, Bool.and_eq_true] at h
    intro M' hM'
    rcases List.mem_cons.mp hM' with rfl | hm
    · exact h.1
    · exact specsAll_memD ex dm mg f ms h.2 M' hm

section Inputs

variable (Kt : Contract Md Cd)
  {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} {I : Inputs NetCheck.Form}
  {σ : ℕ → ℝ} {L0 Lt : ℕ}

/-- §6.3 on any tube pass under the contract. -/
theorem guards_of_inputsM {regs : List Region} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hmos : ∀ M ∈ N₀.mosList, mosOk M = true) (hlen : regs.length = N₀.mosList.length)
    (hg : ∀ x ∈ Dev.regionGuards Cd regs (Dev.devForms Cd (tubeAr L0 Lt) N₀ I), 0 < x) :
    GuardsM Kt N₀ p₀ regs v := by
  intro et het
  rcases het' : et.1 with ⟨name, model, pol, d, g, s, b, wl, l⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
  · set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
    have hMt := mem_zip_expandTags N₀.elems regs hlen et het M (by rw [het']; rfl)
    have hM : M ∈ N₀.mosList := (List.of_mem_zip hMt).1
    obtain ⟨hd, hv, -⟩ := Kt.forms_ok (tubeAr_ok hσ L0 Lt)
      (devInOK_of_inputsOK Kt (tubeAr_ok hσ L0 Lt) hI (hmos M hM))
    exact Kt.guards_ok hσ hd hv fun x hx => hg x
      (regionGuards_memD (fun M => Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M))
        N₀.mosList regs M et.2 hMt x hx)
  all_goals simp [elemGuardM]

include Kt in
/-- §6.7 on any tube pass under the contract. -/
theorem headroom_of_inputsM {Sp : Spec n} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v)
    (hmos : ∀ M ∈ N₀.mosList, mosOk M = true)
    (hs : Dev.specsAll Cd Sp.triodeByDesign (fromRatioUp Sp.dMin.num Sp.dMin.den)
      (fromRatioUp Sp.margin.num Sp.margin.den) N₀.mosList
      (Dev.devForms Cd (tubeAr L0 Lt) N₀ I) = true) :
    ∀ e ∈ N₀.elems, MeetsHeadroomM Md N₀ Sp p₀ (volt N₀ p₀ v) e := by
  intro e he
  rcases e with ⟨name, model, pol, d, g, s, b, wl, l⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
  all_goals try trivial
  set M : Mos n r := ⟨name, pol, d, g, s, b, wl, l⟩
  have hM : M ∈ N₀.mosList := List.mem_filterMap.mpr ⟨_, he, rfl⟩
  obtain ⟨hd, hv, -⟩ := Kt.forms_ok (tubeAr_ok hσ L0 Lt)
    (devInOK_of_inputsOK Kt (tubeAr_ok hσ L0 Lt) hI (hmos M hM))
  have hsp := specsAll_memD (Cd := Cd) _ _ _
    (fun M => Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) N₀.mosList hs M hM
  simp only [Dev.specAt, Bool.or_eq_true] at hsp
  rcases hsp with hx | hsp
  · exact Or.inl (by simpa using hx)
  · right
    show ((Sp.dMin : ℚ) : ℝ) ≤ Md.vdsat (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T
        (mosBias M (volt N₀ p₀ v)) ∧
      Md.vdsat (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) +
        ((Sp.margin : ℚ) : ℝ) ≤ (mosBias M (volt N₀ p₀ v)).vds
    have key : ofFx (fromRatioUp Sp.dMin.num Sp.dMin.den) ≤
          Md.vdsat (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) ∧
        Md.vdsat (devP Md N₀ p₀ M.pol M.wl M.l) p₀.T (mosBias M (volt N₀ p₀ v)) +
          ofFx (fromRatioUp Sp.margin.num Sp.margin.den) ≤ (mosBias M (volt N₀ p₀ v)).vds :=
      Kt.spec_ok hσ hd hv hsp
    have hden : ∀ q : ℚ, (0 : ℤ) < (q.den : ℤ) := fun q => by exact_mod_cast q.den_pos
    have e1 := le_fromRatioUp Sp.dMin.num (hden Sp.dMin)
    have e2 := le_fromRatioUp Sp.margin.num (hden Sp.margin)
    rw [← rat_cast_eq] at e1 e2
    exact ⟨e1.trans key.1, by linarith [key.2]⟩

end Inputs

/-- The matrix `B = B2 / D²` of a leaf of the generic check. -/
noncomputable def leafBmD (Cd : DevCheck) (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    Matrix (Fin n) (Fin n) ℝ := fun i k =>
  ((((boundBOf n (tubeLt N) L.C (Dev.circuitForms Cd N B L).jac).getD i.val []).getD k.val 0 :
    ℤ) : ℝ) / 10 ^ 24

/-- The residual bound `ρ = ρ2 / D²` of a leaf of the generic check. -/
noncomputable def leafRhoD (Cd : DevCheck) (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    Fin n → ℝ :=
  fun i => (((Dev.residualRho Cd N B L).getD i.val 0 : ℤ) : ℝ) / 10 ^ 24

/-- **Leaf soundness under the contract.** -/
theorem checkLeaf_soundM (Kt : Contract Md Cd) {N : Netlist n r nx}
    {B : NetCheck.Box} {L : LeafData} {Sp : Spec n} (h : Dev.checkLeaf Cd N B L Sp = true) :
    LeafSemM Kt N Sp (ibox (7 + nx) B).toBox (leafCert N B L) := by
  simp only [Dev.checkLeaf, Bool.and_eq_true] at h
  obtain ⟨hst, hstg⟩ := h
  have hL := LeafOK.of_structureOk hst
  have hcs : claimShapeOk Sp = true := by
    simp only [structureOk, Bool.and_eq_true] at hst; exact hst.2
  simp only [Dev.leafStagesOk, Bool.and_eq_true] at hstg
  obtain ⟨⟨⟨⟨hg, hc⟩, hsm⟩, hsp⟩, hcl⟩ := hstg
  simp only [contractionOk, selfMapOk, claimOk, List.all_eq_true, List.mem_range,
    Bool.and_eq_true] at hc hsm hcl
  have hwpos : ∀ i, 0 < (leafCert N B L).w i := fun i =>
    div_pos (by exact_mod_cast hL.w_pos i i.isLt) (by norm_num)
  have hrow : ∀ i : Fin n, ((boundBOf n (tubeLt N) L.C (Dev.circuitForms Cd N B L).jac).getD
      i.val []).length = n := fun i => boundBOf_row_length _ _ _ i.isLt
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  have hX : (Dev.circuitForms Cd N B L).X = (tubeInputs N B L (tubeLt N)).X := rfl
  refine ⟨hwpos, by show (9 / 10 : ℝ) < 1; norm_num, by show (0 : ℝ) ≤ 1 / 10; norm_num,
    claimShapeOk_rad hcs, fun i => ?_, leafBmD Cd N B L, leafRhoD Cd N B L, fun i => ?_,
    fun i => ?_, fun p hp => ?_⟩
  · -- radius
    rw [Spec.rad_eq]
    exact radiusAt_sound (hcl i i.isLt).2
  · -- contraction
    simp only [Matrix.mulVec, dotProduct, leafBmD]
    exact contractionAt_sound (hrow i) hL.w_length (hc i i.isLt)
  · -- self-map
    simp only [Matrix.mulVec, dotProduct, leafBmD, leafRhoD]
    exact selfMapAt_sound (hrow i) hL.w_length (hsm i i.isLt)
  · have hp' : InBox B p := hp
    have hG : ∀ y ∈ tube (leafCert N B L).w, GuardsM Kt N p L.regions (ctr N B L p + y) := by
      intro y hy
      simp only [Dev.guardsOk, List.all_eq_true, decide_eq_true_eq] at hg
      exact guards_of_inputsM Kt (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLt N)) hmos hL.regions_length hg
    have h0 : (0 : Fin n → ℝ) ∈ tube (leafCert N B L).w := fun i => by
      simpa using (hwpos i).le
    refine ⟨fun i => ?_, fun y hy => ⟨hG y hy, ⟨fun i => ?_, ?_⟩, fun i k => ?_⟩⟩
    · -- residual at the centre
      have hG0 := hG 0 h0
      rw [add_zero] at hG0
      have hres : residualM Md N p (ctr N B L p) =
          residualTagM Kt N p L.regions (ctr N B L p) :=
        (residualM_eventuallyEq Kt N p L.regions _ hG0).eq_of_nhds
      obtain ⟨σ, hσ, -, ent, hmap, hent, hsum⟩ := resPass_encl_genM Kt (resVal_val hL hp')
        (resInputs_ok hL hp' (resK nx + N.mosList.length)) (by omega) hmos L.regions
      have hmap' : ent.map (fun e => (e.1, e.2.1)) = Dev.residualForms Cd N B L := hmap
      show |(Matrix.mulVec (leafCert N B L).C (residualM Md N p (ctr N B L p))) i| ≤ _
      rw [hres]
      simp only [Matrix.mulVec, dotProduct, leafRhoD, Dev.residualRho, ← hmap', ← hsum]
      exact residualRhoOf_sound hσ L.C _ _ ent hent i
    · -- windows
      have hXi := (tubeInputs_ok hL hp' hy (tubeLt N)).X i
      have hw := (hcl i i.isLt).1
      rw [hX, getD_eq_of_lt _ (tubeAr (tubeL0 n nx) (tubeLt N)).zero
        (by rw [tubeX_length hL]; exact i.isLt)] at hw
      have := windowAt_sound (tubeVal_val hL hp' hy) hXi.1 hw
      rw [Spec.lo_eq, Spec.hi_eq]
      exact this
    · -- headroom
      simp only [Dev.specsOk] at hsp
      exact headroom_of_inputsM Kt (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLt N)) hmos hsp
    · -- the Jacobian bound
      obtain ⟨σ, hσ, -, ⟨ent, hmap, hent, hsum⟩, -⟩ := jacOf_encl_genM Kt
        (tubeVal_val hL hp' hy) (tubeInputs_ok hL hp' hy (tubeLt N)) (by simp [tubeLt]) hmos
        L.regions
      have hmap' : ent.map (fun e => (e.1, e.2.1, e.2.2.1)) = (Dev.circuitForms Cd N B L).jac :=
        hmap
      show |(if i = k then (1 : ℝ) else 0) - (Matrix.mulVec (leafCert N B L).C _) i| ≤
        leafBmD Cd N B L i k
      simp only [Matrix.mulVec, dotProduct, leafBmD, ← hmap']
      refine le_of_eq_of_le ?_
        (boundBOf_sound hσ L.C _ ent (fun e he => ⟨(hent e he).1, (hent e he).2.2⟩) i k)
      congr 2
      exact Finset.sum_congr rfl fun l _ => congrArg _ (hsum l k).symm

theorem checkTree_allLeavesD (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n) :
    ∀ (k : ℕ) (t : Tree) (B : NetCheck.Box), Dev.checkTree Cd N Sp k t B = true →
      B.length = 7 + nx →
      Tree.AllLeaves (fun IB d => Dev.checkLeaf Cd N (boxOf IB) d Sp = true) t (ibox (7 + nx) B)
  | _, .leaf d, B, h, hl => by
    simp only [Tree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkTree_allLeavesD Cd N Sp k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkTree_allLeavesD Cd N Sp k hi _ hhi (by rw [upperBox_length, hl])

/-- **The generic cover check is sound under the contract.** -/
theorem checkCover_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (t : Tree) (h : Dev.checkCover Cd N R Sp t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      ∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  simp only [Dev.checkCover, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hR⟩, ht⟩ := h
  refine dc_solution_isolated_of_checkM Kt N R Sp
    (fun N' IB d Sp' => Dev.checkLeaf Cd N' (boxOf IB) d Sp')
    (fun IB d => leafCert N (boxOf IB) d) (fun IB d hc => ?_) (ibox (7 + nx) (rootBox R))
    (rootBox_mem hR) t (checkTree_allLeavesD Cd N Sp _ t _ ht (rootBox_length hR))
  have := checkLeaf_soundM Kt hc
  rwa [ibox_boxOf] at this

/-- **The generic certificate check is sound under the contract.** -/
theorem checkCert_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (s : String) (h : Dev.checkCert Cd N R Sp s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      ∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  unfold Dev.checkCert at h
  split at h
  · exact checkCover_soundM Kt N R Sp _ h
  · exact absurd h (by simp)

theorem checkCert_nonemptyD {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {s : String}
    (h : Dev.checkCert Cd N R Sp s = true) : ∃ p : Params nx, p.In R := by
  unfold Dev.checkCert at h
  split at h
  · simp only [Dev.checkCover, Bool.and_eq_true] at h
    exact exists_in_of_rangesOk h.1.2
  · exact absurd h (by simp)

/-- `checkCert_soundM` with non-emptiness of the ranges in the conclusion. -/
theorem checkCert_soundM_nonvacuous (Kt : Contract Md Cd)
    (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (s : String)
    (h : Dev.checkCert Cd N R Sp s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      ∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  ⟨checkCert_nonemptyD h, checkCert_soundM Kt N R Sp s h⟩

end NetSound
