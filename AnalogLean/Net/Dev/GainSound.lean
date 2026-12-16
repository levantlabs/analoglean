import AnalogLean.Net.Dev.GainNet
import AnalogLean.Net.Dev.Leaf
import AnalogLean.Net.Sound.Gain

/-!
# The generic gain check is sound under a device contract

`Sound/GainRHS.lean`, the second half of `Sound/GainForms.lean` and `Sound/Gain.lean` over the
record `Cd` and a contract `Kt : Contract Md Cd`: the right-hand side `extR` encloses
`−extDerM` (`extR_okM`), the broken and unbroken tube passes (`brkJac_enclM`,
`jacParts_enclM`), the gain leaf (`checkGainLeaf_soundM`) and the final `checkGCert_soundM`.
The integer comparisons (`bm_bound`, `gainRows_sound`, `gainMin_sound`, `gainRg_sound`) and the
linear elements' entries are the original lemmas.
-/

namespace NetSound

open NetCheck Net Matrix NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

section Node

variable (Kt : Contract Md Cd) {Lt : ℕ} {σ : ℕ → ℝ}

theorem mosRs_okM {N₀ : Netlist n r nx} {p₀ : Params nx} {x : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {L0 : ℕ} (v : Node n r) :
    ∀ (ms : List (Mos n r)) (ts : List Region) (j : ℕ),
      PartsAllD Kt σ Lt N₀ p₀ x I L0 j ms ts →
      ROK (n := n) Lt σ (Dev.mosRs Cd N₀ I L0 Lt v j ms
          (ms.map fun M => Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) ts)
        (fun i => -((ms.zip ts).map (fun Mt =>
          mosColM Kt N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE v) i.val)).sum)
  | [], ts, j, _ => ROK.nil.congr (funext fun i => by cases ts <;> simp)
  | M :: ms, [], j, _ => ROK.nil.congr (funext fun i => by simp)
  | M :: ms, t :: ts, j, hP => by
    obtain ⟨hM, hrest⟩ := hP
    simp only [List.map_cons, Dev.mosRs]
    have ih := mosRs_okM v ms ts (j + 1) hrest
    by_cases ht : t = .cutoff
    · subst ht
      have h0 : Dev.mosParts Cd N₀ I L0 Lt j M
          (Cd.dv (tubeAr L0 Lt) (devIn Cd (tubeAr L0 Lt) N₀ I M)) .cutoff = none := rfl
      rw [h0]
      refine (ROK.append (ROK.nil (n := n)) ih).congr (funext fun i => ?_)
      simp [mosColM_cutoff]
    · rw [mosParts_eqD _ _ _ _ _ _ _ ht]
      refine (ROK.append (mosR_ok v M (hM ht)) ih).congr (funext fun i => ?_)
      simp only [Pi.add_apply, List.zip_cons_cons, List.map_cons, List.sum_cons, mosColM]
      ring

theorem nodeR_okM {N₀ : Netlist n r nx} {p₀ : Params nx} {x : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {L0 : ℕ} {regs : List Region}
    (hP : PartsAllD Kt σ Lt N₀ p₀ x I L0 0 N₀.mosList regs) (v : Node n r) (hv : v.idx = none) :
    ROK (n := n) Lt σ (Dev.nodeR Cd N₀ I L0 Lt (Dev.devForms Cd (tubeAr L0 Lt) N₀ I) regs v)
      (fun i => -(((N₀.mosList.zip regs).map (fun Mt =>
          mosColM Kt N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE v) i.val)).sum +
        (N₀.elems.map (resCol v i.val)).sum)) := by
  refine (ROK.append (mosRs_okM Kt v _ _ 0 hP)
    (ROK.flatMap _ _ N₀.elems fun e _ => elemR_ok (Lt := Lt) (σ := σ) v hv e)).congr
    (funext fun i => ?_)
  simp only [Pi.add_apply, list_sum_map_neg, neg_add]

end Node

theorem mosColM_rails (Kt : Contract Md Cd) (N : Netlist n r nx) (p : Params nx)
    (V : Node n r → ℝ) (k : Fin nx) (M : Mos n r) (tag : Region) (i : ℕ) :
    ∑ j : Fin r, (if N.railVal j = .ext k then (1 : ℝ) else 0) *
        mosColM Kt N p V M tag (nodeE (.rail j)) i = mosColM Kt N p V M tag (extW N k) i := by
  simp only [mosColM, ← extW_eq N k, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The right-hand side of external parameter `k`** under the contract. -/
theorem extR_okM (Kt : Contract Md Cd) {Lt : ℕ} {σ : ℕ → ℝ} {N₀ : Netlist n r nx}
    {p₀ : Params nx} {x : Fin n → ℝ} {I : Inputs NetCheck.Form} {L0 : ℕ} {regs : List Region}
    (hP : PartsAllD Kt σ Lt N₀ p₀ x I L0 0 N₀.mosList regs) (k : Fin nx)
    (hk : ExtFree Md N₀ k.val) :
    ROK (n := n) Lt σ (Dev.extR Cd N₀ I L0 Lt (Dev.devForms Cd (tubeAr L0 Lt) N₀ I) regs k.val)
      (fun i => -extDerM Kt N₀ p₀ regs x k i) := by
  have h1 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n)
    (fun j => if (N₀.railVal j).isExt k.val = true then
      Dev.nodeR Cd N₀ I L0 Lt (Dev.devForms Cd (tubeAr L0 Lt) N₀ I) regs (.rail j) else [])
    (fun j i => if (N₀.railVal j).isExt k.val = true then
      -(((N₀.mosList.zip regs).map (fun Mt =>
          mosColM Kt N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE (.rail j)) i.val)).sum +
        (N₀.elems.map (resCol (.rail j) i.val)).sum) else 0)
    (List.finRange r) (fun j _ => ROK.ite fun _ => nodeR_okM Kt hP (.rail j) rfl)
  have h2 := ROK.flatMap (Lt := Lt) (σ := σ) (n := n) (isrcR Lt k.val) _ N₀.elems
    fun e _ => isrcR_ok k e
  refine (ROK.append h1 h2).congr (funext fun i => ?_)
  rw [extDerM_eq _ _ _ _ _ _ hk]
  simp only [Pi.add_apply]
  rw [← Fin.sum_univ_def]
  have e1 : ∀ j : Fin r, (if (N₀.railVal j).isExt k.val = true then
      -(((N₀.mosList.zip regs).map (fun Mt =>
          mosColM Kt N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE (.rail j)) i.val)).sum +
        (N₀.elems.map (resCol (.rail j) i.val)).sum) else 0) =
      -((if N₀.railVal j = .ext k then (1 : ℝ) else 0) *
        ((N₀.mosList.zip regs).map (fun Mt =>
          mosColM Kt N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE (.rail j)) i.val)).sum +
       (if N₀.railVal j = .ext k then (1 : ℝ) else 0) *
        (N₀.elems.map (resCol (.rail j) i.val)).sum) := fun j => by
    by_cases h : N₀.railVal j = .ext k
    · have h' : (N₀.railVal j).isExt k.val = true := (isExt_iff _ k).mpr h
      simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]; ring
    · have h' : ¬ (N₀.railVal j).isExt k.val = true := fun h'' => h ((isExt_iff _ k).mp h'')
      simp only [h', Bool.false_eq_true, ↓reduceIte]; simp only [h, ↓reduceIte]; ring
  simp only [e1, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [sum_fin_list_comm (fun j => if N₀.railVal j = .ext k then (1 : ℝ) else 0)
      (fun (Mt : Mos n r × Region) (j : Fin r) =>
        mosColM Kt N₀ p₀ (volt N₀ p₀ x) Mt.1 Mt.2 (nodeE (.rail j)) i.val),
    sum_fin_list_comm (fun j => if N₀.railVal j = .ext k then (1 : ℝ) else 0)
      (fun (e : Elem n r nx) (j : Fin r) => resCol (.rail j) i.val e)]
  simp only [mosColM_rails, resCol_rails]
  have e2 : (N₀.elems.map (linCol N₀ k i.val)).sum =
      (N₀.elems.map (fun e => match e with
        | .res _ a b g => (ind a i.val - ind b i.val) * ((g : ℝ) * (extW N₀ k a - extW N₀ k b))
        | _ => 0)).sum +
      (N₀.elems.map (fun e => match e with
        | .isrc _ a b val => (ind a i.val - ind b i.val) * srcW k val
        | _ => 0)).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    cases e <;> simp [linCol]
  rw [e2]
  simp only [list_sum_map_neg]
  ring_nf
  rfl

section LeafBroken

variable (Kt : Contract Md Cd)
  {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

/-- Form 1, the matrix `M = J'` of the generic check under the contract. -/
theorem brkJac_enclM (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) (dev : String) (g : Fin n) :
    let L0 := tubeL0 n nx
    let Lt := tubeLt N
    let N' := N.breakAt dev
    let I' := brkInputs L0 (gainInputs N B L) g.val
    let x := (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = tubeVal N B L p y s) ∧
      JOK Lt σ' (Dev.brkJac Cd N dev g.val B L)
        (fun i k => jacMM Kt N' (p.snocExt (x g)) L.regions x i k) ∧
      PartsAllD Kt σ' Lt N' (p.snocExt (x g)) x I' L0 0 N'.mosList L.regions := by
  intro L0 Lt N' I' x
  have hσ := tubeVal_val hL hp hy
  have hI : InputsOK (tubeAr L0 Lt) (TubeG (tubeVal N B L p y) L0) (gainInputs N B L) N p x :=
    tubeInputs_ok hL hp hy Lt
  have hI' : InputsOK (tubeAr L0 Lt) (TubeG (tubeVal N B L p y) L0) I' N' (p.snocExt (x g)) x :=
    inputsOK_breakAt hI (tubeInputs_P_length hL Lt) (tubeAr_ok hσ L0 Lt).zero dev g _ (hI.X g)
  have hLt : L0 ≤ Lt := by simp [L0, Lt, tubeLt]
  exact jacOf_encl_genM Kt hσ hI' hLt (mosOk_breakAt dev (fun M hM => hL.mosOk hM)) L.regions

/-- Form 2, the matrix `M = J` with the lifted partials, under the contract. -/
theorem jacParts_enclM (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) :
    let L0 := tubeL0 n nx
    let Lt := tubeLt N
    let I := gainInputs N B L
    let x := (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y
    ∃ σ' : ℕ → ℝ, Val σ' ∧ (∀ s < L0, σ' s = tubeVal N B L p y s) ∧
      JOK Lt σ' (Dev.circuitForms Cd N B L).jac (fun i k => jacMM Kt N p L.regions x i k) ∧
      PartsAllD Kt σ' Lt N p x I L0 0 N.mosList L.regions := by
  intro L0 Lt I x
  have hLt : L0 ≤ Lt := by simp [L0, Lt, tubeLt]
  exact jacOf_encl_genM Kt (tubeVal_val hL hp hy) (tubeInputs_ok hL hp hy Lt) hLt
    (fun M hM => hL.mosOk hM) L.regions

end LeafBroken

/-- **Gain leaf soundness under the contract.** -/
theorem checkGainLeaf_soundM (Kt : Contract Md Cd) {N : Netlist n r nx}
    {G : GainSpec n} {B : NetCheck.Box} {L : LeafData} {gd : GainData} (hL : LeafOK N B L)
    (hm : Dev.gainModelOk Cd N G = true) (h : Dev.checkGainLeaf Cd N G B L gd = true) :
    GainLeafSemM Kt N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) := by
  simp only [Dev.checkGainLeaf, Bool.and_eq_true] at h
  obtain ⟨⟨hst, hrows⟩, hmin⟩ := h
  obtain ⟨hwl, hwp, hspec⟩ := gainStructureOk_spec hst
  have hmin' := of_decide_eq_true hmin
  have hrow := gainRowsOk_spec hrows
  cases hk : G.kind with
  | transfer src o =>
    obtain ⟨hsrc, hlam0⟩ := gainSpecOk_transfer hk hspec
    have hlam : ExtFree Md N src :=
      extFree_of Kt hlam0 (by simpa only [Dev.gainModelOk, hk] using hm)
    have hM : Dev.gainM Cd N G B L = (Dev.circuitForms Cd N B L).jac := by
      simp only [Dev.gainM, hk]
    have hR : Dev.gainR Cd N G B L = Dev.srcR Cd N src B L := by simp only [Dev.gainR, hk]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk] at hmin'
    obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLt N) gd _ _ hwl hrow
    refine ⟨gainW_pos gd hwp, by show (9 / 10 : ℝ) < 1; norm_num, _, rOf _, hBq, hself, ?_⟩
    simp only [hk]
    refine ⟨hsrc, hlam, ?_, fun p hp y hy => ?_⟩
    · have h := gainMin_sound hmin'
      simp only [ofFx] at h
      push_cast at h
      rw [gainSign_cast] at h
      simp only [GainCert.ofData, ofFx]
      linarith
    · obtain ⟨σ', hσ', -, hJ, hP⟩ := jacParts_enclM Kt hL hp hy
      exact ⟨fun i k => bm_bound hσ' gd hJ i k,
        fun i => gainRg_sound hσ' gd hJ (extR_okM Kt hP ⟨src, hsrc⟩ hlam) i⟩
  | loop dev =>
    obtain ⟨g, hb⟩ := gainSpecOk_loop hk hspec
    have hM : Dev.gainM Cd N G B L = Dev.brkJac Cd N dev g.val B L := by
      simp only [Dev.gainM, hk, hb]
    have hR : Dev.gainR Cd N G B L = Dev.brkR Cd N dev g.val B L := by
      simp only [Dev.gainR, hk, hb]
    rw [hM, hR] at hrow
    simp only [gainBound, gainSg, gainOut, hk, hb] at hmin'
    obtain ⟨hBq, hself⟩ := gainRows_sound (tubeLt N) gd _ _ hwl hrow
    refine ⟨gainW_pos gd hwp, by show (9 / 10 : ℝ) < 1; norm_num, _, rOf _, hBq, hself, ?_⟩
    simp only [hk]
    refine ⟨g, hb, ?_, fun p hp y hy => ?_⟩
    · have h := gainMin_sound hmin'
      simp only [ofFx] at h
      push_cast at h
      rw [gainSign_cast] at h
      simp only [GainCert.ofData, ofFx]
      linarith
    · obtain ⟨σ', hσ', -, hJ, hP⟩ := brkJac_enclM Kt hL hp hy dev g
      exact ⟨fun i k => bm_bound hσ' gd hJ i k, fun i => gainRg_sound hσ' gd hJ
        (extR_okM Kt hP (Fin.last nx) (extFree_breakAt_last N dev)) i⟩

theorem checkGLeaf_soundM (Kt : Contract Md Cd) {N : Netlist n r nx}
    {B : NetCheck.Box} {L : LeafData} {Sp : Spec n} {G : GainSpec n} {gd : GainData}
    (hm : Dev.gainModelOk Cd N G = true) (h : Dev.checkGLeaf Cd N B L Sp G gd = true) :
    LeafSemM Kt N Sp (ibox (7 + nx) B).toBox (leafCert N B L) ∧
      GainLeafSemM Kt N G (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData gd) := by
  simp only [Dev.checkGLeaf, Bool.and_eq_true] at h
  obtain ⟨hdc, hg⟩ := h
  have hst : structureOk N B L Sp = true := by
    simp only [Dev.checkLeaf, Bool.and_eq_true] at hdc; exact hdc.1
  exact ⟨checkLeaf_soundM Kt hdc,
    checkGainLeaf_soundM Kt (LeafOK.of_structureOk hst) hm hg⟩

theorem checkGTree_allLeavesD (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) :
    ∀ (k : ℕ) (t : GTree) (B : NetCheck.Box), Dev.checkGTree Cd N Sp G k t B = true →
      B.length = 7 + nx →
      GTree.AllLeaves (fun IB d g => Dev.checkGLeaf Cd N (boxOf IB) d Sp G g = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g, B, h, hl => by
    simp only [GTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkGTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkGTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkGTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkGTree_allLeavesD Cd N Sp G k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkGTree_allLeavesD Cd N Sp G k hi _ hhi (by rw [upperBox_length, hl])

theorem checkCoverGain_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (t : GTree)
    (h : Dev.checkCoverGain Cd N R Sp G t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v := by
  simp only [Dev.checkCoverGain, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, -⟩, hm⟩, hR⟩, ht⟩ := h
  refine dc_gain_of_checkM Kt N R Sp G (fun IB d g => Dev.checkGLeaf Cd N (boxOf IB) d Sp G g)
    (fun IB d g hc => ?_) (ibox (7 + nx) (rootBox R)) (rootBox_mem hR) t
    (checkGTree_allLeavesD Cd N Sp G _ t _ ht (rootBox_length hR))
  have := checkGLeaf_soundM Kt hm hc
  rw [ibox_boxOf] at this
  exact ⟨_, _, this⟩

/-- **The generic gain certificate check is sound under the contract.** -/
theorem checkGCert_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (s : String)
    (h : Dev.checkGCert Cd N R Sp G s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v := by
  unfold Dev.checkGCert at h
  split at h
  · exact checkCoverGain_soundM Kt N R Sp G _ h
  · exact absurd h (by simp)

theorem checkGCert_soundM_nonvacuous (Kt : Contract Md Cd)
    (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (s : String)
    (h : Dev.checkGCert Cd N R Sp G s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v := by
  refine ⟨?_, checkGCert_soundM Kt N R Sp G s h⟩
  unfold Dev.checkGCert at h
  split at h
  · simp only [Dev.checkCoverGain, Bool.and_eq_true] at h
    exact exists_in_of_rangesOk h.1.2
  · exact absurd h (by simp)

end NetSound
