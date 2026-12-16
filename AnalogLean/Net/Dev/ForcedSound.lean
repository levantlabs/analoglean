import AnalogLean.Net.Dev.ForcedNet
import AnalogLean.Net.Dev.GainSound
import AnalogLean.Net.Sound.Forced
import NetCheck.Dev.Forced

/-!
# The generic forced check is sound under a device contract

`Sound/Forced.lean` over the record `Cd` and a contract `Kt : Contract Md Cd`: every stage is a
generic lemma at the swapped inputs (`InputsOK.swap`, model-free): both passes
(`jacOf_encl_genM`, `resPass_encl_genM`), guards (`guards_of_inputsM`), headroom
(`headroom_of_inputsM`), `J_s` (`JOK.swap`, `extR_okM`); the offset, windows and gain rows are
the original lemmas.
-/

namespace NetSound

open NetCheck Net Matrix NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

/-- **Forced leaf soundness under the contract.** -/
theorem checkForcedLeaf_soundM (Kt : Contract Md Cd) {N : Netlist n r nx}
    {B : NetCheck.Box} {L : LeafData} {S : SolveSpec n} {Sp : Spec n} {G : GainSpec n}
    {g : GainData} (h : Dev.checkForcedLeaf Cd N Sp G S B L g = true) (hk : S.free < nx)
    (hj : S.ref < nx) (hmf : Dev.modelFree Cd N S.free = true) :
    ForcedLeafSemM Kt N Sp G ⟨S.free, hk⟩ ⟨S.ref, hj⟩ S.node ((S.offsetMax : ℚ) : ℝ)
      (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData g) := by
  simp only [Dev.checkForcedLeaf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hst, hg⟩, hc⟩, hsm⟩, hsp⟩, hoff⟩, hcl⟩, hgr⟩, hmin⟩ := h
  simp only [forcedStructureOk, Bool.and_eq_true] at hst
  obtain ⟨⟨⟨hst, hfs⟩, hgs⟩, hgw⟩ := hst
  have hL := LeafOK.of_structureOk hst
  have hcs : claimShapeOk Sp = true := by
    simp only [structureOk, Bool.and_eq_true] at hst; exact hst.2
  obtain ⟨-, hne, -, -, hG, hlf0, -⟩ := forcedSpecOk_spec hfs
  have hlf : ExtFree Md N S.free := extFree_of Kt hlf0 hmf
  have hwl : g.w.length = n := by
    simp only [gainShapeOk, Bool.and_eq_true, beq_iff_eq] at hgs; exact hgs.2
  have hwp : ∀ i < n, 0 < g.w.getD i 0 := by
    simp only [gainWPosOk, List.all_eq_true, decide_eq_true_eq] at hgw
    intro i hi
    have hi' : i < g.w.length := hwl ▸ hi
    rw [List.getD_eq_getElem _ _ hi']
    exact hgw _ (List.getElem_mem hi')
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  simp only [contractionOk, selfMapOk, claimOk, List.all_eq_true, List.mem_range,
    Bool.and_eq_true] at hc hsm hcl
  simp only [Dev.guardsOk, List.all_eq_true, decide_eq_true_eq, Dev.fTube] at hg
  simp only [Dev.specsOk, Dev.fTube] at hsp
  set k : Fin nx := ⟨S.free, hk⟩
  set j : Fin nx := ⟨S.ref, hj⟩
  set o : Fin n := S.node
  set T := Dev.fTube Cd N S B L
  set Js := swapJ o.val T.jac (Dev.fR Cd N S B L)
  have hwpos : ∀ i, 0 < (leafCert N B L).w i := fun i =>
    div_pos (by exact_mod_cast hL.w_pos i i.isLt) (by norm_num)
  have hrow : ∀ i : Fin n, ((boundBOf n (tubeLt N) L.C Js).getD i.val []).length = n :=
    fun i => boundBOf_row_length _ _ _ i.isLt
  obtain ⟨hgBq, hgself⟩ := gainRows_sound (tubeLt N) g T.jac
    (gainRg n (tubeLt N) g T.jac (Dev.fR Cd N S B L)) hwl (gainRowsOk_spec hgr)
  refine ⟨hwpos, by show (9 / 10 : ℝ) < 1; norm_num, by show (0 : ℝ) ≤ 1 / 10; norm_num,
    claimShapeOk_rad hcs, fun i => ?_, gainW_pos g hwp, by show (9 / 10 : ℝ) < 1; norm_num,
    ?_, bmOf n (tubeLt N) L.C Js, fun i => (((Dev.fRho Cd N S B L).getD i.val 0 : ℤ) : ℝ) / 10 ^ 24,
    bmOf n (tubeLt N) g.C T.jac, rOf (gainRg n (tubeLt N) g T.jac (Dev.fR Cd N S B L)),
    fun i => ?_, fun i => ?_, hgBq, hgself, fun p hp => ?_⟩
  · -- radius
    rw [Spec.rad_eq]
    exact radiusAt_sound (hcl i i.isLt).2
  · -- the gain bound
    have hm := gainMin_sound (of_decide_eq_true hmin)
    simp only [gainBound, gainSg, hG, ofFx] at hm
    push_cast at hm
    rw [gainSign_cast] at hm
    simp only [GainCert.ofData, ofFx]
    linarith
  · -- contraction
    simp only [Matrix.mulVec, dotProduct, bmOf]
    exact contractionAt_sound (hrow i) hL.w_length (hc i i.isLt)
  · -- self-map
    simp only [Matrix.mulVec, dotProduct, bmOf]
    exact selfMapAt_sound (hrow i) hL.w_length (hsm i i.isLt)
  · have hp' : InBox B p := hp
    have h0 : (0 : Fin n → ℝ) ∈ tube (leafCert N B L).w := fun i => by
      simpa using (hwpos i).le
    have hguards : ∀ y ∈ tube (leafCert N B L).w,
        GuardsM Kt N (forcedP k o p (ctr N B L p + y)) L.regions
          (forcedV k o p (ctr N B L p + y)) :=
      fun y hy => guards_of_inputsM Kt (tubeVal_val hL hp' hy) (fTubeInputs_ok hL hp' hy hk)
        hmos hL.regions_length hg
    refine ⟨fun i => ?_, fun y hy => ?_⟩
    · -- residual at the centre
      have hG0 := hguards 0 h0
      rw [add_zero] at hG0
      have hres := (residualM_eventuallyEq Kt N _ _ _ hG0).eq_of_nhds
      obtain ⟨σ, hσ, -, ent, hmap, hent, hsum⟩ := resPass_encl_genM Kt (resVal_val hL hp')
        (fResInputs_ok hL hp' hk) (by omega) hmos L.regions
      show |(Matrix.mulVec (leafCert N B L).C
        (residualM Md N (forcedP k o p (ctr N B L p)) (forcedV k o p (ctr N B L p)))) i| ≤ _
      rw [hres]
      have := residualRhoOf_sound hσ L.C _ _ ent hent i
      rw [hmap] at this
      simp only [hsum] at this
      exact this
    · have hσ := tubeVal_val hL hp' hy
      have hI := fTubeInputs_ok (S := S) hL hp' hy hk
      obtain ⟨σ', hσ', -, hJ, hP⟩ := jacOf_encl_genM Kt hσ hI (by simp [tubeL0, tubeLt])
        hmos L.regions
      have hR := extR_okM Kt hP k hlf
      refine ⟨hguards y hy, ⟨fun i => ?_, headroom_of_inputsM Kt hσ hI hmos hsp⟩, ?_,
        fun i k' => ?_, fun i k' => bm_bound hσ' g hJ i k', fun i => gainRg_sound hσ' g hJ hR i⟩
      · -- windows
        have hX := hI.X i
        have hw := (hcl i i.isLt).1
        rw [getD_eq_of_lt _ (tubeAr (tubeL0 n nx) (tubeLt N)).zero
          (by
            simp only [T, Dev.fTube, fTubeInputs, swapInputs, List.length_set]
            rw [show gainInputs N B L = tubeInputs N B L (tubeLt N) from rfl, tubeX_length hL]
            exact i.isLt)] at hw
        rw [Spec.lo_eq, Spec.hi_eq]
        exact windowAt_sound hσ hX.1 hw
      · -- offset
        have h1 := hI.P (7 + S.free)
        have h2 := hI.P (7 + S.ref)
        have e1 : pvec (forcedP k o p (ctr N B L p + y)) (7 + S.free) = (ctr N B L p + y) o := by
          simp [forcedP, pvec_setExt, k]
        have e2 : pvec (forcedP k o p (ctr N B L p + y)) (7 + S.ref) = p.ext j := by
          have : 7 + S.ref ≠ 7 + k.val := fun h => hne (by simp [k] at h; omega)
          rw [forcedP, pvec_setExt]
          simp only [this, ↓reduceIte]
          exact pvec_ext p j
        rw [e1] at h1
        rw [e2] at h2
        exact offsetOk_sound hσ (Form.sub_encl (h1.2.trans h2.2.symm) h1.1 h2.1) hoff
      · -- the swapped Jacobian bound
        exact bm_bound hσ' ⟨L.C, [], []⟩ (JOK.swap hJ hR o) i k'

theorem checkFTree_allLeavesD (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) :
    ∀ (k : ℕ) (t : GTree) (B : NetCheck.Box), Dev.checkFTree Cd N Sp G S k t B = true →
      B.length = 7 + nx →
      GTree.AllLeaves (fun IB d g => Dev.checkForcedLeaf Cd N Sp G S (boxOf IB) d g = true) t
        (ibox (7 + nx) B)
  | _, .leaf d g, B, h, hl => by
    simp only [GTree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkFTree] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkFTree] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkFTree, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkFTree_allLeavesD Cd N Sp G S k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkFTree_allLeavesD Cd N Sp G S k hi _ hhi (by rw [upperBox_length, hl])

theorem checkCoverForced_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (S : SolveSpec n) (t : GTree)
    (h : Dev.checkCoverForced Cd N R Sp G S t = true) : MeetsForcedM Md N R Sp G S := by
  simp only [Dev.checkCoverForced, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hmf⟩, -⟩, hR⟩, hfs⟩, ht⟩ := h
  obtain ⟨hsw, hne, hk, hj, hG, hlf0, -⟩ := forcedSpecOk_spec hfs
  refine forced_gain_of_checkM Kt N R Sp G S hk hj hne hG hsw (extFree_of Kt hlf0 hmf) (exists_in_of_rangesOk hR)
    (fun IB d g => Dev.checkForcedLeaf Cd N Sp G S (boxOf IB) d g) (fun IB d g hc => ?_)
    (ibox (7 + nx) (forcedRoot R S)) (fun p hp Vo h1 h2 => forcedRoot_mem hR hk p hp Vo h1 h2) t
    (checkFTree_allLeavesD Cd N Sp G S _ t _ ht (forcedRoot_length S hR))
  have := checkForcedLeaf_soundM Kt hc hk hj hmf
  rw [ibox_boxOf] at this
  exact ⟨_, _, this⟩

/-- **The generic forced certificate check is sound under the contract.** -/
theorem checkFCert_soundM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (G : GainSpec n) (S : SolveSpec n) (s : String)
    (h : Dev.checkFCert Cd N R Sp G S s = true) : MeetsForcedM Md N R Sp G S := by
  unfold Dev.checkFCert at h
  split at h
  · exact checkCoverForced_soundM Kt N R Sp G S _ h
  · exact absurd h (by simp)

end NetSound
