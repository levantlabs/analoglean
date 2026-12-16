import AnalogLean.Net.Sound.ForcedInputs
import AnalogLean.Net.Sound.Gain

/-!
# Soundness of the forced checker (spec §12, gain form 3): the final theorems

* `checkForcedLeaf_sound`: a passing forced leaf meets the leaf contract `Net.ForcedLeafSem`
  for the leaf's certificate and the real gain certificate of its gain data. Every stage is an
  existing lemma at the swapped inputs (`InputsOK.swap`): both passes (`jacOf_encl_gen`,
  `resPass_encl_gen`), guards (`guards_of_inputs`), headroom (`headroom_of_inputs`), windows
  (`windowAt_sound`), `J_s` (`JOK.swap`, `extR_ok`), and the gain rows (`bm_bound`,
  `gainRg_sound`); only the offset comparison (`offsetOk_sound`) is new.
* `checkCoverForced_sound`, `checkFCert_sound`: if the forced cover check passes (on a tree, or
  on the certificate text `NC3`), `Net.MeetsForced N R Sp G S` holds. No other hypotheses.
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ}

/-- §12.6 offset: `offsetOk` bounds `|Δ| ≤ offsetMax` for the value `Δ`'s form encloses. -/
theorem offsetOk_sound {S : SolveSpec n} {A : NetCheck.Form} {σ : ℕ → ℝ} {d : ℝ} (hσ : Val σ)
    (hA : Form.Encl A σ d) (h : offsetOk S A = true) : |d| ≤ ((S.offsetMax : ℚ) : ℝ) := by
  simp only [offsetOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := Form.lo_le hσ hA
  have h2 := Form.le_hi hσ hA
  have hd : (0 : ℝ) < (S.offsetMax.den : ℤ) := by exact_mod_cast S.offsetMax.den_pos
  have c1 : ((A.hi * (S.offsetMax.den : ℤ) : ℤ) : ℝ) ≤
      ((S.offsetMax.num * NetCheck.D : ℤ) : ℝ) := by exact_mod_cast h.1
  have c2 : ((-A.lo * (S.offsetMax.den : ℤ) : ℤ) : ℝ) ≤
      ((S.offsetMax.num * NetCheck.D : ℤ) : ℝ) := by exact_mod_cast h.2
  push_cast [D_cast] at c1 c2
  rw [rat_cast_eq]
  simp only [ofFx] at h1 h2
  push_cast at hd ⊢
  rw [div_le_iff₀ (by norm_num)] at h1
  rw [le_div_iff₀ (by norm_num)] at h2
  rw [abs_le]
  constructor
  · rw [neg_le, le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right h1 hd.le]
  · rw [le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right h2 hd.le]

section Leaf

variable {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx} {S : SolveSpec n}

/-- The forced tube-pass inputs enclose the forced point of `c(p) + y`. -/
theorem fTubeInputs_ok (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) (hk : S.free < nx) :
    InputsOK (tubeAr (tubeL0 n nx) (tubeLt N)) (TubeG (tubeVal N B L p y) (tubeL0 n nx))
      (fTubeInputs N S B L) N (forcedP ⟨S.free, hk⟩ S.node p (ctr N B L p + y))
      (forcedV ⟨S.free, hk⟩ S.node p (ctr N B L p + y)) :=
  (tubeInputs_ok hL hp hy (tubeLt N)).swap (tubeInputs_P_length hL _) (tubeX_length hL) _
    ⟨S.free, hk⟩ S.node

/-- The forced residual-pass inputs enclose the forced point of the centre `c(p)`. -/
theorem fResInputs_ok (hL : LeafOK N B L) (hp : InBox B p) (hk : S.free < nx) :
    InputsOK (resAr (resK nx) (resK nx + N.mosList.length)) (ResG (resVal N B p) (resK nx))
      (fResInputs N S B L) N (forcedP ⟨S.free, hk⟩ S.node p (ctr N B L p))
      (forcedV ⟨S.free, hk⟩ S.node p (ctr N B L p)) :=
  (resInputs_ok hL hp _).swap
    (by simp only [mkInputs, paramForms_length, leafSyms, List.length_map]; exact hL.box_length)
    (by simp only [mkInputs, nodeForms_length, hL.c0_length, hL.S_length, min_self]) _
    ⟨S.free, hk⟩ S.node

/-- **Forced leaf soundness**: a passing `checkForcedLeaf` gives the form-3 leaf contract for the
leaf's certificate and the real gain certificate of its gain data. -/
theorem checkForcedLeaf_sound {Sp : Spec n} {G : GainSpec n} {g : GainData}
    (h : checkForcedLeaf N Sp G S B L g = true) (hk : S.free < nx) (hj : S.ref < nx) :
    ForcedLeafSem N Sp G ⟨S.free, hk⟩ ⟨S.ref, hj⟩ S.node ((S.offsetMax : ℚ) : ℝ)
      (ibox (7 + nx) B).toBox (leafCert N B L) (GainCert.ofData g) := by
  simp only [checkForcedLeaf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hst, hg⟩, hc⟩, hsm⟩, hsp⟩, hoff⟩, hcl⟩, hgr⟩, hmin⟩ := h
  simp only [forcedStructureOk, Bool.and_eq_true] at hst
  obtain ⟨⟨⟨hst, hfs⟩, hgs⟩, hgw⟩ := hst
  have hL := LeafOK.of_structureOk hst
  have hcs : claimShapeOk Sp = true := by
    simp only [structureOk, Bool.and_eq_true] at hst; exact hst.2
  obtain ⟨-, hne, -, -, hG, hlf, -⟩ := forcedSpecOk_spec hfs
  have hwl : g.w.length = n := by
    simp only [gainShapeOk, Bool.and_eq_true, beq_iff_eq] at hgs; exact hgs.2
  have hwp : ∀ i < n, 0 < g.w.getD i 0 := by
    simp only [gainWPosOk, List.all_eq_true, decide_eq_true_eq] at hgw
    intro i hi
    have hi' : i < g.w.length := hwl ▸ hi
    rw [List.getD_eq_getElem _ _ hi']
    exact hgw _ (List.getElem_mem hi')
  simp only [contractionOk, selfMapOk, claimOk, List.all_eq_true, List.mem_range,
    Bool.and_eq_true] at hc hsm hcl
  simp only [guardsOk, List.all_eq_true, decide_eq_true_eq, fTube, devOf] at hg
  simp only [specsOk, fTube, devOf] at hsp
  set k : Fin nx := ⟨S.free, hk⟩
  set j : Fin nx := ⟨S.ref, hj⟩
  set o : Fin n := S.node
  set T := fTube N S B L
  set Js := swapJ o.val T.jac (fR N S B L)
  have hwpos : ∀ i, 0 < (leafCert N B L).w i := fun i =>
    div_pos (by exact_mod_cast hL.w_pos i i.isLt) (by norm_num)
  have hrow : ∀ i : Fin n, ((boundBOf n (tubeLt N) L.C Js).getD i.val []).length = n :=
    fun i => boundBOf_row_length _ _ _ i.isLt
  obtain ⟨hgBq, hgself⟩ := gainRows_sound (tubeLt N) g T.jac
    (gainRg n (tubeLt N) g T.jac (fR N S B L)) hwl (gainRowsOk_spec hgr)
  refine ⟨hwpos, by show (9 / 10 : ℝ) < 1; norm_num, by show (0 : ℝ) ≤ 1 / 10; norm_num,
    claimShapeOk_rad hcs, fun i => ?_, gainW_pos g hwp, by show (9 / 10 : ℝ) < 1; norm_num,
    ?_, bmOf n (tubeLt N) L.C Js, fun i => (((fRho N S B L).getD i.val 0 : ℤ) : ℝ) / 10 ^ 24,
    bmOf n (tubeLt N) g.C T.jac, rOf (gainRg n (tubeLt N) g T.jac (fR N S B L)),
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
    -- guards on the tube, at the forced point
    have hguards : ∀ y ∈ tube (leafCert N B L).w,
        Guards N (forcedP k o p (ctr N B L p + y)) L.regions (forcedV k o p (ctr N B L p + y)) :=
      fun y hy => guards_of_inputs (tubeVal_val hL hp' hy) (fTubeInputs_ok hL hp' hy hk)
        hL.regions_length hg
    refine ⟨fun i => ?_, fun y hy => ?_⟩
    · -- residual at the centre
      have hG0 := hguards 0 h0
      rw [add_zero] at hG0
      have hres := residual_eq_residualTag N _ _ _ hG0
      obtain ⟨σ, hσ, -, ent, hmap, hent, hsum⟩ := resPass_encl_gen (resVal_val hL hp')
        (fResInputs_ok hL hp' hk) (by omega) (fun M hM => hL.mosOk hM) L.regions
      show |(Matrix.mulVec (leafCert N B L).C
        (residual N (forcedP k o p (ctr N B L p)) (forcedV k o p (ctr N B L p)))) i| ≤ _
      rw [hres]
      have := residualRhoOf_sound hσ L.C _ _ ent hent i
      rw [hmap] at this
      simp only [hsum] at this
      exact this
    · have hσ := tubeVal_val hL hp' hy
      have hI := fTubeInputs_ok (S := S) hL hp' hy hk
      obtain ⟨σ', hσ', -, hJ, hP⟩ := jacOf_encl_gen hσ hI (by simp [tubeL0, tubeLt])
        (fun M hM => hL.mosOk hM) L.regions
      have hR := extR_ok hP k hlf
      refine ⟨hguards y hy, ⟨fun i => ?_, headroom_of_inputs hσ hI hsp⟩, ?_,
        fun i k' => ?_, fun i k' => bm_bound hσ' g hJ i k', fun i => gainRg_sound hσ' g hJ hR i⟩
      · -- windows
        have hX := hI.X i
        have hw := (hcl i i.isLt).1
        rw [getD_eq_of_lt _ (tubeAr (tubeL0 n nx) (tubeLt N)).zero
          (by
            simp only [T, fTube, fTubeInputs, swapInputs, List.length_set]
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

end Leaf

/-! ## The cover and the certificate -/

/-- **The forced checker is sound** (spec §12): if the forced cover check passes, then
`Net.MeetsForced N R Sp G S`: the ranges are non-empty, and for every parameter point and
every output voltage `Vo` in the swing there is an input `u` within `offsetMax` of the reference
and node voltages with the output at `Vo` that solve the circuit, meet the specs and the
transfer-gain bound, and are locally unique. -/
theorem checkCoverForced_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (t : GTree) (h : checkCoverForced N R Sp G S t = true) :
    MeetsForced N R Sp G S := by
  simp only [checkCoverForced, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hR⟩, hfs⟩, ht⟩ := h
  obtain ⟨hsw, hne, hk, hj, hG, -, -⟩ := forcedSpecOk_spec hfs
  refine forced_gain_of_check N R Sp G S hk hj hne hG hsw (exists_in_of_rangesOk hR)
    (fun IB d g => checkForcedLeaf N Sp G S (boxOf IB) d g) (fun IB d g hc => ?_)
    (ibox (7 + nx) (forcedRoot R S)) (fun p hp Vo h1 h2 => forcedRoot_mem hR hk p hp Vo h1 h2) t
    (checkFTree_allLeaves N Sp G S _ t _ ht (forcedRoot_length S hR))
  have := checkForcedLeaf_sound hc hk hj
  rw [ibox_boxOf] at this
  exact ⟨_, _, this⟩

/-- The final theorem from a forced certificate text (`NC3`): `checkFCert` parses the text and
checks the tree; a text that does not parse fails, so the parser needs no soundness. -/
theorem checkFCert_sound (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (s : String) (h : checkFCert N R Sp G S s = true) :
    MeetsForced N R Sp G S := by
  unfold checkFCert at h
  split at h
  · exact checkCoverForced_sound N R Sp G S _ h
  · exact absurd h (by simp)

end NetSound
