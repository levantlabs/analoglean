import AnalogLean.Net.Dev.ResidualX
import AnalogLean.Net.Dev.Leaf
import AnalogLean.Net.Dev.OffsetX

/-!
# The DC check with extra branches is sound (spec §16, §17; ranged resistors and diodes)

`NetSound.checkCertX_soundM`: for any MOS model `Md` with a contract `Kt : Contract Md Cd`, a
passing `NetCheck.Dev.checkCertX Cd NetCheck.Dev.shockleyDio` gives, at every parameter point of
the ranges, a DC solution of `Net.IsDCSolutionX Md Net.Dev.Shockley.model` (each MOS at its own
vt0-shifted point `pAt`, ranged resistors and Shockley diodes as branches) that meets
`Net.MeetsSpecX` and is the only one within `Sp.rad` of it.

The diode law is the Shockley model because the checker computes its forms (`dioForms`); the
MOS model is any model with a contract. The vt0 offsets are handled in `OffsetX.lean`: each MOS's
shifted inputs (`offIn`) enclose its own point (`inputsOK_inX`), and near a tube point the X
residual is the tagged residual over the elements with their offsets (`residualX_eventuallyEq`).
-/

namespace NetSound

open NetCheck Net NetCheck.Dev Matrix

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck}

theorem t0_num_pos {N : Netlist n r nx} (h : t0Ok N = true) : 0 < N.T0.num := by
  simp only [t0Ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hD : (0 : ℤ) < NetCheck.D := by decide
  have hden : (0 : ℤ) < (N.T0.den : ℤ) := by exact_mod_cast N.T0.den_pos
  have h1 : 0 < t0Fx N * (N.T0.den : ℤ) := Int.mul_pos h.1 hden
  rw [h.2] at h1
  exact pos_of_mul_pos_left h1 hD.le

/-! ## Enclosure congruence for the tube inputs -/

theorem TubeG.congr {σ σ' : ℕ → ℝ} {L0 : ℕ} {A : NetCheck.Form} {x : ℝ}
    (hag : ∀ s < L0, σ' s = σ s) (h : TubeG σ L0 A x) : TubeG σ' L0 A x :=
  ⟨(Form.encl_congr_length (fun i hi => (hag i (h.2 ▸ hi)).symm)).mp h.1, h.2⟩

theorem InputsOK.tubeCongr {σ σ' : ℕ → ℝ} {L0 Lt : ℕ} {I : Inputs NetCheck.Form}
    {N₀ : Netlist n r nx} {p₀ : Params nx} {v : Fin n → ℝ} (hag : ∀ s < L0, σ' s = σ s)
    (h : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N₀ p₀ v) :
    InputsOK (tubeAr L0 Lt) (TubeG σ' L0) I N₀ p₀ v :=
  ⟨fun j => (h.P j).congr hag, h.TH.congr hag, fun i => (h.X i).congr hag, h.Tm.congr hag⟩

/-! ## The two passes of the X check -/

section Passes

variable (Kt : Contract Md Cd) {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}

/-- **Tube pass of the X check**: the `J` entries enclose the tagged X residual's partials (each
MOS at its own point) plus the branch Jacobian. -/
theorem jacX_encl {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v) (hLt : L0 ≤ Lt) (hPl : 4 < I.P.length)
    (hmos : ∀ M ∈ N.mosList, mosOk M = true)
    (hdio : ∀ d ∈ N.diodes, Dev.shockleyDio.valsOk d.vals = true) (hT0 : 0 < N.T0.num)
    (regs : List Region) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧
      JOK Lt σ' (Dev.mosJsX Cd (tubeAr L0 Lt) N I L0 0 N.mosList
          (Dev.devFormsX Cd (tubeAr L0 Lt) N I) regs ++ N.elems.flatMap (elemJ (tubeAr L0 Lt)) ++
          branchStampsJ (tubeAr L0 Lt) N I ++
          dioStampsJ (tubeAr L0 Lt) N I (L0 + 3 * N.mosList.length))
        (fun i k => fderiv ℝ (residualTagX Kt N p regs) v (Pi.single k 1) i +
          brJacX N p v i k) := by
  rw [devFormsX_eq, dioStampsJ_eq]
  have hlen : (mosPairs (offElems N)).length = N.mosList.length := by
    rw [← mosPairs_offElems_fst, List.length_map]
  obtain ⟨τm, hτm, hm⟩ := mosJsX_ok_bnd Kt hσ hI hLt hPl (mosPairs (offElems N))
    (fun y hy => mosOk_of_pairs hmos hy) regs 0 (by rw [mosPairs_offElems_snd]; rfl)
  rw [mosPairs_offElems_fst, hlen] at hm
  obtain ⟨τd, hτd, hd⟩ := dioJs_ok hσ hI hLt hT0 N.diodes hdio (L0 + 3 * N.mosList.length)
    (by omega)
  set σ' : ℕ → ℝ := fun s => if s < L0 then σ s else
    if s < L0 + 3 * N.mosList.length then τm s else τd s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτm s
    · exact hτd s
  have hag : ∀ s < L0, σ' s = σ s := fun s hs => by simp [σ', hs]
  have h1 := hm σ' hag (fun s h1 h2 => by
    simp [σ', show ¬ s < L0 by omega, show s < L0 + 3 * N.mosList.length by omega])
  have h2 := elemJs_ok (n := n) (Lt := Lt) (σ := σ') L0 N.elems
  have h3 := branchStampsJ_ok hval (hI.tubeCongr hag) hLt
  have h4 := hd σ' hag (fun s hs => by
    simp [σ', show ¬ s < L0 by omega, show ¬ s < L0 + 3 * N.mosList.length by omega])
  refine ⟨σ', hval, (((JOK.append h1 h2).append h3).append h4).congr
    (funext fun i => funext fun k => ?_)⟩
  have hb : ∀ M ∈ N.mosList, M.b.idx = none := fun M hM => (mosOk_spec (hmos M hM)).2.2
  rw [fderiv_residualTagX_eq Kt N p regs v hb i k]
  simp only [Pi.add_apply, brJacX]
  ring

/-- **Residual pass of the X check**: the `F` entries enclose the tagged X residual plus the
branch sum at the centre. -/
theorem resX_encl {I : Inputs NetCheck.QForm} {σ : ℕ → ℝ} {K Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (resAr K Lt) (ResG σ K) I N p v) (hLt : K ≤ Lt) (hPl : 4 < I.P.length)
    (hmos : ∀ M ∈ N.mosList, mosOk M = true)
    (hdio : ∀ d ∈ N.diodes, Dev.shockleyDio.valsOk d.vals = true) (hT0 : 0 < N.T0.num)
    (regs : List Region) :
    ∃ σ' : ℕ → ℝ, Val σ' ∧
      FOK K Lt σ' (Dev.mosFsX Cd (resAr K Lt) N I K 0 N.mosList
          (Dev.devFormsX Cd (resAr K Lt) N I) regs ++ N.elems.flatMap (elemF (resAr K Lt) N I) ++
          branchStampsF (resAr K Lt) N I ++ dioStampsF (resAr K Lt) N I (K + N.mosList.length))
        (residualTagX Kt N p regs v + brSum N p v) := by
  rw [devFormsX_eq, dioStampsF_eq]
  have hlen : (mosPairs (offElems N)).length = N.mosList.length := by
    rw [← mosPairs_offElems_fst, List.length_map]
  obtain ⟨τm, hτm, hm⟩ := mosFsX_ok_bnd Kt hσ hI hLt hPl (mosPairs (offElems N))
    (fun y hy => mosOk_of_pairs hmos hy) regs 0 (by rw [mosPairs_offElems_snd]; rfl)
  rw [mosPairs_offElems_fst, hlen] at hm
  obtain ⟨τd, hτd, hd⟩ := dioFs_ok hσ hI hLt hT0 N.diodes hdio (K + N.mosList.length)
    (by omega)
  set σ' : ℕ → ℝ := fun s => if s < K then σ s else
    if s < K + N.mosList.length then τm s else τd s
  have hval : Val σ' := fun s => by
    simp only [σ']; split_ifs
    · exact hσ s
    · exact hτm s
    · exact hτd s
  have hag : ∀ s < K, σ' s = σ s := fun s hs => by simp [σ', hs]
  have h1 := hm σ' hag (fun s h1 h2 => by
    simp [σ', show ¬ s < K by omega, show s < K + N.mosList.length by omega])
  have h2 := elemFs_ok_gen hval (hI.resCongr hag) hLt N.elems
  have h3 := branchStampsF_ok hval (hI.resCongr hag) hLt
  have h4 := hd σ' hag (fun s hs => by
    simp [σ', show ¬ s < K by omega, show ¬ s < K + N.mosList.length by omega])
  refine ⟨σ', hval, (((FOK.append h1 h2).append h3).append h4).congr (funext fun i => ?_)⟩
  simp only [Pi.add_apply]
  rw [residualTagX_split Kt N p _ _ i, brSum_append]
  ring

end Passes

/-! ## What a passing X leaf means, and the Newton core -/

/-- What a passing X leaf means: `LeafSemM` with the X residual (its derivative at every tube
point, which exists there) and the X specs. -/
def LeafSemX (Md : DevModel) (N : Netlist n r nx) (Sp : Spec n) (B : Box (7 + nx))
    (L : LeafCert n nx) : Prop :=
  (∀ i, 0 < L.w i) ∧ L.q < 1 ∧ 0 ≤ L.η ∧
  (∀ i, 0 ≤ ((Sp.rad i : ℚ) : ℝ)) ∧ (∀ i, ((Sp.rad i : ℚ) : ℝ) ≤ L.η * L.w i) ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ),
    (∀ i, (Bm *ᵥ L.w) i ≤ L.q * L.w i) ∧
    (∀ i, ρ i + (Bm *ᵥ L.w) i ≤ (1 - L.η) * L.w i) ∧
    ∀ p : Params nx, B.Mem p.toVec →
      (∀ i, |(L.C *ᵥ residualX Md Net.Dev.Shockley.model N p (L.centre N.T0 p)) i| ≤ ρ i) ∧
      ∀ y ∈ tube L.w,
        DifferentiableAt ℝ (residualX Md Net.Dev.Shockley.model N p) (L.centre N.T0 p + y) ∧
        MeetsSpecX Md Net.Dev.Shockley.model N Sp p (L.centre N.T0 p + y) ∧
        ∀ i k, |(if i = k then 1 else 0) -
          (L.C *ᵥ fderiv ℝ (residualX Md Net.Dev.Shockley.model N p) (L.centre N.T0 p + y)
            (Pi.single k 1)) i| ≤ Bm i k

theorem isDCSolutionX_iff (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) : IsDCSolutionX Md Dd N p v ↔ residualX Md Dd N p v = 0 :=
  ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem leaf_soundX (Md : DevModel) (N : Netlist n r nx) (Sp : Spec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : LeafSemX Md N Sp B L) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      ∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v := by
  obtain ⟨hw, hq, hη, -, hrad, Bm, ρ, hBq, hself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp
  have hJ : ∀ y ∈ tube L.w, HasFDerivAt
      (fun y => residualX Md Net.Dev.Shockley.model N p (L.centre N.T0 p + y))
      (fderiv ℝ (residualX Md Net.Dev.Shockley.model N p) (L.centre N.T0 p + y)) y := by
    intro y hy
    have h1 := (htube y hy).1.hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add (L.centre N.T0 p))
    simpa using h2
  obtain ⟨y, hy, hG, hin, huniq⟩ := leaf_core
    (fun y => residualX Md Net.Dev.Shockley.model N p (L.centre N.T0 p + y)) L.C Bm L.w ρ
    hw L.q L.η hq hη _ hJ (fun y hy => (htube y hy).2.2) (by simpa using hres) hBq hself
  refine ⟨L.centre N.T0 p + y, (isDCSolutionX_iff _ _ _ _ _).mpr hG, (htube y hy).2.1,
    fun v' hv' hnear => ?_⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - y i| = |v' i - (L.centre N.T0 p i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using (isDCSolutionX_iff _ _ _ _ _).mp hv')
  rw [← this]; simp

/-! ## The X leaf check is sound -/

/-- The matrix `B = B2 / D²` of a leaf of the X check. -/
noncomputable def leafBmX (Cd : DevCheck) (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    Matrix (Fin n) (Fin n) ℝ := fun i k =>
  ((((boundBOf n (tubeLtX N) L.C (Dev.circuitFormsX Cd N B L).1.jac).getD i.val []).getD k.val 0 :
    ℤ) : ℝ) / 10 ^ 24

/-- The residual bound `ρ = ρ2 / D²` of a leaf of the X check. -/
noncomputable def leafRhoX (Cd : DevCheck) (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    Fin n → ℝ :=
  fun i => (((Dev.residualRhoX Cd N B L).getD i.val 0 : ℤ) : ℝ) / 10 ^ 24

theorem tubeX_lengthX {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} (hL : LeafOK N B L)
    (Lt : ℕ) : (tubeInputs N B L Lt).X.length = n := by
  simp only [tubeInputs, mkInputs]
  rw [nodeForms_length, hL.c0_length, hL.S_length, min_self]

theorem tubeAr_addConst (L0 Lt : ℕ) (A : NetCheck.Form) (k : ℤ) :
    (tubeAr L0 Lt).addConst A k = Form.addConst A k := rfl

theorem tubeAr_neg (L0 Lt : ℕ) (A : NetCheck.Form) : (tubeAr L0 Lt).neg A = Form.neg A := rfl

/-- The diode guards (§17.5) on a tube pass: every diode's `φ` is below 128. -/
theorem dioBelow_of_guards {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {I : Inputs NetCheck.Form} {σ : ℕ → ℝ} {L0 Lt : ℕ} (hσ : Val σ)
    (hI : InputsOK (tubeAr L0 Lt) (TubeG σ L0) I N p v) (hT0 : 0 < N.T0.num)
    (hdio : ∀ d ∈ N.diodes, Dev.shockleyDio.valsOk d.vals = true)
    (hg : ∀ x ∈ dioGuards (tubeAr L0 Lt) N I, 0 < x) :
    ∀ d ∈ N.diodes, DioBelow N p v d := by
  intro d hd
  obtain ⟨-, hphi, -⟩ := dioForms_ok (tubeAr_ok hσ L0 Lt) hI hT0 (hdio d hd)
  have hA := Form.addConst_encl (128 * NetCheck.D) (Form.neg_encl hphi.1)
  have hlo := Form.lo_le hσ hA
  have hpos : 0 < Form.lo ((tubeAr L0 Lt).addConst ((tubeAr L0 Lt).neg
      (dioForms (tubeAr L0 Lt) N I d).2.1) (128 * NetCheck.D)) :=
    hg _ (List.mem_flatMap.mpr ⟨d, hd, by simp⟩)
  rw [tubeAr_addConst, tubeAr_neg] at hpos
  have h1 : (0 : ℝ) < ofFx (Form.lo (Form.addConst (Form.neg (dioForms (tubeAr L0 Lt) N I d).2.1)
      (128 * NetCheck.D))) := by
    simp only [ofFx]; exact div_pos (by exact_mod_cast hpos) (by norm_num)
  have h2 : ofFx (128 * NetCheck.D) = 128 := by simp [ofFx, D_eq]; norm_num
  unfold DioBelow
  linarith

/-- **Leaf soundness of the X check** (vt0 offsets, ranged resistors, Shockley diodes). -/
theorem checkLeafX_sound (Kt : Contract Md Cd) {N : Netlist n r nx}
    {B : NetCheck.Box} {L : LeafData} {Sp : Spec n} (h : Dev.checkLeafX Cd N B L Sp = true)
    (hdio : ∀ d ∈ N.diodes, Dev.shockleyDio.valsOk d.vals = true) :
    LeafSemX Md N Sp (ibox (7 + nx) B).toBox (leafCert N B L) := by
  simp only [Dev.checkLeafX, Bool.and_eq_true] at h
  obtain ⟨hst, hstg⟩ := h
  have hL := LeafOK.of_structureOk hst
  have hT0 := t0_num_pos hL.t0Ok
  have hcs : claimShapeOk Sp = true := by
    simp only [structureOk, Bool.and_eq_true] at hst; exact hst.2
  simp only [Dev.leafStagesOkX, Bool.and_eq_true] at hstg
  obtain ⟨⟨⟨⟨hg, hc⟩, hsm⟩, hsp⟩, hcl⟩ := hstg
  simp only [contractionOk, selfMapOk, claimOk, List.all_eq_true, List.mem_range,
    Bool.and_eq_true] at hc hsm hcl
  have hwpos : ∀ i, 0 < (leafCert N B L).w i := fun i =>
    div_pos (by exact_mod_cast hL.w_pos i i.isLt) (by norm_num)
  have hrow : ∀ i : Fin n, ((boundBOf n (tubeLtX N) L.C (Dev.circuitFormsX Cd N B L).1.jac).getD
      i.val []).length = n := fun i => boundBOf_row_length _ _ _ i.isLt
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  have hX : (Dev.circuitFormsX Cd N B L).1.X = (tubeInputs N B L (tubeLtX N)).X := rfl
  have hLt : tubeL0 n nx ≤ tubeLtX N := by unfold tubeLtX tubeLt; omega
  have hPt : 4 < (tubeInputs N B L (tubeLtX N)).P.length := by
    rw [tubeInputs_P_length hL]; omega
  have hPr : 4 < (mkInputs (resAr (resK nx) (resLtX N)) N (resK nx) (7 + nx) (leafSyms N B) L
      (fun _ => [])).P.length := by
    simp only [mkInputs, paramForms_length, leafSyms, List.length_map]
    rw [hL.box_length]; omega
  refine ⟨hwpos, by show (9 / 10 : ℝ) < 1; norm_num, by show (0 : ℝ) ≤ 1 / 10; norm_num,
    claimShapeOk_rad hcs, fun i => ?_, leafBmX Cd N B L, leafRhoX Cd N B L, fun i => ?_,
    fun i => ?_, fun p hp => ?_⟩
  · -- radius
    rw [Spec.rad_eq]
    exact radiusAt_sound (hcl i i.isLt).2
  · -- contraction
    simp only [Matrix.mulVec, dotProduct, leafBmX]
    exact contractionAt_sound (hrow i) hL.w_length (hc i i.isLt)
  · -- self-map
    simp only [Matrix.mulVec, dotProduct, leafBmX, leafRhoX]
    exact selfMapAt_sound (hrow i) hL.w_length (hsm i i.isLt)
  · have hp' : InBox B p := hp
    simp only [Dev.guardsOkX, List.all_eq_true, decide_eq_true_eq, List.mem_append] at hg
    have hG : ∀ y ∈ tube (leafCert N B L).w, GuardsX Kt N p L.regions (ctr N B L p + y) := by
      intro y hy
      have hg1 : ∀ x ∈ Dev.regionGuards Cd L.regions
          (Dev.devFormsX Cd (tubeAr (tubeL0 n nx) (tubeLtX N)) N
            (tubeInputs N B L (tubeLtX N))), 0 < x := fun x hx => hg x (Or.inl hx)
      exact guardsX_of_inputs Kt (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLtX N)) hPt hmos hL.regions_length hg1
    have hD : ∀ y ∈ tube (leafCert N B L).w, ∀ d ∈ N.diodes, DioBelow N p (ctr N B L p + y) d := by
      intro y hy
      exact dioBelow_of_guards (tubeVal_val hL hp' hy) (tubeInputs_ok hL hp' hy (tubeLtX N)) hT0
        hdio (fun x hx => hg x (Or.inr hx))
    -- near a tube point the X residual is the tagged residual plus the branch sum
    have hEv : ∀ y ∈ tube (leafCert N B L).w,
        residualX Md Net.Dev.Shockley.model N p =ᶠ[nhds (ctr N B L p + y)]
          fun v => residualTagX Kt N p L.regions v + brSum N p v := fun y hy =>
      residualX_eventuallyEq Kt N p L.regions _ (hG y hy)
    have hDiff : ∀ y ∈ tube (leafCert N B L).w,
        DifferentiableAt ℝ (fun v => residualTagX Kt N p L.regions v + brSum N p v)
          (ctr N B L p + y) := fun y hy =>
      ((residualTagX_differentiable Kt N p L.regions) _).add
        (brSum_differentiableAt N p _ (hD y hy))
    have hFd : ∀ y ∈ tube (leafCert N B L).w, ∀ i k : Fin n,
        fderiv ℝ (residualX Md Net.Dev.Shockley.model N p) (ctr N B L p + y) (Pi.single k 1) i =
          fderiv ℝ (residualTagX Kt N p L.regions) (ctr N B L p + y) (Pi.single k 1) i +
            brJacX N p (ctr N B L p + y) i k := by
      intro y hy i k
      have e : (fun v => residualTagX Kt N p L.regions v + brSum N p v) =
          residualTagX Kt N p L.regions + brSum N p := rfl
      rw [(hEv y hy).fderiv_eq, e, fderiv_add ((residualTagX_differentiable Kt N p L.regions) _)
        (brSum_differentiableAt N p _ (hD y hy))]
      simp only [add_apply, Pi.add_apply]
      rw [fderiv_brSum_apply N p _ k i (hD y hy)]
    have h0 : (0 : Fin n → ℝ) ∈ tube (leafCert N B L).w := fun i => by
      simpa using (hwpos i).le
    refine ⟨fun i => ?_, fun y hy => ⟨((hDiff y hy).congr_of_eventuallyEq (hEv y hy)),
      ⟨fun i => ?_, ?_⟩, fun i k => ?_⟩⟩
    · -- residual at the centre
      have hres : residualX Md Net.Dev.Shockley.model N p (ctr N B L p) =
          residualTagX Kt N p L.regions (ctr N B L p) + brSum N p (ctr N B L p) := by
        have := (hEv 0 h0).eq_of_nhds
        simpa using this
      obtain ⟨σ, hσ, ent, hmap, hent, hsum⟩ := resX_encl Kt (resVal_val hL hp')
        (resInputs_ok hL hp' (resLtX N)) (by unfold resLtX; omega) hPr hmos hdio hT0 L.regions
      have hmap' : ent.map (fun e => (e.1, e.2.1)) = Dev.residualFormsX Cd N B L := hmap
      show |(Matrix.mulVec (leafCert N B L).C
        (residualX Md Net.Dev.Shockley.model N p (ctr N B L p))) i| ≤ _
      rw [hres]
      simp only [Matrix.mulVec, dotProduct, leafRhoX, Dev.residualRhoX, ← hmap', ← hsum]
      exact residualRhoOf_sound hσ L.C _ _ ent hent i
    · -- windows
      have hXi := (tubeInputs_ok hL hp' hy (tubeLtX N)).X i
      have hw := (hcl i i.isLt).1
      rw [hX, getD_eq_of_lt _ (tubeAr (tubeL0 n nx) (tubeLtX N)).zero
        (by rw [tubeX_lengthX hL]; exact i.isLt)] at hw
      have := windowAt_sound (tubeVal_val hL hp' hy) hXi.1 hw
      rw [Spec.lo_eq, Spec.hi_eq]
      exact this
    · -- headroom, each MOS at its own point
      simp only [Dev.specsOk] at hsp
      exact headroomX_of_inputs Kt (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLtX N)) hPt hmos hsp
    · -- the Jacobian bound
      obtain ⟨σ, hσ, ent, hmap, hent, hsum⟩ := jacX_encl Kt (tubeVal_val hL hp' hy)
        (tubeInputs_ok hL hp' hy (tubeLtX N)) hLt hPt hmos hdio hT0 L.regions
      have hmap' : ent.map (fun e => (e.1, e.2.1, e.2.2.1)) =
          (Dev.circuitFormsX Cd N B L).1.jac := hmap
      show |(if i = k then (1 : ℝ) else 0) - (Matrix.mulVec (leafCert N B L).C _) i| ≤
        leafBmX Cd N B L i k
      simp only [Matrix.mulVec, dotProduct, leafBmX, ← hmap']
      refine le_of_eq_of_le ?_
        (boundBOf_sound hσ L.C _ ent (fun e he => ⟨(hent e he).1, (hent e he).2.2⟩) i k)
      congr 2
      exact Finset.sum_congr rfl fun l _ => by rw [hFd y hy l k, hsum l k]; rfl

/-! ## Cover and certificate -/

theorem checkTreeX_allLeaves (Cd : DevCheck) (N : Netlist n r nx) (Sp : Spec n) :
    ∀ (k : ℕ) (t : Tree) (B : NetCheck.Box), Dev.checkTreeX Cd N Sp k t B = true →
      B.length = 7 + nx →
      Tree.AllLeaves (fun IB d => Dev.checkLeafX Cd N (boxOf IB) d Sp = true) t (ibox (7 + nx) B)
  | _, .leaf d, B, h, hl => by
    simp only [Tree.AllLeaves, boxOf_ibox hl]
    simpa [Dev.checkTreeX] using h
  | 0, .split _ _ _ _, _, h, _ => by simp [Dev.checkTreeX] at h
  | k + 1, .split dim cut lo hi, B, h, hl => by
    simp only [Dev.checkTreeX, Bool.and_eq_true] at h
    obtain ⟨⟨hs, hlo⟩, hhi⟩ := h
    have hd := splitOk_dim hs
    refine ⟨hl ▸ hd, ?_, ?_⟩
    · rw [← ibox_lowerBox B dim cut hd]
      exact checkTreeX_allLeaves Cd N Sp k lo _ hlo (by rw [lowerBox_length, hl])
    · rw [← ibox_upperBox B dim cut hd]
      exact checkTreeX_allLeaves Cd N Sp k hi _ hhi (by rw [upperBox_length, hl])

/-- **The X cover check is sound** (each MOS at its own vt0-shifted point; ranged resistors and
Shockley diodes as branches; any MOS model with a contract). -/
theorem checkCoverX_soundM (Kt : Contract Md Cd) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (t : Tree)
    (h : Dev.checkCoverX Cd Dev.shockleyDio N R Sp t = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      ∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  simp only [Dev.checkCoverX, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, hdio⟩, -⟩, hR⟩, ht⟩ := h
  have hdio' : ∀ d ∈ N.diodes, Dev.shockleyDio.valsOk d.vals = true := List.all_eq_true.mp hdio
  intro p hp
  obtain ⟨IB, d, hL, hmem⟩ := Tree.cover _ t (ibox (7 + nx) (rootBox R))
    (checkTreeX_allLeaves Cd N Sp _ t _ ht (rootBox_length hR)) p.toVec (rootBox_mem hR p hp)
  have hS := checkLeafX_sound (Md := Md) Kt hL hdio'
  rw [ibox_boxOf] at hS
  exact leaf_soundX Md N Sp _ _ hS p hmem

/-- **The X certificate check is sound.** -/
theorem checkCertX_soundM (Kt : Contract Md Cd) (N : Netlist n r nx) (R : Ranges nx)
    (Sp : Spec n) (s : String)
    (h : Dev.checkCertX Cd Dev.shockleyDio N R Sp s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      ∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  unfold Dev.checkCertX at h
  split at h
  · exact checkCoverX_soundM Kt N R Sp _ h
  · exact absurd h (by simp)

theorem checkCertX_nonempty {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {s : String}
    (h : Dev.checkCertX Cd Dev.shockleyDio N R Sp s = true) : ∃ p : Params nx, p.In R := by
  unfold Dev.checkCertX at h
  split at h
  · simp only [Dev.checkCoverX, Bool.and_eq_true] at h
    exact exists_in_of_rangesOk h.1.2
  · exact absurd h (by simp)

/-- `checkCertX_soundM` with non-emptiness of the ranges in the conclusion. -/
theorem checkCertX_soundM_nonvacuous (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n) (s : String)
    (h : Dev.checkCertX Cd Dev.shockleyDio N R Sp s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      ∀ v', IsDCSolutionX Md Net.Dev.Shockley.model N p v' →
        (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  ⟨checkCertX_nonempty h, checkCertX_soundM Kt N R Sp s h⟩

end NetSound
