import AnalogLean.Net.Dev.StatesV3Sound

/-!
# States v3 (spec §14.15.3): the box row test in the quadratic arithmetic

`fexclQOk_sound`: as `fexclOk_sound`, with the `F` pass of each region combination in
`resAr L0 (L0 + nM)` (the box's δ symbols are product symbols). The region facts (guards, the
combination the true residual equals) come from the tube pass exactly as before
(`residual_eq_combo`); the row enclosure is `resPass_encl_genM` and `rowSumQ_encl`, the row range
`rowRangeQ_sound` (as `rhoOf_sound`).
-/

namespace NetSound

open NetCheck NetCheck.Dev Net Matrix

variable {n r nx : ℕ} {Md : DevModel} {Cd : NetCheck.Dev.DevCheck}

section Row

variable {σ : ℕ → ℝ}

/-- The range `[rowLoQ, rowHiQ] / D²` of an accumulated quadratic row form contains the value
it encloses at scale `D²`. -/
theorem rowRangeQ_sound (hσ : Val σ) (K : ℕ) (acc : NetCheck.QForm) {S : ℝ}
    (h : |10 ^ 24 * S - ((acc.c : ℝ) + lin acc.a σ + quad K acc.b σ)| ≤ (acc.r : ℝ)) :
    (rowLoQ K acc : ℝ) / 10 ^ 24 ≤ S ∧ S ≤ (rowHiQ K acc : ℝ) / 10 ^ 24 := by
  obtain ⟨Dg, O, hq, h1, h2, h3⟩ := quad_split hσ K acc.b
  have hl := abs_le.mp (abs_lin_le hσ acc.a)
  rw [hq] at h
  have h3' := abs_le.mp h3
  have h' := abs_le.mp h
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    simp only [rowLoQ]
    push_cast
    linarith [hl.1, h3'.1, h'.2]
  · rw [le_div_iff₀ (by norm_num)]
    simp only [rowHiQ]
    push_cast
    linarith [hl.2, h3'.2, h'.1]

theorem rowExclQ_ne (hσ : Val σ) (K : ℕ) (acc : NetCheck.QForm) {S : ℝ}
    (h : |10 ^ 24 * S - ((acc.c : ℝ) + lin acc.a σ + quad K acc.b σ)| ≤ (acc.r : ℝ))
    (hx : rowExclQ K acc = true) : S ≠ 0 := by
  obtain ⟨hlo, hhi⟩ := rowRangeQ_sound hσ K acc h
  simp only [rowExclQ, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with hx | hx
  · have : (0 : ℝ) < (rowLoQ K acc : ℝ) / 10 ^ 24 := div_pos (by exact_mod_cast hx) (by norm_num)
    intro h0; rw [h0] at hlo; linarith
  · have : (rowHiQ K acc : ℝ) / 10 ^ 24 < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hx)
      (by norm_num)
    intro h0; rw [h0] at hhi; linarith

/-- **Exclusion by a row in the quadratic arithmetic**. -/
theorem rowQ_sound (hσ : Val σ) (u : List ℤ) (K Lt : ℕ) (ent : List (ℕ × NetCheck.QForm × ℝ))
    (h : ∀ e ∈ ent, e.1 < n ∧ QForm.Encl K e.2.1 σ e.2.2 ∧ QForm.WF K Lt e.2.1)
    (hx : rowExclQ K (rowSumQ u ⟨0, List.replicate Lt 0, List.replicate (nbOf K) 0, 0⟩
      (ent.map fun e => (e.1, e.2.1))) = true) :
    ¬ ∀ l : Fin n, ofFx (u.getD l.val 0) ≠ 0 →
      (ent.map fun e => if e.1 = l.val then e.2.2 else 0).sum = 0 := by
  intro hF
  have henc := (rowSumQ_encl (σ := σ) u K Lt ent (fun e he => (h e he).2)).2.2
  have hne := rowExclQ_ne hσ K _ henc hx
  apply hne
  have hs := sum_fin_entries (n := n) (fun e : ℕ × NetCheck.QForm × ℝ => e.1) (fun e => e.2.2)
    (fun l => ofFx (u.getD l 0)) ent (fun e he => (h e he).1)
  rw [← hs]
  refine Finset.sum_eq_zero fun l _ => ?_
  show ofFx (u.getD l.val 0) * _ = 0
  by_cases h0 : ofFx (u.getD l.val 0) = 0
  · rw [h0, zero_mul]
  · rw [hF l h0, mul_zero]

end Row

/-- The box inputs in the quadratic arithmetic: node `i` encloses `c_B(p)_i + y_i`, with the
δ symbols among the `L0` product symbols. -/
theorem boxQInputs_ok {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}
    (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B L).w)
    (Lt : ℕ) :
    InputsOK (resAr (tubeL0 n nx) Lt) (ResG (tubeVal N B L p y) (tubeL0 n nx))
      (mkInputs (resAr (tubeL0 n nx) Lt) N (tubeL0 n nx) (7 + nx) (leafSyms N B) L
        (fun i => unitNums n i (L.w.getD i 0 * NetCheck.D))) N p
      ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y) := by
  have := mkInputs_ok (resAr_ok (tubeVal_val hL hp hy) (tubeL0 n nx) Lt) hL
    (fun s hs => (baseVal_param hp _ s hs).1) (baseVal_theta hL hp _).1
    (by simp [tubeL0]) (fun i => unitNums n i (L.w.getD i 0 * NetCheck.D)) y (fun i hi => by
      refine ⟨by simp [unitNums_length, tubeL0], ?_⟩
      rw [lin_unitNums _ _ _ _ hi]
      have h1 : tubeVal N B L p y (i + (7 + nx + 1)) = tubeDelta L y i := by
        rw [tubeVal, add_comm, baseVal_delta]
      rw [h1]
      have := (tubeDelta_spec hy i).2 hi
      simp only [ofFx] at this
      push_cast [D_cast]
      rw [← this]; ring)
  exact this

/-- **§14.15.3 with the quadratic row test is sound.** -/
theorem fexclQOk_sound (Kt : Contract Md Cd) {allowU : Bool} (hU : allowU = true → UnionOK Kt)
    {N : Netlist n r nx} {B : NetCheck.Box} {Lb : LeafData} {xt : List UTag} {u : List ℤ}
    (hfx : Dev.fexclQOk Cd allowU N B Lb xt u = true)
    {p : Params nx} (hp : InBox B p) {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B Lb).w) :
    ¬ IsDCSolutionM Md N p ((leafCert N B Lb).centre ((N.T0 : ℚ) : ℝ) p + y) := by
  simp only [Dev.fexclQOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hfx
  obtain ⟨⟨⟨⟨⟨⟨⟨hal, hlen⟩, hfr⟩, hsh⟩, hwp⟩, hth⟩, hnet⟩, hg, hx⟩ := hfx
  have hU' : xt.any UTag.isUnion = true → UnionOK Kt := fun ha => by
    rcases hal with h | h
    · exact hU h
    · rw [ha] at h; exact absurd h (by simp)
  have hL : LeafOK N B Lb := ⟨hsh, hwp, hth, hnet⟩
  have hmos : ∀ M ∈ N.mosList, mosOk M = true := fun M hM => hL.mosOk hM
  have hσ := tubeVal_val hL hp hy
  have hI := tubeInputs_ok hL hp hy (tubeL0 n nx + N.mosList.length)
  obtain ⟨regs, hrc, hres⟩ := residual_eq_combo Kt hσ hI hmos hlen hU' hg hfr
  have hIQ := boxQInputs_ok hL hp hy (tubeL0 n nx + N.mosList.length)
  obtain ⟨σ', hσ', -, ent, hmap, hent, hsum⟩ :=
    resPass_encl_genM Kt hσ hIQ (by omega) hmos regs
  have hxr := hx regs hrc
  rw [← hmap] at hxr
  have hne := rowQ_sound hσ' u _ _ ent (fun e he => ⟨(hent e he).1, (hent e he).2.1,
    (hent e he).2.2⟩) hxr
  intro hs
  apply hne
  intro l hl
  rw [hsum l, ← hres l (ofFx_ne_zero hl)]
  exact congrFun ((isDCSolutionM_iff _ _ _ _).mp hs) l

end NetSound
