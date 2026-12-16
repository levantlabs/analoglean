import AnalogLean.Net.Dev.StabMath
import AnalogLean.Net.Sound.Assembly
import NetCheck.Dev.Stab

/-!
# Closed-loop stability check (spec §19): the leaf's arithmetic

The checker's list matrices read as real matrices (`rm`), the summed Jacobian forms as
`J = Jc + Σ_s ε_s·J_s + P` with `|P| ≤ Jr` and `|J| ≤ Jabs` (`jforms_decomp`), the entrywise
bound `|Q − Qc| ≤ R` (`q_dom`), and the leaf's verdict: a passing `Stab.yOk` gives
`PencilStable J C σ` for every `J` enclosed by the forms at one symbol vector and every `C` in
the capacitance box (`yOk_sound`).
-/

namespace NetSound.Stab

open Matrix NetCheck NetCheck.Stab Net

variable {n : ℕ}

/-! ## List matrices as real matrices -/

/-- The real matrix of a list matrix. -/
noncomputable def rm (n : ℕ) (A : List (List ℚ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => ((ent A i k : ℚ) : ℝ)

theorem ent_tab (f : ℕ → ℕ → ℚ) {i k : ℕ} (hi : i < n) (hk : k < n) :
    ent (tab n f) i k = f i k := by
  simp [ent, tab, List.getD_eq_getElem?_getD, hi, hk]

@[simp] theorem rm_tab_apply (f : ℕ → ℕ → ℚ) (i k : Fin n) :
    rm n (tab n f) i k = ((f i k : ℚ) : ℝ) := by
  simp [rm, ent_tab f i.isLt k.isLt]

theorem sumN_eq : ∀ (n : ℕ) (f : ℕ → ℚ), sumN n f = ∑ l : Fin n, f l
  | 0, _ => rfl
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← sumN_eq m f]
    simp only [sumN, List.range_succ, List.map_append, List.foldr_append, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil]
    generalize (List.range m).map f = l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons, ih]; ring

theorem qabs_eq (x : ℚ) : qabs x = |x| := by
  unfold qabs
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.1 h)).symm

theorem rm_mm (A B : List (List ℚ)) : rm n (mm n A B) = rm n A * rm n B := by
  funext i k
  rw [mm, rm_tab_apply]; simp only [sumN_eq, Rat.cast_sum, Rat.cast_mul, Matrix.mul_apply, rm]

theorem rm_tr (A : List (List ℚ)) : rm n (tr n A) = (rm n A)ᵀ := by
  funext i k; rw [tr, rm_tab_apply]; simp only [transpose_apply, rm]

theorem rm_absM (A : List (List ℚ)) : rm n (absM n A) = mabs (rm n A) := by
  funext i k; rw [absM, rm_tab_apply]; simp only [qabs_eq, Rat.cast_abs, mabs, rm]

theorem rm_addM (A B : List (List ℚ)) : rm n (addM n A B) = rm n A + rm n B := by
  funext i k; rw [addM, rm_tab_apply]; simp only [Rat.cast_add, Matrix.add_apply, rm]

theorem rm_smul (c : ℚ) (A : List (List ℚ)) : rm n (smul n c A) = (c : ℝ) • rm n A := by
  funext i k; rw [Stab.smul, rm_tab_apply]; simp only [Rat.cast_mul, Matrix.smul_apply, smul_eq_mul, rm]

theorem rm_symM (A : List (List ℚ)) : rm n (symM n A) = rm n A + (rm n A)ᵀ := by
  funext i k; rw [symM, rm_tab_apply]; simp only [Rat.cast_add, Matrix.add_apply, transpose_apply, rm]

theorem rm_zero : rm n (tab n fun _ _ => 0) = 0 := by
  funext i k; simp

theorem unitLower_ok (ints : List ℤ) : UnitLower (rm n (unitLower n ints)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp [unitLower]
  · have h1 : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij.ne
    have h2 : ¬ (j : ℕ) < i := not_lt.2 (Fin.val_fin_le.2 hij.le)
    simp [unitLower, h1, h2]

theorem symUpper_symm (ints : List ℤ) : (rm n (symUpper n ints))ᵀ = rm n (symUpper n ints) := by
  funext i k; simp [symUpper, min_comm, max_comm]

/-- `rm` of the diagonal-shifted matrix. -/
theorem quad_qm (Q R : List (List ℚ)) (z : Fin n → ℝ) :
    quad (rm n (qm n Q R)) z =
      quad (rm n Q) z - ∑ i, z i ^ 2 * ((∑ k, (rm n R i k + rm n R k i)) / 2) := by
  have e : rm n (qm n Q R) = rm n Q -
      Matrix.diagonal (fun i => (∑ k, (rm n R i k + rm n R k i)) / 2) := by
    funext i k
    have := ent_tab (n := n) (fun i k => ent Q i k -
      if i = k then sumN n (fun l => ent R i l + ent R l i) / 2 else 0) i.isLt k.isLt
    simp only [rm, qm, this, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases h : i = k
    · subst h; simp [sumN_eq]
    · simp [h, Fin.val_ne_of_ne h]
  have hd : (Matrix.diagonal (fun i => (∑ k, (rm n R i k + rm n R k i)) / 2)) *ᵥ z =
      fun i => (∑ k, (rm n R i k + rm n R k i)) / 2 * z i := funext (mulVec_diagonal _ _)
  rw [e, quad, sub_mulVec, dotProduct_sub, hd]
  congr 1
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A passing `dominant` gives the hypothesis of `quad_pos_of_dominant`. -/
theorem dominant_spec {K : List (List ℚ)} (h : dominant n K = true) (i : Fin n) :
    (∑ j, if j = i then 0 else |rm n K i j| + |rm n K j i|) / 2 < rm n K i i := by
  simp only [dominant, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h i i.isLt
  rw [sumN_eq] at this
  have e : (∑ j, if j = i then 0 else |rm n K i j| + |rm n K j i|) =
      (((∑ j : Fin n, if (j : ℕ) = i then 0 else qabs (ent K i j) + qabs (ent K j i)) : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · have : (j : ℕ) ≠ i := Fin.val_ne_of_ne hj
      simp [hj, this, qabs_eq, rm]
  rw [e]
  show _ < ((ent K i i : ℚ) : ℝ)
  exact_mod_cast this

/-- **`pdOk` is sound**: `M ≻ 0` on real vectors. -/
theorem pdOk_sound {M : List (List ℚ)} {ints : List ℤ} (h : pdOk n M (unitLower n ints) = true)
    (z : Fin n → ℝ) (hz : z ≠ 0) : 0 < quad (rm n M) z := by
  refine quad_pos_of_congr _ _ (unitLower_ok ints) (fun w hw => ?_) z hz
  have hd := dominant_spec h
  rw [rm_mm, rm_mm, rm_tr] at hd
  exact quad_pos_of_dominant _ hd w hw

/-! ## The Jacobian forms -/

theorem lin_eq_sum : ∀ (a : List ℤ) (σ : ℕ → ℝ),
    lin a σ = ∑ s ∈ Finset.range a.length, (a.getD s 0 : ℝ) * σ s
  | [], _ => by simp
  | x :: xs, σ => by
    rw [lin_cons, lin_eq_sum xs, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- The summed forms enclose the summed entry values. -/
theorem jsum_encl {Lt : ℕ} {σ : ℕ → ℝ} (i k : ℕ) :
    ∀ ent : List (ℕ × ℕ × NetCheck.Form × ℝ),
      (∀ e ∈ ent, Form.Encl e.2.2.1 σ e.2.2.2 ∧ Form.WF Lt e.2.2.1) →
      Form.Encl (jsum Lt i k (ent.map fun e => (e.1, e.2.1, e.2.2.1))) σ
          (ent.map (fun e => if e.1 = i ∧ e.2.1 = k then e.2.2.2 else 0)).sum ∧
        (jsum Lt i k (ent.map fun e => (e.1, e.2.1, e.2.2.1))).a.length = Lt
  | [], _ => by
    refine ⟨?_, by simp [jsum, NetCheck.Form.const]⟩
    have := Form.const_encl 0 Lt σ
    simpa [jsum, ofFx] using this
  | e :: es, h => by
    obtain ⟨ih1, ih2⟩ := jsum_encl i k es fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨he1, he2⟩ := h e List.mem_cons_self
    simp only [List.map_cons, jsum, List.sum_cons]
    split_ifs with hm
    · refine ⟨Form.add_encl (by rw [he2, ih2]) he1 ih1, ?_⟩
      have he2' : e.2.2.1.a.length = Lt := he2
      simp only [NetCheck.Form.add, List.length_zipWith, he2', ih2, min_self]
    · simpa using ⟨ih1, ih2⟩

theorem D_cast : (((NetCheck.D : ℤ) : ℚ) : ℝ) = 10 ^ 12 := by norm_num [NetCheck.D]

theorem D_castR : ((NetCheck.D : ℤ) : ℝ) = 10 ^ 12 := by norm_num [NetCheck.D]

/-- **The summed forms as a symbol expansion**: `J = Jc + Σ_s σ_s·J_s + P`, `|P| ≤ Jr`, and
`|J| ≤ Jabs`. -/
theorem jforms_decomp {Lt : ℕ} {σ : ℕ → ℝ} (hσ : Val σ) {jac : List (ℕ × ℕ × NetCheck.Form)}
    {Jm : Matrix (Fin n) (Fin n) ℝ} (hJ : JOK Lt σ jac (fun i k => Jm i k)) :
    Dom (Jm - rm n (jc n (jforms n Lt jac)) -
        ∑ s ∈ Finset.range Lt, σ s • rm n (js n (jforms n Lt jac) s))
      (rm n (jr n (jforms n Lt jac))) ∧
    Dom Jm (rm n (jabs n (jforms n Lt jac))) := by
  obtain ⟨E, hmap, hprop, hsum⟩ := hJ
  have key : ∀ i k : Fin n, Form.Encl (fent (jforms n Lt jac) i k) σ (Jm i k) ∧
      (fent (jforms n Lt jac) i k).a.length = Lt := by
    intro i k
    have hf : fent (jforms n Lt jac) i k = jsum Lt i k jac := by
      simp [fent, jforms, List.getD_eq_getElem?_getD, i.isLt, k.isLt]
    obtain ⟨he, hl⟩ := jsum_encl (σ := σ) (Lt := Lt) i k E
      (fun e he => ⟨(hprop e he).2.2.1, (hprop e he).2.2.2⟩)
    rw [hmap, hsum i k] at he
    rw [hmap] at hl
    rw [hf]
    exact ⟨he, hl⟩
  constructor
  · intro i k
    obtain ⟨he, hl⟩ := key i k
    set f := fent (jforms n Lt jac) i k
    rw [Form.encl_iff, lin_eq_sum, hl] at he
    have e : (Jm - rm n (jc n (jforms n Lt jac)) -
        ∑ s ∈ Finset.range Lt, σ s • rm n (js n (jforms n Lt jac) s)) i k =
        (10 ^ 12 * Jm i k - ((f.c : ℝ) + ∑ s ∈ Finset.range Lt, (f.a.getD s 0 : ℝ) * σ s)) /
          10 ^ 12 := by
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, jc, js,
        rm_tab_apply]
      push_cast
      simp only [D_castR]
      have hs' : ∑ s ∈ Finset.range Lt, σ s * ((f.a.getD s 0 : ℝ) / 10 ^ 12) =
          (∑ s ∈ Finset.range Lt, (f.a.getD s 0 : ℝ) * σ s) / 10 ^ 12 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hs']
      field_simp
      ring
    have hr : rm n (jr n (jforms n Lt jac)) i k = (f.r : ℝ) / 10 ^ 12 := by
      simp only [jr, rm_tab_apply, f]
      push_cast
      simp only [D_castR]
    rw [e, hr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
    exact div_le_div_of_nonneg_right he (by norm_num)
  · intro i k
    obtain ⟨he, -⟩ := key i k
    set f := fent (jforms n Lt jac) i k
    rw [Form.encl_iff] at he
    have hl := abs_lin_le hσ f.a
    have ha : rm n (jabs n (jforms n Lt jac)) i k =
        (|(f.c : ℝ)| + (sumAbs f.a : ℝ) + f.r) / 10 ^ 12 := by
      simp only [jabs, rm_tab_apply, f]
      push_cast [iabs_eq]
      simp only [D_castR]
    rw [ha, le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 12)]
    have h1 := abs_le.1 he
    have h2 := abs_le.1 hl
    have h3 := abs_le.1 (le_refl |(f.c : ℝ)|)
    have h4 : -|(f.c : ℝ)| ≤ f.c ∧ (f.c : ℝ) ≤ |(f.c : ℝ)| := ⟨neg_abs_le _, le_abs_self _⟩
    have : |Jm i k * 10 ^ 12| ≤ |(f.c : ℝ)| + (sumAbs f.a : ℝ) + f.r :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)] at this

/-- **`|Q − Qc| ≤ R`** (spec §19.6), with `E = C − Cc` and `P = J − Jc − Σ_s ε_s·J_s`. -/
theorem q_dom (Jm C X Jc Jr Ja Cc Cr : Matrix (Fin n) (Fin n) ℝ) (Js : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℕ → ℝ) (Lt : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) (hε : ∀ s, |ε s| ≤ 1)
    (hP : Dom (Jm - Jc - ∑ s ∈ Finset.range Lt, ε s • Js s) Jr) (hJa : Dom Jm Ja)
    (hC : Dom (C - Cc) Cr) :
    Dom (qMat Jm C X σ - ((Ccᵀ * X * Jc + (Ccᵀ * X * Jc)ᵀ) + (-(2 * σ)) • (Ccᵀ * X * Cc)))
      (((∑ s ∈ Finset.range Lt, mabs (Ccᵀ * X * Js s + (Ccᵀ * X * Js s)ᵀ) +
          (mabs (Ccᵀ * X) * Jr + (mabs (Ccᵀ * X) * Jr)ᵀ)) +
          (Crᵀ * mabs X * Ja + (Crᵀ * mabs X * Ja)ᵀ)) +
        (2 * σ) • ((Crᵀ * mabs (X * Cc) + mabs (Ccᵀ * X) * Cr) + Crᵀ * mabs X * Cr)) := by
  set CX := Ccᵀ * X
  set S := ∑ s ∈ Finset.range Lt, ε s • Js s
  set P := Jm - Jc - S
  set E := C - Cc
  have hJ : Jm = Jc + S + P := by simp [P]
  have hC2 : C = Cc + E := by simp [E]
  have hS : CX * S = ∑ s ∈ Finset.range Lt, ε s • (CX * Js s) := by
    simp only [S, Finset.mul_sum, Matrix.mul_smul]
  have h1 : Cᵀ * X * Jm = CX * Jc + CX * S + CX * P + Eᵀ * X * Jm := by
    calc Cᵀ * X * Jm = CX * Jm + Eᵀ * X * Jm := by
          rw [hC2, transpose_add, Matrix.add_mul, Matrix.add_mul]
      _ = _ := by
          nth_rewrite 1 [hJ]
          simp only [Matrix.mul_add]
  have h2 : Cᵀ * X * C = CX * Cc + (Eᵀ * (X * Cc) + CX * E + Eᵀ * X * E) := by
    rw [hC2, transpose_add]
    simp only [Matrix.add_mul, Matrix.mul_add, CX, Matrix.mul_assoc]
    abel
  have hid : qMat Jm C X σ - ((CX * Jc + (CX * Jc)ᵀ) + (-(2 * σ)) • (CX * Cc)) =
      ((∑ s ∈ Finset.range Lt, ε s • (CX * Js s + (CX * Js s)ᵀ) + (CX * P + (CX * P)ᵀ)) +
        (Eᵀ * X * Jm + (Eᵀ * X * Jm)ᵀ)) -
      (2 * σ) • ((Eᵀ * (X * Cc) + CX * E) + Eᵀ * X * E) := by
    have hSt : (CX * S)ᵀ = ∑ s ∈ Finset.range Lt, ε s • (CX * Js s)ᵀ := by
      rw [hS, transpose_sum]; simp only [transpose_smul]
    simp only [qMat, h1, h2, transpose_add, Finset.sum_add_distrib, smul_add, hSt, ← hS]
    simp only [neg_smul, smul_add]
    abel
  rw [hid]
  have hsym : ∀ {A A' : Matrix (Fin n) (Fin n) ℝ}, Dom A A' → Dom (A + Aᵀ) (A' + A'ᵀ) :=
    fun h => h.add h.transpose
  refine Dom.sub ((Dom.add (Dom.add ?_ ?_) ?_)) ?_
  · refine Dom.sum _ fun s _ => ?_
    have := Dom.smul (hε s) (dom_mabs (CX * Js s + (CX * Js s)ᵀ))
    simpa using this
  · exact hsym ((dom_mabs CX).mul hP)
  · exact hsym ((hC.transpose.mul (dom_mabs X)).mul hJa)
  · refine Dom.smul (by rw [abs_of_nonneg (by linarith)]) ?_
    exact ((hC.transpose.mul (dom_mabs _)).add ((dom_mabs CX).mul hC)).add
      ((hC.transpose.mul (dom_mabs X)).mul hC)

theorem rm_symTerms (CX : List (List ℚ)) (F : List (List NetCheck.Form)) :
    ∀ Lt : ℕ, rm n (symTerms n CX F Lt) = ∑ s ∈ Finset.range Lt,
      mabs (rm n CX * rm n (js n F s) + (rm n CX * rm n (js n F s))ᵀ)
  | 0 => by simp [symTerms, rm_zero]
  | s + 1 => by
    rw [symTerms, rm_addM, rm_symTerms CX F s, Finset.sum_range_succ, rm_absM, rm_symM, rm_mm]

/-- **The leaf's verdict is sound**: a passing `yOk` on forms that enclose `J` at one symbol
vector `ε` (`|ε_s| ≤ 1`) and a box that contains `C` gives `PencilStable J C σ`. -/
theorem yOk_sound {Lt : ℕ} {sg : ℚ} (hsg : 0 ≤ sg) {F : List (List NetCheck.Form)}
    {Cc Cr : List (List ℚ)} {y : NetCheck.YData} (h : yOk n Lt sg F Cc Cr y = true)
    (Jm C : Matrix (Fin n) (Fin n) ℝ) (ε : ℕ → ℝ) (hε : ∀ s, |ε s| ≤ 1)
    (hP : Dom (Jm - rm n (jc n F) - ∑ s ∈ Finset.range Lt, ε s • rm n (js n F s)) (rm n (jr n F)))
    (hJa : Dom Jm (rm n (jabs n F))) (hC : Dom (C - rm n Cc) (rm n Cr)) :
    Net.PencilStable Jm C sg := by
  simp only [yOk, Bool.and_eq_true] at h
  obtain ⟨hx, hq⟩ := h
  set X := symUpper n y.X
  refine pencilStable_of_lyap Jm C (rm n X) sg (symUpper_symm _) (pdOk_sound hx)
    (fun z hz => ?_)
  have hM := pdOk_sound hq z hz
  rw [quad_qm] at hM
  have hσ : (0 : ℝ) ≤ sg := by exact_mod_cast hsg
  have hd := q_dom Jm C (rm n X) (rm n (jc n F)) (rm n (jr n F)) (rm n (jabs n F)) (rm n Cc)
    (rm n Cr) (fun s => rm n (js n F s)) ε Lt sg hσ hε hP hJa hC
  have hQc : rm n (Stab.qc n sg F Cc X) = ((rm n Cc)ᵀ * rm n X * rm n (jc n F) +
      ((rm n Cc)ᵀ * rm n X * rm n (jc n F))ᵀ) + (-(2 * (sg : ℝ))) • ((rm n Cc)ᵀ * rm n X * rm n Cc) := by
    simp only [Stab.qc, rm_addM, rm_symM, rm_mm, rm_smul, rm_tr]
    congr 2
    push_cast; ring
  have hR : rm n (qr n Lt sg F Cc Cr X) =
      ((∑ s ∈ Finset.range Lt, mabs ((rm n Cc)ᵀ * rm n X * rm n (js n F s) +
          ((rm n Cc)ᵀ * rm n X * rm n (js n F s))ᵀ) +
          (mabs ((rm n Cc)ᵀ * rm n X) * rm n (jr n F) + (mabs ((rm n Cc)ᵀ * rm n X) * rm n (jr n F))ᵀ)) +
          ((rm n Cr)ᵀ * mabs (rm n X) * rm n (jabs n F) + ((rm n Cr)ᵀ * mabs (rm n X) * rm n (jabs n F))ᵀ)) +
        (2 * (sg : ℝ)) • (((rm n Cr)ᵀ * mabs (rm n X * rm n Cc) + mabs ((rm n Cc)ᵀ * rm n X) * rm n Cr) +
          (rm n Cr)ᵀ * mabs (rm n X) * rm n Cr) := by
    simp only [qr, rm_addM, rm_symM, rm_mm, rm_smul, rm_tr, rm_absM, rm_symTerms]
    push_cast; rfl
  have hb := quad_ge_of_bound (qMat Jm C (rm n X) sg) (rm n (Stab.qc n sg F Cc X))
    (rm n (qr n Lt sg F Cc Cr X)) (fun i k => by
      rw [hQc, hR]; simpa only [Matrix.sub_apply] using hd i k) z
  linarith

end NetSound.Stab
