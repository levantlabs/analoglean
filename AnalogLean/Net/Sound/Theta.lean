import AnalogLean.Net.Sound.QForm
import AnalogLean.Net.Sound.Unary
import NetCheck.Leaf

/-!
# Soundness of the circuit forms, layer 1: θ bounds, symbols, input forms

The checker's input forms (`docs/net-checker-spec.md` §5.2–§5.3, `NetCheck/Circuit.lean`)
enclose the quantities they stand for.

* `thetaBounds_sound`: the θ certificate (`thetaCertOk`, checked by `thetaOk`) bounds
  `Temp.theta T0 T` on the leaf's temperature interval.
* `Form.combo_encl`, `Form.constQ_encl`: the two input constructors of `Circuit.lean`.
* `ArOK`: what one pass's arithmetic (`Ar α`) guarantees at a fixed valuation; instantiated for
  the tube pass (`tubeAr_ok`, affine forms) and the residual pass (`resAr_ok`, quadratic forms),
  so that inputs and devices are proven once for both passes.
* The valuations: `tubeVal` (parameters, θ, one `δ` per node) and `resVal` (parameters, θ);
  the symbols are `(x − centre)/radius` (`symb`).
* `inputs_ok`: the parameter forms, θ, node forms and `T − T0` built by `mkInputs` enclose the
  parameter values, `theta`, the node voltages `c(p) + y` (`c` the centre of
  `LeafCert.ofData`) and `T − T0`.
-/

namespace NetSound

open NetCheck Net

/-! ## Small facts -/

theorem ofFx_D : ofFx NetCheck.D = 1 := by
  simp only [ofFx, D_eq]; norm_num

theorem ofFx_mul_D (x : ℤ) : ofFx (x * NetCheck.D) = (x : ℝ) := by
  simp only [ofFx, D_eq]; push_cast; field_simp; norm_num

/-- The value of a symbol `(x − c)/r` (zero radius allowed: then `x = c` and the symbol is 0). -/
theorem symb {x c r : ℝ} (h : |x - c| ≤ r) :
    r * ((x - c) / r) = x - c ∧ |(x - c) / r| ≤ 1 := by
  rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with h0 | h0
  · subst h0
    have : x - c = 0 := abs_nonpos_iff.mp h
    simp [this]
  · refine ⟨by field_simp, ?_⟩
    rw [abs_div, abs_of_pos h0, div_le_one h0]; exact h

/-! ## §5.2 The θ certificate -/

/-- The θ certificate (`thetaCertOk`, spec §5.2) bounds `theta` on `[tlo, thi]` (all values at
`D = 10^12`). -/
theorem thetaBounds_sound {lo hi tlo thi t0 : ℤ} (h : thetaCertOk lo hi tlo thi t0 = true)
    {T : ℝ} (hT : ofFx tlo ≤ T ∧ T ≤ ofFx thi) :
    ofFx lo ≤ Temp.theta (ofFx t0) T ∧ Temp.theta (ofFx t0) T ≤ ofFx hi := by
  simp only [thetaCertOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨htlo, -⟩, ht0⟩, hlo⟩, hlohi⟩, c1⟩, c2⟩ := h
  simp only [thetaX, D_eq] at c1 c2
  have c1' : ((lo * lo * (thi * thi * thi) : ℤ) : ℝ) ≤ ((t0 * t0 * t0 * 10 ^ 12 * 10 ^ 12 : ℤ) : ℝ) := by
    exact_mod_cast c1
  have c2' : ((t0 * t0 * t0 * 10 ^ 12 * 10 ^ 12 : ℤ) : ℝ) ≤ ((hi * hi * (tlo * tlo * tlo) : ℤ) : ℝ) := by
    exact_mod_cast c2
  push_cast at c1' c2'
  have hlo' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hhi : (0 : ℝ) ≤ hi := by exact_mod_cast hlo.trans hlohi
  apply Temp.theta_bounds (Tlo := ofFx tlo) (Thi := ofFx thi)
  · simp only [ofFx]; have : (0 : ℝ) < t0 := by exact_mod_cast ht0
    positivity
  · simp only [ofFx]; have : (0 : ℝ) < tlo := by exact_mod_cast htlo
    positivity
  · exact hT
  · simp only [ofFx]; positivity
  · simp only [ofFx]; positivity
  · simp only [ofFx]
    calc _ = ((lo : ℝ) * lo * (thi * thi * thi)) / 10 ^ 60 := by ring
      _ ≤ ((t0 : ℝ) * t0 * t0 * 1000000000000 * 1000000000000) / 10 ^ 60 :=
          div_le_div_of_nonneg_right c1' (by positivity)
      _ = _ := by ring
  · simp only [ofFx]
    calc _ = ((t0 : ℝ) * t0 * t0 * 1000000000000 * 1000000000000) / 10 ^ 60 := by ring
      _ ≤ ((hi : ℝ) * hi * (tlo * tlo * tlo)) / 10 ^ 60 :=
          div_le_div_of_nonneg_right c2' (by positivity)
      _ = _ := by ring


/-- `t0Ok` (structure stage, `netOk`): the fixed-point `T0` is exact. -/
theorem t0Fx_eq {n r nx : ℕ} {N : Netlist n r nx} (h : t0Ok N = true) :
    ofFx (t0Fx N) = ((N.T0 : ℚ) : ℝ) := by
  simp only [t0Ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have h2 : ((t0Fx N : ℤ) : ℝ) * (N.T0.den : ℤ) = (N.T0.num : ℝ) * (NetCheck.D : ℤ) := by
    exact_mod_cast h.2
  have hd : (0 : ℝ) < (N.T0.den : ℝ) := by exact_mod_cast N.T0.den_pos
  rw [Rat.cast_def, ofFx, D_eq] at *
  push_cast at h2
  field_simp
  linarith

/-- The leaf's θ bounds (`leafTheta`, certified by `thetaOk`) enclose `theta T0 T` for `T` in
the box's temperature interval (`T0` exact by `t0Ok`). -/
theorem leafTheta_sound {n r nx : ℕ} {N : Netlist n r nx} {B : NetCheck.Box}
    (hθ : thetaOk N B = true) (ht0 : t0Ok N = true) {T : ℝ}
    (hT : ofFx (boxT B).1 ≤ T ∧ T ≤ ofFx (boxT B).2) :
    ofFx (leafTheta N B).1 ≤ Temp.theta ((N.T0 : ℚ) : ℝ) T ∧
      Temp.theta ((N.T0 : ℚ) : ℝ) T ≤ ofFx (leafTheta N B).2 := by
  rw [← t0Fx_eq ht0]
  exact thetaBounds_sound hθ hT

/-! ## `lin` as a finite sum -/

theorem lin_eq_sum : ∀ (a : List ℤ) (σ : ℕ → ℝ),
    lin a σ = ∑ s ∈ Finset.range a.length, ((a.getD s 0 : ℤ) : ℝ) * σ s
  | [], σ => by simp
  | x :: xs, σ => by
    rw [lin_cons, lin_eq_sum xs, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem unitNums_length (L j : ℕ) (v : ℤ) : (unitNums L j v).length = L := by
  simp [unitNums]

theorem lin_unitNums (L j : ℕ) (v : ℤ) (σ : ℕ → ℝ) (hj : j < L) :
    lin (unitNums L j v) σ = v * σ j := by
  rw [lin_eq_sum, unitNums_length]
  have : ∀ s ∈ Finset.range L, (((unitNums L j v).getD s 0 : ℤ) : ℝ) * σ s =
      if s = j then (v : ℝ) * σ j else 0 := by
    intro s hs
    have hs' : s < L := Finset.mem_range.mp hs
    simp only [unitNums, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs',
      Option.map_some, Option.getD_some]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range L) j]
  simp [hj]

/-! ## §5.3 The input constructors `combo` and `constQ` -/

namespace Form

/-- `combo(c, nums)` (spec §5.3) encloses `c + Σ nums[s]·σ_s / D` (values through `ofFx`;
`nums` at scale `D²`). -/
theorem combo_encl {σ : ℕ → ℝ} (hσ : Val σ) (c : ℤ) (nums : List ℤ) :
    Form.Encl (NetCheck.Form.combo c nums) σ (ofFx c + lin nums σ / 10 ^ 24) := by
  have h1 := lin_roundList hσ NetCheck.D nums
  apply Form.encl_of_scaled (k := NetCheck.D) (T := (roundList NetCheck.D nums).2) D_pos _ rfl
  simp only [NetCheck.Form.combo]
  rw [D_cast] at h1 ⊢
  calc _ = |lin nums σ - 10 ^ 12 * lin (roundList NetCheck.D nums).1 σ| := by
        congr 1; simp only [ofFx]; ring
    _ ≤ _ := h1

theorem combo_wf (c : ℤ) (nums : List ℤ) :
    Form.WF nums.length (NetCheck.Form.combo c nums) := by
  simp [Form.WF, NetCheck.Form.combo]

/-- `const_q(x)` (spec §5.3) encloses the rational `x`. -/
theorem constQ_encl (x : ℚ) (L : ℕ) (σ : ℕ → ℝ) :
    Form.Encl (NetCheck.Form.constQ x L) σ (x : ℝ) := by
  have hd : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  apply Form.encl_of_scaled (k := x.den) (T := (rnd (x.num * NetCheck.D) x.den).2) hd _ rfl
  simp only [NetCheck.Form.constQ, lin_replicate_zero, add_zero]
  rw [← rnd_real]
  have hd' : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  rw [Rat.cast_def]
  push_cast [D_cast]
  apply le_of_eq
  congr 1
  field_simp

theorem constQ_wf (x : ℚ) (L : ℕ) : Form.WF L (NetCheck.Form.constQ x L) := by
  simp [Form.WF, NetCheck.Form.constQ]

end Form


/-! ## The arithmetic of a pass -/

theorem fitLen_of_length {L : ℕ} {xs : List ℤ} (h : xs.length = L) : fitLen L xs = xs := by
  subst h; simp [fitLen]

/-- What the operations of a pass (`Ar α`) guarantee at one valuation `σ`: `G A x` says that
`A` encloses `x` and has the base shape (affine: length `L0`; quadratic: linear length `K` and
a full triangle). Base operations keep `G`; `combo` needs `Lb` numerators. `lift` and
`constQT` (full length) are not part of it: the assembly treats them per pass. -/
structure ArOK {α : Type} (ar : Ar α) (σ : ℕ → ℝ) (Lb : ℕ) (G : α → ℝ → Prop) : Prop where
  add : ∀ {A B : α} {x y : ℝ}, G A x → G B y → G (ar.add A B) (x + y)
  sub : ∀ {A B : α} {x y : ℝ}, G A x → G B y → G (ar.sub A B) (x - y)
  neg : ∀ {A : α} {x : ℝ}, G A x → G (ar.neg A) (-x)
  addConst : ∀ {A : α} {x : ℝ} (k : ℤ), G A x → G (ar.addConst A k) (x + ofFx k)
  scale : ∀ {A : α} {x : ℝ} (num : ℤ) {den : ℤ}, 0 < den → G A x →
    G (ar.scale A num den) (x * num / den)
  mul : ∀ {A B : α} {x y : ℝ}, G A x → G B y → G (ar.mul A B) (x * y)
  sqr : ∀ {A : α} {x : ℝ}, G A x → G (ar.sqr A) (x * x)
  constQ : ∀ q : ℚ, G (ar.constQ q) (q : ℝ)
  combo : ∀ (c : ℤ) (nums : List ℤ), nums.length = Lb →
    G (ar.combo c nums) (ofFx c + lin nums σ / 10 ^ 24)
  zero : G ar.zero 0
  /-- A unary tag (spec §3.9) encloses its meaning `UFun.eval` (`Sound/Unary.lean`). -/
  una : ∀ (f : UFun) {A : α} {x : ℝ}, G A x → G (ar.una f A) (UFun.eval f x)

/-- The tube pass's predicate: affine enclosure at `σ` and length `L0`. -/
def TubeG (σ : ℕ → ℝ) (L0 : ℕ) (A : NetCheck.Form) (x : ℝ) : Prop :=
  Form.Encl A σ x ∧ Form.WF L0 A

/-- The residual pass's predicate: quadratic enclosure over `K` product symbols at `σ`,
linear length `K` and a full triangle. -/
def ResG (σ : ℕ → ℝ) (K : ℕ) (A : NetCheck.QForm) (x : ℝ) : Prop :=
  QForm.Encl K A σ x ∧ QForm.WF K K A

theorem tubeAr_ok {σ : ℕ → ℝ} (hσ : Val σ) (L0 Lt : ℕ) :
    ArOK (tubeAr L0 Lt) σ L0 (TubeG σ L0) where
  add hA hB := ⟨Form.add_encl (hA.2.trans hB.2.symm) hA.1 hB.1, Form.add_wf hA.2 hB.2⟩
  sub hA hB := ⟨Form.sub_encl (hA.2.trans hB.2.symm) hA.1 hB.1, Form.sub_wf hA.2 hB.2⟩
  neg hA := ⟨Form.neg_encl hA.1, Form.neg_wf hA.2⟩
  addConst k hA := ⟨Form.addConst_encl k hA.1, Form.addConst_wf k hA.2⟩
  scale num _ hd hA := ⟨Form.scale_encl hσ num hd hA.1, Form.scale_wf _ _ hA.2⟩
  mul hA hB := ⟨Form.mul_encl hσ _ (hA.2.trans hB.2.symm) hA.1 hB.1, Form.mul_wf _ hA.2 hB.2⟩
  sqr hA := ⟨Form.sqr_encl hσ _ hA.1, Form.sqr_wf _ hA.2⟩
  constQ q := ⟨Form.constQ_encl q L0 σ, Form.constQ_wf q L0⟩
  combo c nums h := by
    show TubeG σ L0 (NetCheck.Form.combo c (fitLen L0 nums)) _
    rw [fitLen_of_length h]
    exact ⟨Form.combo_encl hσ c nums, h ▸ Form.combo_wf c nums⟩
  zero := ⟨by simpa [ofFx, tubeAr] using Form.const_encl 0 L0 σ, Form.const_wf 0 L0⟩
  una f _ _ hA := ⟨Unary.Form.una_encl hσ f hA.1, Unary.Form.una_wf f hA.2⟩

theorem resAr_ok {σ : ℕ → ℝ} (hσ : Val σ) (K Lt : ℕ) :
    ArOK (resAr K Lt) σ K (ResG σ K) where
  add hA hB := ⟨QForm.add_encl (hA.2.1.trans hB.2.1.symm) (hA.2.2.trans hB.2.2.symm) hA.1 hB.1,
    QForm.add_wf hA.2 hB.2⟩
  sub hA hB := ⟨QForm.sub_encl (hA.2.1.trans hB.2.1.symm) (hA.2.2.trans hB.2.2.symm) hA.1 hB.1,
    QForm.sub_wf hA.2 hB.2⟩
  neg hA := ⟨QForm.neg_encl hA.1, QForm.neg_wf hA.2⟩
  addConst k hA := ⟨QForm.addConst_encl k hA.1, QForm.addConst_wf k hA.2⟩
  scale num _ hd hA := ⟨QForm.scale_encl hσ num hd hA.1, QForm.scale_wf _ _ hA.2⟩
  mul hA hB := ⟨QForm.mul_encl_wf hσ hA.2 hB.2 hA.1 hB.1, QForm.mul_wf hA.2 hB.2⟩
  sqr hA := ⟨QForm.mul_encl_wf hσ hA.2 hA.2 hA.1 hA.1, QForm.mul_wf hA.2 hA.2⟩
  constQ q := ⟨QForm.ofForm_encl K _ (Form.constQ_encl q K σ),
    QForm.ofForm_wf (Form.constQ_wf q K)⟩
  combo c nums h := by
    show ResG σ K (QForm.ofForm (NetCheck.Form.combo c (fitLen K nums)) (nbOf K)) _
    rw [fitLen_of_length h]
    exact ⟨QForm.ofForm_encl K _ (Form.combo_encl hσ c nums),
      QForm.ofForm_wf (h ▸ Form.combo_wf c nums)⟩
  zero := ⟨QForm.ofForm_encl K _ (by simpa [ofFx] using Form.const_encl 0 K σ),
    QForm.ofForm_wf (Form.const_wf 0 K)⟩
  una f _ _ hA := ⟨Unary.QForm.una_encl hσ f hA.1, Unary.QForm.una_wf f hA.2⟩


/-! ## §5.3 The input lists -/

section Lists

variable {α : Type} (ar : Ar α)

theorem paramForms_getD (L : ℕ) : ∀ (k : ℕ) (ps : List (ℤ × ℤ)) (i : ℕ),
    i < ps.length → (paramForms ar L k ps).getD i ar.zero =
      ar.combo (ps.getD i (0, 0)).1 (unitNums L (k + i) ((ps.getD i (0, 0)).2 * NetCheck.D))
  | _, [], _, h => by simp at h
  | k, p :: ps, 0, _ => by simp [paramForms]
  | k, p :: ps, i + 1, h => by
    simp only [paramForms, List.getD_cons_succ]
    rw [paramForms_getD L (k + 1) ps i (by simpa using h)]
    congr 2; omega

theorem paramForms_getD_ge (L : ℕ) : ∀ (k : ℕ) (ps : List (ℤ × ℤ)) (i : ℕ),
    ps.length ≤ i → (paramForms ar L k ps).getD i ar.zero = ar.zero
  | _, [], _, _ => by simp [paramForms]
  | k, p :: ps, 0, h => by simp at h
  | k, p :: ps, i + 1, h => by
    simp only [paramForms, List.getD_cons_succ]
    exact paramForms_getD_ge L (k + 1) ps i (by simpa using h)

theorem nodeForms_getD (rads : List ℤ) (extra : ℕ → List ℤ) : ∀ (k : ℕ) (cs : List ℤ)
    (rows : List (List ℤ)) (i : ℕ), i < cs.length → i < rows.length →
    (nodeForms ar rads extra k cs rows).getD i ar.zero =
      ar.combo (cs.getD i 0) (rowNums (rows.getD i []) rads ++ extra (k + i))
  | _, [], _, _, h, _ => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h
  | k, c :: cs, row :: rows, 0, _, _ => by simp [nodeForms]
  | k, c :: cs, row :: rows, i + 1, h1, h2 => by
    simp only [nodeForms, List.getD_cons_succ]
    rw [nodeForms_getD rads extra (k + 1) cs rows i (by simpa using h1) (by simpa using h2)]
    congr 3; omega

theorem nodeForms_getD_ge (rads : List ℤ) (extra : ℕ → List ℤ) : ∀ (k : ℕ) (cs : List ℤ)
    (rows : List (List ℤ)) (i : ℕ), cs.length ≤ i →
    (nodeForms ar rads extra k cs rows).getD i ar.zero = ar.zero
  | _, [], _, _, _ => by simp [nodeForms]
  | _, _ :: _, [], _, _ => by simp [nodeForms]
  | k, c :: cs, row :: rows, 0, h => by simp at h
  | k, c :: cs, row :: rows, i + 1, h => by
    simp only [nodeForms, List.getD_cons_succ]
    exact nodeForms_getD_ge rads extra (k + 1) cs rows i (by simpa using h)

end Lists

theorem rowNums_length {row rads : List ℤ} (h : row.length = rads.length) :
    (rowNums row rads).length = row.length := by
  simp [rowNums, h]

theorem rowNums_getD {row rads : List ℤ} (h : row.length = rads.length) (s : ℕ) :
    (rowNums row rads).getD s 0 = row.getD s 0 * rads.getD s 0 := by
  simp only [rowNums, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hs : s < row.length
  · rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (h ▸ hs)]; rfl
  · rw [List.getElem?_eq_none (not_lt.mp hs), List.getElem?_eq_none (h ▸ not_lt.mp hs)]; simp


/-! ## The structure facts a leaf provides -/

/-- The structure-stage facts the circuit-form lemmas use. Every conjunct is a conjunct of
`structureOk N B L Sp` (`LeafOK.of_structureOk`). -/
def LeafOK {n r nx : ℕ} (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) : Prop :=
  shapeOk N B L = true ∧ wPosOk L = true ∧ thetaOk N B = true ∧ netOk N B = true

theorem LeafOK.of_structureOk {n r nx : ℕ} {N : Netlist n r nx} {B : NetCheck.Box}
    {L : LeafData} {Sp : Spec n} (h : structureOk N B L Sp = true) : LeafOK N B L := by
  simp only [structureOk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.2, h.1.2⟩

section LeafFacts

variable {n r nx : ℕ} {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData}

theorem LeafOK.box_length (h : LeafOK N B L) : B.length = 7 + nx := by
  have := h.1; simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.1.1.1

theorem LeafOK.c0_length (h : LeafOK N B L) : L.c0.length = n := by
  have := h.1; simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.1.2

theorem LeafOK.w_length (h : LeafOK N B L) : L.w.length = n := by
  have := h.1; simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.2

theorem LeafOK.S_length (h : LeafOK N B L) : L.S.length = n := by
  have := h.1; simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.2

theorem LeafOK.S_row (h : LeafOK N B L) (i : ℕ) (hi : i < n) :
    (L.S.getD i []).length = 7 + nx + 1 := by
  have := h.1; simp only [shapeOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
  have hS := this.1.1.1.2
  have hl := this.1.1.1.1.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simpa using hS _ (List.getElem_mem _)

theorem LeafOK.regions_length (h : LeafOK N B L) : L.regions.length = N.mosList.length := by
  have := h.1; simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at this; exact this.2

theorem LeafOK.w_pos (h : LeafOK N B L) (i : ℕ) (hi : i < n) : 0 < L.w.getD i 0 := by
  have := h.2.1; simp only [wPosOk, List.all_eq_true, decide_eq_true_eq] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.w_length]; exact hi),
    Option.getD_some]
  exact this _ (List.getElem_mem _)

theorem LeafOK.t0Ok (h : LeafOK N B L) : t0Ok N = true := by
  have := h.2.2.2; simp only [netOk, Bool.and_eq_true] at this; exact this.1.1.1.2

theorem LeafOK.mosOk (h : LeafOK N B L) {M : Mos n r} (hM : M ∈ N.mosList) : mosOk M = true := by
  have := h.2.2.2; simp only [netOk, Bool.and_eq_true, List.all_eq_true] at this
  exact this.1.1.1.1.2 M hM

end LeafFacts

/-! ## Values and valuations -/

section Values

variable {n r nx : ℕ}

/-- The integer box of a checker box, `(lo, hi)` of parameter `j` (`(0, 0)` past the end; the
structure stage checks the length). This is the box the cover theorem `Net.Tree.cover` sees. -/
def ibox (m : ℕ) (B : NetCheck.Box) : IBox m :=
  ⟨fun j => (B.getD j.val (0, 0)).1, fun j => (B.getD j.val (0, 0)).2⟩

/-- The parameter vector indexed by `ℕ` (`0` past the end). -/
noncomputable def pvec (p : Params nx) (j : ℕ) : ℝ :=
  if h : j < 7 + nx then p.toVec ⟨j, h⟩ else 0

/-- `theta` at the netlist's `T0` and the point's temperature. -/
noncomputable def thetaOf (N : Netlist n r nx) (p : Params nx) : ℝ :=
  Temp.theta ((N.T0 : ℚ) : ℝ) p.T

/-- The real certificate of a checker leaf: `LeafCert.ofData` on the leaf's integer box with
the checker's θ centre. Its `centre` is what the node forms enclose. -/
noncomputable def leafCert (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) :
    LeafCert n nx :=
  LeafCert.ofData L (ibox (7 + nx) B) (leafSyms N B).thm

/-- The base valuation of a leaf (spec §5.1): symbol `j < m` is `(p_j − p0_j)/rad_j`, symbol
`m` is `(θ − θm)/θr`, symbol `m + 1 + s` is `δ s`. -/
noncomputable def baseVal (N : Netlist n r nx) (B : NetCheck.Box) (p : Params nx)
    (δ : ℕ → ℝ) : ℕ → ℝ := fun s =>
  if s < 7 + nx then
    (pvec p s - ofFx ((leafSyms N B).pr.getD s (0, 0)).1) / ofFx ((leafSyms N B).pr.getD s (0, 0)).2
  else if s = 7 + nx then
    (thetaOf N p - ofFx (leafSyms N B).thm) / ofFx (leafSyms N B).thr
  else δ (s - (7 + nx + 1))

/-- Tube symbols: `δ_i = y_i / w_i`. -/
noncomputable def tubeDelta (L : LeafData) (y : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then y ⟨i, h⟩ / ofFx (L.w.getD i 0) else 0

theorem centre_symb {lo hi : ℤ} {x : ℝ} (h : ofFx lo ≤ x ∧ x ≤ ofFx hi) :
    |x - ofFx (centre lo hi).1| ≤ ofFx (centre lo hi).2 := by
  simp only [centre]
  have h1 : 2 * ((lo + hi) / 2) ≤ lo + hi := by omega
  have h1' : ((2 * ((lo + hi) / 2) : ℤ) : ℝ) ≤ ((lo + hi : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at h1'
  simp only [ofFx] at h ⊢
  have hx1 : (lo : ℝ) ≤ x * 10 ^ 12 := by rw [← div_le_iff₀ (by norm_num)]; exact h.1
  have hx2 : x * 10 ^ 12 ≤ hi := by rw [← le_div_iff₀ (by norm_num)]; exact h.2
  set c : ℝ := (((lo + hi) / 2 : ℤ) : ℝ)
  have key : |x * 10 ^ 12 - c| ≤ (hi : ℝ) - c := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show x - c / 10 ^ 12 = (x * 10 ^ 12 - c) / 10 ^ 12 by field_simp, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
  push_cast
  exact div_le_div_of_nonneg_right key (by positivity)

theorem leafSyms_pr_getD (N : Netlist n r nx) (B : NetCheck.Box) (s : ℕ) :
    (leafSyms N B).pr.getD s (0, 0) = centre (B.getD s (0, 0)).1 (B.getD s (0, 0)).2 := by
  simp only [leafSyms, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases B[s]? <;> rfl

theorem leafSyms_pr_length (N : Netlist n r nx) (B : NetCheck.Box) :
    (leafSyms N B).pr.length = B.length := by
  simp [leafSyms]

/-- The parameter point lies in the leaf's box. -/
def InBox (B : NetCheck.Box) (p : Params nx) : Prop := (ibox (7 + nx) B).toBox.Mem p.toVec

theorem InBox.coord {B : NetCheck.Box} {p : Params nx} (hp : InBox B p) (s : ℕ) (hs : s < 7 + nx) :
    ofFx (B.getD s (0, 0)).1 ≤ pvec p s ∧ pvec p s ≤ ofFx (B.getD s (0, 0)).2 := by
  have := hp ⟨s, hs⟩
  simp only [NetSound.pvec, hs, ↓reduceDIte]
  simpa [ibox, IBox.toBox] using this

theorem pvec_T (p : Params nx) : pvec p 6 = p.T := by
  simp only [pvec, show 6 < 7 + nx by omega, ↓reduceDIte]
  show p.toVec (Fin.castAdd nx 6) = _
  simp [Params.toVec]

theorem InBox.T {B : NetCheck.Box} {p : Params nx} (hp : InBox B p) :
    ofFx (boxT B).1 ≤ p.T ∧ p.T ≤ ofFx (boxT B).2 := by
  have := hp.coord 6 (by omega)
  rw [pvec_T] at this
  simpa [boxT, tIdx] using this

variable {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

theorem thetaOf_mem (hL : LeafOK N B L) (hp : InBox B p) :
    ofFx (leafTheta N B).1 ≤ thetaOf N p ∧ thetaOf N p ≤ ofFx (leafTheta N B).2 :=
  leafTheta_sound hL.2.2.1 hL.t0Ok hp.T

theorem baseVal_param (hp : InBox B p) (δ : ℕ → ℝ) (s : ℕ) (hs : s < 7 + nx) :
    ofFx ((leafSyms N B).pr.getD s (0, 0)).2 * baseVal N B p δ s =
      pvec p s - ofFx ((leafSyms N B).pr.getD s (0, 0)).1 ∧ |baseVal N B p δ s| ≤ 1 := by
  have h := centre_symb (hp.coord s hs)
  rw [← leafSyms_pr_getD N B s] at h
  simp only [baseVal, hs, ↓reduceIte]
  exact symb h

theorem baseVal_theta (hL : LeafOK N B L) (hp : InBox B p) (δ : ℕ → ℝ) :
    ofFx (leafSyms N B).thr * baseVal N B p δ (7 + nx) = thetaOf N p - ofFx (leafSyms N B).thm ∧
      |baseVal N B p δ (7 + nx)| ≤ 1 := by
  have h := centre_symb (thetaOf_mem hL hp)
  simp only [baseVal, lt_irrefl, ↓reduceIte]
  exact symb h

theorem baseVal_delta (δ : ℕ → ℝ) (i : ℕ) : baseVal N B p δ (7 + nx + 1 + i) = δ i := by
  simp only [baseVal, show ¬ 7 + nx + 1 + i < 7 + nx by omega,
    show 7 + nx + 1 + i ≠ 7 + nx by omega, ↓reduceIte]
  congr 1; omega

theorem baseVal_val (hL : LeafOK N B L) (hp : InBox B p) {δ : ℕ → ℝ} (hδ : ∀ i, |δ i| ≤ 1) :
    Val (baseVal N B p δ) := by
  intro s
  by_cases h1 : s < 7 + nx
  · exact (baseVal_param hp δ s h1).2
  by_cases h2 : s = 7 + nx
  · subst h2; exact (baseVal_theta hL hp δ).2
  obtain ⟨i, rfl⟩ : ∃ i, s = 7 + nx + 1 + i := ⟨s - (7 + nx + 1), by omega⟩
  rw [baseVal_delta]; exact hδ i

theorem tubeDelta_spec {y : Fin n → ℝ} (hy : y ∈ tube (leafCert N B L).w)
    (i : ℕ) : |tubeDelta L y i| ≤ 1 ∧ ∀ h : i < n, ofFx (L.w.getD i 0) * tubeDelta L y i = y ⟨i, h⟩ := by
  unfold tubeDelta
  by_cases h : i < n
  · simp only [h, ↓reduceDIte]
    have hy' : |y ⟨i, h⟩ - 0| ≤ ofFx (L.w.getD i 0) := by simpa [leafCert, LeafCert.ofData] using hy ⟨i, h⟩
    have := symb hy'
    simp only [sub_zero] at this
    exact ⟨this.2, fun _ => this.1⟩
  · simp only [h, ↓reduceDIte, abs_zero, zero_le_one, true_and]
    simp

end Values


/-! ## The centre -/

section Centre

variable {n r nx : ℕ} {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

/-- The radii of a node row: `rad_0, …, rad_{m−1}, θr` (spec §5.3). -/
def radsOf (sy : Syms) : List ℤ := sy.pr.map (·.2) ++ [sy.thr]

theorem pvec_fin (p : Params nx) (j : Fin (7 + nx)) : pvec p j.val = p.toVec j := by
  simp [pvec, j.isLt]

/-- The node forms' centre value: `c0_i + Σ_j S[i][j]·rad_j·σ_j + S[i][m]·θr·σ_m` (scale `D²`)
is the centre `c(p)_i` of `LeafCert.ofData`, at any valuation whose parameter and θ symbols
are those of the leaf. -/
theorem centre_eq (hL : LeafOK N B L) {σ : ℕ → ℝ}
    (hσp : ∀ s < 7 + nx, ofFx ((leafSyms N B).pr.getD s (0, 0)).2 * σ s =
      pvec p s - ofFx ((leafSyms N B).pr.getD s (0, 0)).1)
    (hσθ : ofFx (leafSyms N B).thr * σ (7 + nx) = thetaOf N p - ofFx (leafSyms N B).thm)
    (i : ℕ) (hi : i < n) :
    (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p ⟨i, hi⟩ =
      ofFx (L.c0.getD i 0) + lin (rowNums (L.S.getD i []) (radsOf (leafSyms N B))) σ / 10 ^ 24 := by
  have hrow := hL.S_row i hi
  have hprl : (leafSyms N B).pr.length = 7 + nx := by rw [leafSyms_pr_length, hL.box_length]
  have hrl : (radsOf (leafSyms N B)).length = 7 + nx + 1 := by simp [radsOf, hprl]
  have hlen : (L.S.getD i []).length = (radsOf (leafSyms N B)).length := by rw [hrow, hrl]
  rw [lin_eq_sum, rowNums_length hlen, hrow, Finset.sum_range_succ, add_div, Finset.sum_div]
  simp only [LeafCert.centre, leafCert, LeafCert.ofData, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Pi.sub_apply]
  rw [add_assoc]
  congr 1
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [rowNums_getD hlen]
    have hj := j.isLt
    have hr : (radsOf (leafSyms N B)).getD j.val 0 = ((leafSyms N B).pr.getD j.val (0, 0)).2 := by
      simp only [radsOf, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hprl]), List.getElem?_map]
      cases (leafSyms N B).pr[j.val]? <;> rfl
    rw [hr]
    have h1 := hσp j.val hj
    have hp0 : ofFx ((ibox (7 + nx) B).mid j) = ofFx ((leafSyms N B).pr.getD j.val (0, 0)).1 := by
      rw [leafSyms_pr_getD]; rfl
    rw [hp0, ← pvec_fin, ← h1]
    simp only [ofFx]; push_cast; ring
  · rw [rowNums_getD hlen]
    have hr : (radsOf (leafSyms N B)).getD (7 + nx) 0 = (leafSyms N B).thr := by
      simp only [radsOf, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp [hprl])]
      simp [hprl]
    rw [hr]
    have : Temp.theta ((N.T0 : ℚ) : ℝ) p.T - ofFx (leafSyms N B).thm =
        ofFx (leafSyms N B).thr * σ (7 + nx) := by rw [hσθ]; rfl
    rw [this]
    simp only [ofFx]; push_cast; ring

end Centre


/-! ## The inputs of a pass -/

section Inputs

variable {n r nx : ℕ} {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

theorem G_congr {α : Type} {G : α → ℝ → Prop} {A : α} {x y : ℝ} (h : G A x) (e : x = y) :
    G A y := e ▸ h

/-- What the inputs of a pass enclose: parameter `j` its value (`0` past the end), θ the
value of `theta`, node `i` the value `v i`, and `Tm` the value `T − T0`. -/
structure InputsOK {α : Type} (ar : Ar α) (G : α → ℝ → Prop) (I : Inputs α)
    (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) : Prop where
  P : ∀ j, G (I.P.getD j ar.zero) (pvec p j)
  TH : G I.TH (thetaOf N p)
  X : ∀ i : Fin n, G (I.X.getD i.val ar.zero) (v i)
  Tm : G I.Tm (p.T - ((N.T0 : ℚ) : ℝ))

/-- The inputs of a pass (spec §5.3) over `Lb` base symbols enclose the parameter values,
`theta`, the node values `c(p)_i + yv_i` and `T − T0`, at any valuation whose parameter and θ
symbols are those of the leaf and whose extra (tube) numerators of node `i` give `yv_i`. -/
theorem mkInputs_ok {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}
    (hok : ArOK ar σ Lb G) (hL : LeafOK N B L)
    (hσp : ∀ s < 7 + nx, ofFx ((leafSyms N B).pr.getD s (0, 0)).2 * σ s =
      pvec p s - ofFx ((leafSyms N B).pr.getD s (0, 0)).1)
    (hσθ : ofFx (leafSyms N B).thr * σ (7 + nx) = thetaOf N p - ofFx (leafSyms N B).thm)
    (hLb : 7 + nx + 1 ≤ Lb) (extra : ℕ → List ℤ) (yv : Fin n → ℝ)
    (hex : ∀ i (h : i < n), (extra i).length = Lb - (7 + nx + 1) ∧
      lin (extra i) (fun s => σ (s + (7 + nx + 1))) / 10 ^ 24 = yv ⟨i, h⟩) :
    InputsOK ar G (mkInputs ar N Lb (7 + nx) (leafSyms N B) L extra) N p
      (fun i => (leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p i + yv i) := by
  have hprl : (leafSyms N B).pr.length = 7 + nx := by rw [leafSyms_pr_length, hL.box_length]
  have hP : ∀ j, G ((mkInputs ar N Lb (7 + nx) (leafSyms N B) L extra).P.getD j ar.zero)
      (pvec p j) := by
    intro j
    simp only [mkInputs]
    by_cases hj : j < 7 + nx
    · rw [paramForms_getD ar Lb 0 _ j (by rw [hprl]; exact hj), zero_add]
      refine G_congr (hok.combo _ _ (unitNums_length _ _ _)) ?_
      rw [lin_unitNums _ _ _ _ (by omega)]
      have := hσp j hj
      simp only [ofFx] at this ⊢
      push_cast [D_cast]
      linear_combination this
    · rw [paramForms_getD_ge ar Lb 0 _ j (by rw [hprl]; omega)]
      refine G_congr hok.zero ?_
      simp [pvec, hj]
  refine ⟨hP, ?_, ?_, ?_⟩
  · simp only [mkInputs]
    refine G_congr (hok.combo _ _ (unitNums_length _ _ _)) ?_
    rw [lin_unitNums _ _ _ _ (by omega)]
    simp only [ofFx] at hσθ ⊢
    push_cast [D_cast]
    linear_combination hσθ
  · intro ⟨i, hi⟩
    simp only [mkInputs]
    have hrow := hL.S_row i hi
    have hrl : (radsOf (leafSyms N B)).length = 7 + nx + 1 := by simp [radsOf, hprl]
    have hlen : (L.S.getD i []).length = (radsOf (leafSyms N B)).length := by rw [hrow, hrl]
    rw [nodeForms_getD ar _ extra 0 _ _ i (by rw [hL.c0_length]; exact hi)
      (by rw [hL.S_length]; exact hi), zero_add]
    rw [show (leafSyms N B).pr.map (·.2) ++ [(leafSyms N B).thr] = radsOf (leafSyms N B) from rfl]
    have hnl : (rowNums (L.S.getD i []) (radsOf (leafSyms N B))).length = 7 + nx + 1 := by
      rw [rowNums_length hlen, hrow]
    obtain ⟨he1, he2⟩ := hex i hi
    refine G_congr (hok.combo _ _ (by simp only [List.length_append]; rw [hnl, he1]; omega)) ?_
    rw [lin_append, hnl, add_div, ← add_assoc, ← centre_eq hL hσp hσθ i hi, he2]
  · simp only [mkInputs]
    refine G_congr (hok.addConst _ (hP 6)) ?_
    rw [pvec_T, ofFx_neg, t0Fx_eq hL.t0Ok]; ring

/-- A terminal's form encloses its voltage (`volt`): ground `0`, a rail its source value
(constant or external parameter), an unknown node `v i`. -/
theorem nodeForm_ok {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}
    (hok : ArOK ar σ Lb G) {I : Inputs α} {v : Fin n → ℝ} (hI : InputsOK ar G I N p v)
    (a : Node n r) : G (nodeForm ar N I a) (volt N p v a) := by
  cases a with
  | gnd => exact hok.zero
  | free i => exact hI.X i
  | rail j =>
    simp only [nodeForm, volt]
    cases N.railVal j with
    | const c => exact hok.constQ c
    | ext k =>
      simp only [srcForm, srcVal]
      refine G_congr (hI.P (7 + k.val)) ?_
      simp only [pvec, show 7 + k.val < 7 + nx by omega, ↓reduceDIte]
      show p.toVec (Fin.natAdd 7 k) = _
      simp [Params.toVec]

end Inputs


/-! ## The two passes' inputs -/

section Passes

variable {n r nx : ℕ} {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

/-- The tube pass's base valuation (spec §5.1): parameters, θ, `δ_i = y_i / w_i`. -/
noncomputable def tubeVal (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) (p : Params nx)
    (y : Fin n → ℝ) : ℕ → ℝ :=
  baseVal N B p (tubeDelta L y)

/-- The residual pass's base valuation: parameters and θ (the aux symbols are set by the
assembly). -/
noncomputable def resVal (N : Netlist n r nx) (B : NetCheck.Box) (p : Params nx) : ℕ → ℝ :=
  baseVal N B p (fun _ => 0)

theorem tubeVal_val (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) : Val (tubeVal N B L p y) :=
  baseVal_val hL hp (fun i => (tubeDelta_spec hy i).1)

theorem resVal_val (hL : LeafOK N B L) (hp : InBox B p) : Val (resVal N B p) :=
  baseVal_val hL hp (fun _ => by simp)

/-- Tube pass inputs (spec §6.2): node `i` encloses `c(p)_i + y_i`. -/
theorem tubeInputs_ok (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) (Lt : ℕ) :
    InputsOK (tubeAr (tubeL0 n nx) Lt) (TubeG (tubeVal N B L p y) (tubeL0 n nx))
      (mkInputs (tubeAr (tubeL0 n nx) Lt) N (tubeL0 n nx) (7 + nx) (leafSyms N B) L
        (fun i => unitNums n i (L.w.getD i 0 * NetCheck.D))) N p
      ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y) := by
  have := mkInputs_ok (tubeAr_ok (tubeVal_val hL hp hy) (tubeL0 n nx) Lt) hL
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

/-- Residual pass inputs (spec §6.5): node `i` encloses the centre `c(p)_i`. -/
theorem resInputs_ok (hL : LeafOK N B L) (hp : InBox B p) (Lt : ℕ) :
    InputsOK (resAr (resK nx) Lt) (ResG (resVal N B p) (resK nx))
      (mkInputs (resAr (resK nx) Lt) N (resK nx) (7 + nx) (leafSyms N B) L (fun _ => [])) N p
      ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p) := by
  have := mkInputs_ok (resAr_ok (resVal_val hL hp) (resK nx) Lt) hL
    (fun s hs => (baseVal_param hp _ s hs).1) (baseVal_theta hL hp _).1
    (by simp [resK]) (fun _ => []) 0 (fun i hi => ⟨by simp [resK], by simp⟩)
  simpa using this

end Passes

end NetSound
