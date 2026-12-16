import AnalogLean.Net.Dev.StabSem

/-!
# Closed-loop stability check (spec §19): the matrix facts

Netlist-free lemmas behind `NetCheck.Dev.checkStabCert`:

* `quad_ge_of_bound`: an entrywise bound `|A − B| ≤ R` gives
  `zᵀAz ≥ zᵀBz − Σ_i z_i²·Σ_k (R_ik + R_ki)/2` (Gershgorin on the symmetric part);
* `quad_pos_of_dominant`: a matrix whose every row is strictly dominant in the symmetrised
  sense has `wᵀKw > 0` for `w ≠ 0`; `quad_pos_of_congr`: through a unit lower-triangular
  congruence;
* `Dom` (entrywise domination `|A| ≤ A'`) and its closure under `+`, `·`, `ᵀ`, scalars, sums;
* `pencilStable_of_lyap`: `X` symmetric with `zᵀXz > 0` and
  `Q = CᵀXJ + (CᵀXJ)ᵀ − 2σ·CᵀXC` with `zᵀQz > 0` (both for real `z ≠ 0`) give
  `PencilStable J C σ`: `C` invertible, and for `(J + sC)(a + ib) = 0`,
  `aᵀQa + bᵀQb = −2(Re s + σ)·(uᵀXu + wᵀXw)` with `u = Ca`, `w = Cb`.
-/

namespace NetSound.Stab

open Matrix

variable {n : ℕ}

/-! ## Quadratic forms -/

/-- `zᵀAz`. -/
noncomputable def quad (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ := z ⬝ᵥ (A *ᵥ z)

theorem quad_eq (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quad A z = ∑ i, ∑ k, z i * A i k * z k := by
  simp only [quad, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Gershgorin on the symmetric part.** -/
theorem quad_ge_of_bound (A B R : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i k, |A i k - B i k| ≤ R i k)
    (z : Fin n → ℝ) :
    quad B z - ∑ i, z i ^ 2 * ((∑ k, (R i k + R k i)) / 2) ≤ quad A z := by
  have key : ∀ i k, -(R i k * z i ^ 2 / 2 + R i k * z k ^ 2 / 2) ≤
      z i * A i k * z k - z i * B i k * z k := by
    intro i k
    have hR : 0 ≤ R i k := (abs_nonneg _).trans (h i k)
    have e : z i * A i k * z k - z i * B i k * z k = (A i k - B i k) * (z i * z k) := by ring
    rw [e]
    have h1 : |(A i k - B i k) * (z i * z k)| ≤ R i k * |z i * z k| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i k) (abs_nonneg _)
    have h2 : |z i * z k| ≤ (z i ^ 2 + z k ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|z i| - |z k|), sq_abs (z i), sq_abs (z k)]
    have h3 := mul_le_mul_of_nonneg_left h2 hR
    have := neg_abs_le ((A i k - B i k) * (z i * z k))
    nlinarith
  have hsum : ∑ i, ∑ k, (R i k * z i ^ 2 / 2 + R i k * z k ^ 2 / 2) =
      ∑ i, z i ^ 2 * ((∑ k, (R i k + R k i)) / 2) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i k => R i k * z k ^ 2 / 2)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∑ k, R i k * z i ^ 2 / 2 = z i ^ 2 * (∑ k, R i k) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ k, R k i * z i ^ 2 / 2 = z i ^ 2 * (∑ k, R k i) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]; ring
  rw [quad_eq, quad_eq, ← hsum]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key i k
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib] at this
  linarith

/-- **Strict symmetrised dominance gives a positive form.** -/
theorem quad_pos_of_dominant (K : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i, (∑ j, if j = i then 0 else |K i j| + |K j i|) / 2 < K i i)
    (w : Fin n → ℝ) (hw : w ≠ 0) : 0 < quad K w := by
  set R : Matrix (Fin n) (Fin n) ℝ := fun i k => if i = k then 0 else |K i k|
  have hb : ∀ i k, |K i k - Matrix.diagonal (fun i => K i i) i k| ≤ R i k := by
    intro i k
    by_cases hik : i = k
    · subst hik; simp [R]
    · simp [R, hik]
  have hg := quad_ge_of_bound K _ R hb w
  have hd : quad (Matrix.diagonal fun i => K i i) w = ∑ i, w i ^ 2 * K i i := by
    simp only [quad, mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∀ i, (∑ k, (R i k + R k i)) / 2 =
      (∑ j, if j = i then 0 else |K i j| + |K j i|) / 2 := by
    intro i
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · subst hij; simp [R]
    · simp [R, hij, Ne.symm hij]
  simp only [hR] at hg
  rw [hd, ← Finset.sum_sub_distrib] at hg
  refine lt_of_lt_of_le ?_ hg
  obtain ⟨i0, hi0⟩ : ∃ i, w i ≠ 0 := by
    by_contra hc; push Not at hc; exact hw (funext hc)
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
  · have := h i
    have : 0 ≤ w i ^ 2 := sq_nonneg _
    nlinarith
  · have := h i0
    have : 0 < w i0 ^ 2 := by positivity
    nlinarith

/-- A matrix with ones on the diagonal and zeros above it. -/
def UnitLower (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, L i i = 1) ∧ ∀ i j, i < j → L i j = 0

theorem UnitLower.det {L : Matrix (Fin n) (Fin n) ℝ} (h : UnitLower L) : L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L (fun i j hij => h.2 i j hij)]
  simp [h.1]

/-- **Positivity through a unit lower-triangular congruence.** -/
theorem quad_pos_of_congr (M L : Matrix (Fin n) (Fin n) ℝ) (hL : UnitLower L)
    (hK : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < quad (L * M * Lᵀ) w) (z : Fin n → ℝ) (hz : z ≠ 0) :
    0 < quad M z := by
  have hdet : IsUnit (Lᵀ).det := by rw [det_transpose, hL.det]; exact isUnit_one
  set w := (Lᵀ)⁻¹ *ᵥ z
  have hzw : Lᵀ *ᵥ w = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hw : w ≠ 0 := fun e => hz (by rw [← hzw, e, mulVec_zero])
  have := hK w hw
  have e : quad (L * M * Lᵀ) w = quad M z := by
    simp only [quad]
    rw [← hzw, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rwa [e] at this

/-! ## Entrywise domination -/

/-- `|A| ≤ A'` entrywise. -/
def Dom (A A' : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i k, |A i k| ≤ A' i k

/-- `|A|` entrywise. -/
noncomputable def mabs (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => |A i k|

theorem Dom.nonneg {A A' : Matrix (Fin n) (Fin n) ℝ} (h : Dom A A') (i k : Fin n) :
    0 ≤ A' i k := (abs_nonneg _).trans (h i k)

theorem dom_mabs (A : Matrix (Fin n) (Fin n) ℝ) : Dom A (mabs A) := fun _ _ => le_refl _

theorem Dom.add {A A' B B' : Matrix (Fin n) (Fin n) ℝ} (hA : Dom A A') (hB : Dom B B') :
    Dom (A + B) (A' + B') := fun i k => by
  simp only [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hA i k) (hB i k))

theorem Dom.sub {A A' B B' : Matrix (Fin n) (Fin n) ℝ} (hA : Dom A A') (hB : Dom B B') :
    Dom (A - B) (A' + B') := fun i k => by
  simp only [Matrix.sub_apply, Matrix.add_apply]
  exact (abs_sub _ _).trans (add_le_add (hA i k) (hB i k))

theorem Dom.transpose {A A' : Matrix (Fin n) (Fin n) ℝ} (hA : Dom A A') : Dom Aᵀ A'ᵀ :=
  fun i k => hA k i

theorem Dom.mul {A A' B B' : Matrix (Fin n) (Fin n) ℝ} (hA : Dom A A') (hB : Dom B B') :
    Dom (A * B) (A' * B') := fun i k => by
  simp only [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hA i l) (hB l k) (abs_nonneg _) (hA.nonneg i l)

theorem Dom.smul {A A' : Matrix (Fin n) (Fin n) ℝ} {c c' : ℝ} (hc : |c| ≤ c') (hA : Dom A A') :
    Dom (c • A) (c' • A') := fun i k => by
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul hc (hA i k) (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem Dom.sum {ι : Type*} (s : Finset ι) {A A' : ι → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ j ∈ s, Dom (A j) (A' j)) : Dom (∑ j ∈ s, A j) (∑ j ∈ s, A' j) := fun i k => by
  simp only [Matrix.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => h j hj i k)

/-! ## Stability from a Lyapunov pair -/

/-- `Q(J, C) = CᵀXJ + (CᵀXJ)ᵀ − 2σ·CᵀXC`. -/
noncomputable def qMat (J C X : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Cᵀ * X * J + (Cᵀ * X * J)ᵀ - (2 * σ) • (Cᵀ * X * C)

theorem quad_transpose (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : quad Aᵀ z = quad A z := by
  simp only [quad]
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

theorem quad_congr (C X : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quad (Cᵀ * X * C) z = quad X (C *ᵥ z) := by
  simp only [quad]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose]

theorem quad_qMat (J C X : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (z : Fin n → ℝ) :
    quad (qMat J C X σ) z = 2 * ((C *ᵥ z) ⬝ᵥ (X *ᵥ (J *ᵥ z))) - 2 * σ * quad X (C *ᵥ z) := by
  have h1 : quad (Cᵀ * X * J) z = (C *ᵥ z) ⬝ᵥ (X *ᵥ (J *ᵥ z)) := by
    simp only [quad]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose]
  have hlin : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      quad (A + B) z = quad A z + quad B z ∧ quad (A - c • B) z = quad A z - c * quad B z := by
    intro A B c
    simp only [quad, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    exact ⟨trivial, trivial⟩
  simp only [qMat, (hlin _ _ _).2, (hlin _ _ 0).1, quad_transpose, h1, quad_congr]
  ring

/-- Real and imaginary parts of `(J + sC)x = 0`. -/
theorem acS_re_im (J C : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) (x : Fin n → ℂ)
    (h : Net.acS J C s *ᵥ x = 0) :
    J *ᵥ (fun k => (x k).re) = (-s.re) • (C *ᵥ fun k => (x k).re) + s.im • (C *ᵥ fun k => (x k).im) ∧
    J *ᵥ (fun k => (x k).im) = (-s.re) • (C *ᵥ fun k => (x k).im) + (-s.im) • (C *ᵥ fun k => (x k).re) := by
  have hi : ∀ i, ∑ k, ((J i k : ℂ) + s * (C i k : ℂ)) * x k = 0 := fun i => by
    simpa [mulVec, dotProduct, Net.acS] using congrFun h i
  constructor
  · funext i
    have := congrArg Complex.re (hi i)
    simp only [Complex.re_sum, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at this
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← this]
    refine Finset.sum_congr rfl fun k _ => by simp; ring
  · funext i
    have := congrArg Complex.im (hi i)
    simp only [Complex.im_sum, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im] at this
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← this]
    refine Finset.sum_congr rfl fun k _ => by simp; ring

/-- **Lyapunov's argument for a pencil.** -/
theorem pencilStable_of_lyap (J C X : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (hXs : Xᵀ = X)
    (hX : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < quad X z)
    (hQ : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < quad (qMat J C X σ) z) :
    Net.PencilStable J C σ := by
  have hQ0 : ∀ z, 0 ≤ quad (qMat J C X σ) z := fun z => by
    by_cases hz : z = 0
    · simp [hz, quad]
    · exact (hQ z hz).le
  have hX0 : ∀ z, 0 ≤ quad X z := fun z => by
    by_cases hz : z = 0
    · simp [hz, quad]
    · exact (hX z hz).le
  refine ⟨fun hdet => ?_, fun s x hx hax => ?_⟩
  · obtain ⟨z, hz, hCz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have := hQ z hz
    rw [quad_qMat, hCz] at this
    simp [quad] at this
  · set a : Fin n → ℝ := fun k => (x k).re
    set b : Fin n → ℝ := fun k => (x k).im
    obtain ⟨ha, hb⟩ := acS_re_im J C s x hax
    set u := C *ᵥ a
    set w := C *ᵥ b
    have hsym : u ⬝ᵥ (X *ᵥ w) = w ⬝ᵥ (X *ᵥ u) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hXs, dotProduct_comm]
    have eA : quad (qMat J C X σ) a = -2 * (s.re + σ) * quad X u + 2 * s.im * (u ⬝ᵥ (X *ᵥ w)) := by
      rw [quad_qMat, ha]
      simp only [quad, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have eB : quad (qMat J C X σ) b = -2 * (s.re + σ) * quad X w - 2 * s.im * (w ⬝ᵥ (X *ᵥ u)) := by
      rw [quad_qMat, hb]
      simp only [quad, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hx
      funext k
      apply Complex.ext
      · simpa [a] using congrFun hc.1 k
      · simpa [b] using congrFun hc.2 k
    have hpos : 0 < quad (qMat J C X σ) a + quad (qMat J C X σ) b := by
      rcases hab with h | h
      · linarith [hQ a h, hQ0 b]
      · linarith [hQ b h, hQ0 a]
    have hsum : quad (qMat J C X σ) a + quad (qMat J C X σ) b =
        -2 * (s.re + σ) * (quad X u + quad X w) := by
      rw [eA, eB, hsym]; ring
    have hS := add_nonneg (hX0 u) (hX0 w)
    rw [hsum] at hpos
    by_contra hc
    push Not at hc
    nlinarith

end NetSound.Stab
