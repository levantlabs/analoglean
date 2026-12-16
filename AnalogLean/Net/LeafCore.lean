import Mathlib

/-!
# Abstract leaf lemma: parametric Newton contraction on a weighted tube

No circuits: for one fixed parameter value, `G y = F(c + y)`. If a preconditioner `C` and a
bound `B` on `|I − C·J|` over the tube `{|y_i| ≤ w_i}` satisfy the contraction test
`B·w ≤ q·w` (`q < 1`) and the self-map test `ρ + B·w ≤ (1 − η)·w` with `|C·G 0| ≤ ρ`, then `G`
has exactly one zero in the tube, and it lies in the inner tube `(1 − η)·w`. The weighted max
norm is never defined: every norm argument runs on `z = y / w` in the sup norm of `Fin n → ℝ`,
and the mean-value bound is applied one row at a time.
-/

namespace Net

open Metric Matrix

variable {n : ℕ}

/-- Tube with half-widths `w`. -/
def tube (w : Fin n → ℝ) : Set (Fin n → ℝ) := {y | ∀ i, |y i| ≤ w i}

/-- Rescaling: `y ∈ tube w ↔ y / w ∈ closedBall 0 1` (sup norm). The weighted max norm is never
defined; every norm argument runs on `z = y / w` in the standard sup norm of `Fin n → ℝ`. -/
theorem mem_tube_iff (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (y : Fin n → ℝ) :
    y ∈ tube w ↔ (fun i => y i / w i) ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [tube, Set.mem_ofPred_eq, Real.norm_eq_abs, abs_div, abs_of_pos (hw _)]
  exact forall_congr' fun i => (div_le_one (hw i)).symm

/-- Operator norm of a functional on `Fin n → ℝ` (sup norm) is at most the sum of the
absolute values of its coefficients. -/
theorem norm_le_sum_abs (φ : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖φ‖ ≤ ∑ k, |φ (Pi.single k 1)| := by
  refine φ.opNorm_le_bound (Finset.sum_nonneg fun k _ => abs_nonneg _) fun z => ?_
  have hz : z = ∑ k, z k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
    funext j; simp [Pi.single_apply]
  rw [hz, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := norm_le_pi_norm (∑ k, z k • (Pi.single k (1 : ℝ) : Fin n → ℝ)) k
  rw [← hz, Real.norm_eq_abs] at this
  rw [← hz]; exact this

/-- (b) The contraction bound makes `C` injective. -/
theorem C_injective (C J B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (q : ℝ) (hq : q < 1) (hB : ∀ i k, |(1 - C * J) i k| ≤ B i k)
    (hBq : ∀ i, (B *ᵥ w) i ≤ q * w i) : Function.Injective C.mulVec := by
  -- `C·J` has trivial kernel
  have hker : ∀ v, (C * J) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · funext i; exact (IsEmpty.false i).elim
    obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => |v i| / w i)
    set μ := |v i0| / w i0
    have hμ0 : 0 ≤ μ := div_nonneg (abs_nonneg _) (hw i0).le
    have hvk : ∀ k, |v k| ≤ μ * w k := fun k => by
      have := hi0 k; rwa [div_le_iff₀ (hw k)] at this
    have hfix : v = (1 - C * J) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
    have hrow : |v i0| ≤ q * μ * w i0 := by
      calc |v i0| = |∑ k, (1 - C * J) i0 k * v k| := by
              conv_lhs => rw [hfix]
              rfl
        _ ≤ ∑ k, |(1 - C * J) i0 k| * |v k| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              simp [abs_mul]
        _ ≤ ∑ k, B i0 k * (μ * w k) := by
              refine Finset.sum_le_sum fun k _ => ?_
              exact mul_le_mul (hB i0 k) (hvk k) (abs_nonneg _)
                ((abs_nonneg _).trans (hB i0 k))
        _ = μ * (B *ᵥ w) i0 := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ μ * (q * w i0) := mul_le_mul_of_nonneg_left (hBq i0) hμ0
        _ = q * μ * w i0 := by ring
    have hμ : μ ≤ q * μ := by
      show |v i0| / w i0 ≤ q * μ
      rw [div_le_iff₀ (hw i0)]; exact hrow
    have hμz : μ = 0 := by nlinarith
    funext k
    have := hvk k
    rw [hμz, zero_mul] at this
    exact abs_nonpos_iff.mp this
  have hinj : Function.Injective (C * J).mulVec := by
    intro a b hab
    have := hker (a - b) (by rw [Matrix.mulVec_sub, hab, sub_self])
    exact sub_eq_zero.mp this
  have hu : IsUnit (C * J) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_of_mul_isUnit_left hu)

/-- Row-wise mean-value bound on the rescaled ball: for the Newton map `T y = y − C·G y`, the
`i`-th coordinate of `z ↦ T (w ⊙ z)` is `(B·w)_i`-Lipschitz on `closedBall 0 1` (sup norm).
This is where `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` is applied (target `ℝ`). -/
theorem newton_row_lipschitz (G : (Fin n → ℝ) → (Fin n → ℝ)) (C B : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (J : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hJ : ∀ y ∈ tube w, HasFDerivAt G (J y) y)
    (hB : ∀ y ∈ tube w, ∀ i k,
      |(if i = k then 1 else 0) - (C *ᵥ J y (Pi.single k 1)) i| ≤ B i k)
    (i : Fin n) (z z' : Fin n → ℝ) (hz : z ∈ closedBall (0 : Fin n → ℝ) 1)
    (hz' : z' ∈ closedBall (0 : Fin n → ℝ) 1) :
    |((fun y => y - C *ᵥ G y) (w * z') i) - ((fun y => y - C *ᵥ G y) (w * z) i)| ≤
      (B *ᵥ w) i * ‖z' - z‖ := by
  -- diagonal scaling as a continuous linear map
  let D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun k => w k • ContinuousLinearMap.proj k
  have hD : ∀ x, D x = w * x := fun x => by ext k; simp [D]
  -- row functional of `C`
  let Ci : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j, C i j • ContinuousLinearMap.proj j
  have hCi : ∀ v, Ci v = (C *ᵥ v) i := fun v => by
    simp [Ci, Matrix.mulVec, dotProduct]
  let ψ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ := fun y =>
    ContinuousLinearMap.proj i - Ci.comp (J y)
  have hDin : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, D x ∈ tube w := by
    intro x hx
    rw [mem_tube_iff w hw]
    convert hx using 1
    funext k; rw [hD]; simp only [Pi.mul_apply]; field_simp [(hw k).ne']
  let f : (Fin n → ℝ) → ℝ := fun x => (D x - C *ᵥ G (D x)) i
  have hf : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1,
      HasFDerivWithinAt f ((ψ (D x)).comp D) (closedBall 0 1) x := by
    intro x hx
    have h1 : HasFDerivAt (fun y : Fin n → ℝ => y i - Ci (G y)) (ψ (D x)) (D x) :=
      (ContinuousLinearMap.proj i).hasFDerivAt.sub (Ci.hasFDerivAt.comp _ (hJ _ (hDin x hx)))
    have h2 := h1.comp x D.hasFDerivAt
    refine HasFDerivAt.hasFDerivWithinAt (h2.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun y => by simp [f, hCi]
  have hbound : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ‖(ψ (D x)).comp D‖ ≤ (B *ᵥ w) i := by
    intro x hx
    refine (norm_le_sum_abs _).trans ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun k _ => ?_
    have hek : D (Pi.single k 1) = w k • (Pi.single k 1 : Fin n → ℝ) := by
      rw [hD]; ext j; by_cases hj : j = k <;> simp [hj]
    have := hB _ (hDin x hx) i k
    simp only [ContinuousLinearMap.comp_apply, hek, map_smul, ψ, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.proj_apply, hCi, smul_eq_mul, abs_mul, abs_of_pos (hw k)]
    rw [mul_comm (B i k)]
    refine mul_le_mul_of_nonneg_left ?_ (hw k).le
    convert this using 2
    simp [Pi.single_apply]
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbound (convex_closedBall 0 1)
    hz hz'
  simpa [f, hD, Real.norm_eq_abs] using this

/-- Abstract leaf lemma (conclusions (a), (b) and the inner-tube bound used for (d)).
`G y = F(c + y)` for one fixed parameter value. -/
theorem leaf_core (G : (Fin n → ℝ) → (Fin n → ℝ)) (C B : Matrix (Fin n) (Fin n) ℝ)
    (w ρ : Fin n → ℝ) (hw : ∀ i, 0 < w i) (q η : ℝ) (hq : q < 1) (hη : 0 ≤ η)
    (J : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hJ : ∀ y ∈ tube w, HasFDerivAt G (J y) y)
    (hB : ∀ y ∈ tube w, ∀ i k,
      |(if i = k then 1 else 0) - (C *ᵥ J y (Pi.single k 1)) i| ≤ B i k)
    (hρ : ∀ i, |(C *ᵥ G 0) i| ≤ ρ i)
    (hBq : ∀ i, (B *ᵥ w) i ≤ q * w i)
    (hself : ∀ i, ρ i + (B *ᵥ w) i ≤ (1 - η) * w i) :
    ∃ y ∈ tube w, G y = 0 ∧ (∀ i, |y i| ≤ (1 - η) * w i) ∧
      ∀ y' ∈ tube w, G y' = 0 → y' = y := by
  set s := closedBall (0 : Fin n → ℝ) 1
  set T : (Fin n → ℝ) → (Fin n → ℝ) := fun y => y - C *ᵥ G y with hTdef
  -- rescaled Newton map
  set H : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => T (w * z) i / w i with hHdef
  have h0tube : (0 : Fin n → ℝ) ∈ tube w := fun i => by simp [(hw i).le]
  have hB0 : ∀ i k, 0 ≤ B i k := fun i k => (abs_nonneg _).trans (hB 0 h0tube i k)
  have hBw0 : ∀ i, 0 ≤ (B *ᵥ w) i := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hB0 i k) (hw k).le
  have hrow := newton_row_lipschitz G C B w hw J hJ hB
  have h0s : (0 : Fin n → ℝ) ∈ s := mem_closedBall_self zero_le_one
  have hscale : ∀ z, (fun i => (w * z) i / w i) = z := fun z => by
    funext i; simp only [Pi.mul_apply]; field_simp [(hw i).ne']
  have hwz : ∀ z ∈ s, w * z ∈ tube w := fun z hz => by
    rw [mem_tube_iff w hw, hscale]; exact hz
  -- self-map, componentwise: |T (w z)|_i ≤ (1 − η) w_i
  have hTin : ∀ z ∈ s, ∀ i, |T (w * z) i| ≤ (1 - η) * w i := by
    intro z hz i
    have h1 := hrow i 0 z h0s hz
    have hz1 : ‖z - 0‖ ≤ 1 := by rw [sub_zero]; exact mem_closedBall_zero_iff.mp hz
    have hT0 : |T (w * 0) i| ≤ ρ i := by
      simpa [hTdef] using hρ i
    have h2 : |T (w * z) i| ≤ |T (w * 0) i| + |T (w * z) i - T (w * 0) i| := by
      have := abs_add_le (T (w * 0) i) (T (w * z) i - T (w * 0) i)
      rwa [add_sub_cancel] at this
    have h3 : (B *ᵥ w) i * ‖z - 0‖ ≤ (B *ᵥ w) i := by
      simpa using mul_le_mul_of_nonneg_left hz1 (hBw0 i)
    linarith [hself i]
  have hmaps : Set.MapsTo H s s := by
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, hHdef, abs_div, abs_of_pos (hw i), div_le_one (hw i)]
    nlinarith [hTin z hz i, hw i]
  -- contraction with constant `q`
  have hcontr : ∀ z ∈ s, ∀ z' ∈ s, dist (H z') (H z) ≤ max q 0 * dist z' z := by
    intro z hz z' hz'
    rw [dist_pi_le_iff (mul_nonneg (le_max_right _ _) dist_nonneg)]
    intro i
    rw [Real.dist_eq, hHdef, ← sub_div, abs_div, abs_of_pos (hw i), div_le_iff₀ (hw i),
      dist_eq_norm]
    have := hrow i z z' hz hz'
    have hq' : (B *ᵥ w) i ≤ max q 0 * w i :=
      (hBq i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i).le)
    calc |T (w * z') i - T (w * z) i| ≤ (B *ᵥ w) i * ‖z' - z‖ := this
      _ ≤ max q 0 * w i * ‖z' - z‖ := mul_le_mul_of_nonneg_right hq' (norm_nonneg _)
      _ = _ := by ring
  set K : NNReal := ⟨max q 0, le_max_right _ _⟩
  have hK : K < 1 := by
    show max q 0 < 1
    exact max_lt hq zero_lt_one
  have hcw : ContractingWith K (hmaps.restrict H s s) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    exact hcontr b.1 b.2 a.1 a.2
  obtain ⟨z, hz, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hcw h0s (edist_ne_top _ _)
  -- the solution
  have hTfix : T (w * z) = w * z := by
    funext i
    have := congrFun hfix i
    simp only [hHdef] at this
    rw [div_eq_iff (hw i).ne'] at this
    rw [this, Pi.mul_apply, mul_comm]
  -- `C` is injective (from the bound at `y = 0`)
  let Jm : Matrix (Fin n) (Fin n) ℝ := fun j k => J 0 (Pi.single k 1) j
  have hCJ : ∀ i k, (1 - C * Jm) i k =
      (if i = k then 1 else 0) - (C *ᵥ J 0 (Pi.single k 1)) i := by
    intro i k
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mulVec, dotProduct]
    rfl
  have hCinj : Function.Injective C.mulVec :=
    C_injective C Jm B w hw q hq (fun i k => by rw [hCJ]; exact hB 0 h0tube i k) hBq
  have hGz : ∀ y, T y = y → G y = 0 := by
    intro y hy
    have : C *ᵥ G y = C *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      have := congrArg (fun u => y - u) hy
      simp only [hTdef, sub_sub_cancel, sub_self] at this
      exact this
    exact hCinj this
  refine ⟨w * z, hwz z hz, hGz _ hTfix, fun i => ?_, fun y' hy' hG' => ?_⟩
  · have := hTin z hz i; rwa [hTfix] at this
  · -- uniqueness: `y'/w` is a fixed point of `H`
    set z' : Fin n → ℝ := fun i => y' i / w i
    have hz' : z' ∈ s := (mem_tube_iff w hw y').mp hy'
    have hwz' : w * z' = y' := by
      funext i; simp only [z', Pi.mul_apply]; field_simp [(hw i).ne']
    have hTy' : T y' = y' := by simp [hTdef, hG']
    have hHz' : H z' = z' := by
      funext i; simp only [hHdef, hwz', hTy', z']
    have hHz : H z = z := hfix
    have hd := hcontr z hz z' hz'
    rw [hHz, hHz'] at hd
    have hmq : max q 0 < 1 := hK
    have : dist z' z = 0 := by
      nlinarith [dist_nonneg (x := z') (y := z)]
    rw [← hwz', dist_eq_zero.mp this]

/-- (d) Isolation, pure inequality step: a point within `η·w` of a solution that lies in the
inner tube `(1 − η)·w` lies in the tube. -/
theorem mem_tube_of_near (w y y' : Fin n → ℝ) (η : ℝ) (hy : ∀ i, |y i| ≤ (1 - η) * w i)
    (hnear : ∀ i, |y' i - y i| ≤ η * w i) : y' ∈ tube w := by
  intro i
  have h := abs_add_le (y' i - y i) (y i)
  rw [sub_add_cancel] at h
  linarith [hy i, hnear i]

end Net
