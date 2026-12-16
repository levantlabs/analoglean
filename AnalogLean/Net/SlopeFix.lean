import Mathlib
import AnalogLean.Net.LeafCore
import AnalogLean.Net.SlopeHull

/-!
# A unique fixed point in a box from a slope bound (states v2, spec §14.14)

No circuits. `T` maps the box `c + tube w` into itself and contracts in the weighted max norm
when `|T x − T y| ≤ Bm·|x − y|` entrywise on the box, `Bm·w < w` and `|T c − c| + Bm·w ≤ w`.
Then `T` has exactly one fixed point in the box (`fixed_of_box`).

Proof: rescale `x = c + w ⊙ u` to the closed unit ball of the sup norm, where `T` becomes a
contraction with constant `q = max_i (Bm·w)_i / w_i < 1`; apply
`ContractingWith.exists_fixedPoint'`. Uniqueness from the same bound.
-/

namespace Net.SlopeFix

open Metric NNReal NetCheck
open scoped Matrix

variable {n r nx : ℕ}

/-- A strict bound on each row of a finite family gives one `q ∈ [0, 1)` for all rows. -/
theorem uniform_q' (a b : Fin n → ℝ) (hb : ∀ i, 0 < b i) (h : ∀ i, a i < b i) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i, a i ≤ q * b i := by
  by_cases hm : (Finset.univ : Finset (Fin n)).Nonempty
  · set q0 := Finset.univ.sup' hm (fun i => a i / b i)
    refine ⟨max q0 0, le_max_right _ _, max_lt ?_ (by norm_num), fun i => ?_⟩
    · rw [Finset.sup'_lt_iff]
      intro i _
      rw [div_lt_one (hb i)]; exact h i
    · have h1 := Finset.le_sup' (fun i => a i / b i) (Finset.mem_univ i)
      rw [div_le_iff₀ (hb i)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb i).le)
  · exact ⟨0, le_rfl, by norm_num, fun i => absurd ⟨i, Finset.mem_univ i⟩ hm⟩

/-- Rescaled map: `g u = (T (c + w ⊙ u) − c) / w`. -/
noncomputable def resc (c w : Fin n → ℝ) (T : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => (T (fun k => c k + w k * u k) i - c i) / w i

theorem mem_ball_iff' (u : Fin n → ℝ) : u ∈ closedBall (0 : Fin n → ℝ) 1 ↔ ∀ i, |u i| ≤ 1 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs]

theorem box_of_ball {c w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {u : Fin n → ℝ}
    (hu : u ∈ closedBall (0 : Fin n → ℝ) 1) :
    (fun k => c k + w k * u k) - c ∈ tube w := by
  intro i
  have := (mem_ball_iff' u).1 hu i
  simp only [Pi.sub_apply, add_sub_cancel_left, abs_mul, abs_of_nonneg (hw i)]
  calc w i * |u i| ≤ w i * 1 := mul_le_mul_of_nonneg_left this (hw i)
    _ = w i := mul_one _

/-- **A unique fixed point in the box.** -/
theorem fixed_of_box {c w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (Bm : Matrix (Fin n) (Fin n) ℝ)
    (hB0 : ∀ i k, 0 ≤ Bm i k) (T : (Fin n → ℝ) → (Fin n → ℝ))
    (hlip : ∀ x, x - c ∈ tube w → ∀ y, y - c ∈ tube w → ∀ i,
      |T x i - T y i| ≤ ∑ k, Bm i k * |x k - y k|)
    (hq : ∀ i, ∑ k, Bm i k * w k < w i)
    (hself : ∀ i, |T c i - c i| + ∑ k, Bm i k * w k ≤ w i) :
    ∃! x, x - c ∈ tube w ∧ T x = x := by
  obtain ⟨q, hq0, hq1, hqb⟩ := uniform_q' (fun i => ∑ k, Bm i k * w k) w hw hq
  set g := resc c w T
  set s := closedBall (0 : Fin n → ℝ) 1
  have hwle : ∀ i, 0 ≤ w i := fun i => (hw i).le
  -- the box point of a ball point
  have hbox : ∀ u ∈ s, (fun k => c k + w k * u k) - c ∈ tube w := fun u hu => box_of_ball hwle hu
  -- `T` on the box: `|T x − c| ≤ w`
  have hmaps : Set.MapsTo g s s := by
    intro u hu
    rw [mem_ball_iff']
    intro i
    have hc0 : c - c ∈ tube w := fun k => by simp [hwle k]
    have h1 := hlip _ (hbox u hu) c hc0 i
    have hsum : ∑ k, Bm i k * |(c k + w k * u k) - c k| ≤ ∑ k, Bm i k * w k := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hB0 i k)
      have := hbox u hu k
      simpa using this
    have h2 : |T (fun k => c k + w k * u k) i - c i| ≤ w i := by
      calc |T (fun k => c k + w k * u k) i - c i|
          ≤ |T (fun k => c k + w k * u k) i - T c i| + |T c i - c i| := abs_sub_le _ _ _
        _ ≤ ∑ k, Bm i k * w k + |T c i - c i| := add_le_add (h1.trans hsum) le_rfl
        _ ≤ w i := by linarith [hself i]
    simp only [g, resc]
    rw [abs_div, abs_of_pos (hw i), div_le_one (hw i)]
    exact h2
  -- the weighted contraction
  have hdist : ∀ u ∈ s, ∀ v ∈ s, dist (g u) (g v) ≤ q * dist u v := by
    intro u hu v hv
    rw [dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)]
    intro i
    have h1 := hlip _ (hbox u hu) _ (hbox v hv) i
    have hk : ∀ k, |(c k + w k * u k) - (c k + w k * v k)| ≤ w k * dist u v := fun k => by
      rw [show (c k + w k * u k) - (c k + w k * v k) = w k * (u k - v k) by ring, abs_mul,
        abs_of_pos (hw k)]
      refine mul_le_mul_of_nonneg_left ?_ (hwle k)
      have := dist_le_pi_dist u v k
      rwa [Real.dist_eq] at this
    have hsum : ∑ k, Bm i k * |(c k + w k * u k) - (c k + w k * v k)| ≤
        (∑ k, Bm i k * w k) * dist u v := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      calc Bm i k * |(c k + w k * u k) - (c k + w k * v k)| ≤ Bm i k * (w k * dist u v) :=
            mul_le_mul_of_nonneg_left (hk k) (hB0 i k)
        _ = Bm i k * w k * dist u v := by ring
    have h3 : |T (fun k => c k + w k * u k) i - T (fun k => c k + w k * v k) i| ≤
        q * w i * dist u v := by
      refine (h1.trans hsum).trans ?_
      have := mul_le_mul_of_nonneg_right (hqb i) (dist_nonneg (x := u) (y := v))
      linarith
    simp only [g, resc, Real.dist_eq]
    rw [show (T (fun k => c k + w k * u k) i - c i) / w i -
        (T (fun k => c k + w k * v k) i - c i) / w i =
        (T (fun k => c k + w k * u k) i - T (fun k => c k + w k * v k) i) / w i by
      field_simp; ring]
    rw [abs_div, abs_of_pos (hw i), div_le_iff₀ (hw i)]
    linarith
  set K : ℝ≥0 := ⟨q, hq0⟩ with hKdef
  have hK1 : K < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; exact hq1
  have hK : ContractingWith K (hmaps.restrict g s s) := by
    refine ⟨hK1, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simp only [Set.MapsTo.val_restrict_apply, Subtype.dist_eq, K]
    exact hdist a.1 a.2 b.1 b.2
  have hsc : IsComplete s := isClosed_closedBall.isComplete
  have h0s : (0 : Fin n → ℝ) ∈ s := mem_closedBall_self zero_le_one
  obtain ⟨y, hys, hfix, -, -⟩ :=
    ContractingWith.exists_fixedPoint' hsc hmaps hK h0s (edist_ne_top _ _)
  -- the fixed point in box coordinates
  set x := fun k => c k + w k * y k
  have hxT : T x = x := by
    funext i
    have := congrFun hfix i
    simp only [g, resc] at this
    have hw0 := (hw i).ne'
    field_simp at this
    simp only [x]
    linarith
  refine ⟨x, ⟨hbox y hys, hxT⟩, fun x' ⟨hx', hTx'⟩ => ?_⟩
  -- uniqueness: `d = max_i |x'_i − x_i| / w_i` satisfies `d ≤ q·d`
  by_contra hne
  have hex : ∃ i, x' i ≠ x i := by
    by_contra h; push Not at h; exact hne (funext h)
  set d := Finset.univ.sup' ⟨Classical.choose hex, Finset.mem_univ _⟩
    (fun i => |x' i - x i| / w i)
  have hd : ∀ i, |x' i - x i| ≤ d * w i := fun i => by
    have := Finset.le_sup' (fun i => |x' i - x i| / w i) (Finset.mem_univ i)
    rwa [div_le_iff₀ (hw i)] at this
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' ⟨Classical.choose hex, Finset.mem_univ _⟩
    (fun i => |x' i - x i| / w i)
  have hdpos : 0 < d := by
    have h1 : 0 < |x' (Classical.choose hex) - x (Classical.choose hex)| / w (Classical.choose hex) :=
      div_pos (abs_pos.2 (sub_ne_zero.2 (Classical.choose_spec hex))) (hw _)
    exact h1.trans_le (Finset.le_sup' (fun i => |x' i - x i| / w i) (Finset.mem_univ _))
  have hxi : |x' i0 - x i0| ≤ q * d * w i0 := by
    have h1 := hlip x' hx' x (hbox y hys) i0
    rw [hTx', hxT] at h1
    have hsum : ∑ k, Bm i0 k * |x' k - x k| ≤ d * ∑ k, Bm i0 k * w k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      calc Bm i0 k * |x' k - x k| ≤ Bm i0 k * (d * w k) := mul_le_mul_of_nonneg_left (hd k) (hB0 i0 k)
        _ = d * (Bm i0 k * w k) := by ring
    have := mul_le_mul_of_nonneg_left (hqb i0) hdpos.le
    nlinarith
  have hd0 : d = |x' i0 - x i0| / w i0 := hi0
  have heq : |x' i0 - x i0| = d * w i0 := by rw [hd0, div_mul_cancel₀ _ (hw i0).ne']
  rw [heq] at hxi
  have : d ≤ q * d := le_of_mul_le_mul_right hxi (hw i0)
  nlinarith

/-! ## Zeros from the slope box -/

/-- A vector bounded entrywise by `B·|u|` with `B·w < w` is zero. -/
theorem eq_zero_of_weighted {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB0 : ∀ i k, 0 ≤ B i k) (hq : ∀ i, ∑ k, B i k * w k < w i) (u : Fin n → ℝ)
    (hu : ∀ i, |u i| ≤ ∑ k, B i k * |u k|) : u = 0 := by
  obtain ⟨q, hq0, hq1, hqb⟩ := uniform_q' (fun i => ∑ k, B i k * w k) w hw hq
  by_contra hne
  have hex : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hne' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨Classical.choose hex, Finset.mem_univ _⟩
  set d := Finset.univ.sup' hne' (fun i => |u i| / w i)
  have hd : ∀ i, |u i| ≤ d * w i := fun i => by
    have := Finset.le_sup' (fun i => |u i| / w i) (Finset.mem_univ i)
    rwa [div_le_iff₀ (hw i)] at this
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' hne' (fun i => |u i| / w i)
  have hdpos : 0 < d :=
    (div_pos (abs_pos.2 (Classical.choose_spec hex)) (hw _)).trans_le
      (Finset.le_sup' (fun i => |u i| / w i) (Finset.mem_univ _))
  have hsum : ∑ k, B i0 k * |u k| ≤ d * ∑ k, B i0 k * w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc B i0 k * |u k| ≤ B i0 k * (d * w k) := mul_le_mul_of_nonneg_left (hd k) (hB0 i0 k)
      _ = d * (B i0 k * w k) := by ring
  have heq : |u i0| = d * w i0 := by
    have : d = |u i0| / w i0 := hi0
    rw [this, div_mul_cancel₀ _ (hw i0).ne']
  have h1 : d * w i0 ≤ q * d * w i0 := by
    have := mul_le_mul_of_nonneg_left (hqb i0) hdpos.le
    have h2 := (hu i0).trans hsum
    rw [heq] at h2
    nlinarith
  have : d ≤ q * d := le_of_mul_le_mul_right h1 (hw i0)
  nlinarith

/-- The preconditioner of a contracting slope box is injective. -/
theorem injective_of_box (C Sc B : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hB0 : ∀ i k, 0 ≤ B i k) (hq : ∀ i, ∑ k, B i k * w k < w i)
    (hA : ∀ i k, |(1 - C * Sc) i k| ≤ B i k) (v : Fin n → ℝ) (hv : C *ᵥ v = 0) : v = 0 := by
  -- `C·Sc` is injective
  have hinjA : Function.Injective (Matrix.mulVecLin (C * Sc)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : (C * Sc) *ᵥ u = 0 := hu
    refine eq_zero_of_weighted hw B hB0 hq u fun i => ?_
    have e : u i = ((1 - C * Sc) *ᵥ u) i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hu', sub_zero]
    rw [e]
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA i k) (abs_nonneg _)
  -- hence surjective, so `C` is surjective, hence injective
  have hsurjA : Function.Surjective (Matrix.mulVecLin (C * Sc)) :=
    LinearMap.injective_iff_surjective.mp hinjA
  have hsurjC : Function.Surjective (Matrix.mulVecLin C) := fun y => by
    obtain ⟨u, hu⟩ := hsurjA y
    refine ⟨Sc *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply] at hu ⊢
    rw [Matrix.mulVec_mulVec]; exact hu
  have hinjC : Function.Injective (Matrix.mulVecLin C) :=
    LinearMap.injective_iff_surjective.mpr hsurjC
  exact hinjC (by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_zero]; exact hv)

/-- **Exactly one zero in the tube** (states v2): coordinate slope bounds `[Slo, Shi]` on the
tube, `B ≥ |I − C·Sc| + |C|·Sr`, `B·w < w`, and the self-map bound `|C·G 0| + B·w ≤ w`. -/
theorem existsUnique_zero_of_slope_box (G : (Fin n → ℝ) → (Fin n → ℝ))
    (C B Slo Shi : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hrow : ∀ i j (z : Fin n → ℝ) (a b : ℝ), z ∈ tube w → |a| ≤ w j → |b| ≤ w j → a ≤ b →
      Slo i j * (b - a) ≤ G (Function.update z j b) i - G (Function.update z j a) i ∧
      G (Function.update z j b) i - G (Function.update z j a) i ≤ Shi i j * (b - a))
    (hlh : ∀ i j, Slo i j ≤ Shi i j)
    (hB : ∀ i k, |(1 - C * Matrix.of (fun j k => (Slo j k + Shi j k) / 2)) i k| +
      ∑ j, |C i j| * ((Shi j k - Slo j k) / 2) ≤ B i k)
    (hq : ∀ i, ∑ k, B i k * w k < w i)
    (hself : ∀ i, |(C *ᵥ G 0) i| + ∑ k, B i k * w k ≤ w i) :
    ∃! y, y ∈ tube w ∧ G y = 0 := by
  set Sc : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun j k => (Slo j k + Shi j k) / 2) with hSc
  have h0 : ∀ i j, Slo i j ≤ Sc i j ∧ Sc i j ≤ Shi i j := fun i j => by
    have := hlh i j
    simp only [hSc, Matrix.of_apply]
    constructor <;> linarith
  have hSr0 : ∀ j k, 0 ≤ (Shi j k - Slo j k) / 2 := fun j k => by linarith [hlh j k]
  have hB0 : ∀ i k, 0 ≤ B i k := fun i k =>
    le_trans (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (hSr0 j k))) (hB i k)
  have hA : ∀ i k, |(1 - C * Sc) i k| ≤ B i k := fun i k =>
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (hSr0 j k))) (hB i k)
  -- the Newton-type map in tube coordinates
  set T : (Fin n → ℝ) → (Fin n → ℝ) := fun y => y - C *ᵥ G y
  have hlip : ∀ x, x - 0 ∈ tube w → ∀ y, y - 0 ∈ tube w → ∀ i,
      |T x i - T y i| ≤ ∑ k, B i k * |x k - y k| := by
    intro x hx y hy i
    rw [sub_zero] at hx hy
    have hS : ∀ j k, |Slope.slopeM G Sc y x j k - Sc j k| ≤ (Shi j k - Slo j k) / 2 := by
      intro j k
      obtain ⟨l, u⟩ := Slope.slopeM_mem G Sc Slo Shi w hrow h0 hy hx j k
      rw [abs_le]
      simp only [hSc, Matrix.of_apply]
      constructor <;> linarith
    have hdiff : T x - T y = (1 - C * Slope.slopeM G Sc y x) *ᵥ (x - y) := by
      simp only [T]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        ← Slope.slopeM_spec G Sc y x, Matrix.mulVec_sub]
      abel
    have hi : T x i - T y i = ((1 - C * Slope.slopeM G Sc y x) *ᵥ (x - y)) i := by
      rw [← hdiff]; rfl
    rw [hi]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (Slope.one_sub_mul_le C _ Sc (fun j k => (Shi j k - Slo j k) / 2) hS i k).trans (hB i k)
  have hself' : ∀ i, |T 0 i - (0 : Fin n → ℝ) i| + ∑ k, B i k * w k ≤ w i := fun i => by
    have := hself i
    simp only [T, Pi.sub_apply, Pi.zero_apply, zero_sub, sub_zero, abs_neg]
    exact this
  obtain ⟨y, ⟨hy, hTy⟩, huniq⟩ := fixed_of_box hw B hB0 T hlip hq hself'
  have hzero : ∀ y, T y = y ↔ G y = 0 := fun y => by
    constructor
    · intro h
      have hC : C *ᵥ G y = 0 := by
        have : y - C *ᵥ G y = y := h
        have h2 := congrArg (fun z => y - z) this
        simp only [sub_sub_cancel, sub_self] at h2
        exact h2
      exact injective_of_box C Sc B hw hB0 hq hA _ hC
    · intro h
      simp only [T, h, Matrix.mulVec_zero, sub_zero]
  refine ⟨y, ⟨by simpa using hy, (hzero y).1 hTy⟩, fun y' ⟨hy', hG'⟩ => ?_⟩
  exact huniq y' ⟨by simpa using hy', (hzero y').2 hG'⟩

/-! ## The netlist instance -/

open Net.SlopeHull Net.SlopeNet in
/-- `existsUnique_of_netlist2` under a device model `Md`. **Exactly one DC solution in the box
`c ± w`** (states v2): hull slopes on the box, the
contraction bound and the self-map bound at the centre. -/
theorem existsUnique_of_netlist2M (Md : DevModel) (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (Sl : Elem n r nx → TS) (C Bm Slo Shi : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK2M Md N p Hlo Hhi Sl e)
    (hlo : ∀ i j, Slo i j ≤ sLo2 N Sl i j) (hhi : ∀ i j, sHi2 N Sl i j ≤ Shi i j)
    (hB : ∀ i k, |(1 - C * Matrix.of (fun j k => (Slo j k + Shi j k) / 2)) i k| +
      ∑ j, |C i j| * ((Shi j k - Slo j k) / 2) ≤ Bm i k)
    (hq : ∀ i, ∑ k, Bm i k * w k < w i)
    (hself : ∀ i, |(C *ᵥ residualM Md N p c) i| + ∑ k, Bm i k * w k ≤ w i) :
    ∃! y, y ∈ tube w ∧ residualM Md N p (c + y) = 0 := by
  have hrow : ∀ i j (z : Fin n → ℝ) (a b : ℝ), z ∈ tube w → |a| ≤ w j → |b| ≤ w j → a ≤ b →
      Slo i j * (b - a) ≤ residualM Md N p (c + Function.update z j b) i -
          residualM Md N p (c + Function.update z j a) i ∧
        residualM Md N p (c + Function.update z j b) i -
          residualM Md N p (c + Function.update z j a) i ≤ Shi i j * (b - a) := by
    intro i j z a b hz ha hb hab
    obtain ⟨l, u⟩ := hrow2M Md N p Sl hH hbulk hdev i j z a b hz ha hb hab
    have hba : 0 ≤ b - a := sub_nonneg.2 hab
    exact ⟨(mul_le_mul_of_nonneg_right (hlo i j) hba).trans l,
      u.trans (mul_le_mul_of_nonneg_right (hhi i j) hba)⟩
  have hlh : ∀ i j, Slo i j ≤ Shi i j := fun i j => by
    have hz : (0 : Fin n → ℝ) ∈ tube w := fun k => by simp [(hw k).le]
    have hwj := hw j
    obtain ⟨l, u⟩ := hrow i j 0 (-w j) (w j) hz (by rw [abs_neg, abs_of_pos hwj])
      (by rw [abs_of_pos hwj]) (by linarith)
    have h2 : 0 < w j - -w j := by linarith
    exact le_of_mul_le_mul_right (l.trans u) h2
  exact existsUnique_zero_of_slope_box (fun y => residualM Md N p (c + y)) C Bm Slo Shi w hw hrow hlh
    hB hq (fun i => by simpa using hself i)

open Net.SlopeHull Net.SlopeNet in
/-- **Exactly one DC solution in the box `c ± w`** (states v2): hull slopes on the box, the
contraction bound and the self-map bound at the centre. -/
theorem existsUnique_of_netlist2 (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (Sl : Elem n r nx → TS) (C Bm Slo Shi : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK2 N p Hlo Hhi Sl e)
    (hlo : ∀ i j, Slo i j ≤ sLo2 N Sl i j) (hhi : ∀ i j, sHi2 N Sl i j ≤ Shi i j)
    (hB : ∀ i k, |(1 - C * Matrix.of (fun j k => (Slo j k + Shi j k) / 2)) i k| +
      ∑ j, |C i j| * ((Shi j k - Slo j k) / 2) ≤ Bm i k)
    (hq : ∀ i, ∑ k, Bm i k * w k < w i)
    (hself : ∀ i, |(C *ᵥ residual N p c) i| + ∑ k, Bm i k * w k ≤ w i) :
    ∃! y, y ∈ tube w ∧ residual N p (c + y) = 0 :=
  existsUnique_of_netlist2M level1tModel N p hw Sl C Bm Slo Shi hH hbulk
    (fun e he => (devOK2M_level1t N p Hlo Hhi Sl e).2 (hdev e he)) hlo hhi hB hq hself

end Net.SlopeFix
