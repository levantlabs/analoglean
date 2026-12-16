import Mathlib
import NetCheck.Unary
import AnalogLean.Net.Sound.Form
import AnalogLean.Net.Sound.QForm

/-!
# Unary functions of the checker: meaning and soundness (spec §3.9)

**Trusted definition: `UFun.eval`.** The meaning of a checker tag is a total
function on `ℝ`:

* `exp ↦ x ↦ Real.exp (min x 128)`;
* `ln e ↦ x ↦ Real.log (max x ε)`, `ε = (e + 1)/10^12`;
* `recip e ↦ x ↦ (max x ε)⁻¹`.

A model that uses a tag states its law with `UFun.eval`, so the clamps are visible wherever a
tag is used. Inside the smooth domain (`x ≤ 128` for `exp`, `x ≥ ε` for `ln`/`recip`) the
functions are `exp`, `log`, `x⁻¹`.

Proof side (no hypothesis beyond the enclosure of the argument):

* scalar layer: `expQ_ok` (Taylor polynomial by interval Horner, `Real.exp_bound`, outward
  squarings), `expD_ok`, `lnD_ok` (certificate by `exp`, else `1 − 1/u ≤ log u ≤ u − 1`),
  `recipD_ok`, `valD_ok`, `derRecip_ok`;
* the chord rule: `chord_mono`/`chord_anti` (mean value theorem twice: `chord − f` equals
  `(x − a)(b − x)/(b − a)·(f'(ξ₂) − f'(ξ₁))`), `chordOut_ok`, `hull_ok`, `plan_ok`;
* forms: `Form.una_encl`, `QForm.una_encl`.
-/

namespace NetCheck

/-- **Trusted definition.** The meaning of a unary tag (spec §3.9): total, with the clamps. -/
noncomputable def UFun.eval : UFun → ℝ → ℝ
  | .exp, x => Real.exp (min x 128)
  | .ln e, x => Real.log (max x (((e : ℝ) + 1) / 10 ^ 12))
  | .recip e, x => (max x (((e : ℝ) + 1) / 10 ^ 12))⁻¹

end NetCheck

namespace NetSound

open NetCheck Net

namespace Unary

open NetCheck.Unary

/-! ## Enclosures at a scale -/

/-- `p` encloses `v` at scale `S`: `p.1 ≤ S·v ≤ p.2`. -/
def IEnc (S : ℝ) (p : ℤ × ℤ) (v : ℝ) : Prop := (p.1 : ℝ) ≤ S * v ∧ S * v ≤ p.2

theorem Q_eq : NetCheck.Unary.Q = 10 ^ 24 := by decide

@[simp] theorem Q_cast : ((NetCheck.Unary.Q : ℤ) : ℝ) = 10 ^ 24 := by
  rw [Q_eq]; push_cast; ring

theorem Q_pos : (0 : ℤ) < NetCheck.Unary.Q := by rw [Q_eq]; norm_num

/-- The four corner products bound a product of two intervals. -/
theorem corner {a1 a2 b1 b2 T S : ℝ} (ha : a1 ≤ T ∧ T ≤ a2) (hb : b1 ≤ S ∧ S ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ T * S ∧
      T * S ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  have k1 : min (a1 * S) (a2 * S) ≤ T * S ∧ T * S ≤ max (a1 * S) (a2 * S) := by
    rcases le_total 0 S with hS | hS
    · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : T * S ≤ a2 * S).trans
        (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : T * S ≤ a1 * S).trans
        (le_max_left _ _)⟩
  have k2 : ∀ a : ℝ, min (a * b1) (a * b2) ≤ a * S ∧ a * S ≤ max (a * b1) (a * b2) := by
    intro a
    rcases le_total 0 a with ha | ha
    · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : a * S ≤ a * b2).trans
        (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : a * S ≤ a * b1).trans
        (le_max_left _ _)⟩
  obtain ⟨k3, k4⟩ := k2 a1
  obtain ⟨k5, k6⟩ := k2 a2
  constructor
  · refine le_trans ?_ k1.1
    rcases le_total (a1 * S) (a2 * S) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans k3
    · rw [min_eq_right h]; exact (min_le_right _ _).trans k5
  · refine le_trans k1.2 ?_
    rcases le_total (a1 * S) (a2 * S) with h | h
    · rw [max_eq_right h]; exact k6.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact k4.trans (le_max_left _ _)

theorem min4_cast (a b c d : ℤ) :
    ((min4 a b c d : ℤ) : ℝ) = min (min (a : ℝ) b) (min (c : ℝ) d) := by
  simp [min4, min_assoc]

theorem max4_cast (a b c d : ℤ) :
    ((max4 a b c d : ℤ) : ℝ) = max (max (a : ℝ) b) (max (c : ℝ) d) := by
  simp [max4, max_assoc]

/-- `mulQ` encloses a product at scale `Q`. -/
theorem mulQ_ok {a1 a2 b1 b2 : ℤ} {t s : ℝ} (ht : IEnc (10 ^ 24) (a1, a2) t)
    (hs : IEnc (10 ^ 24) (b1, b2) s) : IEnc (10 ^ 24) (mulQ a1 a2 b1 b2) (t * s) := by
  obtain ⟨c1, c2⟩ := corner (T := 10 ^ 24 * t) (S := 10 ^ 24 * s) ht hs
  have hQ : (0 : ℝ) < 10 ^ 24 := by norm_num
  have e : (10 : ℝ) ^ 24 * (t * s) = (10 ^ 24 * t) * (10 ^ 24 * s) / 10 ^ 24 := by
    field_simp
  simp only [IEnc, mulQ]
  constructor
  · have := floorDiv_le_div (min4 (a1 * b1) (a1 * b2) (a2 * b1) (a2 * b2)) Q_pos
    rw [Q_cast, min4_cast] at this
    push_cast at this
    rw [e]
    exact this.trans (div_le_div_of_nonneg_right c1 hQ.le)
  · have := div_le_ceilDiv (max4 (a1 * b1) (a1 * b2) (a2 * b1) (a2 * b2)) Q_pos
    rw [Q_cast, max4_cast] at this
    push_cast at this
    rw [e]
    exact (div_le_div_of_nonneg_right c2 hQ.le).trans this

/-! ## `exp` -/

/-- The real Horner recursion that `horner` encloses. -/
noncomputable def hr (t : ℝ) : ℕ → ℝ → ℝ
  | 0, s => s
  | i + 1, s => hr t i (1 + t * s / (i + 1 : ℕ))

theorem horner_ok {t1 t2 : ℤ} {t : ℝ} (ht : IEnc (10 ^ 24) (t1, t2) t) :
    ∀ (i : ℕ) (s : ℤ × ℤ) (v : ℝ), IEnc (10 ^ 24) s v →
      IEnc (10 ^ 24) (horner t1 t2 i s) (hr t i v)
  | 0, s, v, hs => hs
  | i + 1, s, v, hs => by
    simp only [horner, hr]
    apply horner_ok ht i
    have hp := mulQ_ok ht (show IEnc (10 ^ 24) (s.1, s.2) v from hs)
    have hj : (0 : ℤ) < ((i + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos i
    have hj' : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    obtain ⟨p1, p2⟩ := hp
    have e : (10 : ℝ) ^ 24 * (1 + t * v / ((i + 1 : ℕ) : ℝ)) =
        10 ^ 24 + 10 ^ 24 * (t * v) / ((i + 1 : ℕ) : ℝ) := by ring
    constructor
    · have := floorDiv_le_div (mulQ t1 t2 s.1 s.2).1 hj
      push_cast at this ⊢
      rw [Q_cast]
      push_cast at e
      rw [e]
      have := div_le_div_of_nonneg_right p1 hj'.le
      push_cast at this
      linarith [floorDiv_le_div (mulQ t1 t2 s.1 s.2).1 hj]
    · have := div_le_ceilDiv (mulQ t1 t2 s.1 s.2).2 hj
      push_cast at this ⊢
      rw [Q_cast]
      push_cast at e
      rw [e]
      have := div_le_div_of_nonneg_right p2 hj'.le
      push_cast at this
      linarith [div_le_ceilDiv (mulQ t1 t2 s.1 s.2).2 hj]

/-- Horner with 24 steps from `1` is the Taylor polynomial of degree 24. -/
theorem hr_taylor (t : ℝ) :
    hr t 24 1 = ∑ m ∈ Finset.range 25, t ^ m / (m.factorial : ℝ) := by
  simp only [hr, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

theorem sqIter_ok : ∀ (k : ℕ) (s : ℤ × ℤ) (y : ℝ), 0 < y → IEnc (10 ^ 24) s y →
    IEnc (10 ^ 24) (sqIter k s) (y ^ (2 ^ k))
  | 0, s, y, _, hs => by simpa [sqIter] using hs
  | k + 1, s, y, hy, hs => by
    simp only [sqIter]
    have hy2 : 0 < y ^ 2 := by positivity
    have := sqIter_ok k (floorDiv (max s.1 0 * max s.1 0) Q, ceilDiv (s.2 * s.2) Q) (y ^ 2) hy2 ?_
    · rw [← pow_mul, ← pow_succ'] at this
      simpa [pow_succ, pow_mul] using this
    obtain ⟨h1, h2⟩ := hs
    have hQ : (0 : ℝ) < 10 ^ 24 := by norm_num
    have hYp : 0 < (10 : ℝ) ^ 24 * y := by positivity
    have e : (10 : ℝ) ^ 24 * y ^ 2 = (10 ^ 24 * y) * (10 ^ 24 * y) / 10 ^ 24 := by
      field_simp
    have hl0 : (0 : ℝ) ≤ ((max s.1 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
    have hl : ((max s.1 0 : ℤ) : ℝ) ≤ 10 ^ 24 * y := by
      push_cast; exact max_le h1 hYp.le
    constructor
    · have := floorDiv_le_div (max s.1 0 * max s.1 0) Q_pos
      rw [Q_cast] at this; push_cast at this ⊢
      rw [e]
      refine this.trans (div_le_div_of_nonneg_right ?_ hQ.le)
      push_cast at hl hl0
      exact mul_le_mul hl hl (by exact hl0) hYp.le
    · have := div_le_ceilDiv (s.2 * s.2) Q_pos
      rw [Q_cast] at this; push_cast at this ⊢
      rw [e]
      refine (div_le_div_of_nonneg_right ?_ hQ.le).trans this
      exact mul_le_mul h2 h2 hYp.le (hYp.le.trans h2)

/-- `|c/D| < 2^(shift c − 1)`, so the halved argument has `|t| ≤ 1/2`. -/
theorem shift_bound (c : ℤ) : |(c : ℝ)| < 10 ^ 12 * 2 ^ (shift c - 1) := by
  set n := (iabs c / NetCheck.D).toNat with hn
  have hk : shift c - 1 = Nat.log2 n + 1 := by simp [shift, hn]
  rw [hk]
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hD := D_pos
  have hq : iabs c / NetCheck.D = (n : ℤ) := by
    rw [hn, Int.toNat_of_nonneg (Int.ediv_nonneg (by rw [iabs_eq]; exact abs_nonneg c) hD.le)]
  have h2 : iabs c < ((n : ℤ) + 1) * NetCheck.D := by
    rw [← hq]; exact Int.lt_ediv_add_one_mul_self _ hD
  rw [iabs_eq] at h2
  have h3 : (((n : ℤ) + 1 : ℤ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 n + 1) := by
    push_cast; exact_mod_cast h1
  have h2' : |(c : ℝ)| < (((n : ℤ) + 1 : ℤ) : ℝ) * 10 ^ 12 := by
    have : ((|c| : ℤ) : ℝ) < (((n : ℤ) + 1) * NetCheck.D : ℤ) := by exact_mod_cast h2
    push_cast at this; rw [D_cast] at this; simpa [Int.cast_abs] using this
  calc |(c : ℝ)| < (((n : ℤ) + 1 : ℤ) : ℝ) * 10 ^ 12 := h2'
    _ ≤ 2 ^ (Nat.log2 n + 1) * 10 ^ 12 := by gcongr
    _ = 10 ^ 12 * 2 ^ (Nat.log2 n + 1) := by ring

theorem taylor_err {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - ∑ m ∈ Finset.range 25, t ^ m / (m.factorial : ℝ)| * 10 ^ 24 ≤ 1 := by
  have h := Real.exp_bound (x := t) (by linarith) (n := 25) (by norm_num)
  have h2 : |t| ^ 25 ≤ (1 / 2) ^ 25 := pow_le_pow_left₀ (abs_nonneg t) ht 25
  have h3 : |t| ^ 25 * ((Nat.succ 25 : ℕ) / ((Nat.factorial 25 : ℕ) * (25 : ℕ)) : ℝ) ≤
      (1 / 2) ^ 25 * ((Nat.succ 25 : ℕ) / ((Nat.factorial 25 : ℕ) * (25 : ℕ)) : ℝ) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : (1 / 2 : ℝ) ^ 25 * ((Nat.succ 25 : ℕ) / ((Nat.factorial 25 : ℕ) * (25 : ℕ)) : ℝ) *
      10 ^ 24 ≤ 1 := by
    simp only [Nat.factorial, Nat.succ_eq_add_one]; norm_num
  have h5 := mul_le_mul_of_nonneg_right (h.trans h3) (by norm_num : (0 : ℝ) ≤ 10 ^ 24)
  push_cast at h5 h4 ⊢
  linarith

/-- `expQ c` encloses `exp(c/D)` at scale `Q`. -/
theorem expQ_ok (c : ℤ) : IEnc (10 ^ 24) (expQ c) (Real.exp ((c : ℝ) / 10 ^ 12)) := by
  set k := shift c with hk
  set t : ℝ := (c : ℝ) / (10 ^ 12 * 2 ^ k) with htdef
  have hk1 : 1 ≤ k := by simp [hk, shift]
  have hden : (0 : ℤ) < NetCheck.D * ((2 ^ k : ℕ) : ℤ) := mul_pos D_pos (by positivity)
  have hdenR : ((NetCheck.D * ((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ) = 10 ^ 12 * 2 ^ k := by
    push_cast; rw [D_cast]
  have hpos : (0 : ℝ) < 10 ^ 12 * 2 ^ k := by positivity
  -- the halved argument
  have hT : IEnc (10 ^ 24) (floorDiv (c * Q) (NetCheck.D * ((2 ^ k : ℕ) : ℤ)),
      ceilDiv (c * Q) (NetCheck.D * ((2 ^ k : ℕ) : ℤ))) t := by
    have e : (10 : ℝ) ^ 24 * t = ((c * Q : ℤ) : ℝ) / ((NetCheck.D * ((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [hdenR]; push_cast; rw [Q_cast, htdef]; ring
    refine ⟨?_, ?_⟩
    · rw [e]; exact floorDiv_le_div _ hden
    · rw [e]; exact div_le_ceilDiv _ hden
  have htb : |t| ≤ 1 / 2 := by
    have hb := shift_bound c
    rw [← hk] at hb
    have e2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1
    rw [htdef, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, e2]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)]
  -- Horner, the Taylor remainder, then the squarings
  have hH := horner_ok hT nTerms (Q, Q) 1 ⟨by simp, by simp⟩
  set H := horner (floorDiv (c * Q) (NetCheck.D * ((2 ^ k : ℕ) : ℤ)))
    (ceilDiv (c * Q) (NetCheck.D * ((2 ^ k : ℕ) : ℤ))) nTerms (Q, Q) with hHdef
  have hH' : IEnc (10 ^ 24) (H.1 - 1, H.2 + 1) (Real.exp t) := by
    have he := taylor_err htb
    rw [show nTerms = 24 from rfl, hr_taylor] at hH
    obtain ⟨h1, h2⟩ := hH
    have := abs_le.mp (show |10 ^ 24 * Real.exp t - 10 ^ 24 *
        ∑ m ∈ Finset.range 25, t ^ m / (m.factorial : ℝ)| ≤ 1 by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 24)]; linarith)
    exact ⟨by push_cast; linarith [this.1], by push_cast; linarith [this.2]⟩
  have hS := sqIter_ok k _ (Real.exp t) (Real.exp_pos t) hH'
  have e3 : Real.exp t ^ (2 ^ k) = Real.exp ((c : ℝ) / 10 ^ 12) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [htdef]; push_cast; field_simp
  rw [e3] at hS
  have hx : expQ c = sqIter k (H.1 - 1, H.2 + 1) := by
    simp only [expQ, hHdef, hk]
  rw [hx]; exact hS

theorem exp_neg128_le : Real.exp (-128) * 10 ^ 12 ≤ 1 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have h2 : (2.7 : ℝ) ^ 128 ≤ Real.exp 1 ^ 128 := pow_le_pow_left₀ (by norm_num) h1 128
  have h3 : Real.exp 1 ^ 128 = Real.exp 128 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (-128) * Real.exp 128 = 1 := by rw [← Real.exp_add]; simp
  have h5 : (10 : ℝ) ^ 12 ≤ 2.7 ^ 128 := by norm_num
  nlinarith [Real.exp_pos (-128)]

/-- `expD c` encloses `exp(min(c/D, 128))` at scale `D`. -/
theorem expD_ok (c : ℤ) : IEnc (10 ^ 12) (expD c) (UFun.eval .exp ((c : ℝ) / 10 ^ 12)) := by
  simp only [UFun.eval]
  unfold expD
  split_ifs with h
  · have hc : (c : ℝ) / 10 ^ 12 < -128 := by
      have : (c : ℝ) < -(128 * 10 ^ 12) := by
        have h' : c < -(128 * NetCheck.D) := by simpa [expCap] using h
        have : (c : ℝ) < ((-(128 * NetCheck.D) : ℤ) : ℝ) := by exact_mod_cast h'
        push_cast at this; rw [D_cast] at this; exact this
      rw [div_lt_iff₀ (by norm_num)]; linarith
    have hm : min ((c : ℝ) / 10 ^ 12) 128 = (c : ℝ) / 10 ^ 12 := min_eq_left (by linarith)
    rw [hm]
    have hle : Real.exp ((c : ℝ) / 10 ^ 12) ≤ Real.exp (-128) := Real.exp_le_exp.mpr hc.le
    refine ⟨by simpa using (by positivity : (0 : ℝ) ≤ 10 ^ 12 * Real.exp ((c : ℝ) / 10 ^ 12)), ?_⟩
    simp only [Int.cast_one]
    nlinarith [exp_neg128_le]
  · set c' := min c expCap with hc'
    have hm : min ((c : ℝ) / 10 ^ 12) 128 = (c' : ℝ) / 10 ^ 12 := by
      rw [hc']; push_cast
      simp only [expCap]; push_cast; rw [D_cast]
      rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 10 ^ 12)]; norm_num
    rw [hm]
    obtain ⟨h1, h2⟩ := expQ_ok c'
    have hD : (0 : ℝ) < 10 ^ 12 := by norm_num
    have e : (10 : ℝ) ^ 12 * Real.exp ((c' : ℝ) / 10 ^ 12) =
        10 ^ 24 * Real.exp ((c' : ℝ) / 10 ^ 12) / 10 ^ 12 := by field_simp
    constructor
    · have := floorDiv_le_div (expQ c').1 D_pos
      rw [D_cast] at this
      rw [e]; exact this.trans (div_le_div_of_nonneg_right h1 hD.le)
    · have := div_le_ceilDiv (expQ c').2 D_pos
      rw [D_cast] at this
      rw [e]; exact (div_le_div_of_nonneg_right h2 hD.le).trans this

/-! ## `ln` and `recip` -/

theorem recipD_ok {x : ℤ} (hx : 0 < x) :
    IEnc (10 ^ 12) (recipD x) ((x : ℝ) / 10 ^ 12)⁻¹ := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have e : (10 : ℝ) ^ 12 * ((x : ℝ) / 10 ^ 12)⁻¹ =
      ((NetCheck.D * NetCheck.D : ℤ) : ℝ) / (x : ℝ) := by
    push_cast; rw [D_cast]; field_simp
  refine ⟨?_, ?_⟩
  · rw [e]; exact floorDiv_le_div _ hx
  · rw [e]; exact div_le_ceilDiv _ hx

theorem lnD_ok {x : ℤ} (hx : 0 < x) :
    IEnc (10 ^ 12) (lnD x) (Real.log ((x : ℝ) / 10 ^ 12)) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hu : (0 : ℝ) < (x : ℝ) / 10 ^ 12 := by positivity
  unfold lnD
  rw [if_neg (not_le.mpr hx)]
  simp only
  split_ifs with hc
  · obtain ⟨hlo, hhi⟩ := hc
    set y := newton x 6 ((((Nat.log2 x.toNat : ℕ) : ℤ) - 39) * ln2D)
    have h1 := (expQ_ok (y - 2)).2
    have h2 := (expQ_ok (y + 2)).1
    have hxD : ((x * NetCheck.D : ℤ) : ℝ) = 10 ^ 24 * ((x : ℝ) / 10 ^ 12) := by
      push_cast; rw [D_cast]; ring
    have a1 : 10 ^ 24 * Real.exp (((y - 2 : ℤ) : ℝ) / 10 ^ 12) ≤ 10 ^ 24 * ((x : ℝ) / 10 ^ 12) := by
      rw [← hxD]; exact h1.trans (by exact_mod_cast hlo)
    have a2 : 10 ^ 24 * ((x : ℝ) / 10 ^ 12) ≤ 10 ^ 24 * Real.exp (((y + 2 : ℤ) : ℝ) / 10 ^ 12) := by
      rw [← hxD]; exact (by exact_mod_cast hhi : ((x * NetCheck.D : ℤ) : ℝ) ≤ _).trans h2
    have b1 := (Real.le_log_iff_exp_le hu).mpr (le_of_mul_le_mul_left a1 (by norm_num))
    have b2 := (Real.log_le_iff_le_exp hu).mpr (le_of_mul_le_mul_left a2 (by norm_num))
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 10 ^ 12)
      push_cast at this ⊢; field_simp at this; linarith
    · have := mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 10 ^ 12)
      push_cast at this ⊢; field_simp at this; linarith
  · have l1 := Real.one_sub_inv_le_log_of_pos hu
    have l2 := Real.log_le_sub_one_of_pos hu
    have r := recipD_ok hx
    refine ⟨?_, ?_⟩
    · have : ((NetCheck.D - ceilDiv (NetCheck.D * NetCheck.D) x : ℤ) : ℝ) ≤
          10 ^ 12 * (1 - ((x : ℝ) / 10 ^ 12)⁻¹) := by
        push_cast; rw [D_cast]
        have := r.2; simp only [recipD] at this; linarith
      linarith [mul_le_mul_of_nonneg_left l1 (by norm_num : (0 : ℝ) ≤ 10 ^ 12)]
    · have : 10 ^ 12 * ((x : ℝ) / 10 ^ 12 - 1) = ((x - NetCheck.D : ℤ) : ℝ) := by
        push_cast; rw [D_cast]; field_simp
      linarith [mul_le_mul_of_nonneg_left l2 (by norm_num : (0 : ℝ) ≤ 10 ^ 12)]

/-! ## Values and derivatives of a tag -/

theorem eps_pos (e : ℕ) : (0 : ℝ) < ((e : ℝ) + 1) / 10 ^ 12 := by positivity

theorem cast_max_div (x E : ℤ) :
    max ((x : ℝ) / 10 ^ 12) ((E : ℝ) / 10 ^ 12) = ((max x E : ℤ) : ℝ) / 10 ^ 12 := by
  push_cast; rw [max_div_div_right (by norm_num : (0 : ℝ) ≤ 10 ^ 12)]

/-- `valD f x` encloses `f(x/D)` at scale `D`. -/
theorem valD_ok (f : UFun) (x : ℤ) :
    IEnc (10 ^ 12) (valD f x) (UFun.eval f ((x : ℝ) / 10 ^ 12)) := by
  cases f with
  | exp => exact expD_ok x
  | ln e =>
    have hE : (0 : ℤ) < max x ((e : ℤ) + 1) := lt_max_of_lt_right (by positivity)
    have := lnD_ok hE
    simp only [valD, UFun.eval]
    have h := cast_max_div x ((e : ℤ) + 1)
    push_cast at h
    rw [h]; push_cast at this ⊢; exact this
  | recip e =>
    have hE : (0 : ℤ) < max x ((e : ℤ) + 1) := lt_max_of_lt_right (by positivity)
    have := recipD_ok hE
    simp only [valD, UFun.eval]
    have h := cast_max_div x ((e : ℤ) + 1)
    push_cast at h
    rw [h]; push_cast at this ⊢; exact this

/-- The derivative enclosure of `recip` (`−1/x²`). -/
theorem derRecip_ok {x : ℤ} (hx : 0 < x) :
    IEnc (10 ^ 12) (-ceilDiv (NetCheck.D * NetCheck.D * NetCheck.D) (x * x),
      -floorDiv (NetCheck.D * NetCheck.D * NetCheck.D) (x * x)) (-(((x : ℝ) / 10 ^ 12) ^ 2)⁻¹) := by
  have hxx : (0 : ℤ) < x * x := mul_pos hx hx
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have e : (10 : ℝ) ^ 12 * (-(((x : ℝ) / 10 ^ 12) ^ 2)⁻¹) =
      -(((NetCheck.D * NetCheck.D * NetCheck.D : ℤ) : ℝ) / ((x * x : ℤ) : ℝ)) := by
    push_cast; rw [D_cast]; field_simp
  have h1 := floorDiv_le_div (NetCheck.D * NetCheck.D * NetCheck.D) hxx
  have h2 := div_le_ceilDiv (NetCheck.D * NetCheck.D * NetCheck.D) hxx
  refine ⟨?_, ?_⟩ <;> rw [e] <;> push_cast at h1 h2 ⊢ <;> linarith

/-- `mid` of an enclosure: `|v − ⌊(p₁ + p₂)/2⌋| ≤ p₂ − ⌊(p₁ + p₂)/2⌋`. -/
theorem mid_ok {p : ℤ × ℤ} {v : ℝ} (h : (p.1 : ℝ) ≤ v ∧ v ≤ p.2) :
    |v - (floorDiv (p.1 + p.2) 2 : ℤ)| ≤ ((p.2 - floorDiv (p.1 + p.2) 2 : ℤ) : ℝ) := by
  have h1 := floorDiv_le (p.1 + p.2) (by norm_num : (0 : ℤ) < 2)
  have h1' : ((floorDiv (p.1 + p.2) 2 : ℤ) : ℝ) * 2 ≤ (p.1 : ℝ) + p.2 := by exact_mod_cast h1
  push_cast
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-! ## The chord rule -/

/-- Mean value theorem twice: for `f` with a monotone derivative on `[a, b]` (enclosed by
`[d₁, d₂]`), `f` lies below its chord by at most `(b − a)·(d₂ − d₁)/4`. -/
theorem chord_mono {f f' : ℝ → ℝ} {a b x d1 d2 : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b)
    (hd : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y) (hm : MonotoneOn f' (Set.Icc a b))
    (hr : ∀ y ∈ Set.Icc a b, d1 ≤ f' y ∧ f' y ≤ d2) :
    f a + (f b - f a) / (b - a) * (x - a) - (b - a) * (d2 - d1) / 4 ≤ f x ∧
      f x ≤ f a + (f b - f a) / (b - a) * (x - a) := by
  have hL : 0 < b - a := by linarith
  have hd12 : d1 ≤ d2 := (hr a ⟨le_rfl, hab.le⟩).1.trans (hr a ⟨le_rfl, hab.le⟩).2
  have hG : 0 ≤ (b - a) * (d2 - d1) / 4 := by
    have := mul_nonneg hL.le (sub_nonneg.mpr hd12); linarith
  rcases eq_or_lt_of_le hxa with rfl | hxa'
  · simp; exact hG
  rcases eq_or_lt_of_le hxb with rfl | hxb'
  · have : f a + (f x - f a) / (x - a) * (x - a) = f x := by field_simp; ring
    rw [this]; exact ⟨by linarith, le_rfl⟩
  have hcont : ∀ {u v : ℝ}, a ≤ u → v ≤ b → ContinuousOn f (Set.Icc u v) := by
    intro u v hu hv y hy
    exact (hd y ⟨hu.trans hy.1, hy.2.trans hv⟩).continuousAt.continuousWithinAt
  have hder : ∀ {u v : ℝ}, a ≤ u → v ≤ b → ∀ y ∈ Set.Ioo u v, HasDerivAt f (f' y) y := by
    intro u v hu hv y hy
    exact hd y ⟨hu.trans hy.1.le, hy.2.le.trans hv⟩
  obtain ⟨p, hp, hp'⟩ := exists_hasDerivAt_eq_slope f f' hxa' (hcont le_rfl hxb)
    (hder le_rfl hxb)
  obtain ⟨q, hq, hq'⟩ := exists_hasDerivAt_eq_slope f f' hxb' (hcont hxa le_rfl)
    (hder hxa le_rfl)
  have hu : 0 < x - a := by linarith
  have hv : 0 < b - x := by linarith
  have e1 : f x - f a = f' p * (x - a) := by rw [hp']; field_simp
  have e2 : f b - f x = f' q * (b - x) := by rw [hq']; field_simp
  have hpI : p ∈ Set.Icc a b := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hqI : q ∈ Set.Icc a b := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hpq : f' p ≤ f' q := hm hpI hqI (by linarith [hp.2, hq.1])
  have hrp := hr p hpI
  have hrq := hr q hqI
  -- chord − f = (x − a)(b − x)/(b − a)·(f'(q) − f'(p))
  have key : (f a + (f b - f a) / (b - a) * (x - a) - f x) * (b - a) =
      (x - a) * (b - x) * (f' q - f' p) := by
    have : f b - f a = f' p * (x - a) + f' q * (b - x) := by linarith
    have hfx : f x = f a + f' p * (x - a) := by linarith
    rw [this, hfx]; field_simp; ring
  have huv : (x - a) * (b - x) * 4 ≤ (b - a) ^ 2 := by nlinarith [sq_nonneg (x - a - (b - x))]
  have hΔ : f' q - f' p ≤ d2 - d1 := by linarith [hrp.1, hrq.2]
  have hΔ0 : 0 ≤ f' q - f' p := by linarith
  have hprod : (x - a) * (b - x) * (f' q - f' p) ≤ (b - a) ^ 2 / 4 * (d2 - d1) := by
    have := mul_le_mul huv hΔ hΔ0 (by positivity)
    nlinarith
  constructor
  · have : (f a + (f b - f a) / (b - a) * (x - a) - f x) ≤ (b - a) * (d2 - d1) / 4 := by
      rw [← mul_le_mul_iff_of_pos_right hL, key]
      nlinarith
    linarith
  · have : 0 ≤ (f a + (f b - f a) / (b - a) * (x - a) - f x) := by
      have h0 : 0 ≤ (x - a) * (b - x) * (f' q - f' p) := by positivity
      rw [← key] at h0
      exact nonneg_of_mul_nonneg_left h0 hL
    linarith

/-- `chord_mono` for an antitone derivative (apply it to `−f`). -/
theorem chord_anti {f f' : ℝ → ℝ} {a b x d1 d2 : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b)
    (hd : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y) (hm : AntitoneOn f' (Set.Icc a b))
    (hr : ∀ y ∈ Set.Icc a b, d1 ≤ f' y ∧ f' y ≤ d2) :
    f a + (f b - f a) / (b - a) * (x - a) ≤ f x ∧
      f x ≤ f a + (f b - f a) / (b - a) * (x - a) + (b - a) * (d2 - d1) / 4 := by
  have := chord_mono (f := fun y => -f y) (f' := fun y => -f' y) (d1 := -d2) (d2 := -d1) hab hxa
    hxb (fun y hy => (hd y hy).neg) (fun u hu v hv huv => neg_le_neg (hm hu hv huv))
    (fun y hy => ⟨neg_le_neg (hr y hy).2, neg_le_neg (hr y hy).1⟩)
  obtain ⟨h1, h2⟩ := this
  have e : -f a + (-f b - -f a) / (b - a) * (x - a) =
      -(f a + (f b - f a) / (b - a) * (x - a)) := by ring
  rw [e] at h1 h2
  constructor
  · linarith
  · have : (b - a) * (-d1 - -d2) / 4 = (b - a) * (d2 - d1) / 4 := by ring
    linarith

/-- The chord-mode output of `plan` (spec §3.9.3), as a function of the four enclosures. -/
def chordOut (cvx : Bool) (lo hi : ℤ) (a b dl dh : ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let fa := floorDiv (a.1 + a.2) 2
  let fb := floorDiv (b.1 + b.2) 2
  let m := max (a.2 - fa) (b.2 - fb)
  let d := hull dl dh
  let L := hi - lo
  let g := ceilDiv (L * (d.2 - d.1)) (4 * NetCheck.D)
  let h := floorDiv g 2
  (lo, fb - fa, L, (if cvx then fa - h else fa + h), m + (g - h))

theorem plan_chord {f : UFun} {lo hi : ℤ} (h1 : lo < hi) (h2 : smooth f lo hi = true) :
    plan f lo hi = chordOut (convex f) lo hi (valD f lo) (valD f hi)
      (derOf f lo (valD f lo)) (derOf f hi (valD f hi)) := by
  rw [plan, if_pos ⟨h1, h2⟩]; rfl

/-- What the output of a lift means: `y` lies within `rad` of the line. -/
def LineOK (P : ℤ × ℤ × ℤ × ℤ × ℤ) (x y : ℝ) : Prop :=
  0 < P.2.2.1 ∧ 0 ≤ P.2.2.2.2 ∧
    |y - ((x + ofFx (-P.1)) * P.2.1 / P.2.2.1 + ofFx P.2.2.2.1)| ≤ ofFx P.2.2.2.2

/-- Soundness of the chord mode, for any `F` with a monotone (`cvx`) or antitone derivative on
`[lo/D, hi/D]`, given enclosures of `F` and `F'` at both ends. -/
theorem chordOut_ok {cvx : Bool} {lo hi : ℤ} {a b dl dh : ℤ × ℤ} {F F' : ℝ → ℝ} {x : ℝ}
    (hlh : lo < hi) (hx1 : ofFx lo ≤ x) (hx2 : x ≤ ofFx hi)
    (hd : ∀ y ∈ Set.Icc (ofFx lo) (ofFx hi), HasDerivAt F (F' y) y)
    (hmono : if cvx then MonotoneOn F' (Set.Icc (ofFx lo) (ofFx hi))
      else AntitoneOn F' (Set.Icc (ofFx lo) (ofFx hi)))
    (ha : IEnc (10 ^ 12) a (F (ofFx lo))) (hb : IEnc (10 ^ 12) b (F (ofFx hi)))
    (hdl : IEnc (10 ^ 12) dl (F' (ofFx lo))) (hdh : IEnc (10 ^ 12) dh (F' (ofFx hi))) :
    LineOK (chordOut cvx lo hi a b dl dh) x (F x) := by
  set A := ofFx lo with hA
  set B := ofFx hi with hB
  have hAB : A < B := by
    rw [hA, hB]; simp only [ofFx]
    have : (lo : ℝ) < hi := by exact_mod_cast hlh
    linarith [div_lt_div_of_pos_right this (by norm_num : (0 : ℝ) < 10 ^ 12)]
  have hDp : (0 : ℝ) < 10 ^ 12 := by norm_num
  set fa := floorDiv (a.1 + a.2) 2 with hfa
  set fb := floorDiv (b.1 + b.2) 2 with hfb
  set m := max (a.2 - fa) (b.2 - fb) with hm
  set d := hull dl dh with hdd
  set g := ceilDiv ((hi - lo) * (d.2 - d.1)) (4 * NetCheck.D) with hg
  set h := floorDiv g 2 with hh
  -- derivative range on the interval
  have hrng : ∀ y ∈ Set.Icc A B, (d.1 : ℝ) / 10 ^ 12 ≤ F' y ∧ F' y ≤ (d.2 : ℝ) / 10 ^ 12 := by
    intro y hy
    have hAI : A ∈ Set.Icc A B := ⟨le_rfl, hAB.le⟩
    have hBI : B ∈ Set.Icc A B := ⟨hAB.le, le_rfl⟩
    have l1 : (dl.1 : ℝ) / 10 ^ 12 ≤ F' A := by rw [div_le_iff₀ hDp]; linarith [hdl.1]
    have l2 : F' A ≤ (dl.2 : ℝ) / 10 ^ 12 := by rw [le_div_iff₀ hDp]; linarith [hdl.2]
    have l3 : (dh.1 : ℝ) / 10 ^ 12 ≤ F' B := by rw [div_le_iff₀ hDp]; linarith [hdh.1]
    have l4 : F' B ≤ (dh.2 : ℝ) / 10 ^ 12 := by rw [le_div_iff₀ hDp]; linarith [hdh.2]
    have m1 : (d.1 : ℝ) / 10 ^ 12 ≤ (dl.1 : ℝ) / 10 ^ 12 ∧ (d.1 : ℝ) / 10 ^ 12 ≤ (dh.1 : ℝ) / 10 ^ 12 := by
      constructor <;> gcongr <;> simp [hdd, hull]
    have m2 : (dl.2 : ℝ) / 10 ^ 12 ≤ (d.2 : ℝ) / 10 ^ 12 ∧ (dh.2 : ℝ) / 10 ^ 12 ≤ (d.2 : ℝ) / 10 ^ 12 := by
      constructor <;> gcongr <;> simp [hdd, hull]
    cases cvx with
    | true =>
      simp only [if_true] at hmono
      have u1 := hmono hAI hy hy.1
      have u2 := hmono hy hBI hy.2
      exact ⟨by linarith [m1.1], by linarith [m2.2]⟩
    | false =>
      simp only [Bool.false_eq_true, if_false] at hmono
      have u1 := hmono hAI hy hy.1
      have u2 := hmono hy hBI hy.2
      exact ⟨by linarith [m1.2], by linarith [m2.1]⟩
  -- the end values
  have hma := mid_ok ha
  have hmb := mid_ok hb
  rw [← hfa] at hma
  rw [← hfb] at hmb
  have hM1 : ((a.2 - fa : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left _ _
  have hM2 : ((b.2 - fb : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right _ _
  set u := 10 ^ 12 * F A - fa with hu
  set v := 10 ^ 12 * F B - fb with hv
  have hu' : |u| ≤ m := hma.trans hM1
  have hv' : |v| ≤ m := hmb.trans hM2
  have hm0 : (0 : ℝ) ≤ m := (abs_nonneg u).trans hu'
  -- the gap bound
  set G := (B - A) * ((d.2 : ℝ) / 10 ^ 12 - (d.1 : ℝ) / 10 ^ 12) / 4 with hGdef
  have hgG : G * 10 ^ 12 ≤ (g : ℝ) := by
    have := div_le_ceilDiv ((hi - lo) * (d.2 - d.1)) (mul_pos (by norm_num) D_pos : (0 : ℤ) < 4 * NetCheck.D)
    rw [← hg] at this
    have e : G * 10 ^ 12 = (((hi - lo) * (d.2 - d.1) : ℤ) : ℝ) / ((4 * NetCheck.D : ℤ) : ℝ) := by
      rw [hGdef, hA, hB]; simp only [ofFx]; push_cast; rw [D_cast]; field_simp
    rw [e]; exact this
  have h2h : (h : ℝ) * 2 ≤ g := by exact_mod_cast floorDiv_le g (by norm_num : (0 : ℤ) < 2)
  -- the chord of F
  have hch : (if cvx then
      (F A + (F B - F A) / (B - A) * (x - A) - G ≤ F x ∧ F x ≤ F A + (F B - F A) / (B - A) * (x - A))
      else (F A + (F B - F A) / (B - A) * (x - A) ≤ F x ∧
        F x ≤ F A + (F B - F A) / (B - A) * (x - A) + G)) := by
    cases cvx with
    | true =>
      simp only [if_true] at hmono ⊢
      exact chord_mono hAB hx1 hx2 hd hmono hrng
    | false =>
      simp only [Bool.false_eq_true, if_false] at hmono ⊢
      exact chord_anti hAB hx1 hx2 hd hmono hrng
  -- the line of the output (without the shift) and its distance to the chord
  set lam := (x - A) / (B - A) with hlam
  have hl0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hl1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hline : (x + ofFx (-lo)) * ((fb - fa : ℤ) : ℝ) / ((hi - lo : ℤ) : ℝ) =
      lam * (((fb : ℝ) - fa) / 10 ^ 12) := by
    rw [hlam, hA, hB]; simp only [ofFx]; push_cast
    have : (hi : ℝ) - lo ≠ 0 := by
      have : (lo : ℝ) < hi := by exact_mod_cast hlh
      linarith
    field_simp
    ring
  have hchord : F A + (F B - F A) / (B - A) * (x - A) = F A + lam * (F B - F A) := by
    rw [hlam]; ring
  have hdist : |(F A + lam * (F B - F A)) - ((fa : ℝ) / 10 ^ 12 + lam * (((fb : ℝ) - fa) / 10 ^ 12))|
      ≤ (m : ℝ) / 10 ^ 12 := by
    have e : (F A + lam * (F B - F A)) - ((fa : ℝ) / 10 ^ 12 + lam * (((fb : ℝ) - fa) / 10 ^ 12)) =
        ((1 - lam) * u + lam * v) / 10 ^ 12 := by rw [hu, hv]; field_simp; ring
    rw [e, abs_div, abs_of_pos hDp]
    apply div_le_div_of_nonneg_right _ hDp.le
    rw [abs_le] at hu' hv' ⊢
    constructor <;> nlinarith
  -- assemble
  have hLpos : (0 : ℤ) < hi - lo := by omega
  have hg0 : (0 : ℝ) ≤ g := by
    have : 0 ≤ G := by
      have := (hrng A ⟨le_rfl, hAB.le⟩)
      have : (d.1 : ℝ) / 10 ^ 12 ≤ (d.2 : ℝ) / 10 ^ 12 := this.1.trans this.2
      rw [hGdef]; have := mul_nonneg (sub_nonneg.mpr hAB.le) (sub_nonneg.mpr this); linarith
    nlinarith
  refine ⟨hLpos, ?_, ?_⟩
  · show (0 : ℤ) ≤ m + (g - h)
    have : (0 : ℝ) ≤ (m : ℝ) + ((g : ℝ) - h) := by nlinarith
    exact_mod_cast this
  · show |F x - ((x + ofFx (-lo)) * ((fb - fa : ℤ) : ℝ) / ((hi - lo : ℤ) : ℝ) +
        ofFx (if cvx then fa - h else fa + h))| ≤ ofFx (m + (g - h))
    rw [hline]
    simp only [ofFx]
    rw [hchord] at hch
    rw [abs_le] at hdist ⊢
    have hG' : G ≤ (g : ℝ) / 10 ^ 12 := by rw [le_div_iff₀ hDp]; exact hgG
    have h2h' : (h : ℝ) / 10 ^ 12 * 2 ≤ (g : ℝ) / 10 ^ 12 := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hDp]; exact h2h
    cases cvx with
    | true =>
      simp only [if_true] at hch ⊢
      push_cast
      constructor
      · linarith [hdist.1, hdist.2, hch.1, hch.2]
      · linarith [hdist.1, hdist.2, hch.1, hch.2]
    | false =>
      simp only [Bool.false_eq_true, if_false] at hch ⊢
      push_cast
      constructor
      · linarith [hdist.1, hdist.2, hch.1, hch.2]
      · linarith [hdist.1, hdist.2, hch.1, hch.2]

/-! ## `plan` -/

theorem ofFx_le_ofFx {a b : ℤ} (h : a ≤ b) : ofFx a ≤ ofFx b := ofFx_le.mpr h

/-- Each tag's meaning is monotone (`exp`, `ln`) or antitone (`recip`). -/
theorem eval_mono (f : UFun) :
    (convex f = true ∧ f ≠ .exp → Antitone (UFun.eval f)) ∧
    ((convex f = false ∨ f = .exp) → Monotone (UFun.eval f)) := by
  cases f with
  | exp =>
    refine ⟨fun h => absurd rfl h.2, fun _ => ?_⟩
    intro u v huv
    simp only [UFun.eval]
    exact Real.exp_le_exp.mpr (min_le_min_right _ huv)
  | ln e =>
    refine ⟨fun h => by simp [convex] at h, fun _ => ?_⟩
    intro u v huv
    simp only [UFun.eval]
    exact Real.log_le_log (lt_max_of_lt_right (eps_pos e)) (max_le_max_right _ huv)
  | recip e =>
    refine ⟨fun _ => ?_, fun h => by simp [convex] at h⟩
    intro u v huv
    simp only [UFun.eval]
    exact inv_anti₀ (lt_max_of_lt_right (eps_pos e)) (max_le_max_right _ huv)

/-- The hull mode of `plan`: a constant from the monotone hull. -/
theorem hull_ok (f : UFun) {lo hi : ℤ} {x : ℝ} (hx1 : ofFx lo ≤ x) (hx2 : x ≤ ofFx hi) :
    LineOK (0, 0, 1, floorDiv ((hull (valD f lo) (valD f hi)).1 + (hull (valD f lo) (valD f hi)).2) 2,
      (hull (valD f lo) (valD f hi)).2 -
        floorDiv ((hull (valD f lo) (valD f hi)).1 + (hull (valD f lo) (valD f hi)).2) 2)
      x (UFun.eval f x) := by
  set v := hull (valD f lo) (valD f hi) with hv
  have hDp : (0 : ℝ) < 10 ^ 12 := by norm_num
  have hl := valD_ok f lo
  have hh := valD_ok f hi
  have hin : (v.1 : ℝ) ≤ 10 ^ 12 * UFun.eval f x ∧ 10 ^ 12 * UFun.eval f x ≤ v.2 := by
    have c1 : (v.1 : ℝ) ≤ (valD f lo).1 ∧ (v.1 : ℝ) ≤ (valD f hi).1 := by
      constructor <;> exact_mod_cast (by simp [hv, hull])
    have c2 : ((valD f lo).2 : ℝ) ≤ v.2 ∧ ((valD f hi).2 : ℝ) ≤ v.2 := by
      constructor <;> exact_mod_cast (by simp [hv, hull])
    have e1 : ((lo : ℝ) / 10 ^ 12) = ofFx lo := rfl
    have e2 : ((hi : ℝ) / 10 ^ 12) = ofFx hi := rfl
    rw [e1] at hl; rw [e2] at hh
    obtain ⟨hA, hM⟩ := eval_mono f
    by_cases hc : convex f = true ∧ f ≠ .exp
    · have m1 := hA hc hx1
      have m2 := hA hc hx2
      constructor <;> nlinarith [hl.1, hl.2, hh.1, hh.2]
    · have hc' : convex f = false ∨ f = .exp := by
        by_cases he : f = .exp
        · exact Or.inr he
        · left; simpa [he] using hc
      have m1 := hM hc' hx1
      have m2 := hM hc' hx2
      constructor <;> nlinarith [hl.1, hl.2, hh.1, hh.2]
  have hmid := mid_ok hin
  refine ⟨by norm_num, ?_, ?_⟩
  · have h2 := floorDiv_le (v.1 + v.2) (by norm_num : (0 : ℤ) < 2)
    have : v.1 ≤ v.2 := by exact_mod_cast hin.1.trans hin.2
    show (0 : ℤ) ≤ v.2 - floorDiv (v.1 + v.2) 2
    omega
  · simp only [ofFx]
    push_cast
    have e : ∀ c : ℝ, UFun.eval f x - ((x + 0 / 10 ^ 12) * 0 / 1 + c / 10 ^ 12)
        = (10 ^ 12 * UFun.eval f x - c) / 10 ^ 12 := fun c => by ring
    rw [e, abs_div, abs_of_pos hDp]
    push_cast at hmid
    exact div_le_div_of_nonneg_right hmid hDp.le

/-- Soundness of `plan`: on `[lo/D, hi/D]` the tag's meaning lies within the radius of the
line. -/
theorem plan_ok (f : UFun) {lo hi : ℤ} {x : ℝ} (hx1 : ofFx lo ≤ x) (hx2 : x ≤ ofFx hi) :
    LineOK (plan f lo hi) x (UFun.eval f x) := by
  by_cases hs : lo < hi ∧ smooth f lo hi = true
  · rw [plan_chord hs.1 hs.2]
    have hlo : ofFx lo ≤ ofFx hi := hx1.trans hx2
    cases f with
    | exp =>
      have hcap : ofFx hi ≤ 128 := by
        have h2 := hs.2
        simp only [smooth] at h2
        have h : hi ≤ 128 * NetCheck.D := of_decide_eq_true h2
        have : (hi : ℝ) ≤ ((128 * NetCheck.D : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at this; rw [D_cast] at this
        simp only [ofFx]; rw [div_le_iff₀ (by norm_num)]; linarith
      have hev : ∀ y, y ≤ 128 → UFun.eval .exp y = Real.exp y := fun y hy => by
        simp [UFun.eval, min_eq_left hy]
      have ha := valD_ok .exp lo
      have hb := valD_ok .exp hi
      have e1 : ((lo : ℝ) / 10 ^ 12) = ofFx lo := rfl
      have e2 : ((hi : ℝ) / 10 ^ 12) = ofFx hi := rfl
      rw [e1, hev _ (hlo.trans hcap)] at ha
      rw [e2, hev _ hcap] at hb
      rw [hev _ (hx2.trans hcap)]
      exact chordOut_ok (F := Real.exp) (F' := Real.exp) hs.1 hx1 hx2
        (fun y _ => Real.hasDerivAt_exp y) (by simpa [convex] using Real.exp_monotone.monotoneOn _)
        ha hb (by simpa [derOf] using ha) (by simpa [derOf] using hb)
    | ln e =>
      have hE : (e : ℤ) + 1 ≤ lo := by
        have h := hs.2; simpa [smooth] using h
      have hlo0 : (0 : ℤ) < lo := by omega
      have hεlo : ((e : ℝ) + 1) / 10 ^ 12 ≤ ofFx lo := by
        simp only [ofFx]; gcongr; exact_mod_cast hE
      have hpos : ∀ y ∈ Set.Icc (ofFx lo) (ofFx hi), 0 < y := fun y hy =>
        lt_of_lt_of_le (eps_pos e) (hεlo.trans hy.1)
      have hev : ∀ y, ofFx lo ≤ y → UFun.eval (.ln e) y = Real.log y := fun y hy => by
        simp [UFun.eval, max_eq_left (hεlo.trans hy)]
      have ha := valD_ok (.ln e) lo
      have hb := valD_ok (.ln e) hi
      have e1 : ((lo : ℝ) / 10 ^ 12) = ofFx lo := rfl
      have e2 : ((hi : ℝ) / 10 ^ 12) = ofFx hi := rfl
      rw [e1, hev _ le_rfl] at ha
      rw [e2, hev _ hlo] at hb
      rw [hev _ hx1]
      have hdl : IEnc (10 ^ 12) (derOf (.ln e) lo (valD (.ln e) lo)) (ofFx lo)⁻¹ := by
        exact recipD_ok hlo0
      have hdh : IEnc (10 ^ 12) (derOf (.ln e) hi (valD (.ln e) hi)) (ofFx hi)⁻¹ := by
        exact recipD_ok (show (0 : ℤ) < hi by omega)
      exact chordOut_ok (F := Real.log) (F' := fun y => y⁻¹) hs.1 hx1 hx2
        (fun y hy => Real.hasDerivAt_log (hpos y hy).ne')
        (by simp only [convex, Bool.false_eq_true, if_false]
            exact fun u hu v hv huv => inv_anti₀ (hpos u hu) huv)
        ha hb hdl hdh
    | recip e =>
      have hE : (e : ℤ) + 1 ≤ lo := by
        have h := hs.2; simpa [smooth] using h
      have hlo0 : (0 : ℤ) < lo := by omega
      have hεlo : ((e : ℝ) + 1) / 10 ^ 12 ≤ ofFx lo := by
        simp only [ofFx]; gcongr; exact_mod_cast hE
      have hpos : ∀ y ∈ Set.Icc (ofFx lo) (ofFx hi), 0 < y := fun y hy =>
        lt_of_lt_of_le (eps_pos e) (hεlo.trans hy.1)
      have hev : ∀ y, ofFx lo ≤ y → UFun.eval (.recip e) y = y⁻¹ := fun y hy => by
        simp [UFun.eval, max_eq_left (hεlo.trans hy)]
      have ha := valD_ok (.recip e) lo
      have hb := valD_ok (.recip e) hi
      have e1 : ((lo : ℝ) / 10 ^ 12) = ofFx lo := rfl
      have e2 : ((hi : ℝ) / 10 ^ 12) = ofFx hi := rfl
      rw [e1, hev _ le_rfl] at ha
      rw [e2, hev _ hlo] at hb
      rw [hev _ hx1]
      have hdl : IEnc (10 ^ 12) (derOf (.recip e) lo (valD (.recip e) lo))
          (-((ofFx lo) ^ 2)⁻¹) := by
        exact derRecip_ok hlo0
      have hdh : IEnc (10 ^ 12) (derOf (.recip e) hi (valD (.recip e) hi))
          (-((ofFx hi) ^ 2)⁻¹) := by
        exact derRecip_ok (show (0 : ℤ) < hi by omega)
      exact chordOut_ok (F := fun y => y⁻¹) (F' := fun y => -(y ^ 2)⁻¹) hs.1 hx1 hx2
        (fun y hy => hasDerivAt_inv (hpos y hy).ne')
        (by simp only [convex, if_true]
            intro u hu v hv huv
            have hu0 := hpos u hu
            exact neg_le_neg (inv_anti₀ (by positivity) (pow_le_pow_left₀ hu0.le huv 2)))
        ha hb hdl hdh
  · have : plan f lo hi = (0, 0, 1, floorDiv ((hull (valD f lo) (valD f hi)).1 +
        (hull (valD f lo) (valD f hi)).2) 2, (hull (valD f lo) (valD f hi)).2 -
        floorDiv ((hull (valD f lo) (valD f hi)).1 + (hull (valD f lo) (valD f hi)).2) 2) := by
      rw [plan, if_neg hs]
    rw [this]
    exact hull_ok f hx1 hx2

/-! ## Forms -/

theorem Form.widen_encl {A : NetCheck.Form} {σ : ℕ → ℝ} {x y : ℝ} {k : ℤ}
    (hA : Form.Encl A σ x) (hy : |y - x| ≤ ofFx k) : Form.Encl (NetCheck.Form.widen A k) σ y := by
  unfold Form.Encl at *
  simp only [NetCheck.Form.widen]
  rw [ofFx_add]
  calc |y - (ofFx A.c + lin A.a σ / 10 ^ 12)|
      = |(y - x) + (x - (ofFx A.c + lin A.a σ / 10 ^ 12))| := by ring_nf
    _ ≤ |y - x| + |x - (ofFx A.c + lin A.a σ / 10 ^ 12)| := abs_add_le _ _
    _ ≤ ofFx k + ofFx A.r := add_le_add hy hA
    _ = ofFx A.r + ofFx k := add_comm _ _

/-- `Form.una` encloses the tag's meaning (spec §3.9). -/
theorem Form.una_encl {A : NetCheck.Form} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ) (f : UFun)
    (hA : Form.Encl A σ x) : Form.Encl (NetCheck.Form.una f A) σ (UFun.eval f x) := by
  unfold NetCheck.Form.una
  obtain ⟨hden, -, hrad⟩ := plan_ok f (Form.lo_le hσ hA) (Form.le_hi hσ hA)
  exact Form.widen_encl
    (Form.addConst_encl _ (Form.scale_encl hσ _ hden (Form.addConst_encl _ hA))) hrad

theorem Form.una_wf {L : ℕ} {A : NetCheck.Form} (f : UFun) (hA : Form.WF L A) :
    Form.WF L (NetCheck.Form.una f A) := by
  unfold Form.WF at *; simp only [NetCheck.Form.una, NetCheck.Form.widen]
  exact Form.addConst_wf _ (Form.scale_wf _ _ (Form.addConst_wf _ hA))

theorem QForm.widen_encl {K : ℕ} {A : NetCheck.QForm} {σ : ℕ → ℝ} {x y : ℝ} {k : ℤ}
    (hA : QForm.Encl K A σ x) (hy : |y - x| ≤ ofFx k) :
    QForm.Encl K (NetCheck.QForm.widen A k) σ y := by
  unfold QForm.Encl at *
  simp only [NetCheck.QForm.widen]
  rw [ofFx_add]
  calc |y - (ofFx A.c + (lin A.a σ + quad K A.b σ) / 10 ^ 12)|
      = |(y - x) + (x - (ofFx A.c + (lin A.a σ + quad K A.b σ) / 10 ^ 12))| := by ring_nf
    _ ≤ |y - x| + |x - (ofFx A.c + (lin A.a σ + quad K A.b σ) / 10 ^ 12)| := abs_add_le _ _
    _ ≤ ofFx k + ofFx A.r := add_le_add hy hA
    _ = ofFx A.r + ofFx k := add_comm _ _

/-- `QForm.una K` encloses the tag's meaning (spec §3.9). -/
theorem QForm.una_encl {K : ℕ} {A : NetCheck.QForm} {σ : ℕ → ℝ} {x : ℝ} (hσ : Val σ)
    (f : UFun) (hA : QForm.Encl K A σ x) :
    QForm.Encl K (NetCheck.QForm.una K f A) σ (UFun.eval f x) := by
  unfold NetCheck.QForm.una
  obtain ⟨hden, -, hrad⟩ := plan_ok f (QForm.lo_le hσ hA) (QForm.le_hi hσ hA)
  exact QForm.widen_encl
    (QForm.addConst_encl _ (QForm.scale_encl hσ _ hden (QForm.addConst_encl _ hA))) hrad

theorem QForm.una_wf {K L : ℕ} {A : NetCheck.QForm} (f : UFun) (hA : QForm.WF K L A) :
    QForm.WF K L (NetCheck.QForm.una K f A) := by
  unfold QForm.WF at *; simp only [NetCheck.QForm.una, NetCheck.QForm.widen]
  exact QForm.addConst_wf _ (QForm.scale_wf _ _ (QForm.addConst_wf _ hA))

end Unary

end NetSound
