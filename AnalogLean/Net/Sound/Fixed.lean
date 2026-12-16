import Mathlib
import NetCheck.Fixed
import AnalogLean.Net.Theorems

/-!
# Soundness of the checker's fixed-point primitives (spec §2)

Real-number bounds for the integer primitives of `NetCheck/Fixed.lean`. The value of a
fixed-point integer `k` is `Net.ofFx k = k / 10^12` (defined in `AnalogLean/Net/Theorems.lean`
and reused here).

* `iabs_eq`, `D_eq`: the checker's `iabs` is `|·|`, its `D` is `10^12`.
* Integer division (`/` on `Int` with a positive divisor is the floor):
  `floorDiv_le`, `le_ceilDiv`, and the real forms `floorDiv_le_div`, `div_le_ceilDiv`.
* `rnd`: `rnd_err` — the error component is exactly `|num − q·den|`. This is all the
  enclosure proofs use; no bound on the error is needed for soundness (`rnd_err_le` gives
  `2·e ≤ den` as well).
* The one rounding step every form operation ends with: `abs_le_ceilDiv`
  (`|z|·b ≤ a`, `b > 0` ⇒ `|z| ≤ ⌈a / b⌉`).
* `fromRatioDn`/`fromRatioUp`, `mulDn`/`mulUp`, `divDn`/`divUp`: real enclosures through `ofFx`.
* `isqrt`, `isqrtUp`: the defining properties of the integer square roots.
-/

namespace NetSound

open NetCheck Net

/-! ## Basic facts -/

theorem iabs_eq (x : ℤ) : iabs x = |x| := by
  unfold iabs
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.mp h)).symm

theorem D_eq : NetCheck.D = 10 ^ 12 := by decide

theorem D_pos : 0 < NetCheck.D := by decide

@[simp] theorem D_cast : ((NetCheck.D : ℤ) : ℝ) = 10 ^ 12 := by
  rw [D_eq]; push_cast; ring

theorem ofFx_def (k : ℤ) : ofFx k = (k : ℝ) / 10 ^ 12 := rfl

@[simp] theorem ofFx_zero : ofFx 0 = 0 := by simp [ofFx]

theorem ofFx_add (a b : ℤ) : ofFx (a + b) = ofFx a + ofFx b := by
  simp only [ofFx]; push_cast; ring

theorem ofFx_sub (a b : ℤ) : ofFx (a - b) = ofFx a - ofFx b := by
  simp only [ofFx]; push_cast; ring

theorem ofFx_neg (a : ℤ) : ofFx (-a) = -ofFx a := by
  simp only [ofFx]; push_cast; ring

theorem ofFx_le {a b : ℤ} : ofFx a ≤ ofFx b ↔ a ≤ b := by
  simp only [ofFx]
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  exact Int.cast_le

theorem ofFx_nonneg {a : ℤ} : 0 ≤ ofFx a ↔ 0 ≤ a := by
  simpa using (ofFx_le (a := 0) (b := a))

/-! ## Integer division with a positive divisor -/

theorem floorDiv_le (a : ℤ) {b : ℤ} (hb : 0 < b) : floorDiv a b * b ≤ a :=
  Int.ediv_mul_le a hb.ne'

theorem lt_floorDiv (a : ℤ) {b : ℤ} (hb : 0 < b) : a < (floorDiv a b + 1) * b :=
  Int.lt_ediv_add_one_mul_self a hb

theorem le_ceilDiv (a : ℤ) {b : ℤ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have := Int.ediv_mul_le (-a) hb.ne'
  unfold ceilDiv; linarith

theorem ceilDiv_lt (a : ℤ) {b : ℤ} (hb : 0 < b) : (ceilDiv a b - 1) * b < a := by
  have := Int.lt_ediv_add_one_mul_self (-a) hb
  unfold ceilDiv; linarith

theorem floorDiv_le_div (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((floorDiv a b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast floorDiv_le a hb

theorem div_le_ceilDiv (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((ceilDiv a b : ℤ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  exact_mod_cast le_ceilDiv a hb

/-- The final rounding step of every form operation: an error `z` with `|z|·b ≤ a` is at
most `⌈a / b⌉`. -/
theorem abs_le_ceilDiv {z : ℝ} {a b : ℤ} (hb : 0 < b) (h : |z| * b ≤ a) :
    |z| ≤ ceilDiv a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : |z| ≤ (a : ℝ) / b := by rw [le_div_iff₀ hb']; exact h
  exact h1.trans (div_le_ceilDiv a hb)

/-! ## `rnd` -/

/-- The error of `rnd` is exactly `|num − q·den|`. -/
theorem rnd_err (num den : ℤ) : (rnd num den).2 = |num - (rnd num den).1 * den| := by
  simp [rnd, iabs_eq]

theorem rnd_err_nonneg (num den : ℤ) : 0 ≤ (rnd num den).2 := by
  rw [rnd_err]; exact abs_nonneg _

/-- Real form of `rnd_err`: `num = q·den + δ` with `|δ| = e`. -/
theorem rnd_real (num den : ℤ) :
    |((num : ℤ) : ℝ) - ((rnd num den).1 : ℝ) * den| = ((rnd num den).2 : ℝ) := by
  rw [rnd_err]; push_cast; rfl

/-- `rnd` is round-to-nearest: `2·e ≤ den` (not needed for soundness). -/
theorem rnd_err_le (num : ℤ) {den : ℤ} (hd : 0 < den) : 2 * (rnd num den).2 ≤ den := by
  rw [rnd_err]
  have h2 : 0 < 2 * den := by omega
  have h1 := Int.ediv_mul_le (2 * num + den) h2.ne'
  have h3 := Int.lt_ediv_add_one_mul_self (2 * num + den) h2
  simp only [rnd]
  set q := (2 * num + den) / (2 * den)
  have h4 : 2 * |num - q * den| ≤ den := by
    rcases abs_cases (num - q * den) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  exact h4

/-! ## Rational constants, products, quotients -/

theorem fromRatioDn_le (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ofFx (fromRatioDn n d) ≤ (n : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have := floorDiv_le_div (n * NetCheck.D) hd
  simp only [floorDiv, D_cast, Int.cast_mul] at this
  simp only [ofFx, fromRatioDn]
  rw [div_le_iff₀ (by norm_num)]
  calc ((n * NetCheck.D / d : ℤ) : ℝ) ≤ (n : ℝ) * 10 ^ 12 / d := this
    _ = (n : ℝ) / d * 10 ^ 12 := by ring

theorem le_fromRatioUp (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (n : ℝ) / d ≤ ofFx (fromRatioUp n d) := by
  have := div_le_ceilDiv (n * NetCheck.D) hd
  simp only [D_cast, Int.cast_mul] at this
  simp only [ofFx, fromRatioUp]
  rw [le_div_iff₀ (by norm_num)]
  calc (n : ℝ) / d * 10 ^ 12 = (n : ℝ) * 10 ^ 12 / d := by ring
    _ ≤ _ := this

theorem mulDn_le (a b : ℤ) : ofFx (mulDn a b) ≤ ofFx a * ofFx b := by
  have := floorDiv_le_div (a * b) D_pos
  simp only [floorDiv, D_cast, Int.cast_mul] at this
  simp only [ofFx, mulDn]
  calc ((a * b / NetCheck.D : ℤ) : ℝ) / 10 ^ 12 ≤ (a : ℝ) * b / 10 ^ 12 / 10 ^ 12 := by
        gcongr
    _ = _ := by ring

theorem le_mulUp (a b : ℤ) : ofFx a * ofFx b ≤ ofFx (mulUp a b) := by
  have := div_le_ceilDiv (a * b) D_pos
  simp only [D_cast, Int.cast_mul] at this
  simp only [ofFx, mulUp]
  calc (a : ℝ) / 10 ^ 12 * (b / 10 ^ 12) = (a : ℝ) * b / 10 ^ 12 / 10 ^ 12 := by ring
    _ ≤ _ := by gcongr

theorem divDn_le (a : ℤ) {b : ℤ} (hb : b ≠ 0) : ofFx (divDn a b) ≤ ofFx a / ofFx b := by
  unfold divDn
  split_ifs with h
  · have hp : 0 < -b := Int.neg_pos_of_neg h
    have := floorDiv_le_div ((-a) * NetCheck.D) hp
    simp only [floorDiv, D_cast, Int.cast_mul, Int.cast_neg] at this
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    simp only [ofFx]
    calc (((-a) * NetCheck.D / -b : ℤ) : ℝ) / 10 ^ 12
        ≤ -(a : ℝ) * 10 ^ 12 / -(b : ℝ) / 10 ^ 12 := by gcongr
      _ = (a : ℝ) / 10 ^ 12 / ((b : ℝ) / 10 ^ 12) := by field_simp
  · have hp : 0 < b := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hb)
    have := floorDiv_le_div (a * NetCheck.D) hp
    simp only [floorDiv, D_cast, Int.cast_mul] at this
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    simp only [ofFx]
    calc ((a * NetCheck.D / b : ℤ) : ℝ) / 10 ^ 12
        ≤ (a : ℝ) * 10 ^ 12 / (b : ℝ) / 10 ^ 12 := by gcongr
      _ = (a : ℝ) / 10 ^ 12 / ((b : ℝ) / 10 ^ 12) := by field_simp

theorem le_divUp (a : ℤ) {b : ℤ} (hb : b ≠ 0) : ofFx a / ofFx b ≤ ofFx (divUp a b) := by
  unfold divUp
  split_ifs with h
  · have hp : 0 < -b := Int.neg_pos_of_neg h
    have := div_le_ceilDiv ((-a) * NetCheck.D) hp
    simp only [D_cast, Int.cast_mul, Int.cast_neg] at this
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    simp only [ofFx]
    calc (a : ℝ) / 10 ^ 12 / ((b : ℝ) / 10 ^ 12)
        = -(a : ℝ) * 10 ^ 12 / -(b : ℝ) / 10 ^ 12 := by field_simp
      _ ≤ _ := by gcongr
  · have hp : 0 < b := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hb)
    have := div_le_ceilDiv (a * NetCheck.D) hp
    simp only [D_cast, Int.cast_mul] at this
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    simp only [ofFx]
    calc (a : ℝ) / 10 ^ 12 / ((b : ℝ) / 10 ^ 12)
        = (a : ℝ) * 10 ^ 12 / (b : ℝ) / 10 ^ 12 := by field_simp
      _ ≤ _ := by gcongr

/-! ## Integer square roots -/

theorem isqrtBits_spec (n : ℕ) :
    ∀ k s, s * s ≤ n → n < (s + 2 ^ k) * (s + 2 ^ k) →
      isqrtBits n k s * isqrtBits n k s ≤ n ∧
        n < (isqrtBits n k s + 1) * (isqrtBits n k s + 1) := by
  intro k
  induction k with
  | zero => intro s h1 h2; simpa [isqrtBits] using ⟨h1, h2⟩
  | succ k ih =>
    intro s h1 h2
    simp only [isqrtBits]
    split_ifs with h
    · apply ih _ h
      have : s + 2 ^ k + 2 ^ k = s + 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [this]; exact h2
    · exact ih _ h1 (not_le.mp h)

/-- `isqrt n` is the integer square root: `s² ≤ n < (s + 1)²`. -/
theorem isqrt_spec (n : ℕ) :
    isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  unfold isqrt
  apply isqrtBits_spec n _ 0 (by simp)
  have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ (n.log2 / 2 + 1) * 2 ^ (n.log2 / 2 + 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa using lt_of_lt_of_le h1 h2

theorem isqrt_le (n : ℕ) : isqrt n * isqrt n ≤ n := (isqrt_spec n).1

theorem lt_isqrt (n : ℕ) : n < (isqrt n + 1) * (isqrt n + 1) := (isqrt_spec n).2

/-- `isqrtUp n` is the smallest `s` with `n ≤ s²`. -/
theorem isqrtUp_spec (n : ℕ) :
    n ≤ isqrtUp n * isqrtUp n ∧ ∀ t, n ≤ t * t → isqrtUp n ≤ t := by
  obtain ⟨h1, h2⟩ := isqrt_spec n
  unfold isqrtUp
  simp only
  split_ifs with h
  · refine ⟨h.ge, fun t ht => ?_⟩
    by_contra hc
    have : t * t < isqrt n * isqrt n := Nat.mul_self_lt_mul_self (not_le.mp hc)
    omega
  · refine ⟨h2.le, fun t ht => ?_⟩
    by_contra hc
    have : t ≤ isqrt n := by omega
    have : t * t ≤ isqrt n * isqrt n := Nat.mul_self_le_mul_self this
    omega

end NetSound
