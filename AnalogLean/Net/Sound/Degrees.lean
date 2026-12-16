import Mathlib
import NetCheck.Degrees

/-!
# Soundness of `degOk` (spec §13.13)

`NetCheck.degOk t θ us = true → θ·π/180 < arctan t` (`degOk_sound`), from
* `atanLo_le`: `x − x³/3 + x⁵/5 − x⁷/7 ≤ arctan x` for `x ≥ 0` (the difference has derivative
  `x⁸/(1 + x²) ≥ 0` and is `0` at `0`);
* `halving_le`: `0 ≤ u < 1`, `2u ≤ x(1 − u²)` give `2·arctan u ≤ arctan x` (`two_mul_arctan`);
* `Real.pi_lt_d6`: `π < 3.141593`.
-/

open Real

namespace NetSound.Degrees

open NetCheck

/-- The polynomial of `atanLo` over `ℝ`. -/
noncomputable def P (x : ℝ) : ℝ := x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7

theorem atanLo_cast (x : ℚ) : ((atanLo x : ℚ) : ℝ) = P (x : ℝ) := by
  simp only [atanLo, P]
  push_cast
  ring

/-- `P x ≤ arctan x` for `x ≥ 0`. -/
theorem P_le_arctan {x : ℝ} (hx : 0 ≤ x) : P x ≤ arctan x := by
  let f : ℝ → ℝ := fun y => arctan y - P y
  have hd : ∀ y, HasDerivAt f (y ^ 8 / (1 + y ^ 2)) y := by
    intro y
    have h1 := hasDerivAt_arctan y
    have h2 : HasDerivAt P (1 - y ^ 2 + y ^ 4 - y ^ 6) y := by
      have := ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
        ((hasDerivAt_pow 5 y).div_const 5)).sub ((hasDerivAt_pow 7 y).div_const 7))
      convert this using 1
      · funext z; simp [P]
      · simp
    have h3 := h1.sub h2
    convert h3 using 1
    have : (0 : ℝ) < 1 + y ^ 2 := by positivity
    field_simp
    ring
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
      rw [(hd y).deriv]; positivity
  have h0 : f 0 = 0 := by simp [f, P]
  have := hmono hx
  rw [h0] at this
  simp only [f] at this
  linarith

/-- One halving: `0 ≤ u < 1` and `2u ≤ x·(1 − u²)` give `2·arctan u ≤ arctan x`. -/
theorem halving_le {u x : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (h : 2 * u ≤ x * (1 - u * u)) :
    2 * arctan u ≤ arctan x := by
  rw [two_mul_arctan (by linarith) h1]
  apply arctan_mono
  have hp : 0 < 1 - u ^ 2 := by nlinarith
  rw [div_le_iff₀ hp]
  nlinarith

/-- The halving chain: `halvings t us = some x` gives `2^k·arctan x ≤ arctan t`. -/
theorem halvings_le : ∀ (t : ℚ) (us : List ℚ) (x : ℚ), halvings t us = some x →
    (2 : ℝ) ^ us.length * arctan (x : ℝ) ≤ arctan (t : ℝ)
  | t, [], x, h => by
    simp only [halvings, Option.some.injEq] at h
    subst h; simp
  | t, u :: us, x, h => by
    simp only [halvings] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hu0, hu1⟩, hux⟩ := hc
      have ih := halvings_le u us x h
      have hh : 2 * arctan (u : ℝ) ≤ arctan (t : ℝ) :=
        halving_le (by exact_mod_cast hu0) (by exact_mod_cast hu1) (by exact_mod_cast hux)
      simp only [List.length_cons, pow_succ]
      nlinarith [ih, hh, pow_pos (show (0 : ℝ) < 2 by norm_num) us.length]
    · exact absurd h (by simp)

/-- **`degOk` is sound**: `0 < θ` and `θ·π/180 < arctan t`. -/
theorem degOk_sound {t θ : ℚ} {us : List ℚ} (h : degOk t θ us = true) :
    0 < θ ∧ (θ : ℝ) * π / 180 < arctan (t : ℝ) := by
  simp only [degOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hθ, hm⟩ := h
  split at hm
  · rename_i x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hx0, hle⟩ := hm
    refine ⟨hθ, ?_⟩
    have hθr : (0 : ℝ) < θ := by exact_mod_cast hθ
    have hle' : (θ : ℝ) * (3141593 / 1000000) ≤ 180 * (2 : ℝ) ^ us.length * P (x : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hle
      push_cast [piHi6] at this
      rw [atanLo_cast] at this
      simpa using this
    have hP := P_le_arctan (show (0 : ℝ) ≤ x by exact_mod_cast hx0)
    have hch := halvings_le t us x hx
    have hpi := Real.pi_lt_d6
    have h2 : (0 : ℝ) < 2 ^ us.length := by positivity
    nlinarith
  · exact absurd hm (by simp)

end NetSound.Degrees
