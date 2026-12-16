import Mathlib

namespace Temp

/-- Temperature scaling of the gain factor: `(T / T0) ^ (-3/2)`. -/
noncomputable def theta (T0 T : ℝ) : ℝ := (T / T0) ^ (-(3:ℝ)/2)

theorem theta_pos {T0 T : ℝ} (h0 : 0 < T0) (hT : 0 < T) : 0 < theta T0 T :=
  Real.rpow_pos_of_pos (div_pos hT h0) _

theorem theta_ref {T0 : ℝ} (h0 : 0 < T0) : theta T0 T0 = 1 := by
  unfold theta
  rw [div_self h0.ne', Real.one_rpow]

theorem theta_sq_mul_cube {T0 T : ℝ} (h0 : 0 < T0) (hT : 0 < T) :
    theta T0 T * theta T0 T * (T / T0) ^ 3 = 1 := by
  have hr : 0 < T / T0 := div_pos hT h0
  unfold theta
  rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_add hr]
  norm_num

theorem theta_bounds {T0 Tlo Thi T thLo thHi : ℝ} (h0 : 0 < T0) (hlo : 0 < Tlo)
    (hT : Tlo ≤ T ∧ T ≤ Thi) (pLo : 0 ≤ thLo) (pHi : 0 ≤ thHi)
    (cLo : thLo * thLo * Thi ^ 3 ≤ T0 ^ 3) (cHi : T0 ^ 3 ≤ thHi * thHi * Tlo ^ 3) :
    thLo ≤ theta T0 T ∧ theta T0 T ≤ thHi := by
  obtain ⟨h1, h2⟩ := hT
  have _ := pLo
  have hTpos : 0 < T := lt_of_lt_of_le hlo h1
  have hth := theta_pos h0 hTpos
  have key := theta_sq_mul_cube h0 hTpos
  have hr : 0 < T / T0 := div_pos hTpos h0
  have hT03 : 0 < T0 ^ 3 := by positivity
  have hup : (T / T0) ^ 3 ≤ (Thi / T0) ^ 3 :=
    pow_le_pow_left₀ hr.le (div_le_div_of_nonneg_right h2 h0.le) 3
  have hdn : (Tlo / T0) ^ 3 ≤ (T / T0) ^ 3 :=
    pow_le_pow_left₀ (div_pos hlo h0).le (div_le_div_of_nonneg_right h1 h0.le) 3
  have eLo : thLo * thLo * (Thi / T0) ^ 3 ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, div_le_one hT03]; exact cLo
  have eHi : 1 ≤ thHi * thHi * (Tlo / T0) ^ 3 := by
    rw [div_pow, ← mul_div_assoc, one_le_div hT03]; exact cHi
  have hr3 : 0 < (T / T0) ^ 3 := by positivity
  constructor
  · by_contra hc
    replace hc := not_le.mp hc
    have : theta T0 T * theta T0 T < thLo * thLo := mul_self_lt_mul_self hth.le hc
    nlinarith [mul_le_mul_of_nonneg_left hup (mul_self_nonneg thLo)]
  · by_contra hc
    replace hc := not_le.mp hc
    have : thHi * thHi < theta T0 T * theta T0 T := mul_self_lt_mul_self pHi hc
    nlinarith [mul_le_mul_of_nonneg_left hdn (mul_self_nonneg thHi)]

end Temp
