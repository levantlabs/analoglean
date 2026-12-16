import Mathlib
import AnalogLean.Models.Temp

/-- Gain-factor temperature scaling stays within rational bounds over the range. -/
example (T : ℝ) (hT : 23315/100 ≤ T ∧ T ≤ 39815/100) :
    (65/100 : ℝ) ≤ Temp.theta (30015/100) T ∧ Temp.theta (30015/100) T ≤ 147/100 :=
  Temp.theta_bounds (T0 := 30015/100) (Tlo := 23315/100) (Thi := 39815/100)
    (by norm_num) (by norm_num) hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)
