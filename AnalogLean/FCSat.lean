import AnalogLean.FCSizes
/-
  Large-signal operating point in a hand-entered square-law model: every transistor of the
  folded cascode stays in saturation (V_DS ≥ V_ov), for every size, process, threshold,
  supply, bias and output voltage in the stated ranges.

  Nodes (one half; the other half is identical by symmetry, M11 is shared):
    P   tail node      V_P  = V_cm − V_tn1 − V_ov1
    F   folding node   V_F  = V_b2 + |V_tp5| + V_ov5
    X   NMOS-cascode source  V_X = V_b3 − V_tn7 − V_ov7
    OUT output         V_out ∈ [0.55, 1.05] V  (both ends are tight: 0.54 or 1.06 is rejected)
  Saturation (V_DS ≥ V_ov):
    M11: V_P ≥ V_ov11       M1: V_F − V_P ≥ V_ov1     M3: V_DD − V_F ≥ V_ov3
    M5:  V_F − V_out ≥ V_ov5  M7: V_out − V_X ≥ V_ov7   M9: V_X ≥ V_ov9
  Overdrives come from sizes via the square law  μ·(W/L)·V_ov² = 2·I.
  Threshold ranges include body effect on M1, M5, M7.
-/

set_option linter.unusedVariables false

namespace FC

/-- Overdrive interval from μ, W/L, I intervals (square law). -/
theorem vov_box {v mu wl i mlo mhi wlo whi ilo ihi lo hi : ℝ}
    (hv : 0 ≤ v) (hsq : mu * wl * (v * v) = 2 * i)
    (hm : In mu mlo mhi) (hw : In wl wlo whi) (hi_ : In i ilo ihi)
    (pm : 0 < mlo) (pw : 0 < wlo) (plo : 0 ≤ lo) (phi : 0 ≤ hi)
    (chi : 2 * ihi ≤ mlo * wlo * (hi * hi)) (clo : mhi * whi * (lo * lo) ≤ 2 * ilo) :
    In v lo hi := by
  unfold In at *
  have hvv : 0 ≤ v * v := mul_nonneg hv hv
  have hmw : mlo * wlo ≤ mu * wl := by
    have := mul_le_mul_of_nonneg_right hm.1 (show 0 ≤ wlo by grind)
    have := mul_le_mul_of_nonneg_left hw.1 (show 0 ≤ mu by grind)
    grind
  have hmw' : mu * wl ≤ mhi * whi := by
    have := mul_le_mul_of_nonneg_right hm.2 (show 0 ≤ wl by grind)
    have := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ mhi by grind)
    grind
  have pmw : 0 < mlo * wlo := mul_pos pm pw
  constructor
  · -- v < lo ⇒ μ·wl·v² < μhi·whi·lo² ≤ 2·ilo ≤ 2·i
    apply Classical.byContradiction; intro hn
    have hsl : v * v < lo * lo := by
      have a := mul_le_mul_of_nonneg_left (show v ≤ lo by grind) hv
      have b := mul_lt_mul_of_pos_left (show v < lo by grind) (show 0 < lo by grind)
      grind
    have := mul_le_mul_of_nonneg_right hmw' hvv
    have := mul_lt_mul_of_pos_left hsl (show 0 < mhi * whi by grind)
    grind
  · -- v > hi ⇒ μ·wl·v² > μlo·wlo·hi² ≥ 2·ihi ≥ 2·i
    apply Classical.byContradiction; intro hn
    have hsl : hi * hi < v * v := by
      have a := mul_le_mul_of_nonneg_left (show hi ≤ v by grind) phi
      have b := mul_lt_mul_of_pos_left (show hi < v by grind) (show 0 < v by grind)
      grind
    have := mul_le_mul_of_nonneg_right hmw hvv
    have := mul_lt_mul_of_pos_left hsl pmw
    grind

/-- **All devices saturated** over the full range box. -/
theorem all_saturated
    -- overdrives and their square-law definitions
    (v1 v3 v5 v7 v9 v11 : ℝ)
    (mun mup : ℝ) (w1 w3 w5 w7 w9 w11 i1 i3 i5 i11 : ℝ)
    (s1 : mun * w1 * (v1 * v1) = 2 * i1)   (s3 : mup * w3 * (v3 * v3) = 2 * i3)
    (s5 : mup * w5 * (v5 * v5) = 2 * i5)   (s7 : mun * w7 * (v7 * v7) = 2 * i5)
    (s9 : mun * w9 * (v9 * v9) = 2 * i5)   (s11 : mun * w11 * (v11 * v11) = 2 * i11)
    (n1 : 0 ≤ v1) (n3 : 0 ≤ v3) (n5 : 0 ≤ v5) (n7 : 0 ≤ v7) (n9 : 0 ≤ v9) (n11 : 0 ≤ v11)
    -- process
    (hmun : In mun 270 330) (hmup : In mup 63 77)
    -- sizes
    (hw1 : In w1 45 55) (hw3 : In w3 90 110) (hw5 : In w5 45 55)
    (hw7 : In w7 (45/2) (55/2)) (hw9 : In w9 18 22) (hw11 : In w11 36 44)
    -- bias currents
    (hi1 : In i1 90 110) (hi3 : In i3 180 220) (hi5 : In i5 90 110) (hi11 : In i11 180 220)
    -- thresholds (incl. body effect), supply, bias voltages, input CM, output
    (vtn1 vtp5 vtn7 vdd vb2 vb3 vcm vout : ℝ)
    (ht1 : In vtn1 (40/100) (55/100)) (ht5 : In vtp5 (50/100) (60/100))
    (ht7 : In vtn7 (45/100) (55/100)) (hdd : In vdd (175/100) (185/100))
    (hb2 : In vb2 (55/100) (59/100)) (hb3 : In vb3 (96/100) (100/100))
    (hcm : In vcm (95/100) (105/100)) (hout : In vout (55/100) (105/100)) :
    let vP := vcm - vtn1 - v1
    let vF := vb2 + vtp5 + v5
    let vX := vb3 - vtn7 - v7
    v11 ≤ vP ∧ v1 ≤ vF - vP ∧ v3 ≤ vdd - vF ∧ v5 ≤ vF - vout ∧ v7 ≤ vout - vX ∧ v9 ≤ vX := by
  have b1 := vov_box n1 s1 hmun hw1 hi1 (lo := 99/1000) (hi := 135/1000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have b3 := vov_box n3 s3 hmup hw3 hi3 (lo := 0) (hi := 279/1000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have b5 := vov_box n5 s5 hmup hw5 hi5 (lo := 206/1000) (hi := 279/1000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have b7 := vov_box n7 s7 hmun hw7 hi5 (lo := 14/100) (hi := 191/1000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have b9 := vov_box n9 s9 hmun hw9 hi5 (lo := 0) (hi := 213/1000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have b11 := vov_box n11 s11 hmun hw11 hi11 (lo := 0) (hi := 213/1000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  unfold In at *
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

end FC
