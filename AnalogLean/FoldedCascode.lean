import Mathlib
/-
  Folded-cascode OTA (fully differential, 11 transistors): small-signal gain of the linearised
  half-circuit below, solved without approximation, with a bound proved over a box of
  hand-entered small-signal parameters (gm, gmb, gds). No device model at this level.

  Differential half-circuit (tail = AC ground by symmetry, ideal CMFB):
    M1  NMOS input     : gate vin, drain F
    M3  PMOS source    : F → AC ground (gds3)
    M5  PMOS cascode   : source F, drain OUT   (gm5, gmb5, gds5)
    M7  NMOS cascode   : drain OUT, source X   (gm7, gmb7, gds7)
    M9  NMOS sink      : X → AC ground (gds9)
    gL  load conductance at OUT
  Every gm, gmb (body effect) and gds is kept. Units: µS.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace FC

/-- Cascode-node factors (exact). -/
def X (gm5 gmb5 gds5 : ℝ) : ℝ := gm5 + gmb5 + gds5
def Y (gm7 gmb7 gds7 gds9 : ℝ) : ℝ := gm7 + gmb7 + gds7 + gds9

/-- Exact circuit determinant: all 33 terms, unsimplified. -/
def D (gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL : ℝ) : ℝ :=
  gL*gds1*gds7 + gL*gds1*gds9 + gL*gds1*gm7 + gL*gds1*gmb7 + gL*gds3*gds7 + gL*gds3*gds9 + gL*gds3*gm7 + gL*gds3*gmb7 + gL*gds5*gds7 + gL*gds5*gds9 + gL*gds5*gm7 + gL*gds5*gmb7 + gL*gds7*gm5 + gL*gds7*gmb5 + gL*gds9*gm5 + gL*gds9*gmb5 + gL*gm5*gm7 + gL*gm5*gmb7 + gL*gm7*gmb5 + gL*gmb5*gmb7 + gds1*gds5*gds7 + gds1*gds5*gds9 + gds1*gds5*gm7 + gds1*gds5*gmb7 + gds1*gds7*gds9 + gds3*gds5*gds7 + gds3*gds5*gds9 + gds3*gds5*gm7 + gds3*gds5*gmb7 + gds3*gds7*gds9 + gds5*gds7*gds9 + gds7*gds9*gm5 + gds7*gds9*gmb5

/-- **Exact gain.** Any solution (vF, vO, vX) of the three KCL equations satisfies
      vO · D = −gm1 · X · Y · vin
    i.e. A = gm1·X·Y / D exactly. Derived by Lean from the raw device
    equations — no hand analysis, no dropped terms. -/
theorem kcl_gain (gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL vin vF vO vX : ℝ)
    (kF : (gm1 * vin + gds1 * vF) + gds3 * vF + ((gm5 + gmb5) * vF + gds5 * (vF - vO)) = 0)
    (kO : ((gm5 + gmb5) * vF + gds5 * (vF - vO)) = (-(gm7 + gmb7) * vX + gds7 * (vO - vX)) + gL * vO)
    (kX : (-(gm7 + gmb7) * vX + gds7 * (vO - vX)) = gds9 * vX) :
    vO * D gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL
      = -(gm1 * X gm5 gmb5 gds5 * Y gm7 gmb7 gds7 gds9) * vin := by
  unfold D X Y
  grind

end FC

/-- Generated certificate (Handelman, degree 4, 96 terms): exact rational
    coefficients found by LP, re-solved in exact arithmetic. Lean re-checks it. -/
theorem gain_cert (gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL : ℝ)
    (b_gm1 : (1478 : ℝ) ≤ gm1 ∧ gm1 ≤ (1999 : ℝ))
    (b_gm5 : (714 : ℝ) ≤ gm5 ∧ gm5 ≤ (966 : ℝ))
    (b_gm7 : (1045 : ℝ) ≤ gm7 ∧ gm7 ≤ (1414 : ℝ))
    (b_gmb5 : (107 : ℝ) ≤ gmb5 ∧ gmb5 ≤ (242 : ℝ))
    (b_gmb7 : (156 : ℝ) ≤ gmb7 ∧ gmb7 ≤ (354 : ℝ))
    (b_gds1 : (13 : ℝ) ≤ gds1 ∧ gds1 ≤ (20 : ℝ))
    (b_gds3 : (16 : ℝ) ≤ gds3 ∧ gds3 ≤ (25 : ℝ))
    (b_gds5 : (16 : ℝ) ≤ gds5 ∧ gds5 ≤ (25 : ℝ))
    (b_gds7 : (13 : ℝ) ≤ gds7 ∧ gds7 ≤ (20 : ℝ))
    (b_gds9 : (6 : ℝ) ≤ gds9 ∧ gds9 ≤ (10 : ℝ))
    (b_gL : (0 : ℝ) ≤ gL ∧ gL ≤ (1/10 : ℝ))
    : 900 * FC.D gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL ≤ gm1 * FC.X gm5 gmb5 gds5 * FC.Y gm7 gmb7 gds7 gds9 := by
  unfold FC.D FC.X FC.Y
  have hlo_gm1 : 0 ≤ (gm1 - (1478 : ℝ)) := by grind
  have hhi_gm1 : 0 ≤ ((1999 : ℝ) - gm1) := by grind
  have hlo_gm5 : 0 ≤ (gm5 - (714 : ℝ)) := by grind
  have hhi_gm5 : 0 ≤ ((966 : ℝ) - gm5) := by grind
  have hlo_gm7 : 0 ≤ (gm7 - (1045 : ℝ)) := by grind
  have hhi_gm7 : 0 ≤ ((1414 : ℝ) - gm7) := by grind
  have hlo_gmb5 : 0 ≤ (gmb5 - (107 : ℝ)) := by grind
  have hhi_gmb5 : 0 ≤ ((242 : ℝ) - gmb5) := by grind
  have hlo_gmb7 : 0 ≤ (gmb7 - (156 : ℝ)) := by grind
  have hhi_gmb7 : 0 ≤ ((354 : ℝ) - gmb7) := by grind
  have hlo_gds1 : 0 ≤ (gds1 - (13 : ℝ)) := by grind
  have hhi_gds1 : 0 ≤ ((20 : ℝ) - gds1) := by grind
  have hlo_gds3 : 0 ≤ (gds3 - (16 : ℝ)) := by grind
  have hhi_gds3 : 0 ≤ ((25 : ℝ) - gds3) := by grind
  have hlo_gds5 : 0 ≤ (gds5 - (16 : ℝ)) := by grind
  have hhi_gds5 : 0 ≤ ((25 : ℝ) - gds5) := by grind
  have hlo_gds7 : 0 ≤ (gds7 - (13 : ℝ)) := by grind
  have hhi_gds7 : 0 ≤ ((20 : ℝ) - gds7) := by grind
  have hlo_gds9 : 0 ≤ (gds9 - (6 : ℝ)) := by grind
  have hhi_gds9 : 0 ≤ ((10 : ℝ) - gds9) := by grind
  have hlo_gL : 0 ≤ (gL - (0 : ℝ)) := by grind
  have hhi_gL : 0 ≤ ((1/10 : ℝ) - gL) := by grind
  have t0 : 0 ≤ (33746238 : ℝ) := (show (0:ℝ) ≤ (33746238 : ℝ) by grind)
  have t1 : 0 ≤ ((1021140 : ℝ) * (gm1 - (1478 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (1021140 : ℝ) by grind) hlo_gm1)
  have t2 : 0 ≤ ((1528628 : ℝ) * (gm5 - (714 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (1528628 : ℝ) by grind) hlo_gm5)
  have t3 : 0 ≤ ((157698 : ℝ) * (gm7 - (1045 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (157698 : ℝ) by grind) hlo_gm7)
  have t4 : 0 ≤ ((1528628 : ℝ) * (gmb5 - (107 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (1528628 : ℝ) by grind) hlo_gmb5)
  have t5 : 0 ≤ ((157698 : ℝ) * (gmb7 - (156 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (157698 : ℝ) by grind) hlo_gmb7)
  have t6 : 0 ≤ ((17991000 : ℝ) * ((20 : ℝ) - gds1)) := (mul_nonneg (show (0:ℝ) ≤ (17991000 : ℝ) by grind) hhi_gds1)
  have t7 : 0 ≤ ((17886600 : ℝ) * ((25 : ℝ) - gds3)) := (mul_nonneg (show (0:ℝ) ≤ (17886600 : ℝ) by grind) hhi_gds3)
  have t8 : 0 ≤ ((48158468 : ℝ) * ((25 : ℝ) - gds5)) := (mul_nonneg (show (0:ℝ) ≤ (48158468 : ℝ) by grind) hhi_gds5)
  have t9 : 0 ≤ ((7143894 : ℝ) * ((20 : ℝ) - gds7)) := (mul_nonneg (show (0:ℝ) ≤ (7143894 : ℝ) by grind) hhi_gds7)
  have t10 : 0 ≤ ((9869823 : ℝ) * ((10 : ℝ) - gds9)) := (mul_nonneg (show (0:ℝ) ≤ (9869823 : ℝ) by grind) hhi_gds9)
  have t11 : 0 ≤ ((954043200 : ℝ) * ((1/10 : ℝ) - gL)) := (mul_nonneg (show (0:ℝ) ≤ (954043200 : ℝ) by grind) hhi_gL)
  have t12 : 0 ≤ (((1224 : ℝ) * (gm1 - (1478 : ℝ))) * (gm5 - (714 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1224 : ℝ) by grind) hlo_gm1) hlo_gm5)
  have t13 : 0 ≤ (((846 : ℝ) * (gm1 - (1478 : ℝ))) * (gm7 - (1045 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (846 : ℝ) by grind) hlo_gm1) hlo_gm7)
  have t14 : 0 ≤ (((1227 : ℝ) * (gm1 - (1478 : ℝ))) * (gmb5 - (107 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1227 : ℝ) by grind) hlo_gm1) hlo_gmb5)
  have t15 : 0 ≤ (((846 : ℝ) * (gm1 - (1478 : ℝ))) * (gmb7 - (156 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (846 : ℝ) by grind) hlo_gm1) hlo_gmb7)
  have t16 : 0 ≤ (((1224 : ℝ) * (gm1 - (1478 : ℝ))) * (gds5 - (16 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1224 : ℝ) by grind) hlo_gm1) hlo_gds5)
  have t17 : 0 ≤ (((837 : ℝ) * (gm1 - (1478 : ℝ))) * (gds7 - (13 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (837 : ℝ) by grind) hlo_gm1) hlo_gds7)
  have t18 : 0 ≤ (((837 : ℝ) * (gm1 - (1478 : ℝ))) * (gds9 - (6 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (837 : ℝ) by grind) hlo_gm1) hlo_gds9)
  have t19 : 0 ≤ (((1388 : ℝ) * (gm5 - (714 : ℝ))) * (gm7 - (1045 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1388 : ℝ) by grind) hlo_gm5) hlo_gm7)
  have t20 : 0 ≤ (((1388 : ℝ) * (gm5 - (714 : ℝ))) * (gmb7 - (156 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1388 : ℝ) by grind) hlo_gm5) hlo_gmb7)
  have t21 : 0 ≤ (((7612 : ℝ) * (gm5 - (714 : ℝ))) * ((20 : ℝ) - gds7)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (7612 : ℝ) by grind) hlo_gm5) hhi_gds7)
  have t22 : 0 ≤ (((9701 : ℝ) * (gm5 - (714 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (9701 : ℝ) by grind) hlo_gm5) hhi_gds9)
  have t23 : 0 ≤ (((1101600 : ℝ) * (gm5 - (714 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1101600 : ℝ) by grind) hlo_gm5) hhi_gL)
  have t24 : 0 ≤ (((1388 : ℝ) * (gm7 - (1045 : ℝ))) * (gmb5 - (107 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1388 : ℝ) by grind) hlo_gm7) hlo_gmb5)
  have t25 : 0 ≤ (((22500 : ℝ) * (gm7 - (1045 : ℝ))) * ((20 : ℝ) - gds1)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (22500 : ℝ) by grind) hlo_gm7) hhi_gds1)
  have t26 : 0 ≤ (((14400 : ℝ) * (gm7 - (1045 : ℝ))) * ((25 : ℝ) - gds3)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (14400 : ℝ) by grind) hlo_gm7) hhi_gds3)
  have t27 : 0 ≤ (((32201 : ℝ) * (gm7 - (1045 : ℝ))) * ((25 : ℝ) - gds5)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (32201 : ℝ) by grind) hlo_gm7) hhi_gds5)
  have t28 : 0 ≤ (((801900 : ℝ) * (gm7 - (1045 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (801900 : ℝ) by grind) hlo_gm7) hhi_gL)
  have t29 : 0 ≤ (((1388 : ℝ) * (gmb5 - (107 : ℝ))) * (gmb7 - (156 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1388 : ℝ) by grind) hlo_gmb5) hlo_gmb7)
  have t30 : 0 ≤ (((7091 : ℝ) * (gmb5 - (107 : ℝ))) * ((20 : ℝ) - gds7)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (7091 : ℝ) by grind) hlo_gmb5) hhi_gds7)
  have t31 : 0 ≤ (((10312 : ℝ) * (gmb5 - (107 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (10312 : ℝ) by grind) hlo_gmb5) hhi_gds9)
  have t32 : 0 ≤ (((1098000 : ℝ) * (gmb5 - (107 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1098000 : ℝ) by grind) hlo_gmb5) hhi_gL)
  have t33 : 0 ≤ (((22500 : ℝ) * (gmb7 - (156 : ℝ))) * ((20 : ℝ) - gds1)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (22500 : ℝ) by grind) hlo_gmb7) hhi_gds1)
  have t34 : 0 ≤ (((14400 : ℝ) * (gmb7 - (156 : ℝ))) * ((25 : ℝ) - gds3)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (14400 : ℝ) by grind) hlo_gmb7) hhi_gds3)
  have t35 : 0 ≤ (((32201 : ℝ) * (gmb7 - (156 : ℝ))) * ((25 : ℝ) - gds5)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (32201 : ℝ) by grind) hlo_gmb7) hhi_gds5)
  have t36 : 0 ≤ (((801900 : ℝ) * (gmb7 - (156 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (801900 : ℝ) by grind) hlo_gmb7) hhi_gL)
  have t37 : 0 ≤ (((19800 : ℝ) * (gds1 - (13 : ℝ))) * ((20 : ℝ) - gds7)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (19800 : ℝ) by grind) hlo_gds1) hhi_gds7)
  have t38 : 0 ≤ (((26100 : ℝ) * (gds1 - (13 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (26100 : ℝ) by grind) hlo_gds1) hhi_gds9)
  have t39 : 0 ≤ (((1098000 : ℝ) * (gds1 - (13 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1098000 : ℝ) by grind) hlo_gds1) hhi_gL)
  have t40 : 0 ≤ (((1107900 : ℝ) * ((20 : ℝ) - gds1)) * (gds5 - (16 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1107900 : ℝ) by grind) hhi_gds1) hlo_gds5)
  have t41 : 0 ≤ (((19800 : ℝ) * (gds3 - (16 : ℝ))) * ((20 : ℝ) - gds7)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (19800 : ℝ) by grind) hlo_gds3) hhi_gds7)
  have t42 : 0 ≤ (((1098000 : ℝ) * (gds3 - (16 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1098000 : ℝ) by grind) hlo_gds3) hhi_gL)
  have t43 : 0 ≤ (((1107900 : ℝ) * ((25 : ℝ) - gds3)) * (gds5 - (16 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1107900 : ℝ) by grind) hhi_gds3) hlo_gds5)
  have t44 : 0 ≤ (((26100 : ℝ) * ((25 : ℝ) - gds3)) * (gds9 - (6 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (26100 : ℝ) by grind) hhi_gds3) hlo_gds9)
  have t45 : 0 ≤ (((30112 : ℝ) * (gds5 - (16 : ℝ))) * ((20 : ℝ) - gds7)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (30112 : ℝ) by grind) hlo_gds5) hhi_gds7)
  have t46 : 0 ≤ (((1101600 : ℝ) * (gds5 - (16 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1101600 : ℝ) by grind) hlo_gds5) hhi_gL)
  have t47 : 0 ≤ (((35801 : ℝ) * ((25 : ℝ) - gds5)) * (gds9 - (6 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (35801 : ℝ) by grind) hhi_gds5) hlo_gds9)
  have t48 : 0 ≤ (((801900 : ℝ) * (gds7 - (13 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (801900 : ℝ) by grind) hlo_gds7) hhi_gds9)
  have t49 : 0 ≤ (((793800 : ℝ) * (gds7 - (13 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (793800 : ℝ) by grind) hlo_gds7) hhi_gL)
  have t50 : 0 ≤ (((793800 : ℝ) * ((10 : ℝ) - gds9)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (793800 : ℝ) by grind) hhi_gds9) hlo_gL)
  have t51 : 0 ≤ ((((1 : ℝ) * (gm1 - (1478 : ℝ))) * (gm5 - (714 : ℝ))) * (gm7 - (1045 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_gm1) hlo_gm5) hlo_gm7)
  have t52 : 0 ≤ ((((1 : ℝ) * (gm1 - (1478 : ℝ))) * (gm5 - (714 : ℝ))) * (gmb7 - (156 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_gm1) hlo_gm5) hlo_gmb7)
  have t53 : 0 ≤ ((((1 : ℝ) * (gm1 - (1478 : ℝ))) * (gm5 - (714 : ℝ))) * (gds7 - (13 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_gm1) hlo_gm5) hlo_gds7)
  have t54 : 0 ≤ ((((1 : ℝ) * (gm1 - (1478 : ℝ))) * (gm7 - (1045 : ℝ))) * (gmb5 - (107 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_gm1) hlo_gm7) hlo_gmb5)
  have t55 : 0 ≤ ((((1 : ℝ) * (gm1 - (1478 : ℝ))) * (gmb5 - (107 : ℝ))) * (gmb7 - (156 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_gm1) hlo_gmb5) hlo_gmb7)
  have t56 : 0 ≤ ((((1 : ℝ) * (gm1 - (1478 : ℝ))) * (gmb5 - (107 : ℝ))) * (gds9 - (6 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_gm1) hlo_gmb5) hlo_gds9)
  have t57 : 0 ≤ ((((1 : ℝ) * (gm1 - (1478 : ℝ))) * (gds5 - (16 : ℝ))) * (gds7 - (13 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_gm1) hlo_gds5) hlo_gds7)
  have t58 : 0 ≤ ((((1 : ℝ) * ((1999 : ℝ) - gm1)) * (gm5 - (714 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_gm1) hlo_gm5) hhi_gds9)
  have t59 : 0 ≤ ((((1 : ℝ) * ((1999 : ℝ) - gm1)) * (gm7 - (1045 : ℝ))) * ((25 : ℝ) - gds5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_gm1) hlo_gm7) hhi_gds5)
  have t60 : 0 ≤ ((((1 : ℝ) * ((1999 : ℝ) - gm1)) * (gmb5 - (107 : ℝ))) * ((20 : ℝ) - gds7)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_gm1) hlo_gmb5) hhi_gds7)
  have t61 : 0 ≤ ((((1 : ℝ) * ((1999 : ℝ) - gm1)) * (gmb7 - (156 : ℝ))) * ((25 : ℝ) - gds5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_gm1) hlo_gmb7) hhi_gds5)
  have t62 : 0 ≤ ((((1 : ℝ) * ((1999 : ℝ) - gm1)) * (gds5 - (16 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_gm1) hlo_gds5) hhi_gds9)
  have t63 : 0 ≤ ((((900 : ℝ) * (gm5 - (714 : ℝ))) * (gm7 - (1045 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm5) hlo_gm7) hhi_gL)
  have t64 : 0 ≤ ((((900 : ℝ) * (gm5 - (714 : ℝ))) * (gmb7 - (156 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm5) hlo_gmb7) hhi_gL)
  have t65 : 0 ≤ ((((900 : ℝ) * (gm5 - (714 : ℝ))) * (gds7 - (13 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm5) hlo_gds7) hhi_gds9)
  have t66 : 0 ≤ ((((900 : ℝ) * (gm5 - (714 : ℝ))) * (gds7 - (13 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm5) hlo_gds7) hhi_gL)
  have t67 : 0 ≤ ((((900 : ℝ) * (gm5 - (714 : ℝ))) * ((10 : ℝ) - gds9)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm5) hhi_gds9) hlo_gL)
  have t68 : 0 ≤ ((((900 : ℝ) * (gm7 - (1045 : ℝ))) * (gmb5 - (107 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm7) hlo_gmb5) hhi_gL)
  have t69 : 0 ≤ ((((900 : ℝ) * (gm7 - (1045 : ℝ))) * (gds1 - (13 : ℝ))) * ((25 : ℝ) - gds5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm7) hlo_gds1) hhi_gds5)
  have t70 : 0 ≤ ((((900 : ℝ) * (gm7 - (1045 : ℝ))) * ((20 : ℝ) - gds1)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm7) hhi_gds1) hlo_gL)
  have t71 : 0 ≤ ((((900 : ℝ) * (gm7 - (1045 : ℝ))) * ((25 : ℝ) - gds3)) * (gds5 - (16 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm7) hhi_gds3) hlo_gds5)
  have t72 : 0 ≤ ((((900 : ℝ) * (gm7 - (1045 : ℝ))) * ((25 : ℝ) - gds3)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm7) hhi_gds3) hlo_gL)
  have t73 : 0 ≤ ((((900 : ℝ) * (gm7 - (1045 : ℝ))) * ((25 : ℝ) - gds5)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gm7) hhi_gds5) hlo_gL)
  have t74 : 0 ≤ ((((900 : ℝ) * (gmb5 - (107 : ℝ))) * (gmb7 - (156 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb5) hlo_gmb7) hhi_gL)
  have t75 : 0 ≤ ((((900 : ℝ) * (gmb5 - (107 : ℝ))) * (gds7 - (13 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb5) hlo_gds7) hhi_gds9)
  have t76 : 0 ≤ ((((900 : ℝ) * (gmb5 - (107 : ℝ))) * (gds7 - (13 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb5) hlo_gds7) hhi_gL)
  have t77 : 0 ≤ ((((900 : ℝ) * (gmb5 - (107 : ℝ))) * (gds9 - (6 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb5) hlo_gds9) hhi_gL)
  have t78 : 0 ≤ ((((900 : ℝ) * (gmb7 - (156 : ℝ))) * (gds1 - (13 : ℝ))) * ((25 : ℝ) - gds5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb7) hlo_gds1) hhi_gds5)
  have t79 : 0 ≤ ((((900 : ℝ) * (gmb7 - (156 : ℝ))) * ((20 : ℝ) - gds1)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb7) hhi_gds1) hlo_gL)
  have t80 : 0 ≤ ((((900 : ℝ) * (gmb7 - (156 : ℝ))) * ((25 : ℝ) - gds3)) * (gds5 - (16 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb7) hhi_gds3) hlo_gds5)
  have t81 : 0 ≤ ((((900 : ℝ) * (gmb7 - (156 : ℝ))) * ((25 : ℝ) - gds3)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb7) hhi_gds3) hlo_gL)
  have t82 : 0 ≤ ((((900 : ℝ) * (gmb7 - (156 : ℝ))) * ((25 : ℝ) - gds5)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gmb7) hhi_gds5) hlo_gL)
  have t83 : 0 ≤ ((((900 : ℝ) * (gds1 - (13 : ℝ))) * (gds5 - (16 : ℝ))) * ((20 : ℝ) - gds7)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gds1) hlo_gds5) hhi_gds7)
  have t84 : 0 ≤ ((((900 : ℝ) * (gds1 - (13 : ℝ))) * (gds5 - (16 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gds1) hlo_gds5) hhi_gds9)
  have t85 : 0 ≤ ((((900 : ℝ) * ((20 : ℝ) - gds1)) * (gds7 - (13 : ℝ))) * (gds9 - (6 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hhi_gds1) hlo_gds7) hlo_gds9)
  have t86 : 0 ≤ ((((900 : ℝ) * ((20 : ℝ) - gds1)) * (gds7 - (13 : ℝ))) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hhi_gds1) hlo_gds7) hlo_gL)
  have t87 : 0 ≤ ((((900 : ℝ) * ((20 : ℝ) - gds1)) * (gds9 - (6 : ℝ))) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hhi_gds1) hlo_gds9) hlo_gL)
  have t88 : 0 ≤ ((((900 : ℝ) * (gds3 - (16 : ℝ))) * (gds5 - (16 : ℝ))) * ((20 : ℝ) - gds7)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gds3) hlo_gds5) hhi_gds7)
  have t89 : 0 ≤ ((((900 : ℝ) * (gds3 - (16 : ℝ))) * (gds5 - (16 : ℝ))) * ((10 : ℝ) - gds9)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gds3) hlo_gds5) hhi_gds9)
  have t90 : 0 ≤ ((((900 : ℝ) * ((25 : ℝ) - gds3)) * (gds7 - (13 : ℝ))) * (gds9 - (6 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hhi_gds3) hlo_gds7) hlo_gds9)
  have t91 : 0 ≤ ((((900 : ℝ) * ((25 : ℝ) - gds3)) * (gds7 - (13 : ℝ))) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hhi_gds3) hlo_gds7) hlo_gL)
  have t92 : 0 ≤ ((((900 : ℝ) * ((25 : ℝ) - gds3)) * (gds9 - (6 : ℝ))) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hhi_gds3) hlo_gds9) hlo_gL)
  have t93 : 0 ≤ ((((900 : ℝ) * (gds5 - (16 : ℝ))) * (gds7 - (13 : ℝ))) * ((1/10 : ℝ) - gL)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gds5) hlo_gds7) hhi_gL)
  have t94 : 0 ≤ ((((900 : ℝ) * (gds5 - (16 : ℝ))) * ((10 : ℝ) - gds9)) * (gL - (0 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hlo_gds5) hhi_gds9) hlo_gL)
  have t95 : 0 ≤ ((((900 : ℝ) * ((25 : ℝ) - gds5)) * (gds7 - (13 : ℝ))) * (gds9 - (6 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (900 : ℝ) by grind) hhi_gds5) hlo_gds7) hlo_gds9)
  linear_combination t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 + t11 + t12 + t13 + t14 + t15 + t16 + t17 + t18 + t19 + t20 + t21 + t22 + t23 + t24 + t25 + t26 + t27 + t28 + t29 + t30 + t31 + t32 + t33 + t34 + t35 + t36 + t37 + t38 + t39 + t40 + t41 + t42 + t43 + t44 + t45 + t46 + t47 + t48 + t49 + t50 + t51 + t52 + t53 + t54 + t55 + t56 + t57 + t58 + t59 + t60 + t61 + t62 + t63 + t64 + t65 + t66 + t67 + t68 + t69 + t70 + t71 + t72 + t73 + t74 + t75 + t76 + t77 + t78 + t79 + t80 + t81 + t82 + t83 + t84 + t85 + t86 + t87 + t88 + t89 + t90 + t91 + t92 + t93 + t94 + t95
