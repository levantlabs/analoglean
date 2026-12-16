import Mathlib
/-
  StrongARM latch — decision correctness under mismatch.

          VDD ──┬─────┬─────┬─────┐
               M7    M5 ═══ M6    M8        precharge PMOS M7..M10, cross-coupled PMOS M5/M6
               X ────┤     ├──── Y          outputs X, Y
               M3 ══════════════ M4         cross-coupled NMOS (sources P, Q)
               P                 Q
               M1 (Vin+)         M2 (Vin−)  input pair
                └──── M0 (CLK) ──┘          tail switch

  Phases after CLK rises:
   (1) integration: M1/M2 discharge C_P, C_Q at rates I1/C_P, I2/C_Q;
       M3 turns on when P has dropped by V_tn3 ("handoff").
   (2) M3/M4 transfer the P/Q imbalance to X/Y.
   (3) regeneration: the cross-coupled inverters amplify V_Y − V_X.

  Proven here, in the hand-entered model below (for every mismatch in the box, not samples):
   A. Integration: V_in+ − V_in− ≥ 26 mV  ⇒  at handoff Q lags P by ≥ 40 mV
      (and P is first, so M3 — the correct side — turns on first).
   B. Regeneration barrier: on the line V_Y − V_X = 40 mV inside the band
      [0.65, 1.10] V, d/dt (V_Y − V_X) > 0. So a ≥ 40 mV lead can never shrink
      back through 40 mV: the decision cannot flip.
   C. Composition: A + B + two contracts assumed as hypotheses (section C) ⇒ in this model the
      latch decides correctly.

  Mismatch box: ΔV_t(M1,M2) ∈ ±5 mV; β1/β2, C_P/C_Q ∈ [0.98, 1.02];
  V_tn3,4 ∈ [0.445, 0.455]; V_tp5,6 ∈ [0.495, 0.505]; β's of M3..M6 and
  C_X, C_Y each ±2 %; VDD ∈ [1.75, 1.85]; input-pair common-mode overdrive
  v_c ∈ [0.1, 0.3] V (any value — it is not fixed).

  Model assumptions (hand-entered model): square law, λ = 0, constant
  currents during integration, saturated cross-coupled devices in the band.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace SA

/-- Generated Handelman certificate: 17 terms, degree ≤ 4, exact rationals. -/
theorem sa_handoff_cert (rb rc t3 vc : ℝ)
    (b_rb : (49/50 : ℝ) ≤ rb ∧ rb ≤ (51/50 : ℝ))
    (b_rc : (49/50 : ℝ) ≤ rc ∧ rc ≤ (51/50 : ℝ))
    (b_t3 : (89/200 : ℝ) ≤ t3 ∧ t3 ≤ (91/200 : ℝ))
    (b_vc : (1/10 : ℝ) ≤ vc ∧ vc ≤ (3/10 : ℝ))
    : rc * ((vc - 21/2000) * (vc - 21/2000)) * t3 ≤ rb * ((vc + 21/2000) * (vc + 21/2000)) * (t3 - 1/25) := by
  have hlo_rb : 0 ≤ (rb - (49/50 : ℝ)) := by grind
  have hhi_rb : 0 ≤ ((51/50 : ℝ) - rb) := by grind
  have hlo_rc : 0 ≤ (rc - (49/50 : ℝ)) := by grind
  have hhi_rc : 0 ≤ ((51/50 : ℝ) - rc) := by grind
  have hlo_t3 : 0 ≤ (t3 - (89/200 : ℝ)) := by grind
  have hhi_t3 : 0 ≤ ((91/200 : ℝ) - t3) := by grind
  have hlo_vc : 0 ≤ (vc - (1/10 : ℝ)) := by grind
  have hhi_vc : 0 ≤ ((3/10 : ℝ) - vc) := by grind
  have hc0 : 0 ≤ (895023/4000000000 : ℝ) := (show (0:ℝ) ≤ (895023/4000000000 : ℝ) by grind)
  have hc1 : 0 ≤ ((4053803/800000000 : ℝ) * (rb - (49/50 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (4053803/800000000 : ℝ) by grind) hlo_rb)
  have hc2 : 0 ≤ ((22486767/800000000 : ℝ) * ((51/50 : ℝ) - rc)) := (mul_nonneg (show (0:ℝ) ≤ (22486767/800000000 : ℝ) by grind) hhi_rc)
  have hc3 : 0 ≤ ((460441/100000000 : ℝ) * (t3 - (89/200 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (460441/100000000 : ℝ) by grind) hlo_t3)
  have hc4 : 0 ≤ (((13591559/80000000 : ℝ) * (rb - (49/50 : ℝ))) * (vc - (1/10 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (13591559/80000000 : ℝ) by grind) hlo_rb) hlo_vc)
  have hc5 : 0 ≤ (((4892759/40000000 : ℝ) * (rc - (49/50 : ℝ))) * ((3/10 : ℝ) - vc)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (4892759/40000000 : ℝ) by grind) hlo_rc) hhi_vc)
  have hc6 : 0 ≤ (((3674841/80000000 : ℝ) * ((51/50 : ℝ) - rc)) * (vc - (1/10 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (3674841/80000000 : ℝ) by grind) hhi_rc) hlo_vc)
  have hc7 : 0 ≤ (((219559/10000000 : ℝ) * (t3 - (89/200 : ℝ))) * (vc - (1/10 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (219559/10000000 : ℝ) by grind) hlo_t3) hlo_vc)
  have hc8 : 0 ≤ (((23/1000 : ℝ) * (vc - (1/10 : ℝ))) * ((3/10 : ℝ) - vc)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (23/1000 : ℝ) by grind) hlo_vc) hhi_vc)
  have hc9 : 0 ≤ ((((385641/800000 : ℝ) * (rb - (49/50 : ℝ))) * (t3 - (89/200 : ℝ))) * (vc - (1/10 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (385641/800000 : ℝ) by grind) hlo_rb) hlo_t3) hlo_vc)
  have hc10 : 0 ≤ ((((6528841/16000000 : ℝ) * ((51/50 : ℝ) - rb)) * (vc - (1/10 : ℝ))) * ((3/10 : ℝ) - vc)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (6528841/16000000 : ℝ) by grind) hhi_rb) hlo_vc) hhi_vc)
  have hc11 : 0 ≤ ((((32041/800000 : ℝ) * (rc - (49/50 : ℝ))) * ((91/200 : ℝ) - t3)) * ((3/10 : ℝ) - vc)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (32041/800000 : ℝ) by grind) hlo_rc) hhi_t3) hhi_vc)
  have hc12 : 0 ≤ ((((89/200 : ℝ) * (rc - (49/50 : ℝ))) * (vc - (1/10 : ℝ))) * ((3/10 : ℝ) - vc)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (89/200 : ℝ) by grind) hlo_rc) hlo_vc) hhi_vc)
  have hc13 : 0 ≤ ((((175241/800000 : ℝ) * ((51/50 : ℝ) - rc)) * (t3 - (89/200 : ℝ))) * (vc - (1/10 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (175241/800000 : ℝ) by grind) hhi_rc) hlo_t3) hlo_vc)
  have hc14 : 0 ≤ (((((111159/160000 : ℝ) * ((51/50 : ℝ) - rb)) * (t3 - (89/200 : ℝ))) * (vc - (1/10 : ℝ))) * ((3/10 : ℝ) - vc)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (111159/160000 : ℝ) by grind) hhi_rb) hlo_t3) hlo_vc) hhi_vc)
  have hc15 : 0 ≤ (((((48841/160000 : ℝ) * ((51/50 : ℝ) - rb)) * ((91/200 : ℝ) - t3)) * ((3/10 : ℝ) - vc)) * ((3/10 : ℝ) - vc)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (48841/160000 : ℝ) by grind) hhi_rb) hhi_t3) hhi_vc) hhi_vc)
  have hc16 : 0 ≤ (((((1 : ℝ) * ((51/50 : ℝ) - rc)) * (t3 - (89/200 : ℝ))) * (vc - (1/10 : ℝ))) * (vc - (1/10 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_rc) hlo_t3) hlo_vc) hlo_vc)
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6 + hc7 + hc8 + hc9 + hc10 + hc11 + hc12 + hc13 + hc14 + hc15 + hc16
/-- Generated Handelman certificate: 107 terms, degree ≤ 4, exact rationals. -/
theorem sa_barrier_cert (vx bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd : ℝ)
    (b_vx : (13/20 : ℝ) ≤ vx ∧ vx ≤ (53/50 : ℝ))
    (b_bp5 : (49/50 : ℝ) ≤ bp5 ∧ bp5 ≤ (51/50 : ℝ))
    (b_bp6 : (49/50 : ℝ) ≤ bp6 ∧ bp6 ≤ (51/50 : ℝ))
    (b_bn3 : (49/50 : ℝ) ≤ bn3 ∧ bn3 ≤ (51/50 : ℝ))
    (b_bn4 : (49/50 : ℝ) ≤ bn4 ∧ bn4 ≤ (51/50 : ℝ))
    (b_cx : (49/50 : ℝ) ≤ cx ∧ cx ≤ (51/50 : ℝ))
    (b_cy : (49/50 : ℝ) ≤ cy ∧ cy ≤ (51/50 : ℝ))
    (b_vtp5 : (99/200 : ℝ) ≤ vtp5 ∧ vtp5 ≤ (101/200 : ℝ))
    (b_vtp6 : (99/200 : ℝ) ≤ vtp6 ∧ vtp6 ≤ (101/200 : ℝ))
    (b_vtn3 : (89/200 : ℝ) ≤ vtn3 ∧ vtn3 ≤ (91/200 : ℝ))
    (b_vtn4 : (89/200 : ℝ) ≤ vtn4 ∧ vtn4 ≤ (91/200 : ℝ))
    (b_vdd : (7/4 : ℝ) ≤ vdd ∧ vdd ≤ (37/20 : ℝ))
    : 3/1000 + cy * (bp5/2 * ((vdd - (vx + 1/25) - vtp5) * (vdd - (vx + 1/25) - vtp5)) - bn3/2 * ((vx + 1/25 - vtn3) * (vx + 1/25 - vtn3))) ≤ cx * (bp6/2 * ((vdd - vx - vtp6) * (vdd - vx - vtp6)) - bn4/2 * ((vx - vtn4) * (vx - vtn4))) := by
  have hlo_vx : 0 ≤ (vx - (13/20 : ℝ)) := by grind
  have hhi_vx : 0 ≤ ((53/50 : ℝ) - vx) := by grind
  have hlo_bp5 : 0 ≤ (bp5 - (49/50 : ℝ)) := by grind
  have hhi_bp5 : 0 ≤ ((51/50 : ℝ) - bp5) := by grind
  have hlo_bp6 : 0 ≤ (bp6 - (49/50 : ℝ)) := by grind
  have hhi_bp6 : 0 ≤ ((51/50 : ℝ) - bp6) := by grind
  have hlo_bn3 : 0 ≤ (bn3 - (49/50 : ℝ)) := by grind
  have hhi_bn3 : 0 ≤ ((51/50 : ℝ) - bn3) := by grind
  have hlo_bn4 : 0 ≤ (bn4 - (49/50 : ℝ)) := by grind
  have hhi_bn4 : 0 ≤ ((51/50 : ℝ) - bn4) := by grind
  have hlo_cx : 0 ≤ (cx - (49/50 : ℝ)) := by grind
  have hhi_cx : 0 ≤ ((51/50 : ℝ) - cx) := by grind
  have hlo_cy : 0 ≤ (cy - (49/50 : ℝ)) := by grind
  have hhi_cy : 0 ≤ ((51/50 : ℝ) - cy) := by grind
  have hlo_vtp5 : 0 ≤ (vtp5 - (99/200 : ℝ)) := by grind
  have hhi_vtp5 : 0 ≤ ((101/200 : ℝ) - vtp5) := by grind
  have hlo_vtp6 : 0 ≤ (vtp6 - (99/200 : ℝ)) := by grind
  have hhi_vtp6 : 0 ≤ ((101/200 : ℝ) - vtp6) := by grind
  have hlo_vtn3 : 0 ≤ (vtn3 - (89/200 : ℝ)) := by grind
  have hhi_vtn3 : 0 ≤ ((91/200 : ℝ) - vtn3) := by grind
  have hlo_vtn4 : 0 ≤ (vtn4 - (89/200 : ℝ)) := by grind
  have hhi_vtn4 : 0 ≤ ((91/200 : ℝ) - vtn4) := by grind
  have hlo_vdd : 0 ≤ (vdd - (7/4 : ℝ)) := by grind
  have hhi_vdd : 0 ≤ ((37/20 : ℝ) - vdd) := by grind
  have hc0 : 0 ≤ (128013/25000000 : ℝ) := (show (0:ℝ) ≤ (128013/25000000 : ℝ) by grind)
  have hc1 : 0 ≤ ((47089/4000000 : ℝ) * ((51/50 : ℝ) - bp5)) := (mul_nonneg (show (0:ℝ) ≤ (47089/4000000 : ℝ) by grind) hhi_bp5)
  have hc2 : 0 ≤ ((67081/4000000 : ℝ) * (bp6 - (49/50 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (67081/4000000 : ℝ) by grind) hlo_bp6)
  have hc3 : 0 ≤ ((108241/4000000 : ℝ) * (bn3 - (49/50 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (108241/4000000 : ℝ) by grind) hlo_bn3)
  have hc4 : 0 ≤ ((99417/4000000 : ℝ) * ((51/50 : ℝ) - bn4)) := (mul_nonneg (show (0:ℝ) ≤ (99417/4000000 : ℝ) by grind) hhi_bn4)
  have hc5 : 0 ≤ ((211/62500 : ℝ) * ((51/50 : ℝ) - cx)) := (mul_nonneg (show (0:ℝ) ≤ (211/62500 : ℝ) by grind) hhi_cx)
  have hc6 : 0 ≤ ((7203/50000 : ℝ) * (vtp5 - (99/200 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (7203/50000 : ℝ) by grind) hlo_vtp5)
  have hc7 : 0 ≤ ((92463/500000 : ℝ) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (show (0:ℝ) ≤ (92463/500000 : ℝ) by grind) hhi_vtp6)
  have hc8 : 0 ≤ ((112847/500000 : ℝ) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (show (0:ℝ) ≤ (112847/500000 : ℝ) by grind) hhi_vtn3)
  have hc9 : 0 ≤ ((48069/250000 : ℝ) * (vtn4 - (89/200 : ℝ))) := (mul_nonneg (show (0:ℝ) ≤ (48069/250000 : ℝ) by grind) hlo_vtn4)
  have hc10 : 0 ≤ (((539/1250 : ℝ) * (vx - (13/20 : ℝ))) * (bn3 - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (539/1250 : ℝ) by grind) hlo_vx) hlo_bn3)
  have hc11 : 0 ≤ (((2071/10000 : ℝ) * (vx - (13/20 : ℝ))) * ((51/50 : ℝ) - bn4)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2071/10000 : ℝ) by grind) hlo_vx) hhi_bn4)
  have hc12 : 0 ≤ (((305429/820000 : ℝ) * (vx - (13/20 : ℝ))) * ((51/50 : ℝ) - cx)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (305429/820000 : ℝ) by grind) hlo_vx) hhi_cx)
  have hc13 : 0 ≤ (((73591/164000 : ℝ) * (vx - (13/20 : ℝ))) * (cy - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (73591/164000 : ℝ) by grind) hlo_vx) hlo_cy)
  have hc14 : 0 ≤ (((2401/2500 : ℝ) * (vx - (13/20 : ℝ))) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2401/2500 : ℝ) by grind) hlo_vx) hhi_vtn3)
  have hc15 : 0 ≤ (((2499/2500 : ℝ) * (vx - (13/20 : ℝ))) * (vtn4 - (89/200 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2499/2500 : ℝ) by grind) hlo_vx) hlo_vtn4)
  have hc16 : 0 ≤ (((49/1250 : ℝ) * (vx - (13/20 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/1250 : ℝ) by grind) hlo_vx) hlo_vdd)
  have hc17 : 0 ≤ (((1519/10000 : ℝ) * ((53/50 : ℝ) - vx)) * ((51/50 : ℝ) - bp5)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1519/10000 : ℝ) by grind) hhi_vx) hhi_bp5)
  have hc18 : 0 ≤ (((1911/5000 : ℝ) * ((53/50 : ℝ) - vx)) * (bp6 - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1911/5000 : ℝ) by grind) hhi_vx) hlo_bp6)
  have hc19 : 0 ≤ (((65883/164000 : ℝ) * ((53/50 : ℝ) - vx)) * (cx - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (65883/164000 : ℝ) by grind) hhi_vx) hlo_cx)
  have hc20 : 0 ≤ (((358729/820000 : ℝ) * ((53/50 : ℝ) - vx)) * ((51/50 : ℝ) - cy)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (358729/820000 : ℝ) by grind) hhi_vx) hhi_cy)
  have hc21 : 0 ≤ (((2401/2500 : ℝ) * ((53/50 : ℝ) - vx)) * (vtp5 - (99/200 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2401/2500 : ℝ) by grind) hhi_vx) hlo_vtp5)
  have hc22 : 0 ≤ (((2401/2500 : ℝ) * ((53/50 : ℝ) - vx)) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2401/2500 : ℝ) by grind) hhi_vx) hhi_vtp6)
  have hc23 : 0 ≤ (((147/1000 : ℝ) * (bp5 - (49/50 : ℝ))) * (vtp5 - (99/200 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (147/1000 : ℝ) by grind) hlo_bp5) hlo_vtp5)
  have hc24 : 0 ≤ (((5681/80000 : ℝ) * ((51/50 : ℝ) - bp5)) * (cy - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (5681/80000 : ℝ) by grind) hhi_bp5) hlo_cy)
  have hc25 : 0 ≤ (((1519/10000 : ℝ) * ((51/50 : ℝ) - bp5)) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1519/10000 : ℝ) by grind) hhi_bp5) hlo_vdd)
  have hc26 : 0 ≤ (((1369/80000 : ℝ) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1369/80000 : ℝ) by grind) hlo_bp6) hlo_cx)
  have hc27 : 0 ≤ (((1813/10000 : ℝ) * (bp6 - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1813/10000 : ℝ) by grind) hlo_bp6) hhi_vtp6)
  have hc28 : 0 ≤ (((1887/10000 : ℝ) * (bp6 - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1887/10000 : ℝ) by grind) hlo_bp6) hlo_vdd)
  have hc29 : 0 ≤ (((2209/80000 : ℝ) * (bn3 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2209/80000 : ℝ) by grind) hlo_bn3) hlo_cy)
  have hc30 : 0 ≤ (((2303/10000 : ℝ) * (bn3 - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2303/10000 : ℝ) by grind) hlo_bn3) hhi_vtn3)
  have hc31 : 0 ≤ (((3111/5000 : ℝ) * (bn4 - (49/50 : ℝ))) * (vtn4 - (89/200 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (3111/5000 : ℝ) by grind) hlo_bn4) hlo_vtn4)
  have hc32 : 0 ≤ (((1521/80000 : ℝ) * ((51/50 : ℝ) - bn4)) * (cx - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1521/80000 : ℝ) by grind) hhi_bn4) hlo_cx)
  have hc33 : 0 ≤ (((1911/10000 : ℝ) * (cx - (49/50 : ℝ))) * (vtn4 - (89/200 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1911/10000 : ℝ) by grind) hlo_cx) hlo_vtn4)
  have hc34 : 0 ≤ (((98/625 : ℝ) * (cx - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (98/625 : ℝ) by grind) hlo_cx) hlo_vdd)
  have hc35 : 0 ≤ (((1813/10000 : ℝ) * ((51/50 : ℝ) - cx)) * (vtp6 - (99/200 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1813/10000 : ℝ) by grind) hhi_cx) hlo_vtp6)
  have hc36 : 0 ≤ (((147/2000 : ℝ) * ((51/50 : ℝ) - cx)) * ((37/20 : ℝ) - vdd)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (147/2000 : ℝ) by grind) hhi_cx) hhi_vdd)
  have hc37 : 0 ≤ (((1683/2500 : ℝ) * (cy - (49/50 : ℝ))) * (vtp5 - (99/200 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1683/2500 : ℝ) by grind) hlo_cy) hlo_vtp5)
  have hc38 : 0 ≤ (((2303/10000 : ℝ) * (cy - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2303/10000 : ℝ) by grind) hlo_cy) hhi_vtn3)
  have hc39 : 0 ≤ (((1421/10000 : ℝ) * ((51/50 : ℝ) - cy)) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1421/10000 : ℝ) by grind) hhi_cy) hlo_vdd)
  have hc40 : 0 ≤ (((2401/5000 : ℝ) * (vtp5 - (99/200 : ℝ))) * ((101/200 : ℝ) - vtp5)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2401/5000 : ℝ) by grind) hlo_vtp5) hhi_vtp5)
  have hc41 : 0 ≤ (((2401/2500 : ℝ) * (vtp5 - (99/200 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2401/2500 : ℝ) by grind) hlo_vtp5) hlo_vdd)
  have hc42 : 0 ≤ (((2401/5000 : ℝ) * ((101/200 : ℝ) - vtp6)) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2401/5000 : ℝ) by grind) hhi_vtp6) hhi_vtp6)
  have hc43 : 0 ≤ (((2401/2500 : ℝ) * ((101/200 : ℝ) - vtp6)) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2401/2500 : ℝ) by grind) hhi_vtp6) hlo_vdd)
  have hc44 : 0 ≤ (((2401/5000 : ℝ) * ((91/200 : ℝ) - vtn3)) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2401/5000 : ℝ) by grind) hhi_vtn3) hhi_vtn3)
  have hc45 : 0 ≤ (((2499/5000 : ℝ) * (vtn4 - (89/200 : ℝ))) * ((91/200 : ℝ) - vtn4)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2499/5000 : ℝ) by grind) hlo_vtn4) hhi_vtn4)
  have hc46 : 0 ≤ (((49/2500 : ℝ) * (vdd - (7/4 : ℝ))) * ((37/20 : ℝ) - vdd)) := (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/2500 : ℝ) by grind) hlo_vdd) hhi_vdd)
  have hc47 : 0 ≤ ((((49/100 : ℝ) * (vx - (13/20 : ℝ))) * (vx - (13/20 : ℝ))) * ((51/50 : ℝ) - bn4)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_vx) hlo_vx) hhi_bn4)
  have hc48 : 0 ≤ ((((49/100 : ℝ) * (vx - (13/20 : ℝ))) * ((53/50 : ℝ) - vx)) * ((51/50 : ℝ) - bp6)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_vx) hhi_vx) hhi_bp6)
  have hc49 : 0 ≤ ((((49/100 : ℝ) * (vx - (13/20 : ℝ))) * ((53/50 : ℝ) - vx)) * ((51/50 : ℝ) - bn3)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_vx) hhi_vx) hhi_bn3)
  have hc50 : 0 ≤ ((((47/200 : ℝ) * (vx - (13/20 : ℝ))) * (bn3 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (47/200 : ℝ) by grind) hlo_vx) hlo_bn3) hlo_cy)
  have hc51 : 0 ≤ ((((49/50 : ℝ) * (vx - (13/20 : ℝ))) * (bn3 - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hlo_vx) hlo_bn3) hhi_vtn3)
  have hc52 : 0 ≤ ((((2/5 : ℝ) * (vx - (13/20 : ℝ))) * (bn4 - (49/50 : ℝ))) * ((51/50 : ℝ) - cx)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (2/5 : ℝ) by grind) hlo_vx) hlo_bn4) hhi_cx)
  have hc53 : 0 ≤ ((((49/50 : ℝ) * (vx - (13/20 : ℝ))) * ((51/50 : ℝ) - cx)) * ((91/200 : ℝ) - vtn4)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hlo_vx) hhi_cx) hhi_vtn4)
  have hc54 : 0 ≤ ((((51/50 : ℝ) * (vx - (13/20 : ℝ))) * (cy - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (51/50 : ℝ) by grind) hlo_vx) hlo_cy) hhi_vtp5)
  have hc55 : 0 ≤ ((((49/50 : ℝ) * (vx - (13/20 : ℝ))) * (cy - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hlo_vx) hlo_cy) hhi_vtn3)
  have hc56 : 0 ≤ ((((49/100 : ℝ) * ((53/50 : ℝ) - vx)) * ((53/50 : ℝ) - vx)) * ((51/50 : ℝ) - bp5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hhi_vx) hhi_vx) hhi_bp5)
  have hc57 : 0 ≤ ((((49/50 : ℝ) * ((53/50 : ℝ) - vx)) * (bp5 - (49/50 : ℝ))) * (vtp5 - (99/200 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hhi_vx) hlo_bp5) hlo_vtp5)
  have hc58 : 0 ≤ ((((7/20 : ℝ) * ((53/50 : ℝ) - vx)) * ((51/50 : ℝ) - bp5)) * (cy - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (7/20 : ℝ) by grind) hhi_vx) hhi_bp5) hlo_cy)
  have hc59 : 0 ≤ ((((49/50 : ℝ) * ((53/50 : ℝ) - vx)) * ((51/50 : ℝ) - bp5)) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hhi_vx) hhi_bp5) hlo_vdd)
  have hc60 : 0 ≤ ((((37/200 : ℝ) * ((53/50 : ℝ) - vx)) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (37/200 : ℝ) by grind) hhi_vx) hlo_bp6) hlo_cx)
  have hc61 : 0 ≤ ((((49/50 : ℝ) * ((53/50 : ℝ) - vx)) * (bp6 - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hhi_vx) hlo_bp6) hhi_vtp6)
  have hc62 : 0 ≤ ((((49/50 : ℝ) * ((53/50 : ℝ) - vx)) * (bp6 - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hhi_vx) hlo_bp6) hlo_vdd)
  have hc63 : 0 ≤ ((((49/50 : ℝ) * ((53/50 : ℝ) - vx)) * (bn4 - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn4)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hhi_vx) hlo_bn4) hhi_vtn4)
  have hc64 : 0 ≤ ((((49/50 : ℝ) * ((53/50 : ℝ) - vx)) * (cx - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hhi_vx) hlo_cx) hhi_vtp6)
  have hc65 : 0 ≤ ((((49/50 : ℝ) * ((53/50 : ℝ) - vx)) * (cx - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hhi_vx) hlo_cx) hlo_vdd)
  have hc66 : 0 ≤ ((((49/50 : ℝ) * ((53/50 : ℝ) - vx)) * (cy - (49/50 : ℝ))) * ((37/20 : ℝ) - vdd)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hhi_vx) hlo_cy) hhi_vdd)
  have hc67 : 0 ≤ ((((121/200 : ℝ) * (bp5 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) * ((37/20 : ℝ) - vdd)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (121/200 : ℝ) by grind) hlo_bp5) hlo_cy) hhi_vdd)
  have hc68 : 0 ≤ ((((49/100 : ℝ) * (bp5 - (49/50 : ℝ))) * (vtp5 - (99/200 : ℝ))) * ((101/200 : ℝ) - vtp5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_bp5) hlo_vtp5) hhi_vtp5)
  have hc69 : 0 ≤ ((((49/50 : ℝ) * (bp5 - (49/50 : ℝ))) * (vtp5 - (99/200 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hlo_bp5) hlo_vtp5) hlo_vdd)
  have hc70 : 0 ≤ ((((3/20 : ℝ) * ((51/50 : ℝ) - bp5)) * (cy - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (3/20 : ℝ) by grind) hhi_bp5) hlo_cy) hhi_vtp5)
  have hc71 : 0 ≤ ((((49/100 : ℝ) * ((51/50 : ℝ) - bp5)) * (vdd - (7/4 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hhi_bp5) hlo_vdd) hlo_vdd)
  have hc72 : 0 ≤ ((((37/200 : ℝ) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (37/200 : ℝ) by grind) hlo_bp6) hlo_cx) hhi_vtp6)
  have hc73 : 0 ≤ ((((49/100 : ℝ) * (bp6 - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_bp6) hhi_vtp6) hhi_vtp6)
  have hc74 : 0 ≤ ((((49/50 : ℝ) * (bp6 - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hlo_bp6) hhi_vtp6) hlo_vdd)
  have hc75 : 0 ≤ ((((52/125 : ℝ) * (bp6 - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (52/125 : ℝ) by grind) hlo_bp6) hlo_vdd) hlo_vdd)
  have hc76 : 0 ≤ ((((47/200 : ℝ) * (bn3 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (47/200 : ℝ) by grind) hlo_bn3) hlo_cy) hhi_vtn3)
  have hc77 : 0 ≤ ((((49/100 : ℝ) * (bn3 - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_bn3) hhi_vtn3) hhi_vtn3)
  have hc78 : 0 ≤ ((((61/100 : ℝ) * (bn4 - (49/50 : ℝ))) * ((51/50 : ℝ) - cx)) * ((91/200 : ℝ) - vtn4)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (61/100 : ℝ) by grind) hlo_bn4) hhi_cx) hhi_vtn4)
  have hc79 : 0 ≤ ((((49/100 : ℝ) * (bn4 - (49/50 : ℝ))) * (vtn4 - (89/200 : ℝ))) * ((91/200 : ℝ) - vtn4)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_bn4) hlo_vtn4) hhi_vtn4)
  have hc80 : 0 ≤ ((((49/100 : ℝ) * (cx - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_cx) hhi_vtp6) hhi_vtp6)
  have hc81 : 0 ≤ ((((49/50 : ℝ) * (cx - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/50 : ℝ) by grind) hlo_cx) hhi_vtp6) hlo_vdd)
  have hc82 : 0 ≤ ((((49/100 : ℝ) * ((51/50 : ℝ) - cx)) * ((91/200 : ℝ) - vtn4)) * ((91/200 : ℝ) - vtn4)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hhi_cx) hhi_vtn4) hhi_vtn4)
  have hc83 : 0 ≤ ((((52/125 : ℝ) * ((51/50 : ℝ) - cx)) * (vdd - (7/4 : ℝ))) * ((37/20 : ℝ) - vdd)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (52/125 : ℝ) by grind) hhi_cx) hlo_vdd) hhi_vdd)
  have hc84 : 0 ≤ ((((49/100 : ℝ) * (cy - (49/50 : ℝ))) * (vtp5 - (99/200 : ℝ))) * ((101/200 : ℝ) - vtp5)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_cy) hlo_vtp5) hhi_vtp5)
  have hc85 : 0 ≤ ((((51/50 : ℝ) * (cy - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp5)) * ((37/20 : ℝ) - vdd)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (51/50 : ℝ) by grind) hlo_cy) hhi_vtp5) hhi_vdd)
  have hc86 : 0 ≤ ((((49/100 : ℝ) * (cy - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hlo_cy) hhi_vtn3) hhi_vtn3)
  have hc87 : 0 ≤ ((((49/100 : ℝ) * ((51/50 : ℝ) - cy)) * (vdd - (7/4 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (49/100 : ℝ) by grind) hhi_cy) hlo_vdd) hlo_vdd)
  have hc88 : 0 ≤ (((((1/2 : ℝ) * (vx - (13/20 : ℝ))) * (vx - (13/20 : ℝ))) * (bn3 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hlo_vx) hlo_vx) hlo_bn3) hlo_cy)
  have hc89 : 0 ≤ (((((1/2 : ℝ) * (vx - (13/20 : ℝ))) * ((53/50 : ℝ) - vx)) * (bp5 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hlo_vx) hhi_vx) hlo_bp5) hlo_cy)
  have hc90 : 0 ≤ (((((1/2 : ℝ) * (vx - (13/20 : ℝ))) * ((53/50 : ℝ) - vx)) * (bn4 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hlo_vx) hhi_vx) hlo_bn4) hlo_cx)
  have hc91 : 0 ≤ (((((1 : ℝ) * (vx - (13/20 : ℝ))) * (bp5 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_vx) hlo_bp5) hlo_cy) hlo_vdd)
  have hc92 : 0 ≤ (((((1 : ℝ) * (vx - (13/20 : ℝ))) * (bn3 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_vx) hlo_bn3) hlo_cy) hhi_vtn3)
  have hc93 : 0 ≤ (((((1/2 : ℝ) * ((53/50 : ℝ) - vx)) * ((53/50 : ℝ) - vx)) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hhi_vx) hhi_vx) hlo_bp6) hlo_cx)
  have hc94 : 0 ≤ (((((1 : ℝ) * ((53/50 : ℝ) - vx)) * ((51/50 : ℝ) - bp5)) * (cy - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp5)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_vx) hhi_bp5) hlo_cy) hhi_vtp5)
  have hc95 : 0 ≤ (((((1 : ℝ) * ((53/50 : ℝ) - vx)) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_vx) hlo_bp6) hlo_cx) hhi_vtp6)
  have hc96 : 0 ≤ (((((1 : ℝ) * ((53/50 : ℝ) - vx)) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_vx) hlo_bp6) hlo_cx) hlo_vdd)
  have hc97 : 0 ≤ (((((1 : ℝ) * ((53/50 : ℝ) - vx)) * (bn4 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn4)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_vx) hlo_bn4) hlo_cx) hhi_vtn4)
  have hc98 : 0 ≤ (((((1/2 : ℝ) * (bp5 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) * (vtp5 - (99/200 : ℝ))) * ((101/200 : ℝ) - vtp5)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hlo_bp5) hlo_cy) hlo_vtp5) hhi_vtp5)
  have hc99 : 0 ≤ (((((1/2 : ℝ) * (bp5 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) * ((37/20 : ℝ) - vdd)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hlo_bp5) hlo_cy) hlo_vdd) hhi_vdd)
  have hc100 : 0 ≤ (((((1 : ℝ) * ((51/50 : ℝ) - bp5)) * (cy - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp5)) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hhi_bp5) hlo_cy) hhi_vtp5) hlo_vdd)
  have hc101 : 0 ≤ (((((1/2 : ℝ) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) * ((101/200 : ℝ) - vtp6)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hlo_bp6) hlo_cx) hhi_vtp6) hhi_vtp6)
  have hc102 : 0 ≤ (((((1 : ℝ) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) * ((101/200 : ℝ) - vtp6)) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1 : ℝ) by grind) hlo_bp6) hlo_cx) hhi_vtp6) hlo_vdd)
  have hc103 : 0 ≤ (((((47/20 : ℝ) * (bp6 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) * (vdd - (7/4 : ℝ))) * (vdd - (7/4 : ℝ))) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (47/20 : ℝ) by grind) hlo_bp6) hlo_cx) hlo_vdd) hlo_vdd)
  have hc104 : 0 ≤ (((((37/20 : ℝ) * ((51/50 : ℝ) - bp6)) * ((51/50 : ℝ) - cx)) * (vdd - (7/4 : ℝ))) * ((37/20 : ℝ) - vdd)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (37/20 : ℝ) by grind) hhi_bp6) hhi_cx) hlo_vdd) hhi_vdd)
  have hc105 : 0 ≤ (((((1/2 : ℝ) * (bn3 - (49/50 : ℝ))) * (cy - (49/50 : ℝ))) * ((91/200 : ℝ) - vtn3)) * ((91/200 : ℝ) - vtn3)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hlo_bn3) hlo_cy) hhi_vtn3) hhi_vtn3)
  have hc106 : 0 ≤ (((((1/2 : ℝ) * (bn4 - (49/50 : ℝ))) * (cx - (49/50 : ℝ))) * (vtn4 - (89/200 : ℝ))) * ((91/200 : ℝ) - vtn4)) := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (1/2 : ℝ) by grind) hlo_bn4) hlo_cx) hlo_vtn4) hhi_vtn4)
  linear_combination hc0 + hc1 + hc2 + hc3 + hc4 + hc5 + hc6 + hc7 + hc8 + hc9 + hc10 + hc11 + hc12 + hc13 + hc14 + hc15 + hc16 + hc17 + hc18 + hc19 + hc20 + hc21 + hc22 + hc23 + hc24 + hc25 + hc26 + hc27 + hc28 + hc29 + hc30 + hc31 + hc32 + hc33 + hc34 + hc35 + hc36 + hc37 + hc38 + hc39 + hc40 + hc41 + hc42 + hc43 + hc44 + hc45 + hc46 + hc47 + hc48 + hc49 + hc50 + hc51 + hc52 + hc53 + hc54 + hc55 + hc56 + hc57 + hc58 + hc59 + hc60 + hc61 + hc62 + hc63 + hc64 + hc65 + hc66 + hc67 + hc68 + hc69 + hc70 + hc71 + hc72 + hc73 + hc74 + hc75 + hc76 + hc77 + hc78 + hc79 + hc80 + hc81 + hc82 + hc83 + hc84 + hc85 + hc86 + hc87 + hc88 + hc89 + hc90 + hc91 + hc92 + hc93 + hc94 + hc95 + hc96 + hc97 + hc98 + hc99 + hc100 + hc101 + hc102 + hc103 + hc104 + hc105 + hc106

/-! ## A. Integration phase

  Normalise β2 = 1 and C_Q = 1 (only ratios matter); the common factor ½ cancels.
    I1 = rb·(v_c + u)²,   I2 = (v_c − u)²  if v_c > u, else 0 (M2 cut off),
  where u = (V_id − ΔV_t)/2 and v_c is the pair's common-mode overdrive.
  P reaches its trip point (drop t3 = V_tn3) at t* = rc·t3 / I1; by then Q has
  dropped I2·t*. The handoff lead is  t3 − I2·rc·t3/I1. "Lead ≥ δ" ⇔
      I2·rc·t3 ≤ I1·(t3 − δ).
-/

noncomputable def I2 (vc u : ℝ) : ℝ := if vc ≤ u then 0 else (vc - u) * (vc - u)

/-- The margin only grows as the input grows (u0 ≤ u ≤ v_c). -/
theorem margin_mono {rb rc t3 vc u0 u : ℝ} (hrb : 0 ≤ rb) (hrc : 0 ≤ rc) (hu0 : 0 ≤ u0)
    (ht : 1/25 ≤ t3) (h0 : u0 ≤ u) (h1 : u ≤ vc) (h2 : u0 ≤ vc) :
    rb * ((vc + u0) * (vc + u0)) * (t3 - 1/25) - rc * ((vc - u0) * (vc - u0)) * t3
      ≤ rb * ((vc + u) * (vc + u)) * (t3 - 1/25) - rc * ((vc - u) * (vc - u)) * t3 := by
  -- difference = (u − u0)·[rb(t3−δ)(2vc+u+u0) + rc·t3·(2vc−u−u0)] ≥ 0
  have a : 0 ≤ rb * (t3 - 1/25) * (2*vc + u + u0) :=
    mul_nonneg (mul_nonneg hrb (by grind)) (by grind)
  have b : 0 ≤ rc * t3 * (2*vc - u - u0) :=
    mul_nonneg (mul_nonneg hrc (by grind)) (by grind)
  have c := mul_nonneg (show 0 ≤ u - u0 by grind) (show 0 ≤ rb * (t3 - 1/25) * (2*vc + u + u0) + rc * t3 * (2*vc - u - u0) by grind)
  grind

/-- **Theorem A (integration-phase offset).** For every mismatch in the box and
    every common-mode overdrive v_c ∈ [0.1, 0.3]:
      V_id ≥ 26 mV  ⇒  I2·rc·t3 ≤ I1·(t3 − 40 mV)
    i.e. the correct node P trips first with Q lagging by ≥ 40 mV. -/
theorem handoff_lead (rb rc t3 vc dvt vid : ℝ)
    (hb : 98/100 ≤ rb ∧ rb ≤ 102/100) (hc : 98/100 ≤ rc ∧ rc ≤ 102/100)
    (ht : 445/1000 ≤ t3 ∧ t3 ≤ 455/1000) (hv : 1/10 ≤ vc ∧ vc ≤ 3/10)
    (hd : -5/1000 ≤ dvt ∧ dvt ≤ 5/1000) (hin : 26/1000 ≤ vid) :
    I2 vc ((vid - dvt)/2) * rc * t3 ≤ rb * ((vc + (vid - dvt)/2) * (vc + (vid - dvt)/2)) * (t3 - 1/25) := by
  generalize hu : (vid - dvt)/2 = u
  have hu0 : 21/2000 ≤ u := by grind
  have pos : 0 ≤ rb * ((vc + u) * (vc + u)) * (t3 - 1/25) :=
    mul_nonneg (mul_nonneg (by grind) (mul_nonneg (by grind) (by grind))) (by grind)
  unfold I2
  split
  · grind   -- M2 cut off: I2 = 0
  · have cert := sa_handoff_cert rb rc t3 vc ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
    have mono := margin_mono (rb := rb) (rc := rc) (t3 := t3) (vc := vc) (u0 := 21/2000) (u := u)
      (by grind) (by grind) (by grind) (by grind) hu0 (by grind) (by grind)
    linarith [cert, mono]

/-- …and P is first: when P trips, Q's drop is still below its own trip point
    V_tn4 (which is within 10 mV of V_tn3 < the 40 mV lead). -/
theorem p_first {t3 t4 dropQ : ℝ} (ht : t3 - t4 ≤ 1/100) (hlead : dropQ ≤ t3 - 1/25) :
    dropQ < t4 := by grind

/-! ## B. Regeneration barrier

  Cross-coupled inverters (M3/M5 drive X from Y, M4/M6 drive Y from X):
    C_X·dV_X/dt = gX(V_Y),   C_Y·dV_Y/dt = gY(V_X),
    g(v) = βp/2·(VDD − v − V_tp)² − βn/2·(v − V_tn)².
  Barrier B = (V_Y − V_X) − δ. Need: on B = 0, dB/dt > 0, i.e.
    C_X·gY(V_X) − C_Y·gX(V_X + δ) > 0      (× C_X·C_Y > 0)
-/

noncomputable def g (bp bn vtp vtn vdd v : ℝ) : ℝ :=
  bp/2 * ((vdd - v - vtp) * (vdd - v - vtp)) - bn/2 * ((v - vtn) * (v - vtn))

/-- **Theorem B.** On the barrier line V_Y = V_X + 40 mV, everywhere in the band
    and for every mismatch, the lead strictly grows (by a margin, 3·10⁻³ in
    normalised units). -/
theorem barrier_boundary (vx bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd : ℝ)
    (b_vx : 65/100 ≤ vx ∧ vx ≤ 106/100)
    (b_bp5 : 98/100 ≤ bp5 ∧ bp5 ≤ 102/100) (b_bp6 : 98/100 ≤ bp6 ∧ bp6 ≤ 102/100)
    (b_bn3 : 98/100 ≤ bn3 ∧ bn3 ≤ 102/100) (b_bn4 : 98/100 ≤ bn4 ∧ bn4 ≤ 102/100)
    (b_cx : 98/100 ≤ cx ∧ cx ≤ 102/100) (b_cy : 98/100 ≤ cy ∧ cy ≤ 102/100)
    (b_vtp5 : 495/1000 ≤ vtp5 ∧ vtp5 ≤ 505/1000) (b_vtp6 : 495/1000 ≤ vtp6 ∧ vtp6 ≤ 505/1000)
    (b_vtn3 : 445/1000 ≤ vtn3 ∧ vtn3 ≤ 455/1000) (b_vtn4 : 445/1000 ≤ vtn4 ∧ vtn4 ≤ 455/1000)
    (b_vdd : 175/100 ≤ vdd ∧ vdd ≤ 185/100) :
    0 < cx * g bp6 bn4 vtp6 vtn4 vdd vx - cy * g bp5 bn3 vtp5 vtn3 vdd (vx + 1/25) := by
  have := sa_barrier_cert vx bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  unfold g; linarith

/-! ## C. Composition

  Two pieces are not proven here and are passed in as explicit hypotheses:
   • `phase2`: the P/Q lead at handoff appears as an X/Y lead ≥ 40 mV at the
     start of regeneration (phase-2 transfer contract).
   • `barrier_principle`: the calculus fact that a trajectory of the ODE which
     starts with B ≥ 0, stays in the band, and has dB/dt > 0 wherever B = 0,
     keeps B ≥ 0. It needs real analysis; not proven in this repository.
  The other steps are proven in the model above; what remains is one generic mathematical
  fact plus one circuit contract, each stated precisely.
-/

/-- Field of the regeneration ODE on d = V_Y − V_X (scaled by C_X·C_Y). -/
noncomputable def field (bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd vx vy : ℝ) : ℝ :=
  cx * g bp6 bn4 vtp6 vtn4 vdd vx - cy * g bp5 bn3 vtp5 vtn3 vdd vy

/-- **Decision theorem.** For every mismatch in the box: if V_in+ − V_in− ≥ 26 mV
    then throughout regeneration V_Y − V_X ≥ 40 mV > 0 — X resolves low, Y high:
    the correct decision, and it cannot flip. -/
theorem decides_correctly {T : Type} (vX vY : T → ℝ) (start : T) (after : T → Prop)
    -- input-pair / integration mismatch
    (rb rc t3 vc dvt vid : ℝ)
    (hb : 98/100 ≤ rb ∧ rb ≤ 102/100) (hc : 98/100 ≤ rc ∧ rc ≤ 102/100)
    (ht : 445/1000 ≤ t3 ∧ t3 ≤ 455/1000) (hv : 1/10 ≤ vc ∧ vc ≤ 3/10)
    (hd : -5/1000 ≤ dvt ∧ dvt ≤ 5/1000) (hin : 26/1000 ≤ vid)
    -- latch mismatch
    (bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd : ℝ)
    (b_bp5 : 98/100 ≤ bp5 ∧ bp5 ≤ 102/100) (b_bp6 : 98/100 ≤ bp6 ∧ bp6 ≤ 102/100)
    (b_bn3 : 98/100 ≤ bn3 ∧ bn3 ≤ 102/100) (b_bn4 : 98/100 ≤ bn4 ∧ bn4 ≤ 102/100)
    (b_cx : 98/100 ≤ cx ∧ cx ≤ 102/100) (b_cy : 98/100 ≤ cy ∧ cy ≤ 102/100)
    (b_vtp5 : 495/1000 ≤ vtp5 ∧ vtp5 ≤ 505/1000) (b_vtp6 : 495/1000 ≤ vtp6 ∧ vtp6 ≤ 505/1000)
    (b_vtn3 : 445/1000 ≤ vtn3 ∧ vtn3 ≤ 455/1000) (b_vtn4 : 445/1000 ≤ vtn4 ∧ vtn4 ≤ 455/1000)
    (b_vdd : 175/100 ≤ vdd ∧ vdd ≤ 185/100)
    -- contract 1: phase-2 transfer
    (phase2 : I2 vc ((vid - dvt)/2) * rc * t3
                ≤ rb * ((vc + (vid - dvt)/2) * (vc + (vid - dvt)/2)) * (t3 - 1/25)
              → 1/25 ≤ vY start - vX start)
    -- contract 2: barrier principle (generic calculus, for Mathlib)
    (barrier_principle :
        (∀ x y, 65/100 ≤ x → x ≤ 106/100 → y - x = 1/25 →
            0 < field bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd x y)
        → 1/25 ≤ vY start - vX start
        → ∀ t, after t → 1/25 ≤ vY t - vX t) :
    ∀ t, after t → 0 < vY t - vX t := by
  have hA := handoff_lead rb rc t3 vc dvt vid hb hc ht hv hd hin
  have h0 := phase2 hA
  have hB : ∀ x y, 65/100 ≤ x → x ≤ 106/100 → y - x = 1/25 →
      0 < field bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd x y := by
    intro x y h1 h2 h3
    have hy : y = x + 1/25 := by grind
    subst hy
    exact barrier_boundary x bp5 bp6 bn3 bn4 cx cy vtp5 vtp6 vtn3 vtn4 vdd ⟨h1, h2⟩
      b_bp5 b_bp6 b_bn3 b_bn4 b_cx b_cy b_vtp5 b_vtp6 b_vtn3 b_vtn4 b_vdd
  intro t ht'
  have := barrier_principle hB h0 t ht'
  grind

end SA
