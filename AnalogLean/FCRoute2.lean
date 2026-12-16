import AnalogLean.FCSizes
/-
  Second, hierarchical route to the gain of the same folded cascode (the first route,
  `FoldedCascode.lean`, solves the flat circuit): the circuit is built from reusable blocks.

  Blocks, each proven once from its own KCL:
    • Cascode output conductance (used twice: PMOS stack up, NMOS stack down)
    • Short-circuit transconductance Gm of the input + folding node
  Composition (Norton):  A = Gm / (G_up + G_down + gL)   — an identity, not an approximation:
  Lean proves the block formulas recombine to the full 33-term determinant.
  Then each block gets its own small interval bound and the bounds compose.
-/

set_option linter.unusedVariables false

namespace FC

/-! ### Block 1: cascode output conductance (generic, reused). -/

/-- A cascode device (gate AC-grounded) with source-degeneration conductance gs,
    driven by test voltage vt at its drain, draws test current it with
      it · (gm + gmb + gds + gs) = gds · gs · vt
    i.e.  G_out = gds·gs / (gm + gmb + gds + gs).  Holds for NMOS and PMOS alike. -/
theorem cascode_G (gm gmb gds gs vt vs it : ℝ)
    (kD : it = -(gm + gmb) * vs + gds * (vt - vs))
    (kS : it = gs * vs) :
    it * (gm + gmb + gds + gs) = gds * gs * vt := by
  grind

/-! ### Block 2: short-circuit transconductance of input + folding node. -/

/-- Output shorted (vO = 0): the current delivered to the output is
      i_sc · (X + gds1 + gds3) = gm1 · X · vin      (sign: current leaving F into M5) -/
theorem input_Gm (gm1 gds1 gds3 gm5 gmb5 gds5 vin vF isc : ℝ)
    (kF : (gm1 * vin + gds1 * vF) + gds3 * vF + ((gm5 + gmb5) * vF + gds5 * vF) = 0)
    (hi : isc = -((gm5 + gmb5) * vF + gds5 * vF)) :
    isc * (X gm5 gmb5 gds5 + (gds1 + gds3)) = gm1 * X gm5 gmb5 gds5 * vin := by
  unfold X; grind

/-! ### Composition is exact.
    The two cascode instances give G_up·(X+g13) = gds5·g13 and G_down·Y = gds7·gds9;
    multiplying the Norton denominator (G_up + G_down + gL) by (X+g13)·Y
    reproduces the full determinant D term for term. -/
theorem norton_exact (gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL Gup Gdn : ℝ)
    (hup : Gup * (X gm5 gmb5 gds5 + (gds1 + gds3)) = gds5 * (gds1 + gds3))
    (hdn : Gdn * Y gm7 gmb7 gds7 gds9 = gds7 * gds9) :
    (Gup + Gdn + gL) * ((X gm5 gmb5 gds5 + (gds1 + gds3)) * Y gm7 gmb7 gds7 gds9)
      = D gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL := by
  rw [D_norton]; grind

/-! ### Block-level bounds (each a 2–4 variable fact, no certificate needed). -/

theorem up_bound {gds5 g X : ℝ} (h5 : gds5 ≤ 25) (hg : 0 ≤ g) (hg' : g ≤ 45) (hX : 837 ≤ X) :
    gds5 * g ≤ 32/25 * (X + g) := by
  have := mul_le_mul_of_nonneg_right h5 hg
  grind

theorem down_bound {gds7 gds9 Y : ℝ} (h7 : 0 ≤ gds7) (h7' : gds7 ≤ 20) (h9 : 0 ≤ gds9)
    (h9' : gds9 ≤ 10) (hY : 1220 ≤ Y) : gds7 * gds9 ≤ 33/200 * Y := by
  have := mul_le_mul_of_nonneg_right h7' h9
  have := mul_le_mul_of_nonneg_left h9' (show (0:ℝ) ≤ 20 by grind)
  grind

theorem gm_bound {gm1 X g : ℝ} (h1 : 1478 ≤ gm1) (hX : 837 ≤ X) (hg : g ≤ 45) :
    1402 * (X + g) ≤ gm1 * X := by
  have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ X by grind)
  grind

/-- **Route-2 gain theorem**: same conclusion as the certificate (`gain_cert`),
    proven by composing three block bounds:
      Gm ≥ 1402 µS,  G_up ≤ 1.28 µS,  G_down ≤ 0.165 µS,  gL ≤ 0.1 µS
      ⇒  A ≥ 1402 / 1.545 ≈ 907 ≥ 900. -/
theorem gain_route2 (gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL : ℝ)
    (b_gm1 : (1478 : ℝ) ≤ gm1 ∧ gm1 ≤ 1999) (b_gm5 : (714 : ℝ) ≤ gm5 ∧ gm5 ≤ 966)
    (b_gm7 : (1045 : ℝ) ≤ gm7 ∧ gm7 ≤ 1414) (b_gmb5 : (107 : ℝ) ≤ gmb5 ∧ gmb5 ≤ 242)
    (b_gmb7 : (156 : ℝ) ≤ gmb7 ∧ gmb7 ≤ 354) (b_gds1 : (13 : ℝ) ≤ gds1 ∧ gds1 ≤ 20)
    (b_gds3 : (16 : ℝ) ≤ gds3 ∧ gds3 ≤ 25) (b_gds5 : (16 : ℝ) ≤ gds5 ∧ gds5 ≤ 25)
    (b_gds7 : (13 : ℝ) ≤ gds7 ∧ gds7 ≤ 20) (b_gds9 : (6 : ℝ) ≤ gds9 ∧ gds9 ≤ 10)
    (b_gL : (0 : ℝ) ≤ gL ∧ gL ≤ 1/10) :
    900 * D gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL
      ≤ gm1 * X gm5 gmb5 gds5 * Y gm7 gmb7 gds7 gds9 := by
  rw [D_norton]
  have hX : 837 ≤ X gm5 gmb5 gds5 := by unfold X; grind
  have hY : 1220 ≤ Y gm7 gmb7 gds7 gds9 := by unfold Y; grind
  generalize X gm5 gmb5 gds5 = Xv at *
  generalize Y gm7 gmb7 gds7 gds9 = Yv at *
  generalize hg : gds1 + gds3 = g
  have bu := up_bound (gds5 := gds5) (g := g) (X := Xv) b_gds5.2 (by grind) (by grind) hX
  have bd := down_bound (gds7 := gds7) (gds9 := gds9) (Y := Yv) (by grind) b_gds7.2 (by grind) b_gds9.2 hY
  have bg := gm_bound (gm1 := gm1) (X := Xv) (g := g) b_gm1.1 hX (by grind)
  have hXg : 0 ≤ Xv + g := by grind
  have hYp : 0 ≤ Yv := by grind
  -- scale each block bound by the other node's factor
  have s1 := mul_le_mul_of_nonneg_right bu hYp
  have s2 := mul_le_mul_of_nonneg_right bd hXg
  have s3 := mul_le_mul_of_nonneg_right b_gL.2 (mul_nonneg hXg hYp)
  have s4 := mul_le_mul_of_nonneg_right bg hYp
  have e1 : gL * (Xv + g) * Yv = gL * ((Xv + g) * Yv) := by grind
  have hP : 0 ≤ (Xv + g) * Yv := mul_nonneg hXg hYp
  grind

end FC
