import Mathlib
/-
  AnalogLean — square-law MOSFET + current mirror, machine-checked in Lean 4.

  Device model: SPICE Level-1 (Shichman–Hodges) NMOS, with channel-length
  modulation applied in both triode and saturation (so I_D is continuous at
  the triode/saturation edge).

  Quantities are real numbers (Mathlib's `ℝ`) and the parameters are symbolic, so every
  theorem holds for all parameter values satisfying its hypotheses, not just at sampled points.
  Units: volts, amps, A/V² for k, 1/V for λ.
-/

set_option linter.unusedVariables false

/-! ## Device model -/

structure NMOS where
  k    : ℝ          -- μn·Cox·W/L  (A/V²)
  vth  : ℝ          -- threshold voltage (V)
  lam  : ℝ          -- channel-length modulation λ (1/V)
  hk   : 0 < k
  hvth : 0 < vth      -- enhancement-mode device
  hlam : 0 ≤ lam

namespace NMOS

/-- Drain current I_D(V_GS, V_DS), source at 0 V. -/
noncomputable def id (m : NMOS) (vgs vds : ℝ) : ℝ :=
  if vgs ≤ m.vth then 0
  else if vds < vgs - m.vth then
    m.k * ((vgs - m.vth) * vds - vds * vds / 2) * (1 + m.lam * vds)   -- triode
  else
    m.k / 2 * (vgs - m.vth) * (vgs - m.vth) * (1 + m.lam * vds)       -- saturation

def inSat (m : NMOS) (vgs vds : ℝ) : Prop :=
  m.vth < vgs ∧ vgs - m.vth ≤ vds

def inTriode (m : NMOS) (vgs vds : ℝ) : Prop :=
  m.vth < vgs ∧ 0 ≤ vds ∧ vds < vgs - m.vth

theorem id_sat (m : NMOS) {vgs vds : ℝ} (h : m.inSat vgs vds) :
    m.id vgs vds = m.k / 2 * (vgs - m.vth) * (vgs - m.vth) * (1 + m.lam * vds) := by
  obtain ⟨h1, h2⟩ := h
  have a : ¬ vgs ≤ m.vth := by grind
  have b : ¬ vds < vgs - m.vth := by grind
  simp [id, a, b]

theorem id_triode (m : NMOS) {vgs vds : ℝ} (h : m.inTriode vgs vds) :
    m.id vgs vds = m.k * ((vgs - m.vth) * vds - vds * vds / 2) * (1 + m.lam * vds) := by
  obtain ⟨h1, _, h3⟩ := h
  have a : ¬ vgs ≤ m.vth := by grind
  simp [id, a, h3]

/-- The model is continuous across the triode/saturation boundary. -/
theorem continuous_at_edge (m : NMOS) (vgs : ℝ) :
    let v := vgs - m.vth
    m.k * (v * v - v * v / 2) * (1 + m.lam * v) = m.k / 2 * v * v * (1 + m.lam * v) := by
  grind

/-- Physical sanity: current is never negative for V_DS ≥ 0. -/
theorem id_nonneg (m : NMOS) {vgs vds : ℝ} (hds : 0 ≤ vds) : 0 ≤ m.id vgs vds := by
  have hk := m.hk
  have hl : 0 ≤ 1 + m.lam * vds := by
    have := mul_nonneg m.hlam hds; grind
  unfold id
  split
  · grind
  · split
    · -- triode: (vov·vds − vds²/2) = vds·(vov − vds/2) ≥ 0
      have hinner : 0 ≤ (vgs - m.vth) * vds - vds * vds / 2 := by
        have : 0 ≤ vds * ((vgs - m.vth) - vds / 2) := mul_nonneg hds (by grind)
        grind
      exact mul_nonneg (mul_nonneg (by grind) hinner) hl
    · have hv : 0 ≤ (vgs - m.vth) * (vgs - m.vth) := mul_nonneg (by grind) (by grind)
      have := mul_nonneg (mul_nonneg (by grind : (0:ℝ) ≤ m.k / 2) hv) hl
      grind

/-- A diode-connected NMOS (V_DS = V_GS) that is on is always saturated. -/
theorem diode_connected_sat (m : NMOS) {vg : ℝ} (hon : m.vth < vg) : m.inSat vg vg := by
  have := m.hvth
  exact ⟨hon, by grind⟩

/-- Below the saturation edge the device conducts strictly less than the
    saturation-law prediction: (vov − vds)² > 0. -/
theorem triode_lt_sat (m : NMOS) {vgs vds : ℝ} (h : m.inTriode vgs vds) (hl0 : m.lam = 0) :
    m.id vgs vds < m.k / 2 * (vgs - m.vth) * (vgs - m.vth) := by
  rw [id_triode m h, hl0]
  obtain ⟨_, _, h3⟩ := h
  have hd : 0 < (vgs - m.vth) - vds := by grind
  have hsq : 0 < ((vgs - m.vth) - vds) * ((vgs - m.vth) - vds) := mul_pos hd hd
  have := mul_lt_mul_of_pos_left
    (show (0:ℝ) < ((vgs - m.vth) - vds) * ((vgs - m.vth) - vds) / 2 by grind) m.hk
  grind

end NMOS

/-! ## Basic current mirror

  M1 diode-connected (gate = drain = vg), M2 shares the gate, sources at ground.
  I_in flows in M1, I_out in M2 at drain voltage vout.
-/

structure Mirror where
  m1 : NMOS
  m2 : NMOS

namespace Mirror

noncomputable def iin  (c : Mirror) (vg : ℝ)      : ℝ := c.m1.id vg vg
noncomputable def iout (c : Mirror) (vg vout : ℝ) : ℝ := c.m2.id vg vout

/-- **Output compliance**: the output device is saturated exactly when
    V_out ≥ V_GS − V_th2 (given the mirror is on). -/
theorem compliance (c : Mirror) {vg vout : ℝ} (hon : c.m2.vth < vg) :
    c.m2.inSat vg vout ↔ vg - c.m2.vth ≤ vout :=
  ⟨fun h => h.2, fun h => ⟨hon, h⟩⟩

/-- **Ideal mirror ratio**: matched V_th, no CLM, output saturated ⇒
    I_out / I_in = k2 / k1  (i.e. the W/L ratio). Stated cross-multiplied. -/
theorem ideal_ratio (c : Mirror) {vg vout : ℝ}
    (hvt : c.m1.vth = c.m2.vth) (hl1 : c.m1.lam = 0) (hl2 : c.m2.lam = 0)
    (hon : c.m1.vth < vg) (hsat : vg - c.m2.vth ≤ vout) :
    c.iout vg vout * c.m1.k = c.iin vg * c.m2.k := by
  unfold iout iin
  rw [NMOS.id_sat _ (c.m1.diode_connected_sat hon), NMOS.id_sat _ ⟨by grind, hsat⟩,
      hl1, hl2, hvt]
  grind

/-- **Mirror fails below compliance**: if V_out drops under the overdrive,
    the output current is strictly below its ideal (k2/k1)·I_in value. -/
theorem below_compliance (c : Mirror) {vg vout : ℝ}
    (hvt : c.m1.vth = c.m2.vth) (hl1 : c.m1.lam = 0) (hl2 : c.m2.lam = 0)
    (hon : c.m1.vth < vg) (hlo : 0 ≤ vout) (hbad : vout < vg - c.m2.vth) :
    c.iout vg vout * c.m1.k < c.iin vg * c.m2.k := by
  have htri : c.m2.inTriode vg vout := ⟨by grind, hlo, hbad⟩
  have hlt := NMOS.triode_lt_sat c.m2 htri hl2
  unfold iout iin
  rw [NMOS.id_sat _ (c.m1.diode_connected_sat hon), hl1, hvt]
  have := mul_lt_mul_of_pos_left hlt c.m1.hk
  grind

/-- **Channel-length-modulation error bound**: matched V_th and λ, both
    saturated, |V_out − V_GS| ≤ a  ⇒
      | I_out·k1 − I_in·k2 |  ≤  λ·a·(I_in·k2).
    i.e. relative mirror error ≤ λ·|V_out − V_GS| for every operating point. -/
theorem clm_error_bound (c : Mirror) {vg vout a : ℝ}
    (hvt : c.m1.vth = c.m2.vth) (hlam : c.m1.lam = c.m2.lam)
    (hon : c.m1.vth < vg) (hsat : vg - c.m2.vth ≤ vout)
    (ha_lo : vg - a ≤ vout) (ha_hi : vout ≤ vg + a) :
    -(c.m1.lam * a * (c.iin vg * c.m2.k)) ≤ c.iout vg vout * c.m1.k - c.iin vg * c.m2.k ∧
    c.iout vg vout * c.m1.k - c.iin vg * c.m2.k ≤ c.m1.lam * a * (c.iin vg * c.m2.k) := by
  have hvth := c.m1.hvth
  unfold iout iin
  rw [NMOS.id_sat _ (c.m1.diode_connected_sat hon), NMOS.id_sat _ ⟨by grind, hsat⟩, ← hlam, ← hvt]
  -- common factor P = k1·k2/2·vov² ≥ 0
  generalize hv : vg - c.m1.vth = v
  have hP : 0 ≤ c.m1.k * c.m2.k / 2 * (v * v) :=
    mul_nonneg (by have := mul_pos c.m1.hk c.m2.hk; grind)
      (mul_nonneg (by grind) (by grind))
  have hl := c.m1.hlam
  -- λ·|vout − vg| ≤ λ·a ≤ λ·a·(1 + λ·vg)   since vg > 0
  have h1 : c.m1.lam * (vout - vg) ≤ c.m1.lam * a :=
    mul_le_mul_of_nonneg_left (by grind) hl
  have h2 : c.m1.lam * (vg - vout) ≤ c.m1.lam * a :=
    mul_le_mul_of_nonneg_left (by grind) hl
  have h3 : 0 ≤ c.m1.lam * a * (c.m1.lam * vg) :=
    mul_nonneg (mul_nonneg hl (by grind)) (mul_nonneg hl (by grind))
  have e1 := mul_le_mul_of_nonneg_left (show c.m1.lam * (vout - vg)
      ≤ c.m1.lam * a * (1 + c.m1.lam * vg) by grind) hP
  have e2 := mul_le_mul_of_nonneg_left (show c.m1.lam * (vg - vout)
      ≤ c.m1.lam * a * (1 + c.m1.lam * vg) by grind) hP
  constructor <;> grind

/-- **Threshold-mismatch bound (an interval / PVT-style guarantee)**:
    no CLM, V_th2 = V_th1 + d with |d| ≤ δ < V_ov, output saturated ⇒
      I_in·k2·(V_ov − δ)² ≤ I_out·k1·V_ov² ≤ I_in·k2·(V_ov + δ)²
    for every mismatch d in the interval (in this model), not a Monte-Carlo sample.
    Reading: the mirror error from ΔV_th scales like δ / V_ov, so larger
    overdrive buys matching. -/
theorem vth_mismatch_bound (c : Mirror) {vg vout d δ : ℝ}
    (hl1 : c.m1.lam = 0) (hl2 : c.m2.lam = 0)
    (hd : c.m2.vth = c.m1.vth + d) (hdlo : -δ ≤ d) (hdhi : d ≤ δ)
    (hδ : δ < vg - c.m1.vth) (hsat : vg - c.m2.vth ≤ vout) :
    c.iin vg * c.m2.k * ((vg - c.m1.vth - δ) * (vg - c.m1.vth - δ))
      ≤ c.iout vg vout * c.m1.k * ((vg - c.m1.vth) * (vg - c.m1.vth)) ∧
    c.iout vg vout * c.m1.k * ((vg - c.m1.vth) * (vg - c.m1.vth))
      ≤ c.iin vg * c.m2.k * ((vg - c.m1.vth + δ) * (vg - c.m1.vth + δ)) := by
  have hon : c.m1.vth < vg := by grind
  unfold iout iin
  rw [NMOS.id_sat _ (c.m1.diode_connected_sat hon), NMOS.id_sat _ ⟨by grind, hsat⟩, hl1, hl2, hd]
  generalize hv : vg - c.m1.vth = v
  have hv' : vg - (c.m1.vth + d) = v - d := by grind
  rw [hv']
  -- Q = k1·k2/2·v² ≥ 0 is the common factor
  have hQ : 0 ≤ c.m1.k * c.m2.k / 2 * (v * v) :=
    mul_nonneg (by have := mul_pos c.m1.hk c.m2.hk; grind)
      (mul_nonneg (by grind) (by grind))
  -- squares are monotone on positives: 0 < v−δ ≤ v−d ≤ v+δ
  have s1 : (v - δ) * (v - δ) ≤ (v - d) * (v - d) := by
    have a := mul_le_mul_of_nonneg_left (show v - δ ≤ v - d by grind) (show 0 ≤ v - δ by grind)
    have b := mul_le_mul_of_nonneg_right (show v - δ ≤ v - d by grind) (show 0 ≤ v - d by grind)
    grind
  have s2 : (v - d) * (v - d) ≤ (v + δ) * (v + δ) := by
    have a := mul_le_mul_of_nonneg_left (show v - d ≤ v + δ by grind) (show 0 ≤ v - d by grind)
    have b := mul_le_mul_of_nonneg_right (show v - d ≤ v + δ by grind) (show 0 ≤ v + δ by grind)
    grind
  have e1 := mul_le_mul_of_nonneg_left s1 hQ
  have e2 := mul_le_mul_of_nonneg_left s2 hQ
  constructor <;> grind

end Mirror
