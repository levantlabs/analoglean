import Mathlib
import AnalogLean.Net.Mono
import AnalogLean.Net.Excl

/-!
# Slope bounds of the channel current and the slope matrix

This is route B of `AnalogLean/Net/Excl.lean`: uniqueness from a slope matrix, without a
derivative.

1. `core_lip_x`, `core_lip_d`: one-sided Lipschitz bounds of the `Level1T` current in `vds` and in
   the overdrive, valid across cutoff, triode and saturation (case analysis on the pieces; no
   derivative).
2. `ChanSlope` (the device slope statement, its conditions and `L = Lsl kH lH eH D X` inside
   the Prop) and its proof `chanSlope`, from `chanCur_slope_vd`, `_vs`, `_vg`; across the
   drain/source swap.
3. Slope matrix of any map `G` between two points (`slopeM`, `slopeM_spec`: exact telescoping
   along the coordinates), its entry bounds from one-coordinate difference bounds
   (`slopeM_mem`), the interval bound on `|I − C·S|` (`one_sub_mul_le`), and
   `unique_of_slope_box`: at most one zero of `G` in the tube.

Not in this file: the netlist instance of `slopeM_mem`'s hypothesis, i.e. the KCL row
difference along one node from the device slopes (`chanSlope` per MOS terminal on that node,
PMOS by sign normalisation, resistors exact, sources constant). It is in
`AnalogLean/Net/SlopeNet.lean`.
-/

namespace Net.Slope

open Net Net.Mono Matrix

/-! ## 1. `core` -/

section core

variable {k d lam D : ℝ}

theorem core_zero_x (k d lam : ℝ) : core k d 0 lam = 0 := by
  unfold core
  split_ifs with h1 h2
  · rfl
  · ring
  · exact absurd (not_le.1 h1) h2

theorem mfac_nonneg (hl : 0 ≤ lam) (hD0 : 0 ≤ D) : 0 ≤ 1 + 2 * lam * D := by
  nlinarith [mul_nonneg hl hD0]

theorem sat_x_coef (hk : 0 ≤ k) (hl : 0 ≤ lam) (hD0 : 0 ≤ D) (hd : 0 < d) (hdD : d ≤ D) :
    k * lam * (d * d) / 2 ≤ k * D * (1 + 2 * lam * D) := by
  have hdd : d * d ≤ D * D := mul_le_mul hdD hdD hd.le hD0
  have h1 := mul_le_mul_of_nonneg_left hdd (mul_nonneg hk hl)
  have h2 := mul_nonneg hk hD0
  have h3 := mul_nonneg (mul_nonneg hk hl) (mul_self_nonneg D)
  nlinarith [h1, h2, h3]

/-- The triode polynomial is `k·D·(1 + 2·lam·D)`-Lipschitz on `[0, d]`. -/
theorem tri_seg (hk : 0 ≤ k) (hl : 0 ≤ lam) (hD0 : 0 ≤ D) (hdD : d ≤ D) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ d) :
    k * (d * b - b * b / 2) * (1 + lam * b) - k * (d * a - a * a / 2) * (1 + lam * a)
      ≤ k * D * (1 + 2 * lam * D) * (b - a) := by
  have hE : k * (d * b - b * b / 2) * (1 + lam * b) - k * (d * a - a * a / 2) * (1 + lam * a)
      = k * ((b - a) * ((d - (a + b) / 2) * (1 + lam * b) + lam * (d * a - a * a / 2))) := by
    ring
  have e2 : d - (a + b) / 2 ≤ D := by linarith
  have e3 : 1 + lam * b ≤ 1 + lam * D := by
    have := mul_le_mul_of_nonneg_left (hb.trans hdD) hl
    linarith
  have t1 : (d - (a + b) / 2) * (1 + lam * b) ≤ D * (1 + lam * D) :=
    mul_le_mul e2 e3 (lam_fac_nonneg hl (ha.trans hab)) hD0
  have hda : d * a ≤ D * D := mul_le_mul hdD ((hab.trans hb).trans hdD) ha hD0
  have t2 : lam * (d * a - a * a / 2) ≤ lam * (D * D) := by
    apply mul_le_mul_of_nonneg_left _ hl
    nlinarith [mul_self_nonneg a]
  have hbr : (d - (a + b) / 2) * (1 + lam * b) + lam * (d * a - a * a / 2) ≤
      D * (1 + 2 * lam * D) := by
    nlinarith [t1, t2]
  rw [hE]
  calc k * ((b - a) * ((d - (a + b) / 2) * (1 + lam * b) + lam * (d * a - a * a / 2)))
      ≤ k * ((b - a) * (D * (1 + 2 * lam * D))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr (by linarith)) hk
    _ = k * D * (1 + 2 * lam * D) * (b - a) := by ring

/-- `core` in `vds`: `0 ≤ x1 ≤ x2`, overdrive at most `D` ⇒ the rise is at most
`k·D·(1 + 2·lam·D)·(x2 − x1)`. -/
theorem core_lip_x (hk : 0 ≤ k) (hl : 0 ≤ lam) (hD0 : 0 ≤ D) (hdD : d ≤ D) {x1 x2 : ℝ}
    (hx1 : 0 ≤ x1) (h12 : x1 ≤ x2) :
    core k d x2 lam - core k d x1 lam ≤ k * D * (1 + 2 * lam * D) * (x2 - x1) := by
  have hM : 0 ≤ k * D * (1 + 2 * lam * D) * (x2 - x1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hk hD0) (mfac_nonneg hl hD0)) (by linarith)
  unfold core
  by_cases hd : d ≤ 0
  · simp only [hd, ↓reduceIte, sub_self]
    exact hM
  simp only [hd, ↓reduceIte]
  rw [not_le] at hd
  have c := sat_x_coef hk hl hD0 hd hdD
  by_cases h1 : x1 < d <;> by_cases h2 : x2 < d
  · simp only [h1, h2, ↓reduceIte]
    exact tri_seg hk hl hD0 hdD hx1 h12 h2.le
  · simp only [h1, h2, ↓reduceIte]
    rw [not_lt] at h2
    have t := tri_seg hk hl hD0 hdD hx1 h1.le le_rfl
    have s : k * lam * (d * d) / 2 * (x2 - d) ≤ k * D * (1 + 2 * lam * D) * (x2 - d) :=
      mul_le_mul_of_nonneg_right c (by linarith)
    nlinarith [t, s]
  · exfalso
    rw [not_lt] at h1
    linarith
  · simp only [h1, h2, ↓reduceIte]
    have s : k * lam * (d * d) / 2 * (x2 - x1) ≤ k * D * (1 + 2 * lam * D) * (x2 - x1) :=
      mul_le_mul_of_nonneg_right c (by linarith)
    nlinarith [s]

/-- `core` in the overdrive: `d1 ≤ d2 ≤ D`, `x ≥ 0` ⇒ the rise is at most
`k·D·(1 + lam·x)·(d2 − d1)`. -/
theorem core_lip_d (hk : 0 ≤ k) (hl : 0 ≤ lam) (hD0 : 0 ≤ D) {x d1 d2 : ℝ} (hx : 0 ≤ x)
    (h12 : d1 ≤ d2) (hd2 : d2 ≤ D) :
    core k d2 x lam - core k d1 x lam ≤ k * D * (1 + lam * x) * (d2 - d1) := by
  have hK : 0 ≤ k * (1 + lam * x) := mul_nonneg hk (lam_fac_nonneg hl hx)
  have hN : 0 ≤ k * D * (1 + lam * x) * (d2 - d1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hk hD0) (lam_fac_nonneg hl hx)) (by linarith)
  unfold core
  by_cases hb : d2 ≤ 0
  · have ha : d1 ≤ 0 := h12.trans hb
    simp only [ha, hb, ↓reduceIte, sub_self]
    exact hN
  rw [not_le] at hb
  simp only [not_le.2 hb, ↓reduceIte]
  by_cases ha : d1 ≤ 0
  · simp only [ha, ↓reduceIte, sub_zero]
    have e1 := mul_nonneg hD0 (by linarith : 0 ≤ -d1)
    have e2 := mul_nonneg hb.le (by linarith : 0 ≤ D - d2)
    by_cases h2 : x < d2
    · simp only [h2, ↓reduceIte]
      have e : 0 ≤ D * (d2 - d1) - (d2 * x - x * x / 2) := by
        nlinarith [e1, e2, mul_self_nonneg (d2 - x), mul_self_nonneg d2]
      nlinarith [mul_nonneg hK e]
    · simp only [h2, ↓reduceIte]
      have e : 0 ≤ D * (d2 - d1) - d2 * d2 / 2 := by
        nlinarith [e1, e2, mul_self_nonneg d2]
      nlinarith [mul_nonneg hK e]
  rw [not_le] at ha
  simp only [not_le.2 ha, ↓reduceIte]
  by_cases h1 : x < d1 <;> by_cases h2 : x < d2
  · simp only [h1, h2, ↓reduceIte]
    have e : 0 ≤ (D - x) * (d2 - d1) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hK e]
  · exfalso
    rw [not_lt] at h2
    linarith
  · simp only [h1, h2, ↓reduceIte]
    rw [not_lt] at h1
    have e : 0 ≤ (D - x) * (d2 - x) + (D - (x + d1) / 2) * (x - d1) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
    nlinarith [mul_nonneg hK e]
  · simp only [h1, h2, ↓reduceIte]
    have e : 0 ≤ (d2 - d1) * (D - (d2 + d1) / 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hK e]

end core

/-! ## 2. `chanCur` -/

/-- The slope bound `L = kH·D·((1 + 2·lH·D) + (1 + eH)·(1 + lH·X))`. -/
def Lsl (kH lH eH D X : ℝ) : ℝ := kH * D * ((1 + 2 * lH * D) + (1 + eH) * (1 + lH * X))

theorem M_le {k kH lam lH D : ℝ} (hk0 : 0 ≤ k) (hkH : k ≤ kH) (hl : 0 ≤ lam) (hlH : lam ≤ lH)
    (hD0 : 0 ≤ D) : k * D * (1 + 2 * lam * D) ≤ kH * D * (1 + 2 * lH * D) := by
  have h1 : 1 + 2 * lam * D ≤ 1 + 2 * lH * D := by
    nlinarith [mul_le_mul_of_nonneg_right hlH hD0]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hkH hD0) h1 (mfac_nonneg hl hD0)
    (mul_nonneg (hk0.trans hkH) hD0)

theorem N_le {k kH lam lH D X x : ℝ} (hk0 : 0 ≤ k) (hkH : k ≤ kH) (hl : 0 ≤ lam)
    (hlH : lam ≤ lH) (hD0 : 0 ≤ D) (hx : 0 ≤ x) (hX : x ≤ X) :
    k * D * (1 + lam * x) ≤ kH * D * (1 + lH * X) := by
  have h1 : lam * x ≤ lH * X := mul_le_mul hlH hX hx (hl.trans hlH)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hkH hD0) (by linarith) (lam_fac_nonneg hl hx)
    (mul_nonneg (hk0.trans hkH) hD0)

theorem ov_sub_src (P : Level1T.Params) (T vg vb a b : ℝ) :
    ov P T vg a vb - ov P T vg b vb = (1 + P.eta) * (b - a) := by
  simp only [ov, Level1T.vt]
  ring

theorem ov_sub_gate (P : Level1T.Params) (T vs vb a b : ℝ) :
    ov P T b vs vb - ov P T a vs vb = b - a := by
  simp only [ov, Level1T.vt]
  ring

theorem ov_le_box {P : Level1T.Params} {T vg vs vb vgH vsL : ℝ} (he : 0 ≤ P.eta)
    (hg : vg ≤ vgH) (hs : vsL ≤ vs) : ov P T vg vs vb ≤ ov P T vgH vsL vb := by
  have := mul_nonneg he (sub_nonneg.2 hs)
  simp only [ov, Level1T.vt]
  nlinarith [this]

section chan

variable {P : Level1T.Params} {T kH lH eH D X : ℝ}

theorem Lsl_split (kH lH eH D X : ℝ) :
    Lsl kH lH eH D X = kH * D * (1 + 2 * lH * D) + (1 + eH) * (kH * D * (1 + lH * X)) := by
  unfold Lsl
  ring

theorem chanCur_slope_vd (hk0 : 0 ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hl : 0 ≤ P.lam) (hlH : P.lam ≤ lH) (he : 0 ≤ P.eta) (heH : P.eta ≤ eH) (hD0 : 0 ≤ D)
    {vg vs vb a b : ℝ} (hab : a ≤ b) (hDs : ov P T vg vs vb ≤ D) (hDd : ov P T vg a vb ≤ D)
    (hX : vs - a ≤ X) (hX0 : 0 ≤ X) :
    chanCur P T b vg vs vb - chanCur P T a vg vs vb ≤ Lsl kH lH eH D X * (b - a) := by
  have hba : 0 ≤ b - a := by linarith
  have hMba := mul_le_mul_of_nonneg_right (M_le hk0 hkH hl hlH hD0) hba
  have hNH0 : 0 ≤ kH * D * (1 + lH * X) :=
    mul_nonneg (mul_nonneg (hk0.trans hkH) hD0) (lam_fac_nonneg (hl.trans hlH) hX0)
  have hNH : 0 ≤ (1 + eH) * (kH * D * (1 + lH * X)) * (b - a) :=
    mul_nonneg (mul_nonneg (by linarith) hNH0) hba
  rw [Lsl_split, chanCur_eq, chanCur_eq]
  by_cases ha : vs ≤ a <;> by_cases hb : vs ≤ b
  · simp only [ha, hb, ↓reduceIte]
    have t := core_lip_x hk0 hl hD0 hDs (x1 := a - vs) (x2 := b - vs) (by linarith)
      (by linarith)
    nlinarith [t, hMba, hNH]
  · exfalso
    exact hb (ha.trans hab)
  · simp only [ha, hb, ↓reduceIte]
    rw [not_le] at ha
    have t1 := core_lip_x hk0 hl hD0 hDs (x1 := 0) (x2 := b - vs) le_rfl (by linarith)
    have t2 := core_lip_x hk0 hl hD0 hDd (x1 := 0) (x2 := vs - a) le_rfl (by linarith)
    rw [core_zero_x] at t1 t2
    nlinarith [t1, t2, hMba, hNH]
  · simp only [ha, hb, ↓reduceIte]
    rw [not_le] at ha hb
    have t1 := core_lip_x hk0 hl hD0 hDd (x1 := vs - b) (x2 := vs - a) (by linarith)
      (by linarith)
    have hov := ov_sub_src P T vg vb a b
    have hob : ov P T vg b vb ≤ ov P T vg a vb := by nlinarith [mul_nonneg he hba]
    have t2 := core_lip_d hk0 hl hD0 (x := vs - b) (by linarith) hob hDd
    have hN := N_le hk0 hkH hl hlH hD0 (x := vs - b) (X := X) (by linarith) (by linarith)
    have hη : ov P T vg a vb - ov P T vg b vb ≤ (1 + eH) * (b - a) := by
      rw [hov]
      nlinarith [mul_le_mul_of_nonneg_right heH hba]
    have t3 : Level1T.kT P T * D * (1 + P.lam * (vs - b)) * (ov P T vg a vb - ov P T vg b vb) ≤
        kH * D * (1 + lH * X) * ((1 + eH) * (b - a)) :=
      mul_le_mul hN hη (by linarith) hNH0
    nlinarith [t1, t2, t3, hMba]

theorem chanCur_slope_vs (hk0 : 0 ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hl : 0 ≤ P.lam) (hlH : P.lam ≤ lH) (he : 0 ≤ P.eta) (heH : P.eta ≤ eH) (hD0 : 0 ≤ D)
    {vd vg vb a b : ℝ} (hab : a ≤ b) (hDd : ov P T vg vd vb ≤ D) (hDa : ov P T vg a vb ≤ D)
    (hX : vd - a ≤ X) (hX0 : 0 ≤ X) :
    chanCur P T vd vg a vb - chanCur P T vd vg b vb ≤ Lsl kH lH eH D X * (b - a) := by
  have hba : 0 ≤ b - a := by linarith
  have hMba := mul_le_mul_of_nonneg_right (M_le hk0 hkH hl hlH hD0) hba
  have hNH0 : 0 ≤ kH * D * (1 + lH * X) :=
    mul_nonneg (mul_nonneg (hk0.trans hkH) hD0) (lam_fac_nonneg (hl.trans hlH) hX0)
  have hNH : 0 ≤ (1 + eH) * (kH * D * (1 + lH * X)) * (b - a) :=
    mul_nonneg (mul_nonneg (by linarith) hNH0) hba
  rw [Lsl_split, chanCur_eq, chanCur_eq]
  by_cases ha : a ≤ vd <;> by_cases hb : b ≤ vd
  · simp only [ha, hb, ↓reduceIte]
    have t1 := core_lip_x hk0 hl hD0 hDa (x1 := vd - b) (x2 := vd - a) (by linarith)
      (by linarith)
    have hov := ov_sub_src P T vg vb a b
    have hob : ov P T vg b vb ≤ ov P T vg a vb := by nlinarith [mul_nonneg he hba]
    have t2 := core_lip_d hk0 hl hD0 (x := vd - b) (by linarith) hob hDa
    have hN := N_le hk0 hkH hl hlH hD0 (x := vd - b) (X := X) (by linarith) (by linarith)
    have hη : ov P T vg a vb - ov P T vg b vb ≤ (1 + eH) * (b - a) := by
      rw [hov]
      nlinarith [mul_le_mul_of_nonneg_right heH hba]
    have t3 : Level1T.kT P T * D * (1 + P.lam * (vd - b)) * (ov P T vg a vb - ov P T vg b vb) ≤
        kH * D * (1 + lH * X) * ((1 + eH) * (b - a)) :=
      mul_le_mul hN hη (by linarith) hNH0
    nlinarith [t1, t2, t3, hMba]
  · simp only [ha, hb, ↓reduceIte]
    rw [not_le] at hb
    have t1 := core_lip_x hk0 hl hD0 hDa (x1 := 0) (x2 := vd - a) le_rfl (by linarith)
    have t2 := core_lip_x hk0 hl hD0 hDd (x1 := 0) (x2 := b - vd) le_rfl (by linarith)
    rw [core_zero_x] at t1 t2
    nlinarith [t1, t2, hMba, hNH]
  · exfalso
    exact ha (hab.trans hb)
  · simp only [ha, hb, ↓reduceIte]
    rw [not_le] at ha hb
    have t := core_lip_x hk0 hl hD0 hDd (x1 := a - vd) (x2 := b - vd) (by linarith)
      (by linarith)
    nlinarith [t, hMba, hNH]

theorem chanCur_slope_vg (hk0 : 0 ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hl : 0 ≤ P.lam) (hlH : P.lam ≤ lH) (he : 0 ≤ P.eta) (heH : P.eta ≤ eH) (hD0 : 0 ≤ D)
    {vd vs vb a b : ℝ} (hab : a ≤ b) (hX1 : vd - vs ≤ X) (hX2 : vs - vd ≤ X)
    (hDs : ov P T b vs vb ≤ D) (hDd : ov P T b vd vb ≤ D) :
    |chanCur P T vd b vs vb - chanCur P T vd a vs vb| ≤ Lsl kH lH eH D X * (b - a) := by
  have hba : 0 ≤ b - a := by linarith
  have hX0 : 0 ≤ X := by
    rcases le_total vs vd with h | h <;> linarith
  have hNH0 : 0 ≤ kH * D * (1 + lH * X) :=
    mul_nonneg (mul_nonneg (hk0.trans hkH) hD0) (lam_fac_nonneg (hl.trans hlH) hX0)
  have hMH0 : 0 ≤ kH * D * (1 + 2 * lH * D) :=
    mul_nonneg (mul_nonneg (hk0.trans hkH) hD0) (mfac_nonneg (hl.trans hlH) hD0)
  have hNL : kH * D * (1 + lH * X) * (b - a) ≤ Lsl kH lH eH D X * (b - a) := by
    rw [Lsl_split]
    have h1 := mul_nonneg hMH0 hba
    have h2 := mul_nonneg (mul_nonneg (he.trans heH) hNH0) hba
    nlinarith [h1, h2]
  rw [chanCur_eq, chanCur_eq]
  by_cases ho : vs ≤ vd
  · simp only [ho, ↓reduceIte]
    have hx : 0 ≤ vd - vs := by linarith
    have hov := ov_sub_gate P T vs vb a b
    have hle : ov P T a vs vb ≤ ov P T b vs vb := by linarith
    have m := core_mono_d hk0 hl hx hle
    have t := core_lip_d hk0 hl hD0 hx hle hDs
    have hN := N_le hk0 hkH hl hlH hD0 hx hX1
    have t3 : Level1T.kT P T * D * (1 + P.lam * (vd - vs)) *
        (ov P T b vs vb - ov P T a vs vb) ≤ kH * D * (1 + lH * X) * (b - a) := by
      rw [hov]
      exact mul_le_mul_of_nonneg_right hN hba
    rw [abs_le]
    constructor <;> nlinarith [m, t, t3, hNL, mul_nonneg hNH0 hba]
  · simp only [ho, ↓reduceIte]
    rw [not_le] at ho
    have hx : 0 ≤ vs - vd := by linarith
    have hov := ov_sub_gate P T vd vb a b
    have hle : ov P T a vd vb ≤ ov P T b vd vb := by linarith
    have m := core_mono_d hk0 hl hx hle
    have t := core_lip_d hk0 hl hD0 hx hle hDd
    have hN := N_le hk0 hkH hl hlH hD0 hx hX2
    have t3 : Level1T.kT P T * D * (1 + P.lam * (vs - vd)) *
        (ov P T b vd vb - ov P T a vd vb) ≤ kH * D * (1 + lH * X) * (b - a) := by
      rw [hov]
      exact mul_le_mul_of_nonneg_right hN hba
    rw [abs_le]
    constructor <;> nlinarith [m, t, t3, hNL, mul_nonneg hNH0 hba]

/-- **Route B's device statement.** Conditions: `0 ≤ kT ≤ kH`, `0 ≤ lam ≤ lH`, `0 ≤ eta ≤ eH`,
`D ≥ 0` bounds the overdrive of either orientation on the node box (checked at the two corners
`(vgH, vsL)` and `(vgH, vdL)`, where it is largest), `X` bounds `|vd − vs|` on the box. Then with
`L = Lsl kH lH eH D X = kH·D·((1 + 2·lH·D) + (1 + eH)·(1 + lH·X))`, every one-terminal difference
of `chanCur` on the box is bounded: drain step in `[0, L]`, source step in `[−L, 0]` (current
falls), gate step in `[−L, L]`, each times the step size. The bulk `vb` is fixed. -/
def ChanSlope (P : Level1T.Params) (T vdL vdH vgL vgH vsL vsH vb kH lH eH D X : ℝ) : Prop :=
  0 ≤ Level1T.kT P T → Level1T.kT P T ≤ kH → 0 ≤ P.lam → P.lam ≤ lH → 0 ≤ P.eta →
  P.eta ≤ eH → 0 ≤ D → ov P T vgH vsL vb ≤ D → ov P T vgH vdL vb ≤ D →
  vdH - vsL ≤ X → vsH - vdL ≤ X →
  (∀ vg vs a b, vgL ≤ vg → vg ≤ vgH → vsL ≤ vs → vs ≤ vsH → vdL ≤ a → a ≤ b → b ≤ vdH →
      chanCur P T b vg vs vb - chanCur P T a vg vs vb ≤ Lsl kH lH eH D X * (b - a)) ∧
  (∀ vd vs a b, vdL ≤ vd → vd ≤ vdH → vsL ≤ vs → vs ≤ vsH → vgL ≤ a → a ≤ b → b ≤ vgH →
      |chanCur P T vd b vs vb - chanCur P T vd a vs vb| ≤ Lsl kH lH eH D X * (b - a)) ∧
  (∀ vd vg a b, vdL ≤ vd → vd ≤ vdH → vgL ≤ vg → vg ≤ vgH → vsL ≤ a → a ≤ b → b ≤ vsH →
      chanCur P T vd vg a vb - chanCur P T vd vg b vb ≤ Lsl kH lH eH D X * (b - a))

/-- Route B's device lemma: `ChanSlope` holds for every box and every bound. -/
theorem chanSlope (P : Level1T.Params) (T vdL vdH vgL vgH vsL vsH vb kH lH eH D X : ℝ) :
    ChanSlope P T vdL vdH vgL vgH vsL vsH vb kH lH eH D X := by
  intro hk0 hkH hl hlH he heH hD0 hD1 hD2 hX1 hX2
  refine ⟨?_, ?_, ?_⟩
  · intro vg vs a b _ hg2 hs1 hs2 ha1 hab _
    exact chanCur_slope_vd hk0 hkH hl hlH he heH hD0 hab
      ((ov_le_box he hg2 hs1).trans hD1) ((ov_le_box he hg2 ha1).trans hD2) (by linarith)
      (by linarith)
  · intro vd vs a b hd1 hd2 hs1 hs2 _ hab hg2
    exact chanCur_slope_vg hk0 hkH hl hlH he heH hD0 hab (by linarith) (by linarith)
      ((ov_le_box he hg2 hs1).trans hD1) ((ov_le_box he hg2 hd1).trans hD2)
  · intro vd vg a b hd1 hd2 _ hg2 hs1 hab _
    exact chanCur_slope_vs hk0 hkH hl hlH he heH hD0 hab
      ((ov_le_box he hg2 hd1).trans hD2) ((ov_le_box he hg2 hs1).trans hD1) (by linarith)
      (by linarith)

end chan

/-! ## 3. The slope matrix -/

section matrix

variable {n : ℕ}

/-- The point that agrees with `y'` on coordinates `< j` and with `y` elsewhere. -/
def mix (y y' : Fin n → ℝ) (j : ℕ) : Fin n → ℝ := fun i => if i.val < j then y' i else y i

theorem mix_zero (y y' : Fin n → ℝ) : mix y y' 0 = y := by
  funext i
  simp [mix]

theorem mix_n (y y' : Fin n → ℝ) : mix y y' n = y' := by
  funext i
  simp [mix, i.isLt]

/-- Stepping coordinate `j` from `y j` to `y' j`. -/
theorem mix_succ (y y' : Fin n → ℝ) (j : Fin n) :
    mix y y' (j.val + 1) = Function.update (mix y y' j.val) j (y' j) := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [mix]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [Function.update_of_ne hij]
    simp only [mix]
    by_cases h1 : i.val < j.val
    · have : i.val < j.val + 1 := by omega
      simp [h1, this]
    · have : ¬ i.val < j.val + 1 := by omega
      simp [h1, this]

theorem mix_self (y y' : Fin n → ℝ) (j : Fin n) :
    mix y y' j.val = Function.update (mix y y' j.val) j (y j) := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [mix]
  · rw [Function.update_of_ne hij]

theorem mix_tube {w y y' : Fin n → ℝ} (hy : y ∈ tube w) (hy' : y' ∈ tube w) (j : ℕ) :
    mix y y' j ∈ tube w := fun i => by
  simp only [mix]
  split_ifs
  · exact hy' i
  · exact hy i

/-- The slope matrix of `G` from `y` to `y'`: column `j` is the difference quotient of `G` when
coordinate `j` steps from `y j` to `y' j` (earlier coordinates already at `y'`); `S0` where the
step is zero. -/
noncomputable def slopeM (G : (Fin n → ℝ) → (Fin n → ℝ)) (S0 : Matrix (Fin n) (Fin n) ℝ)
    (y y' : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if y' j = y j then S0 i j
  else (G (mix y y' (j.val + 1)) i - G (mix y y' j.val) i) / (y' j - y j)

theorem slopeM_spec (G : (Fin n → ℝ) → (Fin n → ℝ)) (S0 : Matrix (Fin n) (Fin n) ℝ)
    (y y' : Fin n → ℝ) : G y' - G y = slopeM G S0 y y' *ᵥ (y' - y) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  have hterm : ∀ j : Fin n, slopeM G S0 y y' i j * (y' j - y j) =
      G (mix y y' (j.val + 1)) i - G (mix y y' j.val) i := by
    intro j
    by_cases h : y' j = y j
    · have hm : mix y y' (j.val + 1) = mix y y' j.val := by
        rw [mix_succ, h, ← mix_self y y' j]
      simp only [slopeM, h, ↓reduceIte, hm, sub_self, mul_zero]
    · simp only [slopeM, h, ↓reduceIte]
      exact div_mul_cancel₀ _ (sub_ne_zero.2 h)
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  symm
  calc ∑ j : Fin n, (G (mix y y' (j.val + 1)) i - G (mix y y' j.val) i)
      = ∑ j ∈ Finset.range n, (G (mix y y' (j + 1)) i - G (mix y y' j) i) :=
        Fin.sum_univ_eq_sum_range (fun j => G (mix y y' (j + 1)) i - G (mix y y' j) i) n
    _ = G (mix y y' n) i - G (mix y y' 0) i :=
        Finset.sum_range_sub (fun j => G (mix y y' j) i) n
    _ = G y' i - G y i := by rw [mix_n, mix_zero]

/-- Entry bounds: if along every coordinate `j`, inside the tube, row `i` of `G` rises by
between `Slo i j` and `Shi i j` times the step, every entry of the slope matrix lies in
`[Slo i j, Shi i j]`. -/
theorem slopeM_mem (G : (Fin n → ℝ) → (Fin n → ℝ)) (S0 Slo Shi : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ)
    (hrow : ∀ i j (z : Fin n → ℝ) (a b : ℝ), z ∈ tube w → |a| ≤ w j → |b| ≤ w j → a ≤ b →
      Slo i j * (b - a) ≤ G (Function.update z j b) i - G (Function.update z j a) i ∧
      G (Function.update z j b) i - G (Function.update z j a) i ≤ Shi i j * (b - a))
    (h0 : ∀ i j, Slo i j ≤ S0 i j ∧ S0 i j ≤ Shi i j)
    {y y' : Fin n → ℝ} (hy : y ∈ tube w) (hy' : y' ∈ tube w) (i j : Fin n) :
    Slo i j ≤ slopeM G S0 y y' i j ∧ slopeM G S0 y y' i j ≤ Shi i j := by
  by_cases h : y' j = y j
  · simp only [slopeM, h, ↓reduceIte]
    exact h0 i j
  simp only [slopeM, h, ↓reduceIte]
  have hz : mix y y' j.val ∈ tube w := mix_tube hy hy' _
  have hstep : G (mix y y' (j.val + 1)) i - G (mix y y' j.val) i =
      G (Function.update (mix y y' j.val) j (y' j)) i -
        G (Function.update (mix y y' j.val) j (y j)) i := by
    rw [mix_succ, ← mix_self y y' j]
  rw [hstep]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · -- y' j < y j: step downwards
    obtain ⟨l, u⟩ := hrow i j _ (y' j) (y j) hz (hy' j) (hy j) hlt.le
    have hd : y' j - y j < 0 := by linarith
    constructor
    · rw [le_div_iff_of_neg hd]
      nlinarith [u]
    · rw [div_le_iff_of_neg hd]
      nlinarith [l]
  · obtain ⟨l, u⟩ := hrow i j _ (y j) (y' j) hz (hy j) (hy' j) hgt.le
    have hd : 0 < y' j - y j := by linarith
    constructor
    · rw [le_div_iff₀ hd]
      exact l
    · rw [div_le_iff₀ hd]
      exact u

/-- The interval bound on `|I − C·S|` for `S` within `Sr` of `Sc`, entrywise. -/
theorem one_sub_mul_le (C S Sc Sr : Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ j k, |S j k - Sc j k| ≤ Sr j k) (i k : Fin n) :
    |(1 - C * S) i k| ≤ |(1 - C * Sc) i k| + ∑ j, |C i j| * Sr j k := by
  have hE : (1 - C * S) i k = (1 - C * Sc) i k - ∑ j, C i j * (S j k - Sc j k) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hE]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hS j k) (abs_nonneg _)

/-- **At most one zero in the tube, from coordinate slope bounds.** `Sc`, `Sr`: centre and radius
of the slope intervals `[Slo, Shi]`; `B ≥ |I − C·Sc| + |C|·Sr` with `B·w ≤ q·w`, `q < 1`. -/
theorem unique_of_slope_box (G : (Fin n → ℝ) → (Fin n → ℝ)) (C B Slo Shi : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (q : ℝ) (hq : q < 1)
    (hrow : ∀ i j (z : Fin n → ℝ) (a b : ℝ), z ∈ tube w → |a| ≤ w j → |b| ≤ w j → a ≤ b →
      Slo i j * (b - a) ≤ G (Function.update z j b) i - G (Function.update z j a) i ∧
      G (Function.update z j b) i - G (Function.update z j a) i ≤ Shi i j * (b - a))
    (hlh : ∀ i j, Slo i j ≤ Shi i j)
    (hB : ∀ i k, |(1 - C * Matrix.of (fun j k => (Slo j k + Shi j k) / 2)) i k| +
      ∑ j, |C i j| * ((Shi j k - Slo j k) / 2) ≤ B i k)
    (hBq : ∀ i, (B *ᵥ w) i ≤ q * w i) :
    ∀ y ∈ tube w, ∀ y' ∈ tube w, G y = 0 → G y' = 0 → y' = y := by
  set Sc : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun j k => (Slo j k + Shi j k) / 2) with hSc
  have h0 : ∀ i j, Slo i j ≤ Sc i j ∧ Sc i j ≤ Shi i j := fun i j => by
    have := hlh i j
    simp only [hSc, Matrix.of_apply]
    constructor <;> linarith
  refine Excl.unique_of_slope G C B w hw q hq hBq (slopeM G Sc)
    (fun y _ y' _ => slopeM_spec G Sc y y') (fun y hy y' hy' i k => ?_)
  have hS : ∀ j k, |slopeM G Sc y y' j k - Sc j k| ≤ (Shi j k - Slo j k) / 2 := by
    intro j k
    obtain ⟨l, u⟩ := slopeM_mem G Sc Slo Shi w hrow h0 hy hy' j k
    rw [abs_le]
    simp only [hSc, Matrix.of_apply]
    constructor <;> linarith
  exact (one_sub_mul_le C _ Sc (fun j k => (Shi j k - Slo j k) / 2) hS i k).trans (hB i k)

end matrix

end Net.Slope
