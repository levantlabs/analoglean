import AnalogLean.Net.Dev.Models.Level1BD
import AnalogLean.Net.Mono

/-!
# `Level1BD` as `Level1T`'s `core` (proof side, for the states v2 contract)

In the labelled orientation (`vds ≥ 0`) and for `m ≥ 1`, the `Level1BD` current is `Level1T`'s
`Mono.core` at `k/m`, the DIBL overdrive `a`, `m·vds` and `λ/m` (`id_eq_law`):
`k/(2m)·(1 + λ·vds)·(pos(a)² − pos(a − m·vds)²)`. So `core`'s monotonicity in `k`, `a`, `vds`
and `λ` carries over; `law_anti_m`: the current is non-increasing in `m`. The symmetric channel
`cur` is the law in the orientation its node values select (`cur_eq_law`). Nothing here is
trusted; the model is `AnalogLean/Net/Dev/Models/Level1BD.lean`.
-/

namespace Net.Dev.Level1BD

open Net Net.Mono

/-- The law at `k`, `λ`, `m`, overdrive `a` and `vds = x`. -/
noncomputable def law (k lam m a x : ℝ) : ℝ := core (k / m) a (m * x) (lam / m)

/-- The overdrive with DIBL, spelled out. -/
theorem ov_eq (P : Params) (T : ℝ) (b : Env.Bias) :
    ov P T b = b.vgs - Level1T.vt P.base T b.vsb + P.sigma * b.vds := by
  simp only [ov, vt]
  ring

/-- **The current is the law** (labelled orientation, `m ≥ 1`). -/
theorem id_eq_law (P : Params) (T : ℝ) (b : Env.Bias) (hm : 1 ≤ P.m) :
    id P T b = law (Level1T.kT P.base T) P.base.lam P.m (ov P T b) b.vds := by
  have hm0 : 0 < P.m := by linarith
  have hr : recipM P = 1 / P.m := recipM_eq P (by norm_num; linarith)
  have hvd : b.vds < vdsat P T b ↔ P.m * b.vds < ov P T b := by
    rw [vdsat, hr, mul_one_div, lt_div_iff₀ hm0]
    constructor <;> intro h <;> linarith
  simp only [id, law, core]
  by_cases hd : ov P T b ≤ 0
  · simp only [hd, ↓reduceIte]
  · rw [ite_eq_right hd, ite_eq_right hd]
    by_cases hx : b.vds < vdsat P T b
    · rw [ite_eq_left hx, ite_eq_left (hvd.1 hx), triId]
      field_simp
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hvd.2 h)), satId, hr]
      field_simp

/-- The symmetric channel as the law in the orientation the node values select. -/
theorem cur_eq_law (P : Params) (T vd vg vs vb : ℝ) (hm : 1 ≤ P.m) :
    cur P T vd vg vs vb =
      if vs ≤ vd then
        law (Level1T.kT P.base T) P.base.lam P.m (ov P T (vg - vs, vd - vs, vs - vb)) (vd - vs)
      else
        -law (Level1T.kT P.base T) P.base.lam P.m (ov P T (vg - vd, vs - vd, vd - vb)) (vs - vd) := by
  simp only [cur, id_eq_law P T _ hm]
  rfl

/-- The law without `core`: `k·(1 + λx)·g` with `g` the `m`-dependent factor. -/
noncomputable def gfac (m a x : ℝ) : ℝ :=
  if a ≤ 0 then 0 else if m * x < a then a * x - m * (x * x) / 2 else a * a / (2 * m)

theorem law_eq_gfac (k lam a x : ℝ) {m : ℝ} (hm : 0 < m) :
    law k lam m a x = k * (1 + lam * x) * gfac m a x := by
  have hm0 : m ≠ 0 := hm.ne'
  simp only [law, core, gfac]
  split_ifs
  · ring
  · field_simp
  · field_simp

theorem gfac_anti {a x m1 m2 : ℝ} (hx : 0 ≤ x) (hm1 : 0 < m1) (h12 : m1 ≤ m2) :
    gfac m2 a x ≤ gfac m1 a x := by
  have hm2 : 0 < m2 := lt_of_lt_of_le hm1 h12
  simp only [gfac]
  by_cases ha : a ≤ 0
  · simp only [ha, ↓reduceIte, le_refl]
  rw [ite_eq_right ha, ite_eq_right ha]
  have ha0 : 0 < a := lt_of_not_ge ha
  have hxx : 0 ≤ x * x := mul_nonneg hx hx
  by_cases h2 : m2 * x < a
  · have h1 : m1 * x < a := lt_of_le_of_lt (mul_le_mul_of_nonneg_right h12 hx) h2
    rw [ite_eq_left h2, ite_eq_left h1]
    nlinarith [mul_le_mul_of_nonneg_right h12 hxx]
  · rw [ite_eq_right h2]
    have h2' : a ≤ m2 * x := le_of_not_gt h2
    by_cases h1 : m1 * x < a
    · rw [ite_eq_left h1, div_le_iff₀ (by positivity)]
      -- a²/(2·m2) ≤ a·x/2 ≤ a·x − m1·x²/2
      have hA : a * a ≤ a * (m2 * x) := mul_le_mul_of_nonneg_left h2' ha0.le
      have hB : m1 * (x * x) ≤ a * x := by nlinarith [mul_le_mul_of_nonneg_right h1.le hx]
      nlinarith [mul_le_mul_of_nonneg_left hB hm2.le]
    · rw [ite_eq_right h1]
      exact div_le_div_of_nonneg_left (mul_self_nonneg a) (by positivity)
        (by linarith)

/-- **The current is non-increasing in `m`** (`k ≥ 0`, `λ ≥ 0`, `x ≥ 0`, `0 < m1 ≤ m2`). -/
theorem law_anti_m {k lam a x m1 m2 : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : 0 ≤ x)
    (hm1 : 0 < m1) (h12 : m1 ≤ m2) : law k lam m2 a x ≤ law k lam m1 a x := by
  rw [law_eq_gfac k lam a x (lt_of_lt_of_le hm1 h12), law_eq_gfac k lam a x hm1]
  exact mul_le_mul_of_nonneg_left (gfac_anti hx hm1 h12)
    (mul_nonneg hk (lam_fac_nonneg hl hx))

theorem law_nonneg {k lam m a x : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : 0 ≤ x) (hm : 0 < m) :
    0 ≤ law k lam m a x :=
  core_nonneg (div_nonneg hk hm.le) (div_nonneg hl hm.le) (mul_nonneg hm.le hx)

theorem law_mono_k {k1 k2 lam m a x : ℝ} (hl : 0 ≤ lam) (hx : 0 ≤ x) (hm : 0 < m)
    (h : k1 ≤ k2) : law k1 lam m a x ≤ law k2 lam m a x :=
  core_mono_k (div_nonneg hl hm.le) (mul_nonneg hm.le hx) (div_le_div_of_nonneg_right h hm.le)

theorem law_mono_lam {k l1 l2 m a x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hm : 0 < m)
    (h : l1 ≤ l2) : law k l1 m a x ≤ law k l2 m a x :=
  core_mono_lam (div_nonneg hk hm.le) (mul_nonneg hm.le hx) (div_le_div_of_nonneg_right h hm.le)

theorem law_mono_a {k lam m a1 a2 x : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : 0 ≤ x) (hm : 0 < m)
    (h : a1 ≤ a2) : law k lam m a1 x ≤ law k lam m a2 x :=
  core_mono_d (div_nonneg hk hm.le) (div_nonneg hl hm.le) (mul_nonneg hm.le hx) h

theorem law_mono_x {k lam m a x1 x2 : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : 0 ≤ x1)
    (hm : 0 < m) (h : x1 ≤ x2) : law k lam m a x1 ≤ law k lam m a x2 :=
  core_mono_x (div_nonneg hk hm.le) (div_nonneg hl hm.le) (mul_nonneg hm.le hx)
    (mul_le_mul_of_nonneg_left h hm.le)

/-- **Corner monotonicity in one step**: at the parameter ends and the overdrive and `vds` upper
bounds, the law bounds every value inside. -/
theorem law_le {k lam m a x kH lH mL aH xH : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : 0 ≤ x)
    (hmL : 0 < mL) (hkH : k ≤ kH) (hlH : lam ≤ lH) (hm : mL ≤ m) (ha : a ≤ aH) (hxH : x ≤ xH) :
    law k lam m a x ≤ law kH lH mL aH xH := by
  have hm0 : 0 < m := lt_of_lt_of_le hmL hm
  calc law k lam m a x ≤ law k lam mL a x := law_anti_m hk hl hx hmL hm
    _ ≤ law k lam mL aH x := law_mono_a hk hl hx hmL ha
    _ ≤ law k lam mL aH xH := law_mono_x hk hl hx hmL hxH
    _ ≤ law kH lam mL aH xH := law_mono_k hl (le_trans hx hxH) hmL hkH
    _ ≤ law kH lH mL aH xH := law_mono_lam (le_trans hk hkH) (le_trans hx hxH) hmL hlH

theorem le_law {k lam m a x kL lL mH aL xL : ℝ} (hkL : 0 ≤ kL) (hlL : 0 ≤ lL) (hxL : 0 ≤ xL)
    (hm : 0 < m) (hkL' : kL ≤ k) (hlL' : lL ≤ lam) (hmH : m ≤ mH) (ha : aL ≤ a)
    (hxL' : xL ≤ x) : law kL lL mH aL xL ≤ law k lam m a x := by
  calc law kL lL mH aL xL ≤ law kL lL m aL xL := law_anti_m hkL hlL hxL hm hmH
    _ ≤ law kL lL m a xL := law_mono_a hkL hlL hxL hm ha
    _ ≤ law kL lL m a x := law_mono_x hkL hlL hxL hm hxL'
    _ ≤ law k lL m a x := law_mono_k hlL (le_trans hxL hxL') hm hkL'
    _ ≤ law k lam m a x := law_mono_lam (le_trans hkL hkL') (le_trans hxL hxL') hm hlL'

end Net.Dev.Level1BD
