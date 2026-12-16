import Mathlib
import AnalogLean.Env.Basic
import AnalogLean.Env.Tactic
import AnalogLean.Models.Temp

/-!
# Reference model: Level-1 square law with temperature

SPICE Level-1 with channel-length modulation, a linearised body effect and temperature
dependence of the gain factor and threshold (sign-normalised bias `(vgs, vds, vsb)`; units µA,
V, K, gain factor in µA/V²):

* `kT = k0·theta(T0, T)`, `vt = vt0 − kappa·(T − T0) + eta·vsb`, `d = vgs − vt`;
* `id = 0` if `d ≤ 0`, `kT·(d·vds − vds²/2)·(1 + lam·vds)` if `vds < d`,
  `kT/2·d²·(1 + lam·vds)` otherwise.

`sat` proves that over a parameter range `PRange` and a region box `Box` the model satisfies the
model-independent envelope `envelope R X T` (`Env.Device.Sat`); `stat_of_satEq` gives the static
relation for any bias on the saturation equation.  `gen/models/level1t.py` is the numeric twin.
-/

namespace Level1T

open Env

structure Params where
  k0 : ℝ
  vt0 : ℝ
  lam : ℝ
  eta : ℝ
  kappa : ℝ
  T0 : ℝ

/-- Closed ranges of the process parameters; `kappa` and `T0` are fixed. -/
structure PRange where
  k0Lo : ℝ
  k0Hi : ℝ
  vt0Lo : ℝ
  vt0Hi : ℝ
  lamLo : ℝ
  lamHi : ℝ
  etaLo : ℝ
  etaHi : ℝ
  kappa : ℝ
  T0 : ℝ

/-- Each parameter lies in its closed range; `kappa` and `T0` equal the range's. -/
def Params.In (p : Params) (R : PRange) : Prop :=
  (R.k0Lo ≤ p.k0 ∧ p.k0 ≤ R.k0Hi) ∧ (R.vt0Lo ≤ p.vt0 ∧ p.vt0 ≤ R.vt0Hi) ∧
  (R.lamLo ≤ p.lam ∧ p.lam ≤ R.lamHi) ∧ (R.etaLo ≤ p.eta ∧ p.eta ≤ R.etaHi) ∧
  p.kappa = R.kappa ∧ p.T0 = R.T0

noncomputable def kT (p : Params) (T : ℝ) : ℝ := p.k0 * Temp.theta p.T0 T
def vt (p : Params) (T vsb : ℝ) : ℝ := p.vt0 - p.kappa * (T - p.T0) + p.eta * vsb

/-- Current on the saturation branch, `kT/2·d²·(1 + lam·vds)`. -/
noncomputable def satId (p : Params) (T : ℝ) (b : Bias) : ℝ :=
  kT p T / 2 * ((b.vgs - vt p T b.vsb) * (b.vgs - vt p T b.vsb)) * (1 + p.lam * b.vds)

/-- The reference device: cutoff, triode and saturation branches; `vdsat = vgs − vt`. -/
noncomputable def device (p : Params) (T : ℝ) : Device where
  id b :=
    if b.vgs - vt p T b.vsb ≤ 0 then 0
    else if b.vds < b.vgs - vt p T b.vsb then
      kT p T * ((b.vgs - vt p T b.vsb) * b.vds - b.vds * b.vds / 2) * (1 + p.lam * b.vds)
    else satId p T b
  vdsat b := b.vgs - vt p T b.vsb

/-- The device sits on its saturation equation with current I. -/
def SatEq (p : Params) (T : ℝ) (b : Env.Bias) (I : ℝ) : Prop :=
  0 < b.vgs - vt p T b.vsb ∧
  2 * I = kT p T * ((b.vgs - vt p T b.vsb) * (b.vgs - vt p T b.vsb)) * (1 + p.lam * b.vds)

/-- Region-box inputs shared by the envelope: current range, voltage bounds, margin, theta
bounds (`vsbLo` is `0`). -/
structure Box where
  iLo : ℝ
  iHi : ℝ
  vdsHi : ℝ
  vsbHi : ℝ
  margin : ℝ
  thLo : ℝ
  thHi : ℝ

/-- Envelope of the reference model over `R` and `X` at temperature `T`. -/
@[env_side_simps]
noncomputable def envelope (R : PRange) (X : Box) (T : ℝ) : Envelope where
  iLo := X.iLo
  iHi := X.iHi
  vdsHi := X.vdsHi
  vsbLo := 0
  vsbHi := X.vsbHi
  margin := X.margin
  vtLo := R.vt0Lo - R.kappa * (T - R.T0)
  vtHi := R.vt0Hi - R.kappa * (T - R.T0)
  vtSlopeLo := R.etaLo
  vtSlopeHi := R.etaHi
  kLo := R.k0Lo * X.thLo
  kHi := R.k0Hi * X.thHi * (1 + R.lamHi * X.vdsHi)
  a := 2 * R.k0Lo * X.thLo
  b := 2 * R.k0Hi * X.thHi * (1 + R.lamHi * X.vdsHi)
  rLo := R.lamLo / (1 + R.lamHi * X.vdsHi)
  rHi := R.lamHi
  eLo := R.etaLo
  eHi := R.etaHi

/-- Numeric side conditions on the ranges, the box and the temperature range `[Tlo, Thi]`. -/
structure Fits (R : PRange) (X : Box) (Tlo Thi : ℝ) : Prop where
  k0Lo_nonneg : 0 ≤ R.k0Lo
  lamLo_nonneg : 0 ≤ R.lamLo
  T0_pos : 0 < R.T0
  Tlo_pos : 0 < Tlo
  margin_pos : 0 < X.margin
  thLo_nonneg : 0 ≤ X.thLo
  thHi_nonneg : 0 ≤ X.thHi
  thLo_cube : X.thLo * X.thLo * Thi ^ 3 ≤ R.T0 ^ 3
  thHi_cube : R.T0 ^ 3 ≤ X.thHi * X.thHi * Tlo ^ 3

/-- Gain-factor bounds: `0 ≤ kT`, `k0Lo·thLo ≤ kT ≤ k0Hi·thHi`. -/
private theorem kT_bounds (p : Params) (R : PRange) (X : Box) (Tlo Thi T : ℝ)
    (hp : p.In R) (hf : Fits R X Tlo Thi) (hT : Tlo ≤ T ∧ T ≤ Thi) :
    0 ≤ kT p T ∧ R.k0Lo * X.thLo ≤ kT p T ∧ kT p T ≤ R.k0Hi * X.thHi := by
  obtain ⟨⟨hk1, hk2⟩, -, -, -, -, hT0⟩ := hp
  have hth := Temp.theta_bounds hf.T0_pos hf.Tlo_pos hT hf.thLo_nonneg hf.thHi_nonneg
    hf.thLo_cube hf.thHi_cube
  have hth0 : 0 < Temp.theta p.T0 T :=
    Temp.theta_pos (hT0 ▸ hf.T0_pos) (lt_of_lt_of_le hf.Tlo_pos hT.1)
  rw [← hT0] at hth
  have hk0 : 0 ≤ p.k0 := le_trans hf.k0Lo_nonneg hk1
  unfold kT
  refine ⟨mul_nonneg hk0 hth0.le, ?_, ?_⟩
  · exact mul_le_mul hk1 hth.1 hf.thLo_nonneg hk0
  · exact mul_le_mul hk2 hth.2 hth0.le (le_trans hk0 hk2)

/-- Channel-length factor bounds: `1 ≤ 1 + lam·vds ≤ 1 + lamHi·vdsHi`. -/
private theorem s_bounds (p : Params) (R : PRange) (X : Box) (Tlo Thi vds : ℝ)
    (hp : p.In R) (hf : Fits R X Tlo Thi) (h0 : 0 ≤ vds) (h1 : vds ≤ X.vdsHi) :
    1 ≤ 1 + p.lam * vds ∧ 1 + p.lam * vds ≤ 1 + R.lamHi * X.vdsHi := by
  obtain ⟨-, -, ⟨hl1, hl2⟩, -⟩ := hp
  have hl0 : 0 ≤ p.lam := le_trans hf.lamLo_nonneg hl1
  constructor
  · linarith [mul_nonneg hl0 h0]
  · linarith [mul_le_mul hl2 h1 h0 (le_trans hl0 hl2)]

theorem stat_of_satEq (p : Params) (R : PRange) (X : Box) (Tlo Thi T : ℝ)
    (hp : p.In R) (hf : Fits R X Tlo Thi) (hT : Tlo ≤ T ∧ T ≤ Thi)
    (b : Env.Bias) (I : ℝ) (he : SatEq p T b I)
    (hds : 0 ≤ b.vds ∧ b.vds ≤ X.vdsHi) (hsb : 0 ≤ b.vsb) :
    (envelope R X T).Stat b I ((device p T).vdsat b) := by
  obtain ⟨hk0, hkLo, hkHi⟩ := kT_bounds p R X Tlo Thi T hp hf hT
  obtain ⟨hs1, hs2⟩ := s_bounds p R X Tlo Thi b.vds hp hf hds.1 hds.2
  obtain ⟨hd, hI⟩ := he
  obtain ⟨-, ⟨hv1, hv2⟩, -, ⟨he1, he2⟩, hkap, hT0⟩ := hp
  set d := b.vgs - vt p T b.vsb with hd_def
  set s := 1 + p.lam * b.vds
  have hdd : 0 ≤ d * d := mul_self_nonneg d
  have hvd : b.vgs - d = vt p T b.vsb := by rw [hd_def]; ring
  have hks : R.k0Lo * X.thLo ≤ kT p T * s := by nlinarith
  have hks' : kT p T * s ≤ R.k0Hi * X.thHi * (1 + R.lamHi * X.vdsHi) := by
    have : 0 ≤ R.k0Hi * X.thHi := le_trans hk0 hkHi
    calc kT p T * s ≤ R.k0Hi * X.thHi * s := mul_le_mul_of_nonneg_right hkHi (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs2 this
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · show R.vt0Lo - R.kappa * (T - R.T0) + R.etaLo * b.vsb ≤ b.vgs - d
    rw [hvd, vt, hkap, hT0]
    linarith [mul_le_mul_of_nonneg_right he1 hsb]
  · show b.vgs - d ≤ R.vt0Hi - R.kappa * (T - R.T0) + R.etaHi * b.vsb
    rw [hvd, vt, hkap, hT0]
    linarith [mul_le_mul_of_nonneg_right he2 hsb]
  · show R.k0Lo * X.thLo * (d * d) ≤ 2 * I
    rw [hI]
    linarith [mul_le_mul_of_nonneg_right hks hdd]
  · show 2 * I ≤ R.k0Hi * X.thHi * (1 + R.lamHi * X.vdsHi) * (d * d)
    rw [hI]
    linarith [mul_le_mul_of_nonneg_right hks' hdd]

theorem id_of_satEq_of_head (p : Params) (T : ℝ) (b : Env.Bias) (I : ℝ) (he : SatEq p T b I)
    (hh : (device p T).vdsat b ≤ b.vds) : (device p T).id b = I := by
  obtain ⟨hd, hI⟩ := he
  simp only [device] at hh ⊢
  rw [ite_eq_right (not_le.mpr hd), ite_eq_right (not_lt.mpr hh), satId]
  linarith

/-- The saturation polynomial has the derivative given by the math reference. -/
private theorem satId_hasFDerivAt (p : Params) (T : ℝ) (b : Bias) :
    ∃ f' : Bias →L[ℝ] ℝ, HasFDerivAt (satId p T) f' b ∧
      f' (1, 0, 0) = kT p T * (b.vgs - vt p T b.vsb) * (1 + p.lam * b.vds) ∧
      f' (0, 1, 0) = kT p T / 2 * ((b.vgs - vt p T b.vsb) * (b.vgs - vt p T b.vsb)) * p.lam ∧
      f' (0, 0, 1) =
        -(p.eta * (kT p T * (b.vgs - vt p T b.vsb) * (1 + p.lam * b.vds))) := by
  have h2 : HasFDerivAt (fun x : Bias => x.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) b :=
    hasFDerivAt_snd
  have hd : HasFDerivAt (fun x : Bias => x.1 - (p.vt0 - p.kappa * (T - p.T0) + p.eta * x.2.2))
      _ b :=
    hasFDerivAt_fst.sub ((h2.snd.const_mul p.eta).const_add _)
  have hs : HasFDerivAt (fun x : Bias => 1 + p.lam * x.2.1) _ b :=
    (h2.fst.const_mul p.lam).const_add 1
  have h := ((hd.mul hd).const_mul (kT p T / 2)).mul hs
  refine ⟨_, h, ?_, ?_, ?_⟩ <;>
    simp [Bias.vgs, Bias.vds, Bias.vsb, vt] <;> ring

theorem sat (p : Params) (R : PRange) (X : Box) (Tlo Thi T : ℝ)
    (hp : p.In R) (hf : Fits R X Tlo Thi) (hT : Tlo ≤ T ∧ T ≤ Thi) :
    (device p T).Sat (envelope R X T) := by
  apply Device.sat_of_hasFDerivAt
  intro b hb
  obtain ⟨hstat, hhead, hvds, hsb, -, -, -⟩ := hb
  have hd : 0 < b.vgs - vt p T b.vsb := hstat.d_pos
  have hm := hf.margin_pos
  change b.vgs - vt p T b.vsb + X.margin < b.vds at hhead
  change b.vds < X.vdsHi at hvds
  change (0 : ℝ) ≤ b.vsb at hsb
  -- The saturation branch holds on an open neighbourhood of `b`.
  have hcd : Continuous (fun x : Bias => x.vgs - vt p T x.vsb) := by
    simp only [Bias.vgs, Bias.vsb, vt]; fun_prop
  have hcv : Continuous (fun x : Bias => x.vds) := by simp only [Bias.vds]; fun_prop
  have hU : IsOpen ({x : Bias | 0 < x.vgs - vt p T x.vsb} ∩
      {x : Bias | x.vgs - vt p T x.vsb < x.vds}) :=
    (isOpen_lt continuous_const hcd).inter (isOpen_lt hcd hcv)
  have hev : (device p T).id =ᶠ[nhds b] satId p T := by
    filter_upwards [hU.mem_nhds ⟨hd, show b.vgs - vt p T b.vsb < b.vds by linarith⟩] with x hx
    simp only [device]
    rw [ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_lt.mpr hx.2.le)]
  obtain ⟨f', hf', h1, h2, h3⟩ := satId_hasFDerivAt p T b
  refine ⟨f', hf'.congr_of_eventuallyEq hev, ?_⟩
  have hI : (device p T).id b = satId p T b := hev.eq_of_nhds
  rw [hI, h1, h2, h3, neg_neg]
  -- Bounds on the gain factor and the channel-length factor.
  obtain ⟨hk0, hkLo, hkHi⟩ := kT_bounds p R X Tlo Thi T hp hf hT
  obtain ⟨hs1, hs2⟩ := s_bounds p R X Tlo Thi b.vds hp hf (by linarith) hvds.le
  obtain ⟨-, -, ⟨hl1, hl2⟩, ⟨he1, he2⟩, -⟩ := hp
  set d := b.vgs - vt p T b.vsb
  set s := 1 + p.lam * b.vds
  set sHi := 1 + R.lamHi * X.vdsHi
  have hdd : 0 ≤ d * d := mul_self_nonneg d
  have hI' : satId p T b = kT p T / 2 * (d * d) * s := rfl
  have hl0 : 0 ≤ p.lam := le_trans hf.lamLo_nonneg hl1
  have hI0 : 0 ≤ satId p T b := by
    rw [hI']; exact mul_nonneg (mul_nonneg (by linarith) hdd) (by linarith)
  have hgm : 0 ≤ kT p T * d * s := mul_nonneg (mul_nonneg hk0 hd.le) (by linarith)
  -- `gm² = 2·kT·s·I`
  have hsq : kT p T * d * s * (kT p T * d * s) = 2 * (kT p T * s) * satId p T b := by
    rw [hI']; ring
  have hks : R.k0Lo * X.thLo ≤ kT p T * s := by nlinarith
  have hks' : kT p T * s ≤ R.k0Hi * X.thHi * sHi := by
    have : 0 ≤ R.k0Hi * X.thHi := le_trans hk0 hkHi
    calc kT p T * s ≤ R.k0Hi * X.thHi * s := mul_le_mul_of_nonneg_right hkHi (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs2 this
  have hkdd : 0 ≤ kT p T / 2 * (d * d) := mul_nonneg (by linarith) hdd
  refine ⟨hgm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 2 * R.k0Lo * X.thLo * satId p T b ≤ _
    rw [hsq]; linarith [mul_le_mul_of_nonneg_right hks hI0]
  · show _ ≤ 2 * R.k0Hi * X.thHi * sHi * satId p T b
    rw [hsq]; linarith [mul_le_mul_of_nonneg_right hks' hI0]
  · show R.lamLo / sHi * satId p T b ≤ kT p T / 2 * (d * d) * p.lam
    have hsH : 0 < sHi := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hsH]
    rw [hI']
    -- `lamLo·(kd·s) ≤ lam·kd·s ≤ lam·kd·sHi` with `kd = kT/2·d²`
    have e1 := mul_le_mul_of_nonneg_right hl1 (mul_nonneg hkdd (by linarith : (0 : ℝ) ≤ s))
    have e2 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hkdd hl0)
    linarith
  · show kT p T / 2 * (d * d) * p.lam ≤ R.lamHi * satId p T b
    rw [hI']
    have e1 := mul_le_mul_of_nonneg_left hl2 hkdd
    have e2 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hkdd (le_trans hl0 hl2))
    linarith
  · exact mul_le_mul_of_nonneg_right he1 hgm
  · exact mul_le_mul_of_nonneg_right he2 hgm

end Level1T
