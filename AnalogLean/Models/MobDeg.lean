import Mathlib
import AnalogLean.Env.Basic
import AnalogLean.Env.Tactic
import AnalogLean.Models.Temp

/-!
# Second model: Level-1 with mobility degradation and temperature

The reference model (`Level1T`) with the square-law current divided by a mobility-degradation
factor `q = 1 + thetaMob·d` (sign-normalised bias `(vgs, vds, vsb)`; units µA, V, K, gain factor
in µA/V², `thetaMob` in 1/V):

* `kT = k0·theta(T0, T)`, `vt = vt0 − kappa·(T − T0) + eta·vsb`, `d = vgs − vt`;
* `id = 0` if `d ≤ 0`, `kT·(d·vds − vds²/2)/q·(1 + lam·vds)` if `vds < d`,
  `kT/2·d²/q·(1 + lam·vds)` otherwise (continuous at `vds = d`).

In saturation `gm = kT·s·d·(2 + thetaMob·d)/(2q²)` (`s = 1 + lam·vds`), `gds·s = lam·I` and
`gmb = eta·gm`.  Since `gm²/I = kT·s·(1 + q)²/(2q³)` and `2I/d² = kT·s/q` depend on `d`, the
envelope uses a cap `dMax` on `d` (a `Box` field): `Fits.dMax_fit`,
`2·iHi·(1 + thetaMobHi·dMax) ≤ k0Lo·thLo·dMax²`, forces `d ≤ dMax` for every current up to
`iHi`, so `1 ≤ q ≤ qM = 1 + thetaMobHi·dMax`.  Envelope constants (the others as `Level1T`):
`kLo = k0Lo·thLo/qM` and `a = 2·k0Lo·thLo/qM²` (from `(1 + q)² ≥ 4q`); `b = 2·kHi` from
`(1 + q)² ≤ 4q³`.

`sat` proves the model satisfies `envelope R X T` (`Env.Device.Sat`); `stat_of_satEq` gives the
static relation for a bias on the saturation equation whose current is at most `iHi` (the extra
hypothesis compared with `Level1T.stat_of_satEq`: without a current cap `d` is unbounded and no
`kLo > 0` holds).  `gen/models/mobdeg.py` is the numeric twin.
-/

namespace MobDeg

open Env

structure Params where
  k0 : ℝ
  vt0 : ℝ
  lam : ℝ
  eta : ℝ
  thetaMob : ℝ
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
  thetaMobLo : ℝ
  thetaMobHi : ℝ
  kappa : ℝ
  T0 : ℝ

/-- Each parameter lies in its closed range; `kappa` and `T0` equal the range's. -/
def Params.In (p : Params) (R : PRange) : Prop :=
  (R.k0Lo ≤ p.k0 ∧ p.k0 ≤ R.k0Hi) ∧ (R.vt0Lo ≤ p.vt0 ∧ p.vt0 ≤ R.vt0Hi) ∧
  (R.lamLo ≤ p.lam ∧ p.lam ≤ R.lamHi) ∧ (R.etaLo ≤ p.eta ∧ p.eta ≤ R.etaHi) ∧
  (R.thetaMobLo ≤ p.thetaMob ∧ p.thetaMob ≤ R.thetaMobHi) ∧
  p.kappa = R.kappa ∧ p.T0 = R.T0

noncomputable def kT (p : Params) (T : ℝ) : ℝ := p.k0 * Temp.theta p.T0 T
def vt (p : Params) (T vsb : ℝ) : ℝ := p.vt0 - p.kappa * (T - p.T0) + p.eta * vsb

/-- Current on the saturation branch, `kT/2·d²/(1 + thetaMob·d)·(1 + lam·vds)`. -/
noncomputable def satId (p : Params) (T : ℝ) (b : Bias) : ℝ :=
  kT p T / 2 * ((b.vgs - vt p T b.vsb) * (b.vgs - vt p T b.vsb)) /
    (1 + p.thetaMob * (b.vgs - vt p T b.vsb)) * (1 + p.lam * b.vds)

/-- The device: cutoff, triode and saturation branches; `vdsat = vgs − vt`. -/
noncomputable def device (p : Params) (T : ℝ) : Device where
  id b :=
    if b.vgs - vt p T b.vsb ≤ 0 then 0
    else if b.vds < b.vgs - vt p T b.vsb then
      kT p T * ((b.vgs - vt p T b.vsb) * b.vds - b.vds * b.vds / 2) /
        (1 + p.thetaMob * (b.vgs - vt p T b.vsb)) * (1 + p.lam * b.vds)
    else satId p T b
  vdsat b := b.vgs - vt p T b.vsb

/-- The device sits on its saturation equation with current I (multiplied out). -/
def SatEq (p : Params) (T : ℝ) (b : Env.Bias) (I : ℝ) : Prop :=
  0 < b.vgs - vt p T b.vsb ∧
  2 * I * (1 + p.thetaMob * (b.vgs - vt p T b.vsb)) =
    kT p T * ((b.vgs - vt p T b.vsb) * (b.vgs - vt p T b.vsb)) * (1 + p.lam * b.vds)

/-- Region-box inputs shared by the envelope: current range, voltage bounds, margin, theta
bounds (`vsbLo` is `0`) and the saturation-voltage cap `dMax`. -/
structure Box where
  iLo : ℝ
  iHi : ℝ
  vdsHi : ℝ
  vsbHi : ℝ
  margin : ℝ
  thLo : ℝ
  thHi : ℝ
  dMax : ℝ

/-- Envelope of the model over `R` and `X` at temperature `T`. -/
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
  kLo := R.k0Lo * X.thLo / (1 + R.thetaMobHi * X.dMax)
  kHi := R.k0Hi * X.thHi * (1 + R.lamHi * X.vdsHi)
  a := 2 * R.k0Lo * X.thLo / ((1 + R.thetaMobHi * X.dMax) * (1 + R.thetaMobHi * X.dMax))
  b := 2 * R.k0Hi * X.thHi * (1 + R.lamHi * X.vdsHi)
  rLo := R.lamLo / (1 + R.lamHi * X.vdsHi)
  rHi := R.lamHi
  eLo := R.etaLo
  eHi := R.etaHi

/-- Numeric side conditions on the ranges, the box and the temperature range `[Tlo, Thi]`. -/
structure Fits (R : PRange) (X : Box) (Tlo Thi : ℝ) : Prop where
  k0Lo_pos : 0 < R.k0Lo
  lamLo_nonneg : 0 ≤ R.lamLo
  thetaMobLo_nonneg : 0 ≤ R.thetaMobLo
  T0_pos : 0 < R.T0
  Tlo_pos : 0 < Tlo
  margin_pos : 0 < X.margin
  thLo_pos : 0 < X.thLo
  thHi_nonneg : 0 ≤ X.thHi
  thLo_cube : X.thLo * X.thLo * Thi ^ 3 ≤ R.T0 ^ 3
  thHi_cube : R.T0 ^ 3 ≤ X.thHi * X.thHi * Tlo ^ 3
  dMax_pos : 0 < X.dMax
  /-- Forces `d ≤ dMax` for every current up to `iHi` (see `d_le_dMax`). -/
  dMax_fit : 2 * X.iHi * (1 + R.thetaMobHi * X.dMax) ≤ R.k0Lo * X.thLo * (X.dMax * X.dMax)

/-- Gain-factor bounds: `0 ≤ kT`, `k0Lo·thLo ≤ kT ≤ k0Hi·thHi`. -/
private theorem kT_bounds (p : Params) (R : PRange) (X : Box) (Tlo Thi T : ℝ)
    (hp : p.In R) (hf : Fits R X Tlo Thi) (hT : Tlo ≤ T ∧ T ≤ Thi) :
    0 ≤ kT p T ∧ R.k0Lo * X.thLo ≤ kT p T ∧ kT p T ≤ R.k0Hi * X.thHi := by
  obtain ⟨⟨hk1, hk2⟩, -, -, -, -, -, hT0⟩ := hp
  have hth := Temp.theta_bounds hf.T0_pos hf.Tlo_pos hT hf.thLo_pos.le hf.thHi_nonneg
    hf.thLo_cube hf.thHi_cube
  have hth0 : 0 < Temp.theta p.T0 T :=
    Temp.theta_pos (hT0 ▸ hf.T0_pos) (lt_of_lt_of_le hf.Tlo_pos hT.1)
  rw [← hT0] at hth
  have hk0 : 0 ≤ p.k0 := le_trans hf.k0Lo_pos.le hk1
  unfold kT
  refine ⟨mul_nonneg hk0 hth0.le, ?_, ?_⟩
  · exact mul_le_mul hk1 hth.1 hf.thLo_pos.le hk0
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

/-- The current cap bounds the saturation voltage: from `2·I·(1 + t·d) = A·d²` with
`K ≤ A`, `I ≤ iHi` and `2·iHi·(1 + tH·dM) ≤ K·dM²` follows `d ≤ dM`. -/
private theorem d_le_dMax {K A I d t tH iHi dM : ℝ} (hK : 0 < K) (hKA : K ≤ A) (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht : t ≤ tH) (hdM : 0 < dM)
    (hfit : 2 * iHi * (1 + tH * dM) ≤ K * (dM * dM)) (hI : I ≤ iHi)
    (he : 2 * I * (1 + t * d) = A * (d * d)) : d ≤ dM := by
  have hq : 0 < 1 + t * d := by positivity
  have hdd : 0 ≤ d * d := mul_self_nonneg d
  have hI0 : 0 ≤ I := by
    have h2 : 0 ≤ 2 * I * (1 + t * d) := by rw [he]; exact mul_nonneg (by linarith) hdd
    have := (mul_nonneg_iff_of_pos_right hq).mp h2
    linarith
  have hKd : K * (d * d) ≤ 2 * I * (1 + t * d) := by
    rw [he]; exact mul_le_mul_of_nonneg_right hKA hdd
  have htd : t * d ≤ tH * d := mul_le_mul_of_nonneg_right ht hd.le
  have hup : 2 * I * (1 + t * d) ≤ 2 * iHi * (1 + tH * d) := by
    have e1 : 2 * I * (1 + t * d) ≤ 2 * I * (1 + tH * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : 2 * I * (1 + tH * d) ≤ 2 * iHi * (1 + tH * d) :=
      mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
    linarith
  have hA : K * (d * d) ≤ 2 * iHi * (1 + tH * d) := le_trans hKd hup
  by_contra hc
  have hlt : dM < d := not_le.mp hc
  have P1 := mul_le_mul_of_nonneg_left hA hdM.le
  have P2 := mul_le_mul_of_nonneg_left hfit hd.le
  have P3 : 0 < K * d * dM * (d - dM) :=
    mul_pos (mul_pos (mul_pos hK hd) hdM) (by linarith)
  have P4 : 0 ≤ iHi * (d - dM) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- `1 ≤ q ≤ qM` for `q = 1 + t·d`, `qM = 1 + tH·dM`. -/
private theorem q_bounds {t tH d dM : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ tH) (hd : 0 ≤ d)
    (hdM : d ≤ dM) : 1 ≤ 1 + t * d ∧ 1 + t * d ≤ 1 + tH * dM := by
  constructor
  · linarith [mul_nonneg ht0 hd]
  · linarith [mul_le_mul ht hdM hd (le_trans ht0 ht)]

/-- Static current bounds from `2·I·q = A·d²`, `K ≤ A ≤ B`, `1 ≤ q ≤ qM`. -/
private theorem cur_bounds {K A B I d q qM : ℝ} (hK : 0 ≤ K) (hKA : K ≤ A) (hAB : A ≤ B)
    (hq1 : 1 ≤ q) (hqM : q ≤ qM) (he : 2 * I * q = A * (d * d)) :
    K / qM * (d * d) ≤ 2 * I ∧ 2 * I ≤ B * (d * d) := by
  have hdd : 0 ≤ d * d := mul_self_nonneg d
  have hA0 : 0 ≤ A := le_trans hK hKA
  have hI0 : 0 ≤ 2 * I := by
    have h2 : 0 ≤ 2 * I * q := by rw [he]; exact mul_nonneg hA0 hdd
    exact (mul_nonneg_iff_of_pos_right (by linarith)).mp h2
  have hKd : K * (d * d) ≤ A * (d * d) := mul_le_mul_of_nonneg_right hKA hdd
  have hBd : A * (d * d) ≤ B * (d * d) := mul_le_mul_of_nonneg_right hAB hdd
  have e1 : 2 * I * q ≤ 2 * I * qM := mul_le_mul_of_nonneg_left hqM hI0
  have e2 : 2 * I * 1 ≤ 2 * I * q := mul_le_mul_of_nonneg_left hq1 hI0
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  · linarith

theorem stat_of_satEq (p : Params) (R : PRange) (X : Box) (Tlo Thi T : ℝ)
    (hp : p.In R) (hf : Fits R X Tlo Thi) (hT : Tlo ≤ T ∧ T ≤ Thi)
    (b : Env.Bias) (I : ℝ) (he : SatEq p T b I)
    (hds : 0 ≤ b.vds ∧ b.vds ≤ X.vdsHi) (hsb : 0 ≤ b.vsb) (hI : I ≤ X.iHi) :
    (envelope R X T).Stat b I ((device p T).vdsat b) := by
  obtain ⟨hk0, hkLo, hkHi⟩ := kT_bounds p R X Tlo Thi T hp hf hT
  obtain ⟨hs1, hs2⟩ := s_bounds p R X Tlo Thi b.vds hp hf hds.1 hds.2
  obtain ⟨hd, hI'⟩ := he
  obtain ⟨-, ⟨hv1, hv2⟩, -, ⟨he1, he2⟩, ⟨ht1, ht2⟩, hkap, hT0⟩ := hp
  set d := b.vgs - vt p T b.vsb with hd_def
  set s := 1 + p.lam * b.vds
  have hvd : b.vgs - d = vt p T b.vsb := by rw [hd_def]; ring
  have hks : R.k0Lo * X.thLo ≤ kT p T * s := by nlinarith
  have hks' : kT p T * s ≤ R.k0Hi * X.thHi * (1 + R.lamHi * X.vdsHi) := by
    have : 0 ≤ R.k0Hi * X.thHi := le_trans hk0 hkHi
    calc kT p T * s ≤ R.k0Hi * X.thHi * s := mul_le_mul_of_nonneg_right hkHi (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs2 this
  have ht0 : 0 ≤ p.thetaMob := le_trans hf.thetaMobLo_nonneg ht1
  have he' : 2 * I * (1 + p.thetaMob * d) = kT p T * s * (d * d) := by rw [hI']; ring
  have hdM : d ≤ X.dMax := d_le_dMax (mul_pos hf.k0Lo_pos hf.thLo_pos) hks hd ht0 ht2
    hf.dMax_pos hf.dMax_fit hI he'
  obtain ⟨hq1, hqM⟩ := q_bounds ht0 ht2 hd.le hdM
  obtain ⟨hc1, hc2⟩ := cur_bounds (mul_pos hf.k0Lo_pos hf.thLo_pos).le hks hks' hq1 hqM he'
  refine ⟨hd, ?_, ?_, hc1, hc2⟩
  · show R.vt0Lo - R.kappa * (T - R.T0) + R.etaLo * b.vsb ≤ b.vgs - d
    rw [hvd, vt, hkap, hT0]
    linarith [mul_le_mul_of_nonneg_right he1 hsb]
  · show b.vgs - d ≤ R.vt0Hi - R.kappa * (T - R.T0) + R.etaHi * b.vsb
    rw [hvd, vt, hkap, hT0]
    linarith [mul_le_mul_of_nonneg_right he2 hsb]

theorem id_of_satEq_of_head (p : Params) (T : ℝ) (b : Env.Bias) (I : ℝ) (he : SatEq p T b I)
    (hh : (device p T).vdsat b ≤ b.vds) (ht : 0 ≤ p.thetaMob) : (device p T).id b = I := by
  obtain ⟨hd, hI⟩ := he
  simp only [device] at hh ⊢
  rw [ite_eq_right (not_le.mpr hd), ite_eq_right (not_lt.mpr hh), satId]
  have hq : 0 < 1 + p.thetaMob * (b.vgs - vt p T b.vsb) := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff hq.ne']
  linarith

/-- The saturation current has the derivative given in the module docstring. -/
private theorem satId_hasFDerivAt (p : Params) (T : ℝ) (b : Bias)
    (hq : 1 + p.thetaMob * (b.vgs - vt p T b.vsb) ≠ 0) :
    ∃ f' : Bias →L[ℝ] ℝ, HasFDerivAt (satId p T) f' b ∧
      f' (1, 0, 0) = kT p T * (1 + p.lam * b.vds) * (b.vgs - vt p T b.vsb) *
        (2 + p.thetaMob * (b.vgs - vt p T b.vsb)) /
        (2 * ((1 + p.thetaMob * (b.vgs - vt p T b.vsb)) *
          (1 + p.thetaMob * (b.vgs - vt p T b.vsb)))) ∧
      f' (0, 1, 0) = kT p T / 2 * ((b.vgs - vt p T b.vsb) * (b.vgs - vt p T b.vsb)) /
        (1 + p.thetaMob * (b.vgs - vt p T b.vsb)) * p.lam ∧
      f' (0, 0, 1) = -(p.eta * (kT p T * (1 + p.lam * b.vds) * (b.vgs - vt p T b.vsb) *
        (2 + p.thetaMob * (b.vgs - vt p T b.vsb)) /
        (2 * ((1 + p.thetaMob * (b.vgs - vt p T b.vsb)) *
          (1 + p.thetaMob * (b.vgs - vt p T b.vsb)))))) := by
  have h2 : HasFDerivAt (fun x : Bias => x.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) b :=
    hasFDerivAt_snd
  have hd : HasFDerivAt (fun x : Bias => x.1 - (p.vt0 - p.kappa * (T - p.T0) + p.eta * x.2.2))
      _ b :=
    hasFDerivAt_fst.sub ((h2.snd.const_mul p.eta).const_add _)
  have hs : HasFDerivAt (fun x : Bias => 1 + p.lam * x.2.1) _ b :=
    (h2.fst.const_mul p.lam).const_add 1
  have hqd := (hd.const_mul p.thetaMob).const_add 1
  have hq' : (1 + p.thetaMob * (b.1 - (p.vt0 - p.kappa * (T - p.T0) + p.eta * b.2.2))) ≠ 0 := by
    simpa [Bias.vgs, Bias.vsb, vt] using hq
  have hinv := (hasDerivAt_inv hq').comp_hasFDerivAt b hqd
  have h := (((hd.mul hd).const_mul (kT p T / 2)).mul hinv).mul hs
  have hfun : satId p T = (fun x : Bias => kT p T / 2 *
      ((x.1 - (p.vt0 - p.kappa * (T - p.T0) + p.eta * x.2.2)) *
        (x.1 - (p.vt0 - p.kappa * (T - p.T0) + p.eta * x.2.2)))) *
      ((fun y : ℝ => y⁻¹) ∘ (fun x : Bias =>
        1 + p.thetaMob * (x.1 - (p.vt0 - p.kappa * (T - p.T0) + p.eta * x.2.2)))) *
      (fun x : Bias => 1 + p.lam * x.2.1) := by
    funext x
    simp only [satId, Bias.vgs, Bias.vds, Bias.vsb, vt, Pi.mul_apply, Function.comp_apply]
    rw [div_eq_mul_inv]
  rw [hfun]
  refine ⟨_, h, ?_, ?_, ?_⟩
  · simp [Bias.vgs, Bias.vds, Bias.vsb, vt]
    field_simp
    ring
  · simp [Bias.vgs, Bias.vsb, vt]
    field_simp
    exact Or.inl trivial
  · simp [Bias.vgs, Bias.vds, Bias.vsb, vt]
    field_simp
    ring

/-- Small-signal gain bounds from `2·I·q = A·d²` and `2·g·q² = A·d·(1 + q)` (`g = gm`):
`(1 + q)² ≥ 4q` gives `2K/qM²·I ≤ g²`, `(1 + q)² ≤ 4q³` gives `g² ≤ 2B·I`. -/
private theorem gm_sq_bounds {K A B d q qM I g : ℝ} (hK : 0 ≤ K) (hKA : K ≤ A) (hAB : A ≤ B)
    (hq1 : 1 ≤ q) (hqM : q ≤ qM) (hI : 2 * I * q = A * (d * d))
    (hg : 2 * g * (q * q) = A * d * (1 + q)) :
    K * 2 / (qM * qM) * I ≤ g * g ∧ g * g ≤ 2 * B * I := by
  have hq0 : 0 < q := by linarith
  have hqM0 : 0 < qM := by linarith
  have hA0 : 0 ≤ A := le_trans hK hKA
  have hX0 : 0 ≤ A * (d * d) := mul_nonneg hA0 (mul_self_nonneg d)
  have h4 : 0 < 4 * (q * q * q * q) := by positivity
  have hsq : q * q ≤ qM * qM := mul_self_le_mul_self hq0.le hqM
  have hlo : 4 * q ≤ (1 + q) * (1 + q) := by nlinarith [sq_nonneg (q - 1)]
  have hhi : (1 + q) * (1 + q) ≤ 4 * (q * q * q) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hq1) (by positivity : (0 : ℝ) ≤ 4 * q * q + 3 * q + 1)]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ h4
    -- `4q·q²·K ≤ (1 + q)²·qM²·A`
    have k1 : 4 * q * (q * q) * K ≤ (1 + q) * (1 + q) * (q * q) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo (by positivity)) hK
    have k2 : (1 + q) * (1 + q) * (q * q) * K ≤ (1 + q) * (1 + q) * (qM * qM) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hK
    have k3 : (1 + q) * (1 + q) * (qM * qM) * K ≤ (1 + q) * (1 + q) * (qM * qM) * A :=
      mul_le_mul_of_nonneg_left hKA (by positivity)
    have key := mul_le_mul_of_nonneg_left (le_trans k1 (le_trans k2 k3)) hX0
    calc K * 2 * I * (4 * (q * q * q * q)) = A * (d * d) * (4 * q * (q * q) * K) := by
          linear_combination (4 * (q * q * q) * K) * hI
      _ ≤ A * (d * d) * ((1 + q) * (1 + q) * (qM * qM) * A) := key
      _ = g * g * (qM * qM) * (4 * (q * q * q * q)) := by
          linear_combination (-(qM * qM) * (2 * g * (q * q) + A * d * (1 + q))) * hg
  · apply le_of_mul_le_mul_right _ h4
    have k1 : A * ((1 + q) * (1 + q)) ≤ A * (4 * (q * q * q)) :=
      mul_le_mul_of_nonneg_left hhi hA0
    have k2 : A * (4 * (q * q * q)) ≤ B * (4 * (q * q * q)) :=
      mul_le_mul_of_nonneg_right hAB (by positivity)
    have key := mul_le_mul_of_nonneg_left (le_trans k1 k2) hX0
    calc g * g * (4 * (q * q * q * q)) = A * (d * d) * (A * ((1 + q) * (1 + q))) := by
          linear_combination (2 * g * (q * q) + A * d * (1 + q)) * hg
      _ ≤ A * (d * d) * (B * (4 * (q * q * q))) := key
      _ = 2 * B * I * (4 * (q * q * q * q)) := by
          linear_combination (-(4 * B * (q * q * q))) * hI

theorem sat (p : Params) (R : PRange) (X : Box) (Tlo Thi T : ℝ)
    (hp : p.In R) (hf : Fits R X Tlo Thi) (hT : Tlo ≤ T ∧ T ≤ Thi) :
    (device p T).Sat (envelope R X T) := by
  apply Device.sat_of_hasFDerivAt
  intro b hb
  obtain ⟨hstat, hhead, hvds, hsb, -, -, hiHi⟩ := hb
  have hd : 0 < b.vgs - vt p T b.vsb := hstat.d_pos
  have hm := hf.margin_pos
  change b.vgs - vt p T b.vsb + X.margin < b.vds at hhead
  change b.vds < X.vdsHi at hvds
  change (0 : ℝ) ≤ b.vsb at hsb
  change (device p T).id b < X.iHi at hiHi
  have ht0 : 0 ≤ p.thetaMob := le_trans hf.thetaMobLo_nonneg hp.2.2.2.2.1.1
  have hq0 : 0 < 1 + p.thetaMob * (b.vgs - vt p T b.vsb) := by positivity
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
  obtain ⟨f', hf', h1, h2, h3⟩ := satId_hasFDerivAt p T b hq0.ne'
  refine ⟨f', hf'.congr_of_eventuallyEq hev, ?_⟩
  have hI : (device p T).id b = satId p T b := hev.eq_of_nhds
  rw [hI] at hiHi ⊢
  rw [h1, h2, h3, neg_neg]
  -- Bounds on the gain factor, the channel-length factor and the degradation factor.
  obtain ⟨hk0, hkLo, hkHi⟩ := kT_bounds p R X Tlo Thi T hp hf hT
  obtain ⟨hs1, hs2⟩ := s_bounds p R X Tlo Thi b.vds hp hf (by linarith) hvds.le
  obtain ⟨-, -, ⟨hl1, hl2⟩, ⟨he1, he2⟩, ⟨-, ht2⟩, -⟩ := hp
  set d := b.vgs - vt p T b.vsb
  set s := 1 + p.lam * b.vds
  set q := 1 + p.thetaMob * d
  set sHi := 1 + R.lamHi * X.vdsHi
  set qM := 1 + R.thetaMobHi * X.dMax
  have hdd : 0 ≤ d * d := mul_self_nonneg d
  have hl0 : 0 ≤ p.lam := le_trans hf.lamLo_nonneg hl1
  have hK : 0 < R.k0Lo * X.thLo := mul_pos hf.k0Lo_pos hf.thLo_pos
  have hks : R.k0Lo * X.thLo ≤ kT p T * s := by nlinarith
  have hks' : kT p T * s ≤ R.k0Hi * X.thHi * sHi := by
    have : 0 ≤ R.k0Hi * X.thHi := le_trans hk0 hkHi
    calc kT p T * s ≤ R.k0Hi * X.thHi * s := mul_le_mul_of_nonneg_right hkHi (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs2 this
  -- the saturation equation, hence `d ≤ dMax` and `1 ≤ q ≤ qM`
  have hIe : 2 * satId p T b * q = kT p T * s * (d * d) := by
    rw [show satId p T b = kT p T / 2 * (d * d) / q * s from rfl]
    field_simp
  have hdM : d ≤ X.dMax := d_le_dMax hK hks hd ht0 ht2 hf.dMax_pos hf.dMax_fit hiHi.le hIe
  obtain ⟨hq1, hqM⟩ := q_bounds ht0 ht2 hd.le hdM
  have hg : 2 * (kT p T * s * d * (2 + p.thetaMob * d) / (2 * (q * q))) * (q * q) =
      kT p T * s * d * (1 + q) := by
    field_simp
    ring
  obtain ⟨hgLo, hgHi⟩ := gm_sq_bounds hK.le hks hks' hq1 hqM hIe hg
  have hgm : 0 ≤ kT p T * s * d * (2 + p.thetaMob * d) / (2 * (q * q)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk0 (by linarith)) hd.le) (by positivity))
      (by positivity)
  set kd := kT p T / 2 * (d * d) / q
  have hkdd : 0 ≤ kd := div_nonneg (mul_nonneg (by linarith) hdd) (by linarith)
  have hI' : satId p T b = kd * s := rfl
  have hI0 : 0 ≤ satId p T b := by rw [hI']; exact mul_nonneg hkdd (by linarith)
  refine ⟨hgm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 2 * R.k0Lo * X.thLo / (qM * qM) * satId p T b ≤ _
    calc 2 * R.k0Lo * X.thLo / (qM * qM) * satId p T b
        = R.k0Lo * X.thLo * 2 / (qM * qM) * satId p T b := by ring
      _ ≤ _ := hgLo
  · show _ ≤ 2 * R.k0Hi * X.thHi * sHi * satId p T b
    calc _ ≤ 2 * (R.k0Hi * X.thHi * sHi) * satId p T b := hgHi
      _ = _ := by ring
  · show R.lamLo / sHi * satId p T b ≤ kd * p.lam
    have hsH : 0 < sHi := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hsH, hI']
    -- `lamLo·(kd·s) ≤ lam·kd·s ≤ lam·kd·sHi`
    have e1 := mul_le_mul_of_nonneg_right hl1 (mul_nonneg hkdd (by linarith : (0 : ℝ) ≤ s))
    have e2 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hkdd hl0)
    linarith
  · show kd * p.lam ≤ R.lamHi * satId p T b
    rw [hI']
    have e1 := mul_le_mul_of_nonneg_left hl2 hkdd
    have e2 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hkdd (le_trans hl0 hl2))
    linarith
  · exact mul_le_mul_of_nonneg_right he1 hgm
  · exact mul_le_mul_of_nonneg_right he2 hgm

end MobDeg
