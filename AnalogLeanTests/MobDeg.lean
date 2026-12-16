import AnalogLean.Models.MobDeg

/-!
Numeric instances of the mobility-degradation model (`MobDeg`): current values at a saturation
and a cutoff bias, and the envelope theorems for device M1 of `specs/folded_cascode_mobdeg.toml`
over the full temperature range, with the constants printed by `gen/models/mobdeg.py`.
-/

open Env MobDeg

noncomputable section

namespace MobDegTest

/-- One concrete parameter point. -/
def p0 : Params where
  k0 := 15000
  vt0 := 2 / 5
  lam := 4 / 25
  eta := 1 / 5
  thetaMob := 1 / 3
  kappa := 1 / 1000
  T0 := 6003 / 20

/-- Saturation bias (vgs, vds, vsb) = (1, 1, 0): d = 3/5 ≤ vds,
current k0/2·d²/(1 + thetaMob·d)·(1 + lam) = 3132 / (6/5) = 2610. -/
example : (device p0 p0.T0).id ((1, 1, 0) : Bias) = 2610 := by
  simp only [device, satId, kT, vt, p0, Bias.vgs, Bias.vds, Bias.vsb,
    Temp.theta_ref (show (0 : ℝ) < 6003 / 20 by norm_num)]
  norm_num

/-- Cutoff bias (vgs, vds, vsb) = (3/10, 1, 0): d < 0, no current. -/
example : (device p0 p0.T0).id ((3 / 10, 1, 0) : Bias) = 0 := by
  simp only [device, vt, p0, Bias.vgs, Bias.vds, Bias.vsb]
  norm_num

/-- M1 parameter ranges (k0 = µCox·W/L, lam = lambda0/L, thetaMob in [0.2, 0.4] 1/V),
T0 = 300.15 K. -/
def R1 : PRange where
  k0Lo := 12150
  k0Hi := 18150
  vt0Lo := 2 / 5
  vt0Hi := 9 / 20
  lamLo := 8 / 55
  lamHi := 8 / 45
  etaLo := 3 / 20
  etaHi := 1 / 4
  thetaMobLo := 1 / 5
  thetaMobHi := 2 / 5
  kappa := 1 / 1000
  T0 := 6003 / 20

/-- M1 region box, theta bounds over [-40 °C, 125 °C] and the saturation-voltage cap `dMax`. -/
def X1 : Box where
  iLo := 90
  iHi := 110
  vdsHi := 37 / 20
  vsbHi := 37 / 20
  margin := 1 / 50
  thLo := 1309 / 2000
  thHi := 1461 / 1000
  dMax := 43 / 250

attribute [env_side_simps] R1 X1

/-- The envelope agrees with `envelope_constants(cfg, "M1")` of the Python twin. -/
example (T : ℝ) :
    (envelope R1 X1 T).kLo = 39760875 / 5344 ∧ (envelope R1 X1 T).kHi = 17619173 / 500 ∧
    (envelope R1 X1 T).a = 24850546875 / 1784896 ∧ (envelope R1 X1 T).b = 17619173 / 250 ∧
    (envelope R1 X1 T).rLo = 360 / 3289 ∧ (envelope R1 X1 T).rHi = 8 / 45 ∧
    (envelope R1 X1 T).vtLo = 14003 / 20000 - 1 / 1000 * T ∧
    (envelope R1 X1 T).vtHi = 15003 / 20000 - 1 / 1000 * T := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [env_side_simps] <;> ring

/-- M1 satisfies its envelope at every temperature of the range. -/
example (p : Params) (hp : p.In R1) (T : ℝ) (hT : 4663 / 20 ≤ T ∧ T ≤ 7963 / 20) :
    (device p T).Sat (envelope R1 X1 T) :=
  sat p R1 X1 (4663 / 20) (7963 / 20) T hp (by env_side) hT

/-- A bias on the saturation equation with current at most `iHi` gives the static relation. -/
example (p : Params) (hp : p.In R1) (T : ℝ) (hT : 4663 / 20 ≤ T ∧ T ≤ 7963 / 20)
    (b : Bias) (I : ℝ) (he : SatEq p T b I) (hds : 0 ≤ b.vds ∧ b.vds ≤ 37 / 20)
    (hsb : 0 ≤ b.vsb) (hI : I ≤ 110) :
    (envelope R1 X1 T).Stat b I ((device p T).vdsat b) :=
  stat_of_satEq p R1 X1 (4663 / 20) (7963 / 20) T hp (by env_side) hT b I he hds hsb hI

end MobDegTest
