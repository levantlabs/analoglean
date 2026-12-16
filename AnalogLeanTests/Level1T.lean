import AnalogLean.Models.Level1T

/-!
Numeric instances of the reference model (`Level1T`): current values at a saturation and a
cutoff bias, and the envelope theorems for device M1 of `specs/folded_cascode.toml` over the full
temperature range, with the constants printed by `gen/models/level1t.py`.
-/

open Env Level1T

noncomputable section

namespace Level1TTest

/-- One concrete parameter point. -/
def p0 : Params where
  k0 := 15000
  vt0 := 2 / 5
  lam := 4 / 25
  eta := 1 / 5
  kappa := 1 / 1000
  T0 := 6003 / 20

/-- Saturation bias (vgs, vds, vsb) = (1, 1, 0): d = 3/5 ≤ vds, current k0/2·d²·(1 + lam). -/
example : (device p0 p0.T0).id ((1, 1, 0) : Bias) = 3132 := by
  simp only [device, satId, kT, vt, p0, Bias.vgs, Bias.vds, Bias.vsb,
    Temp.theta_ref (show (0 : ℝ) < 6003 / 20 by norm_num)]
  norm_num

/-- Cutoff bias (vgs, vds, vsb) = (3/10, 1, 0): d < 0, no current. -/
example : (device p0 p0.T0).id ((3 / 10, 1, 0) : Bias) = 0 := by
  simp only [device, vt, p0, Bias.vgs, Bias.vds, Bias.vsb]
  norm_num

/-- M1 parameter ranges (k0 = µCox·W/L, lam = lambda0/L), T0 = 300.15 K. -/
def R1 : PRange where
  k0Lo := 12150
  k0Hi := 18150
  vt0Lo := 2 / 5
  vt0Hi := 9 / 20
  lamLo := 8 / 55
  lamHi := 8 / 45
  etaLo := 3 / 20
  etaHi := 1 / 4
  kappa := 1 / 1000
  T0 := 6003 / 20

/-- M1 region box and theta bounds over [-40 °C, 125 °C]. -/
def X1 : Box where
  iLo := 90
  iHi := 110
  vdsHi := 37 / 20
  vsbHi := 37 / 20
  margin := 1 / 50
  thLo := 1309 / 2000
  thHi := 1461 / 1000

attribute [env_side_simps] R1 X1

/-- The envelope agrees with `envelope_constants(cfg, "M1")` of the Python twin. -/
example (T : ℝ) :
    (envelope R1 X1 T).kLo = 318087 / 40 ∧ (envelope R1 X1 T).kHi = 17619173 / 500 ∧
    (envelope R1 X1 T).a = 318087 / 20 ∧ (envelope R1 X1 T).b = 17619173 / 250 ∧
    (envelope R1 X1 T).rLo = 360 / 3289 ∧ (envelope R1 X1 T).rHi = 8 / 45 ∧
    (envelope R1 X1 T).vtLo = 14003 / 20000 - 1 / 1000 * T ∧
    (envelope R1 X1 T).vtHi = 15003 / 20000 - 1 / 1000 * T := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [env_side_simps] <;> ring

/-- M1 satisfies its envelope at every temperature of the range. -/
example (p : Params) (hp : p.In R1) (T : ℝ) (hT : 4663 / 20 ≤ T ∧ T ≤ 7963 / 20) :
    (device p T).Sat (envelope R1 X1 T) :=
  sat p R1 X1 (4663 / 20) (7963 / 20) T hp (by env_side) hT

/-- A bias on the saturation equation gives the static envelope relation. -/
example (p : Params) (hp : p.In R1) (T : ℝ) (hT : 4663 / 20 ≤ T ∧ T ≤ 7963 / 20)
    (b : Bias) (I : ℝ) (he : SatEq p T b I) (hds : 0 ≤ b.vds ∧ b.vds ≤ 37 / 20)
    (hsb : 0 ≤ b.vsb) :
    (envelope R1 X1 T).Stat b I ((device p T).vdsat b) :=
  stat_of_satEq p R1 X1 (4663 / 20) (7963 / 20) T hp (by env_side) hT b I he hds hsb

end Level1TTest
