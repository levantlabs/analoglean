import AnalogLean.FC.Ref

/-!
Numeric instance of the per-model glue: the tuned configuration `specs/folded_cascode.toml`
(model `level1t`, temperature range [-40 °C, 125 °C], reference 27 °C) with the theta bounds,
saturation-voltage bounds and gain block constants printed by `gen/fcenv.py`.  `Side` is proved
by `env_side`; `composed` then gives the claim at every operating point.
-/

open Env Level1T FCRef

noncomputable section

namespace FCRefTest

/-- NMOS parameter ranges (k0 = µCox·W/L, lam = lambda0/L), T0 = 300.15 K. -/
def nR (k0Lo k0Hi lamLo lamHi : ℝ) : PRange where
  k0Lo := k0Lo
  k0Hi := k0Hi
  vt0Lo := 2 / 5
  vt0Hi := 9 / 20
  lamLo := lamLo
  lamHi := lamHi
  etaLo := 3 / 20
  etaHi := 1 / 4
  kappa := 1 / 1000
  T0 := 6003 / 20

/-- PMOS parameter ranges. -/
def pR (k0Lo k0Hi lamLo lamHi : ℝ) : PRange :=
  { nR k0Lo k0Hi lamLo lamHi with vt0Lo := 1 / 2, vt0Hi := 11 / 20 }

/-- Region box: current range, `vdsHi = vsbHi = vddHi`, margin, theta bounds on the range. -/
def bx (iLo iHi : ℝ) : Box where
  iLo := iLo
  iHi := iHi
  vdsHi := 37 / 20
  vsbHi := 37 / 20
  margin := 1 / 50
  thLo := 1309 / 2000
  thHi := 1461 / 1000

def cfg : Config where
  Tlo := 4663 / 20
  Thi := 7963 / 20
  T0 := 6003 / 20
  r1 := nR 12150 18150 (8 / 55) (8 / 45)
  r3 := pR 5670 8470 (1 / 11) (1 / 9)
  r5 := pR 2835 4235 (2 / 11) (2 / 9)
  r7 := nR 6075 9075 (8 / 55) (8 / 45)
  r9 := nR 4860 7260 (4 / 55) (4 / 45)
  r11 := nR 9720 14520 (4 / 55) (4 / 45)
  x1 := bx 90 110
  x3 := bx 180 220
  x5 := bx 90 110
  x7 := bx 90 110
  x9 := bx 90 110
  x11 := bx 180 220
  vddLo := 7 / 4
  vddHi := 37 / 20
  vcmLo := 21 / 20
  vcmHi := 23 / 20
  voutLo := 127 / 200
  voutHi := 917 / 1000
  vb2Lo := 373 / 1000
  vb2Hi := 393 / 1000
  vb2Tc := 1 / 1000
  vb3Lo := 523 / 500
  vb3Hi := 533 / 500
  vb3Tc := -1 / 1000
  dB := {
    d1Lo := 7147 / 100000, d1Hi := 104 / 625
    d3Lo := 1553 / 10000, d3Hi := 861 / 2500
    d5Lo := 287 / 2000, d5Hi := 861 / 2500
    d7Lo := 101 / 1000, d7Hi := 2353 / 10000
    d9Lo := 1207 / 10000, d9Hi := 263 / 1000
    d11Lo := 1207 / 10000, d11Hi := 263 / 1000 }
  G := {
    N := 600, gLHi := 1 / 10, GmLo := 1121, GupHi := 183 / 125, GdnHi := 889 / 5000
    gH := 44, gm1L := 1196, XLo := 3323 / 5 }

attribute [env_side_simps] nR pR bx cfg

theorem side : cfg.Side := by
  env_side

/-- Every operating point of the tuned configuration satisfying `Hyp` has all six devices in
their valid regions and gain at least 600, at every temperature of the range. -/
example : Spec cfg := composed cfg side

/-- The same, unfolded for one operating point: gain at least 600. -/
example (T : ℝ) (p1 p3 p5 p7 p9 p11 : Params) (n : FCEnv.Nodes)
    (b1 b3 b5 b7 b9 b11 : Bias) (I1 I3 I5 I7 I9 I11 : ℝ)
    (h : Hyp cfg T p1 p3 p5 p7 p9 p11 n b1 b3 b5 b7 b9 b11 I1 I3 I5 I7 I9 I11)
    (gL vin vF vO vX : ℝ) (hL0 : 0 ≤ gL) (hL1 : gL ≤ 1 / 10) (hvin : 0 < vin)
    (kF : ((device p1 T).gm b1 * vin + (device p1 T).gds b1 * vF) + (device p3 T).gds b3 * vF
      + (((device p5 T).gm b5 + (device p5 T).gmb b5) * vF + (device p5 T).gds b5 * (vF - vO))
      = 0)
    (kO : (((device p5 T).gm b5 + (device p5 T).gmb b5) * vF + (device p5 T).gds b5 * (vF - vO))
      = (-((device p7 T).gm b7 + (device p7 T).gmb b7) * vX + (device p7 T).gds b7 * (vO - vX))
        + gL * vO)
    (kX : (-((device p7 T).gm b7 + (device p7 T).gmb b7) * vX
      + (device p7 T).gds b7 * (vO - vX)) = (device p9 T).gds b9 * vX) :
    600 * vin ≤ -vO :=
  (composed cfg side T p1 p3 p5 p7 p9 p11 n b1 b3 b5 b7 b9 b11 I1 I3 I5 I7 I9 I11 h).2
    gL vin vF vO vX hL0 hL1 hvin kF kO kX

end FCRefTest
