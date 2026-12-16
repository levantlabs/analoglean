import AnalogLean.Env.FoldedCascode

/-!
Numeric instance of the envelope-level region theorem: the envelope constants, voltage ranges
and saturation-voltage bounds of `specs/folded_cascode.toml` (model `level1t`, constants over the
full temperature range) with thresholds and cascode bias ranges at the reference temperature
300.15 K, as computed by `gen/fcenv.py`.
-/

open Env FCEnv

noncomputable section

namespace EnvFCTest

/-- NMOS envelope (M1, M7, M9, M11 share everything but currents and gain factors). -/
def nEnv (iLo iHi kLo kHi a b rLo rHi : ℝ) : Envelope where
  iLo := iLo
  iHi := iHi
  vdsHi := 37 / 20
  vsbLo := 0
  vsbHi := 37 / 20
  margin := 1 / 50
  vtLo := 2 / 5
  vtHi := 9 / 20
  vtSlopeLo := 3 / 20
  vtSlopeHi := 1 / 4
  kLo := kLo
  kHi := kHi
  a := a
  b := b
  rLo := rLo
  rHi := rHi
  eLo := 3 / 20
  eHi := 1 / 4

/-- PMOS envelope (M3, M5). -/
def pEnv (iLo iHi kLo kHi a b rLo rHi : ℝ) : Envelope :=
  { nEnv iLo iHi kLo kHi a b rLo rHi with vtLo := 1 / 2, vtHi := 11 / 20 }

def E1 : Envelope := nEnv 90 110 (318087 / 40) (17619173 / 500) (318087 / 20) (17619173 / 250)
  (360 / 3289) (8 / 45)
def E3 : Envelope := pEnv 180 220 (742203 / 200) (89510113 / 6000) (742203 / 100)
  (89510113 / 3000) (180 / 2387) (1 / 9)
def E5 : Envelope := pEnv 90 110 (742203 / 400) (52386103 / 6000) (742203 / 200)
  (52386103 / 3000) (180 / 1397) (2 / 9)
def E7 : Envelope := nEnv 90 110 (318087 / 80) (17619173 / 1000) (318087 / 40) (17619173 / 500)
  (360 / 3289) (8 / 45)
def E9 : Envelope := nEnv 90 110 (318087 / 100) (7719437 / 625) (318087 / 50) (15438874 / 625)
  (90 / 1441) (4 / 45)
def E11 : Envelope := nEnv 180 220 (318087 / 50) (15438874 / 625) (318087 / 25)
  (30877748 / 625) (90 / 1441) (4 / 45)

def R : VRanges where
  vddLo := 7 / 4
  vddHi := 37 / 20
  vb2Lo := 373 / 1000
  vb2Hi := 393 / 1000
  vb3Lo := 523 / 500
  vb3Hi := 533 / 500
  vcmLo := 21 / 20
  vcmHi := 23 / 20
  voutLo := 127 / 200
  voutHi := 917 / 1000

def B : DBounds where
  d1Lo := 7147 / 100000
  d1Hi := 104 / 625
  d3Lo := 1553 / 10000
  d3Hi := 861 / 2500
  d5Lo := 287 / 2000
  d5Hi := 861 / 2500
  d7Lo := 101 / 1000
  d7Hi := 2353 / 10000
  d9Lo := 1207 / 10000
  d9Hi := 263 / 1000
  d11Lo := 1207 / 10000
  d11Hi := 263 / 1000

attribute [env_side_simps] nEnv pEnv E1 E3 E5 E7 E9 E11 R B

theorem side : RegionSide E1 E3 E5 E7 E9 E11 R B := by
  env_side

/-- M5 (the PMOS cascode, tightest headroom) is in its valid region at every admissible
operating point. -/
example (n : Nodes) (b1 b3 b5 b7 b9 b11 : Bias) (hw : Wiring n b1 b3 b5 b7 b9 b11)
    (hv : R.Contains n) (I1 I3 I5 I7 I9 I11 d1 d3 d5 d7 d9 d11 : ℝ)
    (h1 : E1.Stat b1 I1 d1) (h3 : E3.Stat b3 I3 d3) (h5 : E5.Stat b5 I5 d5)
    (h7 : E7.Stat b7 I7 d7) (h9 : E9.Stat b9 I9 d9) (h11 : E11.Stat b11 I11 d11)
    (c1 : E1.iLo < I1 ∧ I1 < E1.iHi) (c3 : E3.iLo < I3 ∧ I3 < E3.iHi)
    (c5 : E5.iLo < I5 ∧ I5 < E5.iHi) (c7 : E7.iLo < I7 ∧ I7 < E7.iHi)
    (c9 : E9.iLo < I9 ∧ I9 < E9.iHi) (c11 : E11.iLo < I11 ∧ I11 < E11.iHi)
    (hpos : 0 ≤ b1.vds ∧ 0 ≤ b3.vds ∧ 0 ≤ b5.vds ∧ 0 ≤ b7.vds ∧ 0 ≤ b9.vds ∧ 0 ≤ b11.vds) :
    E5.InRegion b5 I5 d5 :=
  (in_region E1 E3 E5 E7 E9 E11 R B side n b1 b3 b5 b7 b9 b11 hw hv
    I1 I3 I5 I7 I9 I11 d1 d3 d5 d7 d9 d11 h1 h3 h5 h7 h9 h11 c1 c3 c5 c7 c9 c11 hpos).2.2.1

/-- The headroom it yields, unfolded: the cascode keeps 20 mV beyond its saturation voltage. -/
example (n : Nodes) (b1 b3 b5 b7 b9 b11 : Bias) (hw : Wiring n b1 b3 b5 b7 b9 b11)
    (hv : R.Contains n) (I1 I3 I5 I7 I9 I11 d1 d3 d5 d7 d9 d11 : ℝ)
    (h1 : E1.Stat b1 I1 d1) (h3 : E3.Stat b3 I3 d3) (h5 : E5.Stat b5 I5 d5)
    (h7 : E7.Stat b7 I7 d7) (h9 : E9.Stat b9 I9 d9) (h11 : E11.Stat b11 I11 d11)
    (c1 : E1.iLo < I1 ∧ I1 < E1.iHi) (c3 : E3.iLo < I3 ∧ I3 < E3.iHi)
    (c5 : E5.iLo < I5 ∧ I5 < E5.iHi) (c7 : E7.iLo < I7 ∧ I7 < E7.iHi)
    (c9 : E9.iLo < I9 ∧ I9 < E9.iHi) (c11 : E11.iLo < I11 ∧ I11 < E11.iHi)
    (hpos : 0 ≤ b1.vds ∧ 0 ≤ b3.vds ∧ 0 ≤ b5.vds ∧ 0 ≤ b7.vds ∧ 0 ≤ b9.vds ∧ 0 ≤ b11.vds) :
    d5 + 1 / 50 < n.vF - n.vout := by
  have h := (in_region E1 E3 E5 E7 E9 E11 R B side n b1 b3 b5 b7 b9 b11 hw hv
    I1 I3 I5 I7 I9 I11 d1 d3 d5 d7 d9 d11 h1 h3 h5 h7 h9 h11 c1 c3 c5 c7 c9 c11 hpos).2.2.1.head
  rw [hw.vds5] at h
  simpa [E5, pEnv, nEnv] using h

/-- A concrete operating point (currents mid-range): node voltages and device biases. -/
def n0 : Nodes := ⟨9 / 5, 383 / 1000, 1056 / 1000, 11 / 10, 4 / 5, 1 / 2, 6 / 5, 2 / 5⟩
def b1 : Bias := (3 / 5, 7 / 10, 1 / 2)
def b3 : Bias := (77 / 100, 3 / 5, 0)
def b5 : Bias := (817 / 1000, 2 / 5, 3 / 5)
def b7 : Bias := (656 / 1000, 2 / 5, 2 / 5)
def b9 : Bias := (31 / 50, 2 / 5, 0)
def b11 : Bias := (31 / 50, 1 / 2, 0)

/-- The hypotheses are satisfiable: the point above meets the wiring, the ranges and every
static relation, and `in_region` applies to it. -/
example :
    E1.InRegion b1 100 (1 / 10) ∧ E3.InRegion b3 200 (1 / 4) ∧ E5.InRegion b5 100 (1 / 5) ∧
    E7.InRegion b7 100 (3 / 20) ∧ E9.InRegion b9 100 (1 / 5) ∧ E11.InRegion b11 200 (1 / 5) := by
  have hw : Wiring n0 b1 b3 b5 b7 b9 b11 := by
    constructor <;> norm_num [n0, b1, b3, b5, b7, b9, b11, Bias.vgs, Bias.vds, Bias.vsb]
  have hv : R.Contains n0 := by
    norm_num [VRanges.Contains, R, n0]
  have stat : ∀ (E : Envelope) (b : Bias) (I d : ℝ), 0 < d →
      E.vtLo + E.vtSlopeLo * b.vsb ≤ b.vgs - d → b.vgs - d ≤ E.vtHi + E.vtSlopeHi * b.vsb →
      E.kLo * (d * d) ≤ 2 * I → 2 * I ≤ E.kHi * (d * d) → E.Stat b I d :=
    fun _ _ _ _ h1 h2 h3 h4 h5 => ⟨h1, h2, h3, h4, h5⟩
  apply in_region E1 E3 E5 E7 E9 E11 R B side n0 b1 b3 b5 b7 b9 b11 hw hv <;>
    first
    | apply stat <;> norm_num [E1, E3, E5, E7, E9, E11, nEnv, pEnv, b1, b3, b5, b7, b9, b11,
        Bias.vgs, Bias.vds, Bias.vsb]
    | norm_num [E1, E3, E5, E7, E9, E11, nEnv, pEnv, b1, b3, b5, b7, b9, b11,
        Bias.vgs, Bias.vds, Bias.vsb]

/-! ### Gain -/

/-- Gain block constants of the same configuration, as computed by `gen/fcenv.py`'s `_gain`;
`N` is the configured `gain_min` (the largest provable gain is about 643). -/
def G : GainConsts where
  N := 600
  gLHi := 1 / 10
  GmLo := 1121
  GupHi := 183 / 125
  GdnHi := 889 / 5000
  gH := 44
  gm1L := 1196
  XLo := 3323 / 5

attribute [env_side_simps] G

theorem gside : GainSide E1 E3 E5 E7 E9 G := by
  env_side

/-- Gain ≥ 600 for any small-signal parameters in the envelopes' ranges and any solution of the
three KCL equations. -/
example (I1 I3 I5 I7 I9 gm1 gds1 gmb1 gm3 gds3 gmb3 gm5 gds5 gmb5 gm7 gds7 gmb7 gm9 gds9 gmb9 : ℝ)
    (s1 : E1.SS I1 gm1 gds1 gmb1) (s3 : E3.SS I3 gm3 gds3 gmb3) (s5 : E5.SS I5 gm5 gds5 gmb5)
    (s7 : E7.SS I7 gm7 gds7 gmb7) (s9 : E9.SS I9 gm9 gds9 gmb9)
    (c1 : E1.iLo < I1 ∧ I1 < E1.iHi) (c3 : E3.iLo < I3 ∧ I3 < E3.iHi)
    (c5 : E5.iLo < I5 ∧ I5 < E5.iHi) (c7 : E7.iLo < I7 ∧ I7 < E7.iHi)
    (c9 : E9.iLo < I9 ∧ I9 < E9.iHi)
    (gL vin vF vO vX : ℝ) (hL : 0 ≤ gL ∧ gL ≤ 1 / 10) (hvin : 0 < vin)
    (kF : (gm1 * vin + gds1 * vF) + gds3 * vF + ((gm5 + gmb5) * vF + gds5 * (vF - vO)) = 0)
    (kO : ((gm5 + gmb5) * vF + gds5 * (vF - vO))
      = (-(gm7 + gmb7) * vX + gds7 * (vO - vX)) + gL * vO)
    (kX : (-(gm7 + gmb7) * vX + gds7 * (vO - vX)) = gds9 * vX) :
    600 * vin ≤ -vO :=
  gain E1 E3 E5 E7 E9 G gside I1 I3 I5 I7 I9 gm1 gds1 gmb1 gm3 gds3 gmb3 gm5 gds5 gmb5
    gm7 gds7 gmb7 gm9 gds9 gmb9 s1 s3 s5 s7 s9 c1 c3 c5 c7 c9 gL vin vF vO vX hL hvin kF kO kX

/-! ### Composed -/

/-- The composed theorem applies to any six devices that satisfy their envelopes. -/
example (dev1 dev3 dev5 dev7 dev9 dev11 : Device)
    (m1 : dev1.Sat E1) (m3 : dev3.Sat E3) (m5 : dev5.Sat E5)
    (m7 : dev7.Sat E7) (m9 : dev9.Sat E9) (m11 : dev11.Sat E11)
    (n : Nodes) (b1 b3 b5 b7 b9 b11 : Bias) (hw : Wiring n b1 b3 b5 b7 b9 b11) (hv : R.Contains n)
    (h1 : E1.Stat b1 (dev1.id b1) (dev1.vdsat b1)) (h3 : E3.Stat b3 (dev3.id b3) (dev3.vdsat b3))
    (h5 : E5.Stat b5 (dev5.id b5) (dev5.vdsat b5)) (h7 : E7.Stat b7 (dev7.id b7) (dev7.vdsat b7))
    (h9 : E9.Stat b9 (dev9.id b9) (dev9.vdsat b9))
    (h11 : E11.Stat b11 (dev11.id b11) (dev11.vdsat b11))
    (c1 : E1.iLo < dev1.id b1 ∧ dev1.id b1 < E1.iHi)
    (c3 : E3.iLo < dev3.id b3 ∧ dev3.id b3 < E3.iHi)
    (c5 : E5.iLo < dev5.id b5 ∧ dev5.id b5 < E5.iHi)
    (c7 : E7.iLo < dev7.id b7 ∧ dev7.id b7 < E7.iHi)
    (c9 : E9.iLo < dev9.id b9 ∧ dev9.id b9 < E9.iHi)
    (c11 : E11.iLo < dev11.id b11 ∧ dev11.id b11 < E11.iHi)
    (hpos : 0 ≤ b1.vds ∧ 0 ≤ b3.vds ∧ 0 ≤ b5.vds ∧ 0 ≤ b7.vds ∧ 0 ≤ b9.vds ∧ 0 ≤ b11.vds) :
    Claim E1 E3 E5 E7 E9 E11 G dev1 dev3 dev5 dev7 dev9 dev11 b1 b3 b5 b7 b9 b11 :=
  composed E1 E3 E5 E7 E9 E11 R B G side gside dev1 dev3 dev5 dev7 dev9 dev11 m1 m3 m5 m7 m9 m11
    n b1 b3 b5 b7 b9 b11 hw hv h1 h3 h5 h7 h9 h11 c1 c3 c5 c7 c9 c11 hpos

/-! ### `env_side` with fields affine in the temperature

PMOS lower threshold `vtLo(T) = 23/40 − T/4000`, which is at least the constant `1/2` used above
for `T ≤ 300`; and a gain target `N(T) = 150 + 3/2·T`, at most `600` for `T ≤ 300`. -/

def E3T (T : ℝ) : Envelope := { E3 with vtLo := 23 / 40 + -1 / 4000 * T }
def E5T (T : ℝ) : Envelope := { E5 with vtLo := 23 / 40 + -1 / 4000 * T }
def GT (T : ℝ) : GainConsts := { G with N := 150 + 3 / 2 * T }

attribute [env_side_simps] E3T E5T GT

example (T : ℝ) (hT : 233 ≤ T ∧ T ≤ 300) : RegionSide E1 (E3T T) (E5T T) E7 E9 E11 R B := by
  env_side

example : ∀ T : ℝ, 233 ≤ T ∧ T ≤ 300 → RegionSide E1 (E3T T) (E5T T) E7 E9 E11 R B := by
  env_side

example (T : ℝ) (hT : 233 ≤ T ∧ T ≤ 300) : GainSide E1 E3 E5 E7 E9 (GT T) := by
  env_side

end EnvFCTest

end
