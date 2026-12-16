import AnalogLean.Env.Basic
import AnalogLean.Env.Tactic
import AnalogLean.FCSizes

/-!
# Folded cascode at the envelope level

The folded-cascode amplifier stated over device envelopes (`Env.Envelope`) only: no transistor
model appears.  Six devices carry the signal path (M1 input, M11 tail, M3 PMOS source,
M5 PMOS cascode, M7 NMOS cascode, M9 NMOS sink); their biases are tied to node voltages by the
wiring table, and each obeys its envelope's static relation `Env.Envelope.Stat`.

## Valid region (`in_region`)

Given the external voltages in their ranges (`VRanges`), each device's current in its range
and no device reverse-biased, every device lies in the valid region (`Env.Envelope.InRegion`)
of its envelope, provided the numeric side conditions `RegionSide` hold.

Route: each saturation voltage `d` lies in `[dLo, dHi]` (`DBounds`), from the square-law
current bounds of `Stat`.  The threshold bound is affine in the device's actual `vsb`, which
for M1, M5, M7 is itself a node voltage, so the static relations bound the internal nodes
`vP`, `vF`, `vX` after multiplying through by `1 + slope`.  Each headroom side condition is the
resulting lower bound on `vds - d - margin`, evaluated at its worst corner and kept multiplied
through, so `RegionSide` is polynomial in the constants (and linear in thresholds and cascode
bias ranges).  The same conditions are evaluated in Python by `gen/fcenv.py`.

## Gain (`gain`)

For small-signal parameters obeying the envelopes' `Env.Envelope.SS` relations, any solution of
the three KCL equations has `N·vin ≤ −vO`, provided the numeric side conditions `GainSide` hold.
Route: the exact gain `vO·D = −gm1·X·Y·vin` (`FC.kcl_gain`) with the Norton form of `D`
(`FC.D_norton`) and four block facts with rational block constants (`GainConsts`), each derived
from the `SS` bounds and a side condition in squared form.

## Composed (`composed`)

Devices that satisfy their envelopes (`Env.Device.Sat`) and obey the static relations at an
admissible operating point are in their valid regions (`in_region`), hence have small-signal
parameters in the envelopes' ranges, hence the gain claim holds with their actual `gm`, `gds`,
`gmb` (`Claim`).
-/

namespace FCEnv

open Env

/-- Node voltages: supply, cascode gate biases, input common mode, output and the three
internal nodes (input-pair tail `vP`, folding node `vF`, NMOS cascode source `vX`). -/
structure Nodes where
  vdd : ℝ
  vb2 : ℝ
  vb3 : ℝ
  vcm : ℝ
  vout : ℝ
  vP : ℝ
  vF : ℝ
  vX : ℝ

/-- The wiring table: ties each device's bias to node voltages.  Gate voltages of M11, M3, M9
are set by mirrors that are not modelled; they are left free. -/
structure Wiring (n : Nodes) (b1 b3 b5 b7 b9 b11 : Bias) : Prop where
  vgs1 : b1.vgs = n.vcm - n.vP
  vds1 : b1.vds = n.vF - n.vP
  vsb1 : b1.vsb = n.vP
  vds11 : b11.vds = n.vP
  vsb11 : b11.vsb = 0
  vds3 : b3.vds = n.vdd - n.vF
  vsb3 : b3.vsb = 0
  vgs5 : b5.vgs = n.vF - n.vb2
  vds5 : b5.vds = n.vF - n.vout
  vsb5 : b5.vsb = n.vdd - n.vF
  vgs7 : b7.vgs = n.vb3 - n.vX
  vds7 : b7.vds = n.vout - n.vX
  vsb7 : b7.vsb = n.vX
  vds9 : b9.vds = n.vX
  vsb9 : b9.vsb = 0

/-- Ranges of the externally set voltages. -/
structure VRanges where
  vddLo : ℝ
  vddHi : ℝ
  vb2Lo : ℝ
  vb2Hi : ℝ
  vb3Lo : ℝ
  vb3Hi : ℝ
  vcmLo : ℝ
  vcmHi : ℝ
  voutLo : ℝ
  voutHi : ℝ

/-- Each of the five external voltages lies in its closed range. -/
def VRanges.Contains (R : VRanges) (n : Nodes) : Prop :=
  R.vddLo ≤ n.vdd ∧ n.vdd ≤ R.vddHi ∧ R.vb2Lo ≤ n.vb2 ∧ n.vb2 ≤ R.vb2Hi ∧
  R.vb3Lo ≤ n.vb3 ∧ n.vb3 ≤ R.vb3Hi ∧ R.vcmLo ≤ n.vcm ∧ n.vcm ≤ R.vcmHi ∧
  R.voutLo ≤ n.vout ∧ n.vout ≤ R.voutHi

/-- Rational helpers: upper/lower bounds on each device's saturation voltage. -/
structure DBounds where
  d1Lo : ℝ
  d1Hi : ℝ
  d3Lo : ℝ
  d3Hi : ℝ
  d5Lo : ℝ
  d5Hi : ℝ
  d7Lo : ℝ
  d7Hi : ℝ
  d9Lo : ℝ
  d9Hi : ℝ
  d11Lo : ℝ
  d11Hi : ℝ

/-- Numeric side conditions of the region theorem. Every field is a polynomial inequality in the
    fields of the envelopes, `R` and `B`; fields that mention `vtLo`, `vtHi`, `vb2*`, `vb3*` are
    linear in them.  Notation in the comments: `sLo`, `sHi` are `vtSlopeLo`, `vtSlopeHi`;
    `m` is `margin`.

    Note: the lower saturation-voltage bounds `dLo*` and the `0 ≤ kHi*` signs of devices other
    than M5 are not used by `in_region`; they are kept to mirror the per-device conditions that
    `gen/fcenv.py` evaluates. -/
structure RegionSide (E1 E3 E5 E7 E9 E11 : Envelope) (R : VRanges) (B : DBounds) : Prop where
  -- threshold slopes of the devices whose `vsb` is a node voltage
  s1Lo : 0 ≤ E1.vtSlopeLo
  s1Hi : 0 ≤ E1.vtSlopeHi
  s5Lo : 0 ≤ E5.vtSlopeLo
  s5Hi : 0 ≤ E5.vtSlopeHi
  s7Lo : 0 ≤ E7.vtSlopeLo
  s7Hi : 0 ≤ E7.vtSlopeHi
  -- margins of M3 and M11 (they make `vF < vdd` and `0 < vP` strict)
  m3 : 0 ≤ E3.margin
  m11 : 0 ≤ E11.margin
  -- gain-factor signs
  kLo1 : 0 ≤ E1.kLo
  kHi1 : 0 ≤ E1.kHi
  kLo3 : 0 ≤ E3.kLo
  kHi3 : 0 ≤ E3.kHi
  kLo5 : 0 ≤ E5.kLo
  kHi5 : 0 ≤ E5.kHi
  kLo7 : 0 ≤ E7.kLo
  kHi7 : 0 ≤ E7.kHi
  kLo9 : 0 ≤ E9.kLo
  kHi9 : 0 ≤ E9.kHi
  kLo11 : 0 ≤ E11.kLo
  kHi11 : 0 ≤ E11.kHi
  -- saturation-voltage bounds: `kHi·dLo² ≤ 2·iLo`, `2·iHi ≤ kLo·dHi²`, `0 ≤ dHi`
  dLo1 : E1.kHi * (B.d1Lo * B.d1Lo) ≤ 2 * E1.iLo
  dHi1 : 2 * E1.iHi ≤ E1.kLo * (B.d1Hi * B.d1Hi)
  dHi1_nonneg : 0 ≤ B.d1Hi
  dLo3 : E3.kHi * (B.d3Lo * B.d3Lo) ≤ 2 * E3.iLo
  dHi3 : 2 * E3.iHi ≤ E3.kLo * (B.d3Hi * B.d3Hi)
  dHi3_nonneg : 0 ≤ B.d3Hi
  dLo5 : E5.kHi * (B.d5Lo * B.d5Lo) ≤ 2 * E5.iLo
  dHi5 : 2 * E5.iHi ≤ E5.kLo * (B.d5Hi * B.d5Hi)
  dHi5_nonneg : 0 ≤ B.d5Hi
  dLo7 : E7.kHi * (B.d7Lo * B.d7Lo) ≤ 2 * E7.iLo
  dHi7 : 2 * E7.iHi ≤ E7.kLo * (B.d7Hi * B.d7Hi)
  dHi7_nonneg : 0 ≤ B.d7Hi
  dLo9 : E9.kHi * (B.d9Lo * B.d9Lo) ≤ 2 * E9.iLo
  dHi9 : 2 * E9.iHi ≤ E9.kLo * (B.d9Hi * B.d9Hi)
  dHi9_nonneg : 0 ≤ B.d9Hi
  dLo11 : E11.kHi * (B.d11Lo * B.d11Lo) ≤ 2 * E11.iLo
  dHi11 : 2 * E11.iHi ≤ E11.kLo * (B.d11Hi * B.d11Hi)
  dHi11_nonneg : 0 ≤ B.d11Hi
  -- headroom `d + m < vds` at the worst corner, multiplied through by the `1 + slope` factors
  /-- M11: `vds = vP`, with `(1+sHi1)·vP ≥ vcm − d1 − vtHi1`. -/
  head11 : (1 + E1.vtSlopeHi) * (B.d11Hi + E11.margin) < R.vcmLo - B.d1Hi - E1.vtHi
  /-- M1: `vds = vF − vP`, with `(1+sLo5)·vF ≥ vb2 + d5 + vtLo5 + sLo5·vdd` and
      `(1+sLo1)·vP ≤ vcm − d1 − vtLo1`. -/
  head1 : (1 + E5.vtSlopeLo) * (R.vcmHi - B.d1Hi - E1.vtLo)
      + (1 + E1.vtSlopeLo) * (1 + E5.vtSlopeLo) * (B.d1Hi + E1.margin)
      < (1 + E1.vtSlopeLo) * (R.vb2Lo + B.d5Lo + E5.vtLo + E5.vtSlopeLo * R.vddLo)
  /-- M3: `vds = vdd − vF`, with `(1+sHi5)·vF ≤ vb2 + d5 + vtHi5 + sHi5·vdd`. -/
  head3 : (1 + E5.vtSlopeHi) * (B.d3Hi + E3.margin) < R.vddLo - R.vb2Hi - B.d5Hi - E5.vtHi
  /-- M5: `vds = vF − vout`, with `(1+sLo5)·vF ≥ vb2 + d5 + vtLo5 + sLo5·vdd`. -/
  head5 : (1 + E5.vtSlopeLo) * (R.voutHi + E5.margin) + E5.vtSlopeLo * B.d5Hi
      < R.vb2Lo + E5.vtLo + E5.vtSlopeLo * R.vddLo
  /-- M7: `vds = vout − vX`, with `(1+sLo7)·vX ≤ vb3 − d7 − vtLo7`. -/
  head7 : R.vb3Hi + E7.vtSlopeLo * B.d7Hi + (1 + E7.vtSlopeLo) * E7.margin
      < (1 + E7.vtSlopeLo) * R.voutLo + E7.vtLo
  /-- M9: `vds = vX`, with `(1+sHi7)·vX ≥ vb3 − d7 − vtHi7`. -/
  head9 : (1 + E7.vtSlopeHi) * (B.d9Hi + E9.margin) < R.vb3Lo - B.d7Hi - E7.vtHi
  -- region box: every `vsb` lies in `[0, vdd]` and every `vds` below `vdd`
  vsbLo1 : E1.vsbLo ≤ 0
  vsbHi1 : R.vddHi ≤ E1.vsbHi
  vdsHi1 : R.vddHi ≤ E1.vdsHi
  vsbLo3 : E3.vsbLo ≤ 0
  vsbHi3 : R.vddHi ≤ E3.vsbHi
  vdsHi3 : R.vddHi ≤ E3.vdsHi
  vsbLo5 : E5.vsbLo ≤ 0
  vsbHi5 : R.vddHi ≤ E5.vsbHi
  vdsHi5 : R.vddHi ≤ E5.vdsHi
  vsbLo7 : E7.vsbLo ≤ 0
  vsbHi7 : R.vddHi ≤ E7.vsbHi
  vdsHi7 : R.vddHi ≤ E7.vdsHi
  vsbLo9 : E9.vsbLo ≤ 0
  vsbHi9 : R.vddHi ≤ E9.vsbHi
  vdsHi9 : R.vddHi ≤ E9.vdsHi
  vsbLo11 : E11.vsbLo ≤ 0
  vsbHi11 : R.vddHi ≤ E11.vsbHi
  vdsHi11 : R.vddHi ≤ E11.vdsHi

/-! ### Real-arithmetic steps of the region proof -/

/-- Upper saturation-voltage bound from the square-law current bound. -/
theorem d_le_hi {kLo iHi dHi I d : ℝ} (hk : 0 ≤ kLo) (hdH : 0 ≤ dHi)
    (hs : 2 * iHi ≤ kLo * (dHi * dHi)) (hcur : kLo * (d * d) ≤ 2 * I) (hI : I < iHi) :
    d ≤ dHi := by
  by_contra h
  have h2 := mul_le_mul_of_nonneg_left (mul_self_lt_mul_self hdH (not_le.mp h)).le hk
  linarith

/-- Lower saturation-voltage bound from the square-law current bound. -/
theorem lo_le_d {kHi iLo dLo I d : ℝ} (hk : 0 ≤ kHi) (hd : 0 < d)
    (hs : kHi * (dLo * dLo) ≤ 2 * iLo) (hcur : 2 * I ≤ kHi * (d * d)) (hI : iLo < I) :
    dLo ≤ d := by
  by_contra h
  have h2 := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hd.le (not_le.mp h).le) hk
  linarith

private theorem lt_of_scaled {s x y : ℝ} (hs : 0 ≤ s) (h : (1 + s) * x < (1 + s) * y) : x < y :=
  lt_of_mul_lt_mul_left h (by linarith)

/-- M11 headroom (`vds = vP`). -/
theorem headroom11 {s vt vcm vP d1 d11 m vcmLo d1Hi d11Hi : ℝ} (hs : 0 ≤ s)
    (hstat : vcm - vP - d1 ≤ vt + s * vP) (hvcm : vcmLo ≤ vcm) (hd1 : d1 ≤ d1Hi)
    (hd11 : d11 ≤ d11Hi) (hside : (1 + s) * (d11Hi + m) < vcmLo - d1Hi - vt) :
    d11 + m < vP := by
  apply lt_of_scaled hs
  linarith [mul_le_mul_of_nonneg_left hd11 hs]

/-- M1 headroom (`vds = vF − vP`): both node bounds, each scaled by the other's factor. -/
theorem headroom1 {s1 s5 vt1 vt5 vcm vb2 vdd vP vF d1 d5 m vcmHi vb2Lo vddLo d1Hi d5Lo : ℝ}
    (hs1 : 0 ≤ s1) (hs5 : 0 ≤ s5)
    (hP : vt1 + s1 * vP ≤ vcm - vP - d1) (hF : vt5 + s5 * (vdd - vF) ≤ vF - vb2 - d5)
    (hvcm : vcm ≤ vcmHi) (hvb2 : vb2Lo ≤ vb2) (hvdd : vddLo ≤ vdd)
    (hd1 : d1 ≤ d1Hi) (hd5 : d5Lo ≤ d5)
    (hside : (1 + s5) * (vcmHi - d1Hi - vt1) + (1 + s1) * (1 + s5) * (d1Hi + m)
      < (1 + s1) * (vb2Lo + d5Lo + vt5 + s5 * vddLo)) :
    d1 + m < vF - vP := by
  have h1 : 0 ≤ 1 + s1 := by linarith
  have h5 : 0 ≤ 1 + s5 := by linarith
  have hF' : vb2Lo + d5Lo + vt5 + s5 * vddLo ≤ (1 + s5) * vF := by
    linarith [mul_le_mul_of_nonneg_left hvdd hs5]
  have hP' : (1 + s1) * vP ≤ vcmHi - d1 - vt1 := by linarith
  have hA := mul_le_mul_of_nonneg_left hF' h1
  have hB := mul_le_mul_of_nonneg_left hP' h5
  have hC := mul_le_mul_of_nonneg_left hd1 (mul_nonneg h5 hs1)
  refine lt_of_mul_lt_mul_left (a := (1 + s1) * (1 + s5)) ?_ (mul_nonneg h1 h5)
  linarith

/-- M3 headroom (`vds = vdd − vF`). -/
theorem headroom3 {s vt vdd vb2 vF d5 d3 m vddLo vb2Hi d5Hi d3Hi : ℝ} (hs : 0 ≤ s)
    (hstat : vF - vb2 - d5 ≤ vt + s * (vdd - vF)) (hvdd : vddLo ≤ vdd) (hvb2 : vb2 ≤ vb2Hi)
    (hd5 : d5 ≤ d5Hi) (hd3 : d3 ≤ d3Hi)
    (hside : (1 + s) * (d3Hi + m) < vddLo - vb2Hi - d5Hi - vt) :
    d3 + m < vdd - vF := by
  apply lt_of_scaled hs
  linarith [mul_le_mul_of_nonneg_left hd3 hs]

/-- M5 headroom (`vds = vF − vout`). -/
theorem headroom5 {s vt vdd vb2 vout vF d5 m vddLo vb2Lo voutHi d5Hi : ℝ} (hs : 0 ≤ s)
    (hstat : vt + s * (vdd - vF) ≤ vF - vb2 - d5) (hvdd : vddLo ≤ vdd) (hvb2 : vb2Lo ≤ vb2)
    (hvout : vout ≤ voutHi) (hd5 : d5 ≤ d5Hi)
    (hside : (1 + s) * (voutHi + m) + s * d5Hi < vb2Lo + vt + s * vddLo) :
    d5 + m < vF - vout := by
  apply lt_of_scaled hs
  linarith [mul_le_mul_of_nonneg_left hvdd hs, mul_le_mul_of_nonneg_left hvout hs,
    mul_le_mul_of_nonneg_left hd5 hs]

/-- M7 headroom (`vds = vout − vX`). -/
theorem headroom7 {s vt vb3 vout vX d7 m voutLo vb3Hi d7Hi : ℝ} (hs : 0 ≤ s)
    (hstat : vt + s * vX ≤ vb3 - vX - d7) (hvout : voutLo ≤ vout) (hvb3 : vb3 ≤ vb3Hi)
    (hd7 : d7 ≤ d7Hi) (hside : vb3Hi + s * d7Hi + (1 + s) * m < (1 + s) * voutLo + vt) :
    d7 + m < vout - vX := by
  apply lt_of_scaled hs
  linarith [mul_le_mul_of_nonneg_left hvout hs, mul_le_mul_of_nonneg_left hd7 hs]

/-- M9 headroom (`vds = vX`). -/
theorem headroom9 {s vt vb3 vX d7 d9 m vb3Lo d7Hi d9Hi : ℝ} (hs : 0 ≤ s)
    (hstat : vb3 - vX - d7 ≤ vt + s * vX) (hvb3 : vb3Lo ≤ vb3) (hd7 : d7 ≤ d7Hi)
    (hd9 : d9 ≤ d9Hi) (hside : (1 + s) * (d9Hi + m) < vb3Lo - d7Hi - vt) :
    d9 + m < vX := by
  apply lt_of_scaled hs
  linarith [mul_le_mul_of_nonneg_left hd9 hs]

/-! ### Valid region -/

/-- Every device of the folded cascode is in the valid region of its envelope. -/
theorem in_region (E1 E3 E5 E7 E9 E11 : Envelope) (R : VRanges) (B : DBounds)
    (hside : RegionSide E1 E3 E5 E7 E9 E11 R B)
    (n : Nodes) (b1 b3 b5 b7 b9 b11 : Bias) (hw : Wiring n b1 b3 b5 b7 b9 b11)
    (hv : R.Contains n) (I1 I3 I5 I7 I9 I11 d1 d3 d5 d7 d9 d11 : ℝ)
    (h1 : E1.Stat b1 I1 d1) (h3 : E3.Stat b3 I3 d3) (h5 : E5.Stat b5 I5 d5)
    (h7 : E7.Stat b7 I7 d7) (h9 : E9.Stat b9 I9 d9) (h11 : E11.Stat b11 I11 d11)
    (c1 : E1.iLo < I1 ∧ I1 < E1.iHi) (c3 : E3.iLo < I3 ∧ I3 < E3.iHi)
    (c5 : E5.iLo < I5 ∧ I5 < E5.iHi) (c7 : E7.iLo < I7 ∧ I7 < E7.iHi)
    (c9 : E9.iLo < I9 ∧ I9 < E9.iHi) (c11 : E11.iLo < I11 ∧ I11 < E11.iHi)
    (hpos : 0 ≤ b1.vds ∧ 0 ≤ b3.vds ∧ 0 ≤ b5.vds ∧ 0 ≤ b7.vds ∧ 0 ≤ b9.vds ∧ 0 ≤ b11.vds) :
    E1.InRegion b1 I1 d1 ∧ E3.InRegion b3 I3 d3 ∧ E5.InRegion b5 I5 d5 ∧
    E7.InRegion b7 I7 d7 ∧ E9.InRegion b9 I9 d9 ∧ E11.InRegion b11 I11 d11 := by
  obtain ⟨hdd1, hdd2, hb21, hb22, hb31, hb32, hcm1, hcm2, ho1, ho2⟩ := hv
  obtain ⟨p1, p3, p5, p7, p9, p11⟩ := hpos
  rw [hw.vds1] at p1
  rw [hw.vds3] at p3
  rw [hw.vds5] at p5
  rw [hw.vds7] at p7
  rw [hw.vds9] at p9
  rw [hw.vds11] at p11
  -- saturation-voltage bounds
  have u1 := d_le_hi hside.kLo1 hside.dHi1_nonneg hside.dHi1 h1.cur_lo c1.2
  have u3 := d_le_hi hside.kLo3 hside.dHi3_nonneg hside.dHi3 h3.cur_lo c3.2
  have u5 := d_le_hi hside.kLo5 hside.dHi5_nonneg hside.dHi5 h5.cur_lo c5.2
  have u7 := d_le_hi hside.kLo7 hside.dHi7_nonneg hside.dHi7 h7.cur_lo c7.2
  have u9 := d_le_hi hside.kLo9 hside.dHi9_nonneg hside.dHi9 h9.cur_lo c9.2
  have u11 := d_le_hi hside.kLo11 hside.dHi11_nonneg hside.dHi11 h11.cur_lo c11.2
  have l5 := lo_le_d hside.kHi5 h5.d_pos hside.dLo5 h5.cur_hi c5.1
  -- static relations in node voltages
  have t1lo := h1.vt_lo
  have t1hi := h1.vt_hi
  have t5lo := h5.vt_lo
  have t5hi := h5.vt_hi
  have t7lo := h7.vt_lo
  have t7hi := h7.vt_hi
  rw [hw.vgs1, hw.vsb1] at t1lo t1hi
  rw [hw.vgs5, hw.vsb5] at t5lo t5hi
  rw [hw.vgs7, hw.vsb7] at t7lo t7hi
  -- headroom of every device
  have g11 : d11 + E11.margin < n.vP := headroom11 hside.s1Hi t1hi hcm1 u1 u11 hside.head11
  have g1 : d1 + E1.margin < n.vF - n.vP :=
    headroom1 hside.s1Lo hside.s5Lo t1lo t5lo hcm2 hb21 hdd1 u1 l5 hside.head1
  have g3 : d3 + E3.margin < n.vdd - n.vF :=
    headroom3 hside.s5Hi t5hi hdd1 hb22 u5 u3 hside.head3
  have g5 : d5 + E5.margin < n.vF - n.vout :=
    headroom5 hside.s5Lo t5lo hdd1 hb21 ho2 u5 hside.head5
  have g7 : d7 + E7.margin < n.vout - n.vX := headroom7 hside.s7Lo t7lo ho1 hb32 u7 hside.head7
  have g9 : d9 + E9.margin < n.vX := headroom9 hside.s7Hi t7hi hb31 u7 u9 hside.head9
  -- node ordering: 0 < vP ≤ vF < vdd and 0 ≤ vX ≤ vout ≤ vF
  have hP : 0 < n.vP := by linarith [h11.d_pos, hside.m11]
  have hF : n.vF < n.vdd := by linarith [h3.d_pos, hside.m3]
  have S := hside
  refine ⟨⟨h1, ?_, ?_, ?_, ?_, c1.1, c1.2⟩, ⟨h3, ?_, ?_, ?_, ?_, c3.1, c3.2⟩,
    ⟨h5, ?_, ?_, ?_, ?_, c5.1, c5.2⟩, ⟨h7, ?_, ?_, ?_, ?_, c7.1, c7.2⟩,
    ⟨h9, ?_, ?_, ?_, ?_, c9.1, c9.2⟩, ⟨h11, ?_, ?_, ?_, ?_, c11.1, c11.2⟩⟩ <;>
    simp only [hw.vds1, hw.vsb1, hw.vds3, hw.vsb3, hw.vds5, hw.vsb5, hw.vds7, hw.vsb7,
      hw.vds9, hw.vsb9, hw.vds11, hw.vsb11] <;>
    linarith [S.vsbLo1, S.vsbHi1, S.vdsHi1, S.vsbLo3, S.vsbHi3, S.vdsHi3, S.vsbLo5, S.vsbHi5,
      S.vdsHi5, S.vsbLo7, S.vsbHi7, S.vdsHi7, S.vsbLo9, S.vsbHi9, S.vdsHi9, S.vsbLo11,
      S.vsbHi11, S.vdsHi11]

/-! ## Gain -/

/-- Rational block constants of the gain route: the gain target `N`, the largest load
conductance `gLHi`, the block bounds `GmLo`, `GupHi`, `GdnHi`, and the helpers `gH` (upper bound
on `gds1 + gds3`), `gm1L` (lower bound on `gm1`), `XLo` (lower bound on `(1 + eLo5)·gm5`). -/
structure GainConsts where
  N : ℝ
  gLHi : ℝ
  GmLo : ℝ
  GupHi : ℝ
  GdnHi : ℝ
  gH : ℝ
  gm1L : ℝ
  XLo : ℝ

/-- The numeric side conditions listed under "Gain" in the math reference, plus sign conditions.
Every field is a polynomial inequality in the fields of the envelopes and of `G`; the squared
forms stand for the square roots that define the block constants.  The block conditions are
those `gen/fcenv.py`'s `_gain` evaluates. -/
structure GainSide (E1 E3 E5 E7 E9 : Envelope) (G : GainConsts) : Prop where
  -- currents are nonnegative
  i1Lo : 0 ≤ E1.iLo
  i3Lo : 0 ≤ E3.iLo
  i5Lo : 0 ≤ E5.iLo
  i7Lo : 0 ≤ E7.iLo
  i9Lo : 0 ≤ E9.iLo
  -- output-conductance ratios (`gds7`, `gds9` strictly positive make the determinant positive)
  r1Lo : 0 ≤ E1.rLo
  r3Lo : 0 ≤ E3.rLo
  r5Lo : 0 ≤ E5.rLo
  r7Lo : 0 < E7.rLo
  r9Lo : 0 < E9.rLo
  r1Hi : 0 ≤ E1.rHi
  r3Hi : 0 ≤ E3.rHi
  r9Hi : 0 ≤ E9.rHi
  -- transconductance and body-effect ratios
  a1 : 0 ≤ E1.a
  a5 : 0 ≤ E5.a
  e5Lo : 0 ≤ 1 + E5.eLo
  e7Lo : 0 ≤ 1 + E7.eLo
  -- block-constant signs
  N_nonneg : 0 ≤ G.N
  GmLo_nonneg : 0 ≤ G.GmLo
  GupHi_nonneg : 0 ≤ G.GupHi
  GdnHi_nonneg : 0 ≤ G.GdnHi
  XLo_pos : 0 < G.XLo
  -- block conditions
  /-- `gds1 + gds3 ≤ gH`. -/
  gH : E1.rHi * E1.iHi + E3.rHi * E3.iHi ≤ G.gH
  /-- `gm1L ≤ gm1`. -/
  gm1L : G.gm1L * G.gm1L ≤ E1.a * E1.iLo
  /-- `XLo ≤ (1 + eLo5)·gm5`. -/
  XLo : G.XLo * G.XLo ≤ (1 + E5.eLo) * (1 + E5.eLo) * E5.a * E5.iLo
  /-- `gds5·g ≤ GupHi·(X + g)`. -/
  GupHi : E5.rHi * E5.rHi * E5.iHi * (G.gH * G.gH)
      ≤ G.GupHi * G.GupHi * ((1 + E5.eLo) * (1 + E5.eLo)) * E5.a
  /-- `gds7·gds9 ≤ GdnHi·Y`. -/
  GdnHi : E7.rHi * E7.rHi * E7.iHi * (E9.rHi * E9.rHi) * (E9.iHi * E9.iHi)
      ≤ G.GdnHi * G.GdnHi * ((1 + E7.eLo) * (1 + E7.eLo)) * E7.a
  /-- `GmLo·(X + g) ≤ gm1·X`. -/
  GmLo : G.GmLo * (G.XLo + G.gH) ≤ G.gm1L * G.XLo
  /-- `N·(gL + Gup + Gdn) ≤ Gm`. -/
  gain_min : G.N * (G.gLHi + G.GupHi + G.GdnHi) ≤ G.GmLo

/-! ### Real-arithmetic steps of the gain proof -/

/-- A lower square-root bound: `x ≤ y` from `x·x ≤ y·y` and `0 ≤ y`. -/
theorem le_of_mul_self_le {x y : ℝ} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_contra hc
  have := mul_self_lt_mul_self hy (not_le.mp hc)
  linarith

/-- Upper cascode block: `gds5·g ≤ Gup·(X + g)` with `X = gm5 + gmb5 + gds5`. -/
theorem block_up {gm5 gmb5 gds5 g I5 a5 e5 r5Hi i5Hi gH Gup : ℝ}
    (hgm : 0 ≤ gm5) (hgmlo : a5 * I5 ≤ gm5 * gm5) (hgmb : e5 * gm5 ≤ gmb5)
    (hgds0 : 0 ≤ gds5) (hgds : gds5 ≤ r5Hi * I5) (hI0 : 0 ≤ I5) (hI : I5 ≤ i5Hi)
    (hg0 : 0 ≤ g) (hg : g ≤ gH) (he : 0 ≤ 1 + e5) (hG : 0 ≤ Gup)
    (hside : r5Hi * r5Hi * i5Hi * (gH * gH) ≤ Gup * Gup * ((1 + e5) * (1 + e5)) * a5) :
    gds5 * g ≤ Gup * (gm5 + gmb5 + gds5 + g) := by
  have p1 : gds5 * g ≤ r5Hi * I5 * gH := mul_le_mul hgds hg hg0 (hgds0.trans hgds)
  have q1 := mul_self_le_mul_self (mul_nonneg hgds0 hg0) p1
  have q2 := mul_le_mul_of_nonneg_right hI (mul_nonneg (mul_self_nonneg (r5Hi * gH)) hI0)
  have q3 := mul_le_mul_of_nonneg_left hside hI0
  have q4 := mul_le_mul_of_nonneg_left hgmlo
    (mul_self_nonneg (Gup * (1 + e5)))
  have sq : (gds5 * g) * (gds5 * g) ≤ (Gup * ((1 + e5) * gm5)) * (Gup * ((1 + e5) * gm5)) := by
    nlinarith
  have hz := le_of_mul_self_le (mul_nonneg hG (mul_nonneg he hgm)) sq
  have h1 := mul_le_mul_of_nonneg_left (show (1 + e5) * gm5 ≤ gm5 + gmb5 by linarith) hG
  have h2 := mul_nonneg hG (add_nonneg hgds0 hg0)
  linarith

/-- Lower cascode block: `gds7·gds9 ≤ Gdn·Y` with `Y = gm7 + gmb7 + gds7 + gds9`. -/
theorem block_dn {gm7 gmb7 gds7 gds9 I7 I9 a7 e7 r7Hi r9Hi i7Hi i9Hi Gdn : ℝ}
    (hgm : 0 ≤ gm7) (hgmlo : a7 * I7 ≤ gm7 * gm7) (hgmb : e7 * gm7 ≤ gmb7)
    (hgds7_0 : 0 ≤ gds7) (hgds7 : gds7 ≤ r7Hi * I7) (hI7_0 : 0 ≤ I7) (hI7 : I7 ≤ i7Hi)
    (hgds9_0 : 0 ≤ gds9) (hgds9 : gds9 ≤ r9Hi * I9) (hI9 : I9 ≤ i9Hi) (hr9 : 0 ≤ r9Hi)
    (he : 0 ≤ 1 + e7) (hG : 0 ≤ Gdn)
    (hside : r7Hi * r7Hi * i7Hi * (r9Hi * r9Hi) * (i9Hi * i9Hi)
      ≤ Gdn * Gdn * ((1 + e7) * (1 + e7)) * a7) :
    gds7 * gds9 ≤ Gdn * (gm7 + gmb7 + gds7 + gds9) := by
  have g9 : gds9 ≤ r9Hi * i9Hi := hgds9.trans (mul_le_mul_of_nonneg_left hI9 hr9)
  have p1 : gds7 * gds9 ≤ r7Hi * I7 * (r9Hi * i9Hi) :=
    mul_le_mul hgds7 g9 hgds9_0 (hgds7_0.trans hgds7)
  have q1 := mul_self_le_mul_self (mul_nonneg hgds7_0 hgds9_0) p1
  have q2 := mul_le_mul_of_nonneg_right hI7
    (mul_nonneg (mul_self_nonneg (r7Hi * (r9Hi * i9Hi))) hI7_0)
  have q3 := mul_le_mul_of_nonneg_left hside hI7_0
  have q4 := mul_le_mul_of_nonneg_left hgmlo (mul_self_nonneg (Gdn * (1 + e7)))
  have sq : (gds7 * gds9) * (gds7 * gds9)
      ≤ (Gdn * ((1 + e7) * gm7)) * (Gdn * ((1 + e7) * gm7)) := by
    nlinarith
  have hz := le_of_mul_self_le (mul_nonneg hG (mul_nonneg he hgm)) sq
  have h1 := mul_le_mul_of_nonneg_left (show (1 + e7) * gm7 ≤ gm7 + gmb7 by linarith) hG
  have h2 := mul_nonneg hG (add_nonneg hgds7_0 hgds9_0)
  linarith

/-- Transconductance block: `Gm·(X + g) ≤ gm1·X`. -/
theorem block_gm {gm1 X g gm1L XLo gH Gm : ℝ} (hgm1 : gm1L ≤ gm1) (hX : XLo ≤ X)
    (hg0 : 0 ≤ g) (hg : g ≤ gH) (hGm : 0 ≤ Gm) (hXLo : 0 < XLo)
    (hside : Gm * (XLo + gH) ≤ gm1L * XLo) :
    Gm * (X + g) ≤ gm1 * X := by
  have hgH := mul_le_mul_of_nonneg_left hg hGm
  have hGmL : Gm ≤ gm1L := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.mp h) hXLo
    linarith [mul_nonneg hGm (hg0.trans hg)]
  have h1 := mul_le_mul_of_nonneg_right hgm1 (hXLo.le.trans hX)
  have h2 := mul_nonneg (sub_nonneg.mpr hGmL) (sub_nonneg.mpr hX)
  linarith

/-! ### Gain -/

/-- Small-signal gain at least `N`: any solution of the KCL equations with small-signal
parameters in the envelopes' ranges has `N·vin ≤ −vO`. -/
theorem gain (E1 E3 E5 E7 E9 : Envelope) (G : GainConsts) (hside : GainSide E1 E3 E5 E7 E9 G)
    (I1 I3 I5 I7 I9 gm1 gds1 gmb1 gm3 gds3 gmb3 gm5 gds5 gmb5 gm7 gds7 gmb7 gm9 gds9 gmb9 : ℝ)
    (s1 : E1.SS I1 gm1 gds1 gmb1) (s3 : E3.SS I3 gm3 gds3 gmb3) (s5 : E5.SS I5 gm5 gds5 gmb5)
    (s7 : E7.SS I7 gm7 gds7 gmb7) (s9 : E9.SS I9 gm9 gds9 gmb9)
    (c1 : E1.iLo < I1 ∧ I1 < E1.iHi) (c3 : E3.iLo < I3 ∧ I3 < E3.iHi) (c5 : E5.iLo < I5 ∧ I5 < E5.iHi)
    (c7 : E7.iLo < I7 ∧ I7 < E7.iHi) (c9 : E9.iLo < I9 ∧ I9 < E9.iHi)
    (gL vin vF vO vX : ℝ) (hL : 0 ≤ gL ∧ gL ≤ G.gLHi) (hvin : 0 < vin)
    (kF : (gm1 * vin + gds1 * vF) + gds3 * vF + ((gm5 + gmb5) * vF + gds5 * (vF - vO)) = 0)
    (kO : ((gm5 + gmb5) * vF + gds5 * (vF - vO)) = (-(gm7 + gmb7) * vX + gds7 * (vO - vX)) + gL * vO)
    (kX : (-(gm7 + gmb7) * vX + gds7 * (vO - vX)) = gds9 * vX) :
    G.N * vin ≤ -vO := by
  have S := hside
  -- currents and output conductances are nonnegative
  have I1p : 0 ≤ I1 := by linarith [S.i1Lo, c1.1]
  have I3p : 0 ≤ I3 := by linarith [S.i3Lo, c3.1]
  have I5p : 0 ≤ I5 := by linarith [S.i5Lo, c5.1]
  have I7p : 0 < I7 := by linarith [S.i7Lo, c7.1]
  have I9p : 0 < I9 := by linarith [S.i9Lo, c9.1]
  have o1 : 0 ≤ gds1 := (mul_nonneg S.r1Lo I1p).trans s1.gds_lo
  have o3 : 0 ≤ gds3 := (mul_nonneg S.r3Lo I3p).trans s3.gds_lo
  have o5 : 0 ≤ gds5 := (mul_nonneg S.r5Lo I5p).trans s5.gds_lo
  have o7 : 0 < gds7 := (mul_pos S.r7Lo I7p).trans_le s7.gds_lo
  have o9 : 0 < gds9 := (mul_pos S.r9Lo I9p).trans_le s9.gds_lo
  -- `g = gds1 + gds3 ≤ gH`
  have hg : gds1 + gds3 ≤ G.gH := by
    have := mul_le_mul_of_nonneg_left c1.2.le S.r1Hi
    have := mul_le_mul_of_nonneg_left c3.2.le S.r3Hi
    linarith [s1.gds_hi, s3.gds_hi, S.gH]
  -- `gm1L ≤ gm1` and `XLo ≤ (1 + eLo5)·gm5 ≤ X`
  have hgm1 : G.gm1L ≤ gm1 := by
    apply le_of_mul_self_le s1.gm_nonneg
    linarith [S.gm1L, mul_le_mul_of_nonneg_left c1.1.le S.a1, s1.gm_lo]
  have hX5 : G.XLo ≤ (1 + E5.eLo) * gm5 := by
    apply le_of_mul_self_le (mul_nonneg S.e5Lo s5.gm_nonneg)
    have h1 := mul_le_mul_of_nonneg_left c5.1.le
      (mul_nonneg (mul_self_nonneg (1 + E5.eLo)) S.a5)
    have h2 := mul_le_mul_of_nonneg_left s5.gm_lo (mul_self_nonneg (1 + E5.eLo))
    nlinarith [S.XLo]
  have hX : G.XLo ≤ gm5 + gmb5 + gds5 := by linarith [s5.gmb_lo]
  -- the four block facts
  have bup := block_up s5.gm_nonneg s5.gm_lo s5.gmb_lo o5 s5.gds_hi I5p c5.2.le
    (add_nonneg o1 o3) hg S.e5Lo S.GupHi_nonneg S.GupHi
  have bdn := block_dn s7.gm_nonneg s7.gm_lo s7.gmb_lo o7.le s7.gds_hi I7p.le c7.2.le
    o9.le s9.gds_hi c9.2.le S.r9Hi S.e7Lo S.GdnHi_nonneg S.GdnHi
  have bgm := block_gm hgm1 hX (add_nonneg o1 o3) hg S.GmLo_nonneg S.XLo_pos S.GmLo
  -- exact gain in Norton form, over the atoms `X`, `Y`
  have ex := FC.kcl_gain gm1 gm5 gm7 gmb5 gmb7 gds1 gds3 gds5 gds7 gds9 gL vin vF vO vX kF kO kX
  rw [FC.D_norton] at ex
  unfold FC.X FC.Y at ex
  have hY : 0 ≤ gm7 + gmb7 + gds7 + gds9 := by
    linarith [s7.gmb_lo, mul_nonneg S.e7Lo s7.gm_nonneg]
  have hg0 : 0 ≤ gds1 + gds3 := add_nonneg o1 o3
  generalize gm5 + gmb5 + gds5 = X at hX bup bgm ex
  generalize gm7 + gmb7 + gds7 + gds9 = Y at hY bdn ex
  generalize gds1 + gds3 = g at hg0 bup bgm ex
  have hXg : 0 < X + g := by linarith [S.XLo_pos]
  -- `D > 0` and `N·D ≤ gm1·X·Y`
  have hD : 0 < gL * (X + g) * Y + gds5 * g * Y + gds7 * gds9 * (X + g) := by
    have p1 := mul_nonneg (mul_nonneg hL.1 hXg.le) hY
    have p2 := mul_nonneg (mul_nonneg o5 hg0) hY
    have p3 := mul_pos (mul_pos o7 o9) hXg
    linarith
  have cert : G.N * (gL * (X + g) * Y + gds5 * g * Y + gds7 * gds9 * (X + g)) ≤ gm1 * X * Y := by
    have t1 := mul_le_mul_of_nonneg_right hL.2 (mul_nonneg hXg.le hY)
    have t2 := mul_le_mul_of_nonneg_right bup hY
    have t3 := mul_le_mul_of_nonneg_right bdn hXg.le
    have hDS : gL * (X + g) * Y + gds5 * g * Y + gds7 * gds9 * (X + g)
        ≤ (G.gLHi + G.GupHi + G.GdnHi) * ((X + g) * Y) := by linarith
    have t4 := mul_le_mul_of_nonneg_left hDS S.N_nonneg
    have t5 := mul_le_mul_of_nonneg_right S.gain_min (mul_nonneg hXg.le hY)
    have t6 := mul_le_mul_of_nonneg_right bgm hY
    linarith
  generalize gL * (X + g) * Y + gds5 * g * Y + gds7 * gds9 * (X + g) = D at hD cert ex
  generalize gm1 * X * Y = A at cert ex
  -- `−vO·D = A·vin ≥ N·D·vin`, so `−vO ≥ N·vin`
  have h1 := mul_le_mul_of_nonneg_right cert hvin.le
  by_contra hn
  have h2 := mul_lt_mul_of_pos_left (not_le.mp hn) hD
  linarith

/-! ## Composed -/

/-- Conclusion of the composed theorem: region membership and the gain claim, for given devices.
Every device is in the valid region of its envelope at its bias, and any solution of the three
KCL equations whose coefficients are the devices' actual small-signal parameters
(`Env.Device.gm`, `gds`, `gmb` at their biases) has gain at least `G.N`. -/
def Claim (E1 E3 E5 E7 E9 E11 : Envelope) (G : GainConsts)
    (dev1 dev3 dev5 dev7 dev9 dev11 : Device) (b1 b3 b5 b7 b9 b11 : Bias) : Prop :=
  (E1.InRegion b1 (dev1.id b1) (dev1.vdsat b1) ∧ E3.InRegion b3 (dev3.id b3) (dev3.vdsat b3) ∧
    E5.InRegion b5 (dev5.id b5) (dev5.vdsat b5) ∧ E7.InRegion b7 (dev7.id b7) (dev7.vdsat b7) ∧
    E9.InRegion b9 (dev9.id b9) (dev9.vdsat b9) ∧
    E11.InRegion b11 (dev11.id b11) (dev11.vdsat b11)) ∧
  ∀ gL vin vF vO vX : ℝ, 0 ≤ gL → gL ≤ G.gLHi → 0 < vin →
    (dev1.gm b1 * vin + dev1.gds b1 * vF) + dev3.gds b3 * vF
      + ((dev5.gm b5 + dev5.gmb b5) * vF + dev5.gds b5 * (vF - vO)) = 0 →
    ((dev5.gm b5 + dev5.gmb b5) * vF + dev5.gds b5 * (vF - vO))
      = (-(dev7.gm b7 + dev7.gmb b7) * vX + dev7.gds b7 * (vO - vX)) + gL * vO →
    (-(dev7.gm b7 + dev7.gmb b7) * vX + dev7.gds b7 * (vO - vX)) = dev9.gds b9 * vX →
    G.N * vin ≤ -vO

-- `m11` is part of the stated interface but unused (see the docstring).
set_option linter.unusedVariables false in
/-- Composed theorem: devices satisfying their envelopes, wired as the folded cascode at an
admissible operating point, are all in their valid regions and the amplifier has gain at
least `G.N`.  (`m11` is not needed: M11 carries no small-signal parameter of the gain.) -/
theorem composed (E1 E3 E5 E7 E9 E11 : Envelope) (R : VRanges) (B : DBounds) (G : GainConsts)
    (hr : RegionSide E1 E3 E5 E7 E9 E11 R B) (hg : GainSide E1 E3 E5 E7 E9 G)
    (dev1 dev3 dev5 dev7 dev9 dev11 : Device)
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
    Claim E1 E3 E5 E7 E9 E11 G dev1 dev3 dev5 dev7 dev9 dev11 b1 b3 b5 b7 b9 b11 := by
  have reg := in_region E1 E3 E5 E7 E9 E11 R B hr n b1 b3 b5 b7 b9 b11 hw hv
    (dev1.id b1) (dev3.id b3) (dev5.id b5) (dev7.id b7) (dev9.id b9) (dev11.id b11)
    (dev1.vdsat b1) (dev3.vdsat b3) (dev5.vdsat b5) (dev7.vdsat b7) (dev9.vdsat b9)
    (dev11.vdsat b11) h1 h3 h5 h7 h9 h11 c1 c3 c5 c7 c9 c11 hpos
  refine ⟨reg, fun gL vin vF vO vX hL0 hL1 hvin kF kO kX => ?_⟩
  obtain ⟨r1, r3, r5, r7, r9, -⟩ := reg
  exact gain E1 E3 E5 E7 E9 G hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (m1 b1 r1).2 (m3 b3 r3).2 (m5 b5 r5).2 (m7 b7 r7).2 (m9 b9 r9).2 c1 c3 c5 c7 c9
    gL vin vF vO vX ⟨hL0, hL1⟩ hvin kF kO kX

end FCEnv
