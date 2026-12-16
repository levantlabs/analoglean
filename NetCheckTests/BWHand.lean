/-
Hand vectors for the closed-loop bandwidth check (spec §20, text format `NC7`), written by hand.
Vectors generated from the Python reference (`gen/net/bw.py`): `NetCheckTests/BWV.lean`.
Evaluated with `native_decide`.

1. The source-coupling box `Dev.cuCR` on `ota5_unity_cl` (values computed by hand from the
   overlaps `cgso = cgdo = 2.5·10⁻¹⁶ F/µm`, `cox = 8.4·10⁻¹⁵ F/µm²` and the Meyer table of
   `Dev.level1t`).
2. The slice stage `BW.slicesBW` on a one-node system: a resistor `g = 1000 µS` from the source
   rail to the node, `C1 = 1 µF` from the source rail to the node, `C2 = 1 µF` to ground, so
   `H(jω) = (g + jωC1)/(g + jω(C1 + C2))`, `|H|` falls from 1 to 1/2 with `|H|² = 1/2` at
   `ω = √(5·10⁵) ≈ 707 rad/s` (112.5 Hz). `J = [g]`, `r = −∂F/∂u = [g]`, `C = [C1 + C2]`,
   `c_u = [−C1]` (the capacitor from the rail stamps `−C1`).
-/
import NetCheck.Dev.BW
import NetCheck.Dev.Level1T

namespace NetCheckTests.BWHand

open NetCheck

def netlist : NetCheck.Netlist 4 2 3 where
  nodeNames := ["A", "P", "OUT", "VBN"]
  rails := [⟨"vdd", "vdd", (.ext 0)⟩, ⟨"vcm", "vcm", (.ext 1)⟩]
  techN := ⟨(.const (2 / 25 : Rat)), (1 / 1000 : Rat)⟩
  techP := ⟨(.const (1 / 10 : Rat)), (1 / 1000 : Rat)⟩
  T0 := (6003 / 20 : Rat)
  elems := [
    .mos "M1" .level1t .n (.free 0) (.rail 1) (.free 1) .gnd (8 / 1 : Rat) (1 / 1 : Rat),
    .mos "M2" .level1t .n (.free 2) (.free 2) (.free 1) .gnd (8 / 1 : Rat) (1 / 1 : Rat),
    .mos "M3" .level1t .p (.free 0) (.free 0) (.rail 0) (.rail 0) (12 / 1 : Rat) (1 / 1 : Rat),
    .mos "M4" .level1t .p (.free 2) (.free 0) (.rail 0) (.rail 0) (12 / 1 : Rat) (1 / 1 : Rat),
    .mos "M5" .level1t .n (.free 1) (.free 3) .gnd .gnd (16 / 1 : Rat) (1 / 1 : Rat),
    .mos "MB1" .level1t .n (.free 3) (.free 3) .gnd .gnd (16 / 1 : Rat) (1 / 1 : Rat),
    .cap "CL" (.free 2) .gnd (1 / 1000000000000 : Rat),
    .isrc "iref" (.rail 0) (.free 3) (.ext 2)]
  ovN := ⟨(1 / 4000000000000000 : Rat), (1 / 4000000000000000 : Rat)⟩
  ovP := ⟨(1 / 4000000000000000 : Rat), (1 / 4000000000000000 : Rat)⟩
  coxN := (21 / 2500000000000000 : Rat)
  coxP := (21 / 2500000000000000 : Rat)

/-! ## 1. The source-coupling box -/

/-- Source `vcm` (M1's gate), every MOS in `sat`: node A gets `−cgdo·W1 = −2·10⁻¹⁵ F`, node P
`−(cgso·W1 + 2/3·cox·W1·L1) = −4.68·10⁻¹⁴ F` (µF below); radius 0. -/
theorem cu_vcm_sat :
    Dev.cuCR Dev.level1t netlist 1 [.sat, .sat, .sat, .sat, .sat, .sat] =
      ([-1 / 500000000, -117 / 2500000000, 0, 0], [0, 0, 0, 0]) := by native_decide

/-- Source `vcm`, M1 in `triode` (Meyer box `cgs ∈ X·(7/12 ± 1/12)`, `cgd ∈ X·(1/4 ± 1/4)`,
`X = 6.72·10⁻¹⁴ F`). -/
theorem cu_vcm_triode :
    Dev.cuCR Dev.level1t netlist 1 [.triode, .sat, .sat, .sat, .sat, .sat] =
      ([-47 / 2500000000, -103 / 2500000000, 0, 0], [21 / 1250000000, 7 / 1250000000, 0, 0]) := by
  native_decide

/-- Source `vdd` (M3/M4 sources and bulks), all `sat`: node A (gate of M3 and M4) gets
`−2·(cgso·W + 2/3·cox·W·L) = −1.404·10⁻¹³ F`. -/
theorem cu_vdd_sat :
    Dev.cuCR Dev.level1t netlist 0 [.sat, .sat, .sat, .sat, .sat, .sat] =
      ([-351 / 2500000000, 0, 0, 0], [0, 0, 0, 0]) := by native_decide

/-! ## 2. The slice stage on the one-node system -/

def Dq : Int := 1000000000000
def M1 : List (Nat × Nat × Form) := [(0, 0, ⟨1000 * Dq, [], 0⟩)]
def r1 : List (Nat × Form) := [(0, ⟨1000 * Dq, [], 0⟩)]
/-- `ω` ends `1, 10, 20, …, 4000` rad/s. -/
def ws1 : List Nat := 1 :: (List.range 400).map (fun i => 10 * (i + 1))
/-- `μ` ends `2.5·10⁻⁵ … 2.5·10⁻⁴` s/rad (`μ_k·ω_m = 2.5·10¹¹·4000 = 10¹⁵`). -/
def mus1 : List Nat := (List.range 10).map (fun i => 25000000000 * (i + 1))

/-- Within 3 dB (`a = 0.708`) to 50 Hz, peaking at most `b = 1.01`. -/
theorem hand_pass :
    BW.slicesBW 1 0 0 50 (7080 / 10000) (101 / 100) M1 r1 [[2]] [[0]] [-1] [0] ws1 mus1 = true := by
  native_decide

/-- `b = 0.99 < |H(0)| = 1`: the peak test fails. -/
theorem hand_peak_low :
    BW.slicesBW 1 0 0 50 (7080 / 10000) (99 / 100) M1 r1 [[2]] [[0]] [-1] [0] ws1 mus1 = false := by
  native_decide

/-- 120 Hz is above the true −3 dB point (112.5 Hz): the band test fails. -/
theorem hand_band_high :
    BW.slicesBW 1 0 0 120 (7080 / 10000) (101 / 100) M1 r1 [[2]] [[0]] [-1] [0] ws1 mus1 = false := by
  native_decide

/-- The last `ω` slice dropped: `μ_k·ω_m < 10¹⁵`, the tail is not covered. -/
theorem hand_gap :
    BW.slicesBW 1 0 0 50 (7080 / 10000) (101 / 100) M1 r1 [[2]] [[0]] [-1] [0] ws1.dropLast mus1 =
      false := by
  native_decide

/-- Only the first `μ` slice: the tail is not covered. -/
theorem hand_tail_short :
    BW.slicesBW 1 0 0 50 (7080 / 10000) (101 / 100) M1 r1 [[2]] [[0]] [-1] [0] ws1 (mus1.take 1) =
      false := by
  native_decide

/-- No slices at all. -/
theorem hand_empty :
    BW.slicesBW 1 0 0 50 (7080 / 10000) (101 / 100) M1 r1 [[2]] [[0]] [-1] [0] [] [] = false := by
  native_decide

/-- The `c_u` rows matter: with `c_u = −2 µF` (`C1 = 2`, `C2 = 0`, so `H = 1` at every `ω`) a
flat claim (`a = 0.99` to 600 Hz, `b = 1.01`) passes on the matching capacitance `[[2]]`, and
fails when the source coupling is dropped (`H = g/(g + 2jω)`, `−3 dB` at 79.6 Hz). -/
theorem hand_flat :
    BW.slicesBW 1 0 0 600 (99 / 100) (101 / 100) M1 r1 [[2]] [[0]] [-2] [0] ws1 mus1 = true := by
  native_decide

theorem hand_flat_no_cu :
    BW.slicesBW 1 0 0 600 (99 / 100) (101 / 100) M1 r1 [[2]] [[0]] [] [] ws1 mus1 = false := by
  native_decide

/-- A text with another magic token does not parse as `NC7`. -/
theorem parse_magic : parseWCert "NC6 1 1 0 L" = none := by native_decide

end NetCheckTests.BWHand
