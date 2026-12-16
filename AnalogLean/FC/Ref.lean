import AnalogLean.Env.FoldedCascode
import AnalogLean.Models.Level1T

/-!
# Folded cascode with the reference model

Joins the model-independent folded-cascode theorems (`FCEnv`) to the reference transistor model
(`Level1T`).  A `Config` holds every number of one instance: temperature range, parameter
ranges and region boxes of the six devices, ranges of the external voltages (cascode biases
tracking temperature), saturation-voltage bounds and gain block constants.  `Config.Side` is the
purely numeric part (proved by `env_side` in generated files); `Hyp` collects everything about
one operating point; `composed` says that under `Side`, every operating point satisfying `Hyp`
has all devices in their valid regions and gain at least `G.N`, at every temperature of the
range.

Route of `composed`: the `0 ≤ vds` facts and the wiring order the nodes
(`0 ≤ vP ≤ vF ≤ vdd`, `0 ≤ vX ≤ vout ≤ vF`), so every `vsb ≥ 0` and every `vds ≤ vddHi`;
`Level1T.stat_of_satEq` gives each static relation with `d = vdsat`; `FCEnv.in_region` gives
the headroom `vdsat + margin < vds`, so each device is on its saturation branch and its current
is the hypothesised one (`Level1T.id_of_satEq_of_head`); `Level1T.sat` and `FCEnv.composed`
finish.
-/

namespace FCRef

open Env

/-- Every number of one instance. Generated files build exactly one of these. -/
structure Config where
  (Tlo Thi T0 : ℝ)
  (r1 r3 r5 r7 r9 r11 : Level1T.PRange)
  (x1 x3 x5 x7 x9 x11 : Level1T.Box)
  (vddLo vddHi vcmLo vcmHi voutLo voutHi : ℝ)
  /-- Cascode gate biases: `lo ≤ vb − tc·(T − T0) ≤ hi`. -/
  (vb2Lo vb2Hi vb2Tc vb3Lo vb3Hi vb3Tc : ℝ)
  dB : FCEnv.DBounds
  G : FCEnv.GainConsts

/-- Ranges of the external voltages at temperature `T`: the cascode bias ranges shifted by
`tc·(T − T0)`, the others as configured. -/
@[env_side_simps]
def Config.vranges (C : Config) (T : ℝ) : FCEnv.VRanges where
  vddLo := C.vddLo
  vddHi := C.vddHi
  vb2Lo := C.vb2Lo + C.vb2Tc * (T - C.T0)
  vb2Hi := C.vb2Hi + C.vb2Tc * (T - C.T0)
  vb3Lo := C.vb3Lo + C.vb3Tc * (T - C.T0)
  vb3Hi := C.vb3Hi + C.vb3Tc * (T - C.T0)
  vcmLo := C.vcmLo
  vcmHi := C.vcmHi
  voutLo := C.voutLo
  voutHi := C.voutHi

/-- Envelopes of the six devices at temperature `T`. -/
@[env_side_simps] noncomputable def Config.env1 (C : Config) (T : ℝ) : Envelope :=
  Level1T.envelope C.r1 C.x1 T
@[env_side_simps] noncomputable def Config.env3 (C : Config) (T : ℝ) : Envelope :=
  Level1T.envelope C.r3 C.x3 T
@[env_side_simps] noncomputable def Config.env5 (C : Config) (T : ℝ) : Envelope :=
  Level1T.envelope C.r5 C.x5 T
@[env_side_simps] noncomputable def Config.env7 (C : Config) (T : ℝ) : Envelope :=
  Level1T.envelope C.r7 C.x7 T
@[env_side_simps] noncomputable def Config.env9 (C : Config) (T : ℝ) : Envelope :=
  Level1T.envelope C.r9 C.x9 T
@[env_side_simps] noncomputable def Config.env11 (C : Config) (T : ℝ) : Envelope :=
  Level1T.envelope C.r11 C.x11 T

/-- The numeric side conditions of an instance; nothing here mentions an operating point.
`fits*`: each device's ranges and box meet the model's `Fits` over `[Tlo, Thi]`.
`region`, `gain`: the envelope-level side conditions at every temperature of the range.
`T0_*`: each device range's reference temperature is the config's `T0`, so all six
devices and the config read their parameters at the same reference temperature. -/
structure Config.Side (C : Config) : Prop where
  fits1 : Level1T.Fits C.r1 C.x1 C.Tlo C.Thi
  fits3 : Level1T.Fits C.r3 C.x3 C.Tlo C.Thi
  fits5 : Level1T.Fits C.r5 C.x5 C.Tlo C.Thi
  fits7 : Level1T.Fits C.r7 C.x7 C.Tlo C.Thi
  fits9 : Level1T.Fits C.r9 C.x9 C.Tlo C.Thi
  fits11 : Level1T.Fits C.r11 C.x11 C.Tlo C.Thi
  region : ∀ T, C.Tlo ≤ T ∧ T ≤ C.Thi →
    FCEnv.RegionSide (C.env1 T) (C.env3 T) (C.env5 T) (C.env7 T) (C.env9 T) (C.env11 T)
      (C.vranges T) C.dB
  gain : ∀ T, C.Tlo ≤ T ∧ T ≤ C.Thi →
    FCEnv.GainSide (C.env1 T) (C.env3 T) (C.env5 T) (C.env7 T) (C.env9 T) C.G
  T0_1 : C.r1.T0 = C.T0
  T0_3 : C.r3.T0 = C.T0
  T0_5 : C.r5.T0 = C.T0
  T0_7 : C.r7.T0 = C.T0
  T0_9 : C.r9.T0 = C.T0
  T0_11 : C.r11.T0 = C.T0

/-- All hypotheses about one operating point, in plain words:
- `temp`: the temperature `T` lies in `[Tlo, Thi]` (one temperature for all devices);
- `in*`: each device's parameters lie in its configured ranges;
- `wiring`: the biases come from the node voltages through the half-circuit wiring;
- `vranges`: supply, input common mode, output voltage and the cascode gate biases
  (shifted with `T`) lie in their ranges;
- `i*`: each branch current lies strictly inside its range; the currents are
  independent, no current balance between branches is assumed;
- `sat*`: each device's current and bias satisfy the `Level1T` saturation-branch
  equation (`SatEq`);
- `pos*`: no device is reverse-biased (`0 ≤ vds`). -/
structure Hyp (C : Config) (T : ℝ) (p1 p3 p5 p7 p9 p11 : Level1T.Params)
    (n : FCEnv.Nodes) (b1 b3 b5 b7 b9 b11 : Bias) (I1 I3 I5 I7 I9 I11 : ℝ) : Prop where
  temp : C.Tlo ≤ T ∧ T ≤ C.Thi
  in1 : p1.In C.r1
  in3 : p3.In C.r3
  in5 : p5.In C.r5
  in7 : p7.In C.r7
  in9 : p9.In C.r9
  in11 : p11.In C.r11
  wiring : FCEnv.Wiring n b1 b3 b5 b7 b9 b11
  vranges : (C.vranges T).Contains n
  i1 : C.x1.iLo < I1 ∧ I1 < C.x1.iHi
  i3 : C.x3.iLo < I3 ∧ I3 < C.x3.iHi
  i5 : C.x5.iLo < I5 ∧ I5 < C.x5.iHi
  i7 : C.x7.iLo < I7 ∧ I7 < C.x7.iHi
  i9 : C.x9.iLo < I9 ∧ I9 < C.x9.iHi
  i11 : C.x11.iLo < I11 ∧ I11 < C.x11.iHi
  sat1 : Level1T.SatEq p1 T b1 I1
  sat3 : Level1T.SatEq p3 T b3 I3
  sat5 : Level1T.SatEq p5 T b5 I5
  sat7 : Level1T.SatEq p7 T b7 I7
  sat9 : Level1T.SatEq p9 T b9 I9
  sat11 : Level1T.SatEq p11 T b11 I11
  /-- No device is reverse-biased. -/
  pos1 : 0 ≤ b1.vds
  pos3 : 0 ≤ b3.vds
  pos5 : 0 ≤ b5.vds
  pos7 : 0 ≤ b7.vds
  pos9 : 0 ≤ b9.vds
  pos11 : 0 ≤ b11.vds

/-- Every operating point satisfying `Hyp` has all devices in their valid regions and gain at
least `C.G.N`. -/
def Spec (C : Config) : Prop :=
  ∀ T p1 p3 p5 p7 p9 p11 n b1 b3 b5 b7 b9 b11 I1 I3 I5 I7 I9 I11,
    Hyp C T p1 p3 p5 p7 p9 p11 n b1 b3 b5 b7 b9 b11 I1 I3 I5 I7 I9 I11 →
    FCEnv.Claim (C.env1 T) (C.env3 T) (C.env5 T) (C.env7 T) (C.env9 T) (C.env11 T) C.G
      (Level1T.device p1 T) (Level1T.device p3 T) (Level1T.device p5 T)
      (Level1T.device p7 T) (Level1T.device p9 T) (Level1T.device p11 T) b1 b3 b5 b7 b9 b11

/-- Some operating point satisfies `Hyp` (the hypotheses of `Spec` are not vacuous). -/
def Witness (C : Config) : Prop :=
  ∃ T p1 p3 p5 p7 p9 p11 n b1 b3 b5 b7 b9 b11 I1 I3 I5 I7 I9 I11,
    Hyp C T p1 p3 p5 p7 p9 p11 n b1 b3 b5 b7 b9 b11 I1 I3 I5 I7 I9 I11

/-- One device: once the headroom is known, the current is the hypothesised one. -/
private theorem id_dev (p : Level1T.Params) (X : Level1T.Box) (T : ℝ) (b : Bias) (I : ℝ)
    (E : Envelope) (hm : E.margin = X.margin) (hpos : 0 < X.margin)
    (he : Level1T.SatEq p T b I) (hr : E.InRegion b I ((Level1T.device p T).vdsat b)) :
    (Level1T.device p T).id b = I :=
  Level1T.id_of_satEq_of_head p T b I he (by linarith [hr.head])

theorem composed (C : Config) (hC : C.Side) : Spec C := by
  intro T p1 p3 p5 p7 p9 p11 n b1 b3 b5 b7 b9 b11 I1 I3 I5 I7 I9 I11 h
  have hr := hC.region T h.temp
  have hw := h.wiring
  obtain ⟨hdd1, hdd2, -, -, -, -, -, -, -, -⟩ := h.vranges
  change C.vddLo ≤ n.vdd at hdd1
  change n.vdd ≤ C.vddHi at hdd2
  -- node ordering from the `0 ≤ vds` facts
  have q1 := h.pos1
  have q3 := h.pos3
  have q5 := h.pos5
  have q7 := h.pos7
  have q9 := h.pos9
  have q11 := h.pos11
  rw [hw.vds1] at q1
  rw [hw.vds3] at q3
  rw [hw.vds5] at q5
  rw [hw.vds7] at q7
  rw [hw.vds9] at q9
  rw [hw.vds11] at q11
  -- `vddHi ≤ vdsHi` for every device (from the region box of `RegionSide`)
  have v1 : C.vddHi ≤ C.x1.vdsHi := hr.vdsHi1
  have v3 : C.vddHi ≤ C.x3.vdsHi := hr.vdsHi3
  have v5 : C.vddHi ≤ C.x5.vdsHi := hr.vdsHi5
  have v7 : C.vddHi ≤ C.x7.vdsHi := hr.vdsHi7
  have v9 : C.vddHi ≤ C.x9.vdsHi := hr.vdsHi9
  have v11 : C.vddHi ≤ C.x11.vdsHi := hr.vdsHi11
  -- static relations
  have s1 := Level1T.stat_of_satEq p1 C.r1 C.x1 C.Tlo C.Thi T h.in1 hC.fits1 h.temp b1 I1 h.sat1
    ⟨h.pos1, by rw [hw.vds1]; linarith⟩ (by rw [hw.vsb1]; linarith)
  have s3 := Level1T.stat_of_satEq p3 C.r3 C.x3 C.Tlo C.Thi T h.in3 hC.fits3 h.temp b3 I3 h.sat3
    ⟨h.pos3, by rw [hw.vds3]; linarith⟩ (by rw [hw.vsb3])
  have s5 := Level1T.stat_of_satEq p5 C.r5 C.x5 C.Tlo C.Thi T h.in5 hC.fits5 h.temp b5 I5 h.sat5
    ⟨h.pos5, by rw [hw.vds5]; linarith⟩ (by rw [hw.vsb5]; linarith)
  have s7 := Level1T.stat_of_satEq p7 C.r7 C.x7 C.Tlo C.Thi T h.in7 hC.fits7 h.temp b7 I7 h.sat7
    ⟨h.pos7, by rw [hw.vds7]; linarith⟩ (by rw [hw.vsb7]; linarith)
  have s9 := Level1T.stat_of_satEq p9 C.r9 C.x9 C.Tlo C.Thi T h.in9 hC.fits9 h.temp b9 I9 h.sat9
    ⟨h.pos9, by rw [hw.vds9]; linarith⟩ (by rw [hw.vsb9])
  have s11 := Level1T.stat_of_satEq p11 C.r11 C.x11 C.Tlo C.Thi T h.in11 hC.fits11 h.temp b11 I11
    h.sat11 ⟨h.pos11, by rw [hw.vds11]; linarith⟩ (by rw [hw.vsb11])
  -- valid region with the hypothesised currents, hence the currents are the devices' own
  have reg := FCEnv.in_region (C.env1 T) (C.env3 T) (C.env5 T) (C.env7 T) (C.env9 T)
    (C.env11 T) (C.vranges T) C.dB hr n b1 b3 b5 b7 b9 b11 hw h.vranges I1 I3 I5 I7 I9 I11
    _ _ _ _ _ _ s1 s3 s5 s7 s9 s11 h.i1 h.i3 h.i5 h.i7 h.i9 h.i11
    ⟨h.pos1, h.pos3, h.pos5, h.pos7, h.pos9, h.pos11⟩
  obtain ⟨r1, r3, r5, r7, r9, r11⟩ := reg
  have e1 := id_dev p1 C.x1 T b1 I1 _ rfl hC.fits1.margin_pos h.sat1 r1
  have e3 := id_dev p3 C.x3 T b3 I3 _ rfl hC.fits3.margin_pos h.sat3 r3
  have e5 := id_dev p5 C.x5 T b5 I5 _ rfl hC.fits5.margin_pos h.sat5 r5
  have e7 := id_dev p7 C.x7 T b7 I7 _ rfl hC.fits7.margin_pos h.sat7 r7
  have e9 := id_dev p9 C.x9 T b9 I9 _ rfl hC.fits9.margin_pos h.sat9 r9
  have e11 := id_dev p11 C.x11 T b11 I11 _ rfl hC.fits11.margin_pos h.sat11 r11
  rw [← e1] at s1
  rw [← e3] at s3
  rw [← e5] at s5
  rw [← e7] at s7
  rw [← e9] at s9
  rw [← e11] at s11
  have c1 := h.i1
  have c3 := h.i3
  have c5 := h.i5
  have c7 := h.i7
  have c9 := h.i9
  have c11 := h.i11
  rw [← e1] at c1
  rw [← e3] at c3
  rw [← e5] at c5
  rw [← e7] at c7
  rw [← e9] at c9
  rw [← e11] at c11
  exact FCEnv.composed (C.env1 T) (C.env3 T) (C.env5 T) (C.env7 T) (C.env9 T) (C.env11 T)
    (C.vranges T) C.dB C.G hr (hC.gain T h.temp) _ _ _ _ _ _
    (Level1T.sat p1 C.r1 C.x1 C.Tlo C.Thi T h.in1 hC.fits1 h.temp)
    (Level1T.sat p3 C.r3 C.x3 C.Tlo C.Thi T h.in3 hC.fits3 h.temp)
    (Level1T.sat p5 C.r5 C.x5 C.Tlo C.Thi T h.in5 hC.fits5 h.temp)
    (Level1T.sat p7 C.r7 C.x7 C.Tlo C.Thi T h.in7 hC.fits7 h.temp)
    (Level1T.sat p9 C.r9 C.x9 C.Tlo C.Thi T h.in9 hC.fits9 h.temp)
    (Level1T.sat p11 C.r11 C.x11 C.Tlo C.Thi T h.in11 hC.fits11 h.temp)
    n b1 b3 b5 b7 b9 b11 hw h.vranges s1 s3 s5 s7 s9 s11 c1 c3 c5 c7 c9 c11
    ⟨h.pos1, h.pos3, h.pos5, h.pos7, h.pos9, h.pos11⟩

/-! ### Witness at the reference temperature -/

/-- The saturation equation at the reference temperature, where `theta = 1` and the threshold
has no temperature shift. -/
private theorem satEq_ref (R : Level1T.PRange) (T0 k v l e : ℝ) (b : Bias) (I : ℝ)
    (hT : R.T0 = T0) (h0 : 0 < T0) (hd : 0 < b.vgs - (v + e * b.vsb))
    (hI : 2 * I = k * ((b.vgs - (v + e * b.vsb)) * (b.vgs - (v + e * b.vsb))) * (1 + l * b.vds)) :
    Level1T.SatEq ⟨k, v, l, e, R.kappa, R.T0⟩ T0 b I := by
  have hv : Level1T.vt ⟨k, v, l, e, R.kappa, R.T0⟩ T0 b.vsb = v + e * b.vsb := by
    simp only [Level1T.vt, hT, sub_self, mul_zero, sub_zero]
  have hk : Level1T.kT ⟨k, v, l, e, R.kappa, R.T0⟩ T0 = k := by
    simp only [Level1T.kT, hT, Temp.theta_ref h0, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hv]; exact hd
  · rw [hv, hk]; exact hI

/-- The same for a free-gate device (`vsb = 0`, gate at `v + d`). -/
private theorem satEq_free (R : Level1T.PRange) (T0 k v l e d vds I : ℝ)
    (hT : R.T0 = T0) (h0 : 0 < T0) (hd : 0 < d) (hI : 2 * I = k * (d * d) * (1 + l * vds)) :
    Level1T.SatEq ⟨k, v, l, e, R.kappa, R.T0⟩ T0 (v + d, vds, 0) I := by
  have he : Bias.vgs (v + d, vds, 0) - (v + e * Bias.vsb (v + d, vds, 0)) = d := by
    simp only [Bias.vgs, Bias.vsb]; ring
  apply satEq_ref R T0 k v l e _ I hT h0
  · rw [he]; exact hd
  · rw [he]; exact hI

/-- A witness at the reference temperature `T = C.T0` from theta-free facts.  The parameters
of each device are given by `k0, vt0, lam, eta` (`kappa`, `T0` from its range), the biases
follow the wiring from the nodes `n`, and the free gates of M11, M3, M9 sit at `vt0 + d`.
Every fact is a polynomial (in)equality in the arguments and the fields of `C`, so a generated
file closes it with `env_side`. -/
theorem witness_at_ref (C : Config) (hC : C.Side)
    (k1 v1 l1 e1 k3 v3 l3 e3 k5 v5 l5 e5 k7 v7 l7 e7 k9 v9 l9 e9 k11 v11 l11 e11 : ℝ)
    (n : FCEnv.Nodes) (d3 d9 d11 I1 I3 I5 I7 I9 I11 : ℝ)
    (h : (C.Tlo ≤ C.T0 ∧ C.T0 ≤ C.Thi) ∧
      -- parameters in their ranges
      ((C.r1.k0Lo ≤ k1 ∧ k1 ≤ C.r1.k0Hi) ∧ (C.r1.vt0Lo ≤ v1 ∧ v1 ≤ C.r1.vt0Hi) ∧
        (C.r1.lamLo ≤ l1 ∧ l1 ≤ C.r1.lamHi) ∧ (C.r1.etaLo ≤ e1 ∧ e1 ≤ C.r1.etaHi)) ∧
      ((C.r3.k0Lo ≤ k3 ∧ k3 ≤ C.r3.k0Hi) ∧ (C.r3.vt0Lo ≤ v3 ∧ v3 ≤ C.r3.vt0Hi) ∧
        (C.r3.lamLo ≤ l3 ∧ l3 ≤ C.r3.lamHi) ∧ (C.r3.etaLo ≤ e3 ∧ e3 ≤ C.r3.etaHi)) ∧
      ((C.r5.k0Lo ≤ k5 ∧ k5 ≤ C.r5.k0Hi) ∧ (C.r5.vt0Lo ≤ v5 ∧ v5 ≤ C.r5.vt0Hi) ∧
        (C.r5.lamLo ≤ l5 ∧ l5 ≤ C.r5.lamHi) ∧ (C.r5.etaLo ≤ e5 ∧ e5 ≤ C.r5.etaHi)) ∧
      ((C.r7.k0Lo ≤ k7 ∧ k7 ≤ C.r7.k0Hi) ∧ (C.r7.vt0Lo ≤ v7 ∧ v7 ≤ C.r7.vt0Hi) ∧
        (C.r7.lamLo ≤ l7 ∧ l7 ≤ C.r7.lamHi) ∧ (C.r7.etaLo ≤ e7 ∧ e7 ≤ C.r7.etaHi)) ∧
      ((C.r9.k0Lo ≤ k9 ∧ k9 ≤ C.r9.k0Hi) ∧ (C.r9.vt0Lo ≤ v9 ∧ v9 ≤ C.r9.vt0Hi) ∧
        (C.r9.lamLo ≤ l9 ∧ l9 ≤ C.r9.lamHi) ∧ (C.r9.etaLo ≤ e9 ∧ e9 ≤ C.r9.etaHi)) ∧
      ((C.r11.k0Lo ≤ k11 ∧ k11 ≤ C.r11.k0Hi) ∧ (C.r11.vt0Lo ≤ v11 ∧ v11 ≤ C.r11.vt0Hi) ∧
        (C.r11.lamLo ≤ l11 ∧ l11 ≤ C.r11.lamHi) ∧ (C.r11.etaLo ≤ e11 ∧ e11 ≤ C.r11.etaHi)) ∧
      -- external voltages in their ranges at `T0` (no cascode-bias shift there)
      (C.vddLo ≤ n.vdd ∧ n.vdd ≤ C.vddHi ∧ C.vb2Lo ≤ n.vb2 ∧ n.vb2 ≤ C.vb2Hi ∧
        C.vb3Lo ≤ n.vb3 ∧ n.vb3 ≤ C.vb3Hi ∧ C.vcmLo ≤ n.vcm ∧ n.vcm ≤ C.vcmHi ∧
        C.voutLo ≤ n.vout ∧ n.vout ≤ C.voutHi) ∧
      -- currents strictly inside their ranges
      (C.x1.iLo < I1 ∧ I1 < C.x1.iHi) ∧ (C.x3.iLo < I3 ∧ I3 < C.x3.iHi) ∧
      (C.x5.iLo < I5 ∧ I5 < C.x5.iHi) ∧ (C.x7.iLo < I7 ∧ I7 < C.x7.iHi) ∧
      (C.x9.iLo < I9 ∧ I9 < C.x9.iHi) ∧ (C.x11.iLo < I11 ∧ I11 < C.x11.iHi) ∧
      -- saturation equations with `theta = 1`
      (0 < n.vcm - n.vP - (v1 + e1 * n.vP) ∧
        2 * I1 = k1 * ((n.vcm - n.vP - (v1 + e1 * n.vP)) * (n.vcm - n.vP - (v1 + e1 * n.vP)))
          * (1 + l1 * (n.vF - n.vP))) ∧
      (0 < d3 ∧ 2 * I3 = k3 * (d3 * d3) * (1 + l3 * (n.vdd - n.vF))) ∧
      (0 < n.vF - n.vb2 - (v5 + e5 * (n.vdd - n.vF)) ∧
        2 * I5 = k5 * ((n.vF - n.vb2 - (v5 + e5 * (n.vdd - n.vF)))
          * (n.vF - n.vb2 - (v5 + e5 * (n.vdd - n.vF)))) * (1 + l5 * (n.vF - n.vout))) ∧
      (0 < n.vb3 - n.vX - (v7 + e7 * n.vX) ∧
        2 * I7 = k7 * ((n.vb3 - n.vX - (v7 + e7 * n.vX)) * (n.vb3 - n.vX - (v7 + e7 * n.vX)))
          * (1 + l7 * (n.vout - n.vX))) ∧
      (0 < d9 ∧ 2 * I9 = k9 * (d9 * d9) * (1 + l9 * n.vX)) ∧
      (0 < d11 ∧ 2 * I11 = k11 * (d11 * d11) * (1 + l11 * n.vP)) ∧
      -- no device reverse-biased
      (0 ≤ n.vF - n.vP ∧ 0 ≤ n.vdd - n.vF ∧ 0 ≤ n.vF - n.vout ∧ 0 ≤ n.vout - n.vX ∧
        0 ≤ n.vX ∧ 0 ≤ n.vP)) :
    Witness C := by
  obtain ⟨hT, i1, i3, i5, i7, i9, i11, hv, c1, c3, c5, c7, c9, c11, s1, s3, s5, s7, s9, s11,
    q1, q3, q5, q7, q9, q11⟩ := h
  have h0 : 0 < C.T0 := hC.T0_1 ▸ hC.fits1.T0_pos
  refine ⟨C.T0, ⟨k1, v1, l1, e1, C.r1.kappa, C.r1.T0⟩, ⟨k3, v3, l3, e3, C.r3.kappa, C.r3.T0⟩,
    ⟨k5, v5, l5, e5, C.r5.kappa, C.r5.T0⟩, ⟨k7, v7, l7, e7, C.r7.kappa, C.r7.T0⟩,
    ⟨k9, v9, l9, e9, C.r9.kappa, C.r9.T0⟩, ⟨k11, v11, l11, e11, C.r11.kappa, C.r11.T0⟩, n,
    (n.vcm - n.vP, n.vF - n.vP, n.vP), (v3 + d3, n.vdd - n.vF, 0),
    (n.vF - n.vb2, n.vF - n.vout, n.vdd - n.vF), (n.vb3 - n.vX, n.vout - n.vX, n.vX),
    (v9 + d9, n.vX, 0), (v11 + d11, n.vP, 0), I1, I3, I5, I7, I9, I11, ?_⟩
  have hvr : (C.vranges C.T0).Contains n := by
    simp only [FCEnv.VRanges.Contains, Config.vranges, sub_self, mul_zero, add_zero]
    exact hv
  exact {
    temp := hT
    in1 := ⟨i1.1, i1.2.1, i1.2.2.1, i1.2.2.2, rfl, rfl⟩
    in3 := ⟨i3.1, i3.2.1, i3.2.2.1, i3.2.2.2, rfl, rfl⟩
    in5 := ⟨i5.1, i5.2.1, i5.2.2.1, i5.2.2.2, rfl, rfl⟩
    in7 := ⟨i7.1, i7.2.1, i7.2.2.1, i7.2.2.2, rfl, rfl⟩
    in9 := ⟨i9.1, i9.2.1, i9.2.2.1, i9.2.2.2, rfl, rfl⟩
    in11 := ⟨i11.1, i11.2.1, i11.2.2.1, i11.2.2.2, rfl, rfl⟩
    wiring := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    vranges := hvr
    i1 := c1
    i3 := c3
    i5 := c5
    i7 := c7
    i9 := c9
    i11 := c11
    sat1 := satEq_ref C.r1 C.T0 k1 v1 l1 e1 _ I1 hC.T0_1 h0 s1.1 s1.2
    sat3 := satEq_free C.r3 C.T0 k3 v3 l3 e3 d3 _ I3 hC.T0_3 h0 s3.1 s3.2
    sat5 := satEq_ref C.r5 C.T0 k5 v5 l5 e5 _ I5 hC.T0_5 h0 s5.1 s5.2
    sat7 := satEq_ref C.r7 C.T0 k7 v7 l7 e7 _ I7 hC.T0_7 h0 s7.1 s7.2
    sat9 := satEq_free C.r9 C.T0 k9 v9 l9 e9 d9 _ I9 hC.T0_9 h0 s9.1 s9.2
    sat11 := satEq_free C.r11 C.T0 k11 v11 l11 e11 d11 _ I11 hC.T0_11 h0 s11.1 s11.2
    pos1 := q1
    pos3 := q3
    pos5 := q5
    pos7 := q7
    pos9 := q9
    pos11 := q11 }

end FCRef
