import AnalogLean.Net.Gain

/-!
Tests of the gain semantics (`AnalogLean/Net/Gain.lean`): the definitions unfolded on two
one-node netlists, in terms of the trusted device current `Net.mosDrainCur` and its partial
derivatives `gm` (in the gate voltage) and `gds` (in the drain voltage). They pin the sign
conventions of the gain definitions (docs/net-checker-spec.md §9.1):

* common-source stage with a resistor load: the transfer gain from the gate source to the
  drain is `−gm/(gds + G)` (inverting, negative);
* diode-connected NMOS with a resistor to the supply: the loop gain broken at its gate is
  `T = gm/(gds + G)` (negative feedback, positive).

Then a numeric 2×2 instance of `Net.linsolve_enclosure` and the final theorem's type restated.
-/

namespace NetGainTest

open NetCheck Net Matrix

/-- `z ↦ (φ'·z₀)` on `ℝ¹`. -/
noncomputable def oneJ (φ' : ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ =>
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) φ').comp (ContinuousLinearMap.proj 0)

/-- One-node helper: if the residual is `φ (v 0)` at the one node and its value as a function of
the parameter `u_k` is `ψ u`, then the transfer gain to the node is `−ψ'/φ'`. -/
theorem transferGain_one_node {r nx : ℕ} (N : Netlist 1 r nx) (p : Params nx) (v : Fin 1 → ℝ)
    (k : Fin nx) (φ ψ : ℝ → ℝ) (φ' β : ℝ)
    (hres : ∀ v' : Fin 1 → ℝ, Net.residual N p v' = fun _ => φ (v' 0))
    (hext : ∀ u, Net.residual N (p.setExt k u) v = fun _ => ψ u)
    (hφ : HasDerivAt φ φ' (v 0)) (hψ : HasDerivAt ψ β (p.ext k)) (h0 : φ' ≠ 0) :
    TransferGain N p v k 0 (-β / φ') := by
  set J := oneJ φ' with hJdef
  have hJ : ∀ z : Fin 1 → ℝ, J z = fun _ => φ' * z 0 := by
    intro z; funext i
    simp [hJdef, oneJ, mul_comm]
  refine ⟨J, fun _ => β, fun _ => -β / φ', ?_, ?_, ⟨fun a b hab => ?_, fun y => ?_⟩, ?_, rfl⟩
  · have hf : residual N p = fun v' : Fin 1 → ℝ => fun _ : Fin 1 => φ (v' 0) := funext hres
    rw [hf, hJdef, oneJ, hasFDerivAt_pi]
    intro i
    convert hφ.hasFDerivAt.comp v (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0).hasFDerivAt using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro z; simp [mul_comm]
  · have hf : (fun u => residual N (p.setExt k u) v) = fun u => fun _ : Fin 1 => ψ u :=
      funext hext
    rw [hf, hasDerivAt_pi]
    intro _; exact hψ
  · have := congrFun hab 0
    rw [hJ, hJ] at this
    funext i; fin_cases i
    exact mul_left_cancel₀ h0 this
  · refine ⟨fun _ => y 0 / φ', ?_⟩
    rw [hJ]; funext i; fin_cases i; simp; field_simp
  · rw [hJ]; funext i; simp; field_simp

/-! ## Common-source stage: transfer gain -/

/-- One free node `OUT`; rails `vdd` (external parameter 0) and `in` (external parameter 1).
`M1`: drain `OUT`, gate `in`, source and bulk at ground, `W/L = 10`, `L = 1`. `R1` (10 µS)
from `vdd` to `OUT`. -/
def csnet : Netlist 1 2 2 where
  nodeNames := ["OUT"]
  rails := [⟨"vdd", "V1", .ext 0⟩, ⟨"in", "V2", .ext 1⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.rail 1) .gnd .gnd 10 1,
      .res "R1" (.rail 0) (.free 0) 10 ]

theorem csnet_residual (p : Params 2) (v : Fin 1 → ℝ) :
    Net.residual csnet p v = fun _ =>
      mosDrainCur (devParams csnet p .n 10 1) .n p.T (v 0) (p.ext 1) 0 0 +
        10 * (v 0 - p.ext 0) := by
  funext i; fin_cases i
  simp [Net.residual, csnet, elemOut, volt, srcVal, Netlist.railVal]

/-- **Sign pin (transfer).** With `gm = ∂I_D/∂v_G` and `gds = ∂I_D/∂v_D` of the trusted drain
current at the operating point, the transfer gain from `in` (parameter 1) to `OUT` is
`−gm/(gds + G)`, `G = 10 µS`; and the spec `transfer 1 OUT ≥ min` holds iff
`min ≤ −gm/(gds + G)`. -/
theorem cs_transfer (p : Params 2) (v : Fin 1 → ℝ) (gm gds : ℝ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams csnet p .n 10 1) .n p.T (v 0) vg 0 0)
      gm (p.ext 1))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams csnet p .n 10 1) .n p.T vd (p.ext 1)
      0 0) gds (v 0))
    (h0 : gds + 10 ≠ 0) :
    TransferGain csnet p v 1 0 (-gm / (gds + 10)) := by
  refine transferGain_one_node csnet p v 1
    (fun vd => mosDrainCur (devParams csnet p .n 10 1) .n p.T vd (p.ext 1) 0 0 +
      10 * (vd - p.ext 0))
    (fun u => mosDrainCur (devParams csnet p .n 10 1) .n p.T (v 0) u 0 0 +
      10 * (v 0 - p.ext 0)) (gds + 10) gm (fun v' => csnet_residual p v') (fun u => ?_)
    ?_ ?_ h0
  · rw [csnet_residual]
    simp [Params.setExt, devParams, Params.proc, srcVal, Netlist.tech, csnet]
  · exact hgds.add ((((hasDerivAt_id _).sub_const (p.ext 0)).const_mul 10).congr_deriv
      (by ring))
  · simpa using hgm.add_const (10 * (v 0 - p.ext 0))

theorem cs_meetsGain (p : Params 2) (v : Fin 1 → ℝ) (gm gds : ℝ) (m : ℚ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams csnet p .n 10 1) .n p.T (v 0) vg 0 0)
      gm (p.ext 1))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams csnet p .n 10 1) .n p.T vd (p.ext 1)
      0 0) gds (v 0))
    (h0 : gds + 10 ≠ 0) (inv : Bool) :
    MeetsGain csnet ⟨.transfer 1 0, inv, m⟩ p v ↔
      (m : ℝ) ≤ gainSign (⟨.transfer 1 0, inv, m⟩ : GainSpec 1) * (-gm / (gds + 10)) := by
  have ht := cs_transfer p v gm gds hgm hgds h0
  constructor
  · rintro ⟨_, a, ha, hm⟩
    rwa [ha.unique ht] at hm
  · intro hm
    exact ⟨by norm_num, _, ht, hm⟩

/-- Non-inverting reading: `−gm/(gds + G) ≥ min` (only a negative `min` can hold). -/
example (p : Params 2) (v : Fin 1 → ℝ) (gm gds : ℝ) (m : ℚ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams csnet p .n 10 1) .n p.T (v 0) vg 0 0)
      gm (p.ext 1))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams csnet p .n 10 1) .n p.T vd (p.ext 1)
      0 0) gds (v 0))
    (h0 : gds + 10 ≠ 0) :
    MeetsGain csnet ⟨.transfer 1 0, false, m⟩ p v ↔ (m : ℝ) ≤ -gm / (gds + 10) := by
  rw [cs_meetsGain p v gm gds m hgm hgds h0]; simp [gainSign]

/-- **Inverting spec** (`inverting = true`): the common-source stage meets `min` iff
`gm/(gds + G) ≥ min`, i.e. its gain is at most `−min`. -/
example (p : Params 2) (v : Fin 1 → ℝ) (gm gds : ℝ) (m : ℚ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams csnet p .n 10 1) .n p.T (v 0) vg 0 0)
      gm (p.ext 1))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams csnet p .n 10 1) .n p.T vd (p.ext 1)
      0 0) gds (v 0))
    (h0 : gds + 10 ≠ 0) :
    MeetsGain csnet ⟨.transfer 1 0, true, m⟩ p v ↔ (m : ℝ) ≤ gm / (gds + 10) := by
  rw [cs_meetsGain p v gm gds m hgm hgds h0]; simp [gainSign, neg_div]

/-! ## Diode-connected NMOS with a resistor: loop gain -/

/-- One free node `X`, one rail `vdd` (external parameter 0). `M1`: drain and gate at `X`,
source and bulk at ground, `W/L = 10`, `L = 1`. `R1` (10 µS) from `vdd` to `X`. -/
def dnet : Netlist 1 1 1 where
  nodeNames := ["X"]
  rails := [⟨"vdd", "V1", .ext 0⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.free 0) .gnd .gnd 10 1,
      .res "R1" (.rail 0) (.free 0) 10 ]

theorem dnet_brkGate : dnet.brkGate "M1" = some 0 := by decide

/-- The broken residual: `M1`'s gate is at the test voltage `vt`, its drain stays at `X`. -/
theorem dnet_residualBrk (p : Params 1) (vt : ℝ) (v : Fin 1 → ℝ) :
    residualBrk dnet p "M1" vt v = fun _ =>
      mosDrainCur (devParams dnet p .n 10 1) .n p.T (v 0) vt 0 0 + 10 * (v 0 - p.ext 0) := by
  funext i; fin_cases i
  simp [residualBrk, Net.residual, Netlist.breakAt, dnet, Elem.breakGate, Node.liftRail,
    SrcVal.liftExt, elemOut, volt, srcVal, Netlist.railVal, Params.snocExt, devParams,
    Params.proc, List.ofFn_succ, Netlist.tech, Tech.liftExt]
  rw [show (1 : Fin (1 + 1)) = Fin.last 1 from rfl, Fin.snoc_last]

/-- **Sign pin (loop).** With `gm`, `gds` of the trusted drain current at the operating point
(`v_G = v_D = v_X`), the loop gain broken at `M1`'s gate is `T = gm/(gds + G)`, positive for a
conducting device; the spec `loop M1 ≥ min` holds iff `min ≤ gm/(gds + G)`. -/
theorem diode_loop (p : Params 1) (v : Fin 1 → ℝ) (gm gds : ℝ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams dnet p .n 10 1) .n p.T (v 0) vg 0 0)
      gm (v 0))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams dnet p .n 10 1) .n p.T vd (v 0) 0 0)
      gds (v 0))
    (h0 : gds + 10 ≠ 0) :
    LoopGain dnet p v "M1" (gm / (gds + 10)) := by
  rw [loopGain_iff]
  refine ⟨0, dnet_brkGate, ?_⟩
  have hdp : devParams (dnet.breakAt "M1") (p.snocExt (v 0)) .n 10 1 =
      devParams dnet p .n 10 1 := rfl
  have h := transferGain_one_node (dnet.breakAt "M1") (p.snocExt (v 0)) v (Fin.last 1)
    (fun vd => mosDrainCur (devParams dnet p .n 10 1) .n p.T vd (v 0) 0 0 +
      10 * (vd - p.ext 0))
    (fun u => mosDrainCur (devParams dnet p .n 10 1) .n p.T (v 0) u 0 0 +
      10 * (v 0 - p.ext 0)) (gds + 10) gm
    (fun v' => dnet_residualBrk p (v 0) v') (fun u => ?_) ?_ ?_ h0
  · simpa [neg_div] using h
  · rw [Params.snocExt_setExt_last]
    exact dnet_residualBrk p u v
  · exact hgds.add ((((hasDerivAt_id _).sub_const (p.ext 0)).const_mul 10).congr_deriv
      (by ring))
  · rw [Params.snocExt_last]
    simpa using hgm.add_const (10 * (v 0 - p.ext 0))

theorem diode_meetsGain (p : Params 1) (v : Fin 1 → ℝ) (gm gds : ℝ) (m : ℚ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams dnet p .n 10 1) .n p.T (v 0) vg 0 0)
      gm (v 0))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams dnet p .n 10 1) .n p.T vd (v 0) 0 0)
      gds (v 0))
    (h0 : gds + 10 ≠ 0) :
    MeetsGain dnet ⟨.loop "M1", false, m⟩ p v ↔ (m : ℝ) ≤ gm / (gds + 10) := by
  have ht := diode_loop p v gm gds hgm hgds h0
  have hs : gainSign (⟨.loop "M1", false, m⟩ : GainSpec 1) = 1 := by simp [gainSign]
  constructor
  · rintro ⟨T, hT, hm⟩
    rwa [hT.unique ht, hs, one_mul] at hm
  · intro hm
    exact ⟨_, ht, by rwa [hs, one_mul]⟩

/-- The break leaves the operating point unchanged: with the test voltage at `v X`, the broken
residual vanishes exactly at the DC solutions. -/
example (p : Params 1) (v : Fin 1 → ℝ) :
    IsDCSolution dnet p v ↔ residualBrk dnet p "M1" (v 0) v = 0 :=
  isDCSolution_iff_residualBrk dnet_brkGate p v

/-- A break at a device that does not exist is never met. -/
example (p : Params 1) (v : Fin 1 → ℝ) (m : ℚ) : ¬ MeetsGain dnet ⟨.loop "M9", false, m⟩ p v := by
  rintro ⟨T, ⟨g, hg, -⟩, -⟩
  have : dnet.brkGate "M9" = none := by decide
  rw [this] at hg; cases hg

/-- A transfer gain from a parameter that does not exist is never met. -/
example (p : Params 1) (v : Fin 1 → ℝ) (m : ℚ) : ¬ MeetsGain dnet ⟨.transfer 5 0, false, m⟩ p v := by
  rintro ⟨h, -⟩; omega

/-! ## Source degeneration: the broken device keeps its source and bulk terms -/

/-- Free nodes `OUT` (0), `S` (1), `G` (2); rails `vdd` (parameter 0), `in` (parameter 1).
`M1`: drain `OUT`, gate `G`, source `S`, bulk at ground. `RD` (10 µS) `vdd`–`OUT`, `RS`
(100 µS) `S`–ground, `RG` (1 µS) `in`–`G`. -/
def sdnet : Netlist 3 2 2 where
  nodeNames := ["OUT", "S", "G"]
  rails := [⟨"vdd", "V1", .ext 0⟩, ⟨"in", "V2", .ext 1⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.free 2) (.free 1) .gnd 10 1,
      .res "RD" (.rail 0) (.free 0) 10,
      .res "RS" (.free 1) .gnd 100,
      .res "RG" (.rail 1) (.free 2) 1 ]

theorem sdnet_brkGate : sdnet.brkGate "M1" = some 2 := by decide

/-- The broken residual: `M1`'s gate takes the test voltage `vt`; its drain stays on `OUT`, its
source on `S` (`v 1`) and its bulk on ground, so the source node's voltage still enters the
device current (its `gm + gds` and body terms); node `G` keeps only `RG`. -/
theorem sdnet_residualBrk (p : Params 2) (vt : ℝ) (v : Fin 3 → ℝ) :
    residualBrk sdnet p "M1" vt v = ![
      mosDrainCur (devParams sdnet p .n 10 1) .n p.T (v 0) vt (v 1) 0 + 10 * (v 0 - p.ext 0),
      -mosDrainCur (devParams sdnet p .n 10 1) .n p.T (v 0) vt (v 1) 0 + 100 * v 1,
      1 * (v 2 - p.ext 1)] := by
  funext i
  fin_cases i <;>
  simp [residualBrk, Net.residual, Netlist.breakAt, sdnet, Elem.breakGate, Node.liftRail,
    SrcVal.liftExt, elemOut, volt, srcVal, Netlist.railVal, Params.snocExt, devParams,
    Params.proc, List.ofFn_succ, Netlist.tech, Tech.liftExt]
  · rw [show (2 : Fin (2 + 1)) = Fin.last 2 from rfl, Fin.snoc_last]
  · rw [show (2 : Fin (2 + 1)) = Fin.last 2 from rfl, Fin.snoc_last]
  · exact Fin.snoc_castSucc (α := fun _ => ℝ) (i := (1 : Fin 2)) ..

/-- Source column of `J'` (row `OUT`): the derivative of the broken residual in `v_S` is the
full source derivative `∂I_D/∂v_S` of the device (which is `−(gm + gds + gmb)` in saturation),
exactly as in the unbroken circuit. -/
example (p : Params 2) (v : Fin 3 → ℝ) (gsrc : ℝ)
    (hs : HasDerivAt (fun vs => mosDrainCur (devParams sdnet p .n 10 1) .n p.T (v 0) (v 2) vs 0)
      gsrc (v 1)) :
    HasDerivAt (fun vs => residualBrk sdnet p "M1" (v 2) (Function.update v 1 vs) 0) gsrc
      (v 1) := by
  simp only [sdnet_residualBrk]
  simpa using hs.add_const (10 * (v 0 - p.ext 0))

/-- Gate column of `J'` (row `OUT`): zero, the device's `gm` has moved to the test voltage. -/
example (p : Params 2) (v : Fin 3 → ℝ) :
    HasDerivAt (fun vg => residualBrk sdnet p "M1" (v 2) (Function.update v 2 vg) 0) 0
      (v 2) := by
  simp only [sdnet_residualBrk]
  simpa using hasDerivAt_const (v 2)
    (mosDrainCur (devParams sdnet p .n 10 1) .n p.T (v 0) (v 2) (v 1) 0 + 10 * (v 0 - p.ext 0))

/-! ## The matrix lemma on a 2×2 instance -/

/-- `M = [[2, 1], [1, 3]]`, `r = (3, 4)` (solution `(1, 1)`), Jacobi preconditioner
`C = diag(1/2, 1/3)`, so `|I − C·M| = [[0, 1/2], [1/3, 0]]`; the crude guess `x̃ = 0` gives
`R = |C·r| = (3/2, 4/3)`; with `w = (3, 3)`: `B·w = (3/2, 1) ≤ (9/10)·w` and
`R + B·w = (3, 7/3) ≤ w`. So `M` is invertible and `|M⁻¹·r| ≤ 3` entrywise. -/
example : IsUnit !![(2 : ℝ), 1; 1, 3] ∧
    ∀ i, |((!![(2 : ℝ), 1; 1, 3])⁻¹ *ᵥ ![3, 4]) i - (0 : Fin 2 → ℝ) i| ≤ ![3, 3] i := by
  refine linsolve_enclosure _ !![(1 : ℝ) / 2, 0; 0, 1 / 3] !![0, 1 / 2; 1 / 3, 0] ![3, 4] 0
    ![3, 3] ![3 / 2, 4 / 3] (9 / 10) (fun i => ?_) (by norm_num) (fun i k => ?_) (fun i => ?_)
    (fun i => ?_) (fun i => ?_) <;>
  fin_cases i <;> (try fin_cases k) <;>
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-! ## The final theorem, restated in full -/

/-- `Net.dc_gain_of_check` for any netlist, ranges, DC spec and gain spec: a leaf check whose
`true` gives the DC and the gain contracts for one DC leaf certificate, a root box containing
the ranges and a cover whose leaves pass. -/
example {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (check : IBox (7 + nx) → LeafData → GainData → Bool)
    (check_sound : ∀ B d g, check B d g = true → ∃ (L : LeafCert n nx) (Gc : GainCert n),
      LeafSem N Sp B.toBox L ∧ GainLeafSem N G B.toBox L Gc)
    (B0 : IBox (7 + nx)) (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : GTree)
    (hcov : GTree.AllLeaves (fun B d g => check B d g = true) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGain N G p v :=
  dc_gain_of_check N R Sp G check check_sound B0 hroot cov hcov

/-- On the diode netlist: the final theorem, with `MeetsGain` read through `diode_meetsGain`. -/
example (R : Ranges 1) (Sp : Spec 1) (m : ℚ)
    (check : IBox (7 + 1) → LeafData → GainData → Bool)
    (check_sound : ∀ B d g, check B d g = true → ∃ (L : LeafCert 1 1) (Gc : GainCert 1),
      LeafSem dnet Sp B.toBox L ∧ GainLeafSem dnet ⟨.loop "M1", false, m⟩ B.toBox L Gc)
    (B0 : IBox (7 + 1)) (hroot : ∀ p : Params 1, p.In R → B0.toBox.Mem p.toVec) (cov : GTree)
    (hcov : GTree.AllLeaves (fun B d g => check B d g = true) cov B0) :
    ∀ p : Params 1, p.In R → ∃ v, IsDCSolution dnet p v ∧
      ∃ T, LoopGain dnet p v "M1" T ∧ (m : ℝ) ≤ T := by
  intro p hp
  obtain ⟨v, hv, -, -, T, hT, hm⟩ :=
    dc_gain_of_check dnet R Sp _ check check_sound B0 hroot cov hcov p hp
  exact ⟨v, hv, T, hT, by simpa [gainSign] using hm⟩

/-- `GainCert.ofData` reads fixed point at `D = 10^12` and fixes `q = 9/10`. -/
example : (GainCert.ofData (n := 1) ⟨[[1000000000000]], [-2000000000000], [500000000]⟩).xt 0 = -2 ∧
    (GainCert.ofData (n := 1) ⟨[[1000000000000]], [-2000000000000], [500000000]⟩).q = 9 / 10 := by
  simp [GainCert.ofData, ofFx]
  norm_num

end NetGainTest
