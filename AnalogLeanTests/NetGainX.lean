import AnalogLean.Net.Dev.GainXLemmas
import AnalogLean.Net.Dev.Models.Shockley

/-!
Tests of the gain semantics with offsets (`AnalogLean/Net/Dev/GainSemX.lean`) under the
reference model, on one-node netlists:

* worked example: the diode-connected NMOS with a resistor (`NetGainTest.dnet`) with a constant
  vt0 offset `δ = 1/100` and gain-factor offset `β = 1/10` on `M1`. The device carries
  `(1 + β)·I(v_D, v_G − δ)`, `I` the nominal current, so the loop gain broken at its gate is
  `T = (1 + β)·gm/((1 + β)·gds + G)` with `gm`, `gds` the nominal partials at `(v_X, v_X − δ)`;
* negative example: the common-source stage (`NetGainTest.csnet`) with `vtOff = [.ext 1]`, the
  offset reading the gate rail's own parameter. The source then moves the gate and the
  threshold together, so the true derivative of the residual in it is `0`, and the transfer gain
  is `0`, not `−gm/(gds + G)`: the reason a generated module proves that its source occurs in no
  offset expression (`Netlist.offUses`).
-/

namespace NetGainXTest

open NetCheck Net NetSound

/-- `z ↦ (φ'·z₀)` on `ℝ¹`. -/
noncomputable def oneJ (φ' : ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ =>
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) φ').comp (ContinuousLinearMap.proj 0)

/-- One-node helper (as `NetGainTest.transferGain_one_node`, over `residualX`). -/
theorem transferGainX_one_node {r nx : ℕ} (Md : DevModel) (Dd : DiodeModel) (N : Netlist 1 r nx)
    (p : Params nx) (v : Fin 1 → ℝ) (k : Fin nx) (φ ψ : ℝ → ℝ) (φ' β : ℝ)
    (hres : ∀ v' : Fin 1 → ℝ, residualX Md Dd N p v' = fun _ => φ (v' 0))
    (hext : ∀ u, residualX Md Dd N (p.setExt k u) v = fun _ => ψ u)
    (hφ : HasDerivAt φ φ' (v 0)) (hψ : HasDerivAt ψ β (p.ext k)) (h0 : φ' ≠ 0) :
    TransferGainX Md Dd N p v k 0 (-β / φ') := by
  set J := oneJ φ' with hJdef
  have hJ : ∀ z : Fin 1 → ℝ, J z = fun _ => φ' * z 0 := by
    intro z; funext i
    simp [hJdef, oneJ, mul_comm]
  refine ⟨J, fun _ => β, fun _ => -β / φ', ?_, ?_, ⟨fun a b hab => ?_, fun y => ?_⟩, ?_, rfl⟩
  · have hf : residualX Md Dd N p = fun v' : Fin 1 → ℝ => fun _ : Fin 1 => φ (v' 0) :=
      funext hres
    rw [hf, hJdef, oneJ, hasFDerivAt_pi]
    intro i
    convert hφ.hasFDerivAt.comp v (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0).hasFDerivAt using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro z; simp [mul_comm]
  · have hf : (fun u => residualX Md Dd N (p.setExt k u) v) = fun u => fun _ : Fin 1 => ψ u :=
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

/-- A Level1T device whose gain factor is `c` times and whose `vt0` is `δ` above another's, its
other values equal, carries `c` times the other's current at the gate voltage lowered by `δ`. -/
theorem chanCur_offset (P P' : Level1T.Params) (c δ : ℝ) (hk : P'.k0 = c * P.k0)
    (hv : P'.vt0 = P.vt0 + δ) (hl : P'.lam = P.lam) (he : P'.eta = P.eta)
    (hκ : P'.kappa = P.kappa) (hT : P'.T0 = P.T0) (T vd vg vs vb : ℝ) :
    chanCur P' T vd vg vs vb = c * chanCur P T vd (vg - δ) vs vb := by
  have hvt : ∀ x, Level1T.vt P' T x = Level1T.vt P T x + δ := by
    intro x; simp only [Level1T.vt, hv, he, hκ, hT]; ring
  have hkT : Level1T.kT P' T = c * Level1T.kT P T := by
    simp only [Level1T.kT, hk, hT]; ring
  have hdev : ∀ a d s : ℝ,
      (Level1T.device P' T).id (a, d, s) = c * (Level1T.device P T).id (a - δ, d, s) := by
    intro a d s
    have e1 : a - (Level1T.vt P T s + δ) = a - δ - Level1T.vt P T s := by ring
    simp only [Level1T.device, Level1T.satId, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, hvt,
      hkT, hl, e1]
    by_cases h1 : a - δ - Level1T.vt P T s ≤ 0
    · simp [h1]
    · by_cases h2 : d < a - δ - Level1T.vt P T s
      · simp [h1, h2]; ring
      · simp [h1, h2]; ring
  unfold chanCur
  have e2 : vg - δ - vs = vg - vs - δ := by ring
  have e3 : vg - δ - vd = vg - vd - δ := by ring
  by_cases h : vs ≤ vd
  · simp only [h, ↓reduceIte, hdev, e2]
  · simp only [h, ↓reduceIte, hdev, e3]; ring

/-- The NMOS record at `(p.vtAdd .n δ).muScale .n β` is the record at `p` with `k0` scaled by
`1 + β` and `vt0` raised by `δ`. -/
theorem chanCur_devP_offset {n r nx : ℕ} (N : Netlist n r nx) (p : Params nx) (δ β : ℝ)
    (wl l : ℚ) (T vd vg vs vb : ℝ) :
    chanCur (devP level1tModel N ((p.vtAdd .n δ).muScale .n β) .n wl l) T vd vg vs vb =
      (1 + β) * chanCur (devP level1tModel N p .n wl l) T vd (vg - δ) vs vb := by
  have hs : srcVal ((p.vtAdd .n δ).muScale .n β) = srcVal p := by funext s; cases s <;> rfl
  have ht : techVals level1tModel.nq N ((p.vtAdd .n δ).muScale .n β) .n =
      techVals level1tModel.nq N p .n := by
    simp only [techVals, hs]
  apply chanCur_offset <;> simp only [devP, ht] <;>
    simp [level1tModel, procSlots, Params.vtAdd, Params.muScale, Params.proc]
  ring

/-! ## Worked example: constant offsets change the loop gain -/

/-- `NetGainTest.dnet` with `M1`'s vt0 raised by `1/100` V and its gain factor by 10 %. -/
def dnetX : Netlist 1 1 1 where
  nodeNames := ["X"]
  rails := [⟨"vdd", "V1", .ext 0⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.free 0) .gnd .gnd 10 1,
      .res "R1" (.rail 0) (.free 0) 10 ]
  vtOff := [.const (1 / 100), .const 0]
  betaOff := [.const (1 / 10), .const 0]

theorem dnetX_brkGate : dnetX.brkGate "M1" = some 0 := by decide

/-- The nominal current of `M1` (no offsets). -/
noncomputable def Inom (p : Params 1) (vd vg : ℝ) : ℝ :=
  chanCur (devP level1tModel dnetX p .n 10 1) p.T vd vg 0 0

/-- The broken residual: `M1` carries `(1 + β)·Inom(v_X, vt − δ)`. -/
theorem dnetX_residualBrk (Dd : DiodeModel) (p : Params 1) (vt : ℝ) (v : Fin 1 → ℝ) :
    residualBrkX level1tModel Dd dnetX p "M1" vt v = fun _ =>
      (1 + 1 / 10) * Inom p (v 0) (vt - 1 / 100) + 10 * (v 0 - p.ext 0) := by
  funext i; fin_cases i
  have hs1 : Fin.snoc (α := fun _ => ℝ) p.ext vt 1 = vt := Fin.snoc_last (α := fun _ => ℝ) ..
  simp [residualBrkX, residualX, brList, Netlist.breakAt, dnetX, Elem.breakGate, Node.liftRail,
    SrcVal.liftExt, PExpr.liftExt, elemOutM, mosDrainCurM, sgn, volt, srcVal, Netlist.railVal,
    pAt, vtOffVal, betaOffVal, PExpr.eval, List.ofFn_succ]
  rw [show level1tModel.cur = chanCur from rfl]
  erw [chanCur_offset (devP level1tModel dnetX p .n 10 1) _ (1 + 10⁻¹) 100⁻¹] <;>
  simp [devP, level1tModel, procSlots, techVals, Params.vtAdd, Params.muScale, Params.proc,
    Params.snocExt, Tech.liftExt, SrcVal.liftExt, srcVal, Netlist.tech, Netlist.model, dnetX,
    Inom, hs1]
  ring

/-- **Worked example (loop).** With `gm = ∂Inom/∂v_G` and `gds = ∂Inom/∂v_D` of the nominal
device at `(v_X, v_X − δ)`, the loop gain broken at `M1`'s gate is
`(1 + β)·gm/((1 + β)·gds + G)`, `δ = 1/100`, `β = 1/10`, `G = 10 µS`: the vt0 offset moves the
point at which the partials are taken, the gain-factor offset scales them. -/
theorem dnetX_loop (Dd : DiodeModel) (p : Params 1) (v : Fin 1 → ℝ) (gm gds : ℝ)
    (hgm : HasDerivAt (fun vg => Inom p (v 0) vg) gm (v 0 - 1 / 100))
    (hgds : HasDerivAt (fun vd => Inom p vd (v 0 - 1 / 100)) gds (v 0))
    (h0 : (1 + 1 / 10) * gds + 10 ≠ 0) :
    LoopGainX level1tModel Dd dnetX p v "M1" ((1 + 1 / 10) * gm / ((1 + 1 / 10) * gds + 10)) := by
  rw [loopGainX_iff]
  refine ⟨0, dnetX_brkGate, ?_⟩
  have h := transferGainX_one_node level1tModel Dd (dnetX.breakAt "M1") (p.snocExt (v 0)) v
    (Fin.last 1)
    (fun vd => (1 + 1 / 10) * Inom p vd (v 0 - 1 / 100) + 10 * (vd - p.ext 0))
    (fun u => (1 + 1 / 10) * Inom p (v 0) (u - 1 / 100) + 10 * (v 0 - p.ext 0))
    ((1 + 1 / 10) * gds + 10) ((1 + 1 / 10) * gm)
    (fun v' => dnetX_residualBrk Dd p (v 0) v') (fun u => ?_) ?_ ?_ h0
  · simpa [neg_div] using h
  · rw [Params.snocExt_setExt_last]
    exact dnetX_residualBrk Dd p u v
  · exact (hgds.const_mul _).add ((((hasDerivAt_id _).sub_const (p.ext 0)).const_mul 10).congr_deriv
      (by ring))
  · rw [Params.snocExt_last]
    have hc := (hgm.comp (v 0) ((hasDerivAt_id (v 0)).sub_const (1 / 100))).const_mul (1 + 1 / 10)
    simpa using hc.add_const (10 * (v 0 - p.ext 0))

/-- The constant offsets read no external parameter: the reader's check of a generated module. -/
example : dnetX.offUses 0 = false := by decide

/-! ## Negative example: an offset that reads the source -/

/-- `NetGainTest.csnet` with `M1`'s vt0 offset equal to the gate rail's parameter `in`. -/
def csX : Netlist 1 2 2 where
  nodeNames := ["OUT"]
  rails := [⟨"vdd", "V1", .ext 0⟩, ⟨"in", "V2", .ext 1⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.rail 1) .gnd .gnd 10 1,
      .res "R1" (.rail 0) (.free 0) 10 ]
  vtOff := [.ext 1, .const 0]

/-- The offset reads the transfer source: the reader's check fails here. -/
example : csX.offUses 1 = true := by decide

/-- The nominal current of `M1`. -/
noncomputable def Ics (p : Params 2) (vd vg : ℝ) : ℝ :=
  chanCur (devP level1tModel csX p .n 10 1) p.T vd vg 0 0

/-- `M1` sees `v_G − vt0_offset = in − in = 0` whatever `in` is. -/
theorem csX_residual (Dd : DiodeModel) (p : Params 2) (v : Fin 1 → ℝ) :
    residualX level1tModel Dd csX p v = fun _ => Ics p (v 0) 0 + 10 * (v 0 - p.ext 0) := by
  funext i; fin_cases i
  simp [residualX, brList, csX, elemOutM, mosDrainCurM, sgn, volt, srcVal, Netlist.railVal,
    pAt, vtOffVal, betaOffVal, PExpr.eval]
  rw [show level1tModel.cur = chanCur from rfl]
  erw [chanCur_offset (devP level1tModel csX p .n 10 1) _ (1 + 0) (p.ext 1)] <;>
  simp [devP, level1tModel, procSlots, techVals, Params.vtAdd, Params.muScale, Params.proc,
    srcVal, Netlist.tech, Netlist.model, csX, Ics]

theorem Ics_setExt (p : Params 2) (k : Fin 2) (u vd vg : ℝ) :
    Ics (p.setExt k u) vd vg = Ics p vd vg := by
  simp [Ics, devP, level1tModel, procSlots, techVals, Params.setExt, Params.proc, srcVal,
    Netlist.tech, Netlist.model, csX]

/-- **Negative example.** The transfer gain from `in` to `OUT` is `0`: moving `in` moves the
gate and the threshold together. -/
theorem csX_transfer_zero (Dd : DiodeModel) (p : Params 2) (v : Fin 1 → ℝ) (gds : ℝ)
    (hgds : HasDerivAt (fun vd => Ics p vd 0) gds (v 0)) (h0 : gds + 10 ≠ 0) :
    TransferGainX level1tModel Dd csX p v 1 0 0 := by
  have h := transferGainX_one_node level1tModel Dd csX p v 1
    (fun vd => Ics p vd 0 + 10 * (vd - p.ext 0))
    (fun _ => Ics p (v 0) 0 + 10 * (v 0 - p.ext 0)) (gds + 10) 0
    (fun v' => csX_residual Dd p v') (fun u => ?_) ?_ (hasDerivAt_const _ _) h0
  · simpa using h
  · rw [csX_residual, Ics_setExt]
    simp [Params.setExt]
  · exact hgds.add ((((hasDerivAt_id _).sub_const (p.ext 0)).const_mul 10).congr_deriv
      (by ring))

/-- So it is not `−gm/(gds + G)` for any conducting device (`gm ≠ 0`). -/
theorem csX_not_frozen_gain (Dd : DiodeModel) (p : Params 2) (v : Fin 1 → ℝ) (gm gds : ℝ)
    (hgds : HasDerivAt (fun vd => Ics p vd 0) gds (v 0)) (h0 : gds + 10 ≠ 0) (hgm : gm ≠ 0) :
    ¬ TransferGainX level1tModel Dd csX p v 1 0 (-gm / (gds + 10)) := by
  intro h
  have := TransferGainX.unique h (csX_transfer_zero Dd p v gds hgds h0)
  rw [neg_div, neg_eq_zero, div_eq_zero_iff] at this
  exact this.elim hgm h0

end NetGainXTest
