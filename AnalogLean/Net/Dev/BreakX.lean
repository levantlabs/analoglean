import AnalogLean.Net.Dev.SemanticsX
import AnalogLean.Net.Dev.GainNet

/-!
# The broken netlist under the semantics with offsets, ranged resistors and diodes

`Netlist.breakAt` keeps every element in place (`elems.map (Elem.breakGate dev)`), so element
`j` keeps its vt0 and gain-factor offsets, and it lifts the offset expressions, the ranged
resistors and the diodes by `liftExt`/`liftRail`, which never read the new last external
parameter (the test voltage). So, at a parameter point `p.snocExt vt`:

* an expression evaluates as at `p` (`PExpr.eval_liftExt`);
* every element is evaluated at its own point of `N`, extended by `vt` (`pAt_breakAt`);
* with the test voltage at its operating value `vt = v g`, the residual of the broken netlist
  is the residual of `N` (`residualX_breakAt`): the break does not move the operating point.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ} {Md : DevModel}

/-- A lifted expression does not read the new last external parameter. -/
@[simp] theorem _root_.NetCheck.PExpr.eval_liftExt (p : Params nx) (vt : ℝ) (e : PExpr nx) :
    e.liftExt.eval (p.snocExt vt) = e.eval p := by
  induction e with
  | const c => rfl
  | ext k => simp [PExpr.liftExt, PExpr.eval, Params.snocExt]
  | add a b ha hb => simp [PExpr.liftExt, PExpr.eval, ha, hb]
  | sub a b ha hb => simp [PExpr.liftExt, PExpr.eval, ha, hb]
  | mul a b ha hb => simp [PExpr.liftExt, PExpr.eval, ha, hb]

theorem vtOffVal_breakAt (N : Netlist n r nx) (dev : String) (p : Params nx) (vt : ℝ) (j : ℕ) :
    vtOffVal (N.breakAt dev) (p.snocExt vt) j = vtOffVal N p j := by
  have h0 : (PExpr.const 0 : PExpr (nx + 1)) = PExpr.liftExt (.const 0) := rfl
  simp only [vtOffVal, Netlist.breakAt]
  rw [h0, List.getD_map, PExpr.eval_liftExt]

theorem betaOffVal_breakAt (N : Netlist n r nx) (dev : String) (p : Params nx) (vt : ℝ)
    (j : ℕ) : betaOffVal (N.breakAt dev) (p.snocExt vt) j = betaOffVal N p j := by
  have h0 : (PExpr.const 0 : PExpr (nx + 1)) = PExpr.liftExt (.const 0) := rfl
  simp only [betaOffVal, Netlist.breakAt]
  rw [h0, List.getD_map, PExpr.eval_liftExt]

theorem snocExt_vtAdd (p : Params nx) (vt : ℝ) (pol : Pol) (δ : ℝ) :
    (p.snocExt vt).vtAdd pol δ = (p.vtAdd pol δ).snocExt vt := by
  cases pol <;> rfl

theorem snocExt_muScale (p : Params nx) (vt : ℝ) (pol : Pol) (δ : ℝ) :
    (p.snocExt vt).muScale pol δ = (p.muScale pol δ).snocExt vt := by
  cases pol <;> rfl

/-- **Pin.** Element `j` of the broken netlist is evaluated at element `j`'s own point of `N`,
extended by the test voltage: the break keeps each device's offsets. -/
theorem pAt_breakAt (N : Netlist n r nx) (dev : String) (p : Params nx) (vt : ℝ) (j : ℕ)
    (e : Elem n r nx) :
    pAt (N.breakAt dev) (p.snocExt vt) j (e.breakGate dev) = (pAt N p j e).snocExt vt := by
  cases e <;>
    simp only [pAt, Elem.breakGate, vtOffVal_breakAt, betaOffVal_breakAt, snocExt_vtAdd,
      snocExt_muScale]

/-- A diode of the broken netlist (`Netlist.breakAt`'s `diodes` entry). -/
def dioLift (d : Dio n r nx) : Dio n (r + 1) (nx + 1) :=
  ⟨d.name, d.a.liftRail, d.b.liftRail, d.vals.map SrcVal.liftExt⟩

theorem breakAt_diodes (N : Netlist n r nx) (dev : String) :
    (N.breakAt dev).diodes = N.diodes.map dioLift := rfl

theorem breakAt_resx (N : Netlist n r nx) (dev : String) :
    (N.breakAt dev).resx = N.resx.map fun x =>
      (⟨x.name, x.a.liftRail, x.b.liftRail, x.g.liftExt⟩ : ResX n (r + 1) (nx + 1)) := rfl

theorem dioVals_breakAt (p : Params nx) (vt : ℝ) (d : Dio n r nx) :
    dioVals (p.snocExt vt) (dioLift d) = dioVals p d := by
  funext k
  have h0 : (SrcVal.const 0 : SrcVal (nx + 1)) = SrcVal.liftExt (.const 0) := rfl
  simp only [dioVals, dioLift]
  rw [h0, List.getD_map, srcVal_liftExt]

/-- The branches of the broken netlist carry the same currents at `p.snocExt vt`. -/
theorem brSum_breakAt (Dd : DiodeModel) (N : Netlist n r nx) (dev : String) (p : Params nx)
    (vt : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    ((brList Dd (N.breakAt dev)).map
        (brOut (p.snocExt vt) (volt (N.breakAt dev) (p.snocExt vt) v) i)).sum =
      ((brList Dd N).map (brOut p (volt N p v) i)).sum := by
  have hT0 : (N.breakAt dev).T0 = N.T0 := rfl
  simp only [brList, breakAt_resx, breakAt_diodes, hT0, List.map_append, List.map_map,
    List.sum_append]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp, brOut, liftRail_eq_free, volt_breakAt_lift, PExpr.eval_liftExt]
  · congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp, brOut, dioLift, liftRail_eq_free, volt_breakAt_lift,
      Params.snocExt_T]
    rw [show (⟨d.name, d.a.liftRail, d.b.liftRail, d.vals.map SrcVal.liftExt⟩ : Dio n (r + 1)
      (nx + 1)) = dioLift d from rfl, dioVals_breakAt]

/-- **The break does not move the operating point.** With the test voltage at `v g` (`g` the
gate node of `dev`), the residual of the broken netlist, offsets, ranged resistors and diodes
included, is the residual of `N`. -/
theorem residualX_breakAt (Dd : DiodeModel) {N : Netlist n r nx} {dev : String} {g : Fin n}
    (hb : N.brkGate dev = some g) (p : Params nx) (v : Fin n → ℝ) :
    residualX Md Dd (N.breakAt dev) (p.snocExt (v g)) v = residualX Md Dd N p v := by
  funext i
  simp only [residualX]
  rw [brSum_breakAt]
  congr 1
  congr 1
  have hel : (N.breakAt dev).elems = N.elems.map (Elem.breakGate dev) := rfl
  rw [hel]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_mapIdx, List.getElem_map]
  rw [pAt_breakAt]
  have hmem := List.getElem_mem (l := N.elems) (n := j) (by simpa using h2)
  generalize N.elems[j]'(by simpa using h2) = e at hmem ⊢
  generalize pAt N p j e = q
  cases e with
  | mos name m pol d g0 s b wl l =>
    simp only [Elem.breakGate, elemOutM, liftRail_eq_free, devP_breakAt, Params.snocExt_T,
      volt_breakAt_lift]
    rw [volt_breakAt_gate hb p v hmem]
  | res name a b c =>
    simp only [Elem.breakGate, elemOutM, liftRail_eq_free, volt_breakAt_lift]
  | isrc name a b val =>
    simp only [Elem.breakGate, elemOutM, liftRail_eq_free, srcVal_liftExt]
  | cap => rfl

end NetSound
