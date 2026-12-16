import AnalogLean.Net.Dev.Model

/-!
# Netlist semantics over a device model (trusted definition, generic)

`Net.IsDCSolutionM Md N p v` and `Net.MeetsSpecM Md N Sp p v` are `Net.IsDCSolution` and
`Net.MeetsSpec` with every MOS evaluated by the model `Md : DevModel` instead of `Level1T`:

* each MOS's parameter record is `Md.bind` of its polarity's process slots at `p`
  (`procSlots`: µCox, vt0, η today), its polarity's tech constants (`techVals`: κ, and λ0 read
  like a source value, then the model's `Md.nq` parameters from the netlist's
  `modelN`/`modelP`, each read like a source value), its `W/L`, `L` and the netlist's `T0` (`devP`);
* its drain current is `mosDrainCurM`: the model's channel current `Md.cur` on the
  sign-normalised terminal voltages (all four multiplied by `+1` for NMOS, `−1` for PMOS), and
  the result multiplied by the same sign;
* the headroom spec compares `Md.vdsat` (on the sign-normalised bias in the labelled
  orientation) with `dMin` and `vds − margin`.

Everything else (ground, rails as ideal sources to ground, current sources, resistors,
capacitors open, KCL at every free node, windows) is exactly `IsDCSolution` / `MeetsSpec`;
their docstrings state it. What a model does and does not include (subthreshold conduction,
leakage, symmetry under a source/drain swap) is the model's docstring. At the reference model
both are the original definitions (`isDCSolutionM_level1t`, `meetsSpecM_level1t`, by
`Iff.rfl`).
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- The model record of a device of polarity `pol`, `W/L = wl`, `L = l` at parameters `p`. -/
noncomputable def devP (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (pol : Pol)
    (wl l : ℚ) : Md.P :=
  Md.bind (procSlots p pol) (techVals Md.nq N p pol) wl l ((N.T0 : ℚ) : ℝ)

/-- Current leaving free node `i` into element `e` under model `Md`. -/
noncomputable def elemOutM (Md : DevModel) (N : Netlist n r nx) (p : Params nx)
    (V : Node n r → ℝ) (i : Fin n) : Elem n r nx → ℝ
  | .mos _ _ pol d g s b wl l =>
      let I := mosDrainCurM Md (devP Md N p pol wl l) pol p.T (V d) (V g) (V s) (V b)
      (if d = .free i then I else 0) - (if s = .free i then I else 0)
  | .res _ a b g =>
      (if a = .free i then (g : ℝ) * (V a - V b) else 0) +
      (if b = .free i then (g : ℝ) * (V b - V a) else 0)
  | .isrc _ a b val =>
      (if a = .free i then srcVal p val else 0) - (if b = .free i then srcVal p val else 0)
  | .cap .. => 0

/-- The KCL residual under model `Md`. -/
noncomputable def residualM (Md : DevModel) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (N.elems.map (fun e => elemOutM Md N p (volt N p v) i e)).sum

/-- `v` is a DC solution of `N` at `p` under model `Md`: at every free node the currents (µA)
leaving the node into the elements sum to zero (`IsDCSolution` with `Md` for every MOS; the MOS
currents are `Md.cur`'s, in µA by the model's contract with its reader, `DevModel`). -/
def IsDCSolutionM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (N.elems.map (fun e => elemOutM Md N p (volt N p v) i e)).sum = 0

theorem isDCSolutionM_iff (Md : DevModel) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) : IsDCSolutionM Md N p v ↔ residualM Md N p v = 0 := by
  constructor
  · intro h; funext i; exact h i
  · intro h i; exact congrFun h i

/-- Headroom and saturation-voltage spec of one element under model `Md` (`MeetsHeadroom` with
the model's `vdsat`): `vdsat ≥ dMin` bounds the overdrive only where `vdsat` is the overdrive
(Level1T, Level1Lin); under Level1BD it bounds `d/m`. -/
def MeetsHeadroomM (Md : DevModel) (N : Netlist n r nx) (Sp : Spec n) (p : Params nx)
    (V : Node n r → ℝ) : Elem n r nx → Prop
  | .mos name _ pol d g s b wl l =>
      name ∈ Sp.triodeByDesign ∨
        (let P := devP Md N p pol wl l
         let β := orientedBias pol (V d) (V g) (V s) (V b)
         ((Sp.dMin : ℚ) : ℝ) ≤ Md.vdsat P p.T β ∧ Md.vdsat P p.T β + ((Sp.margin : ℚ) : ℝ) ≤ β.vds)
  | _ => True

/-- The specs under model `Md`: windows, and every element meets `MeetsHeadroomM`. -/
def MeetsSpecM (Md : DevModel) (N : Netlist n r nx) (Sp : Spec n) (p : Params nx)
    (v : Fin n → ℝ) : Prop :=
  (∀ i, ((Sp.lo i : ℚ) : ℝ) ≤ v i ∧ v i ≤ ((Sp.hi i : ℚ) : ℝ)) ∧
    ∀ e ∈ N.elems, MeetsHeadroomM Md N Sp p (volt N p v) e

theorem residualM_level1t (N : Netlist n r nx) (p : Params nx) :
    residualM level1tModel N p = residual N p := rfl

theorem isDCSolutionM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) :
    IsDCSolutionM level1tModel N p v ↔ IsDCSolution N p v := Iff.rfl

theorem meetsSpecM_level1t (N : Netlist n r nx) (Sp : Spec n) (p : Params nx)
    (v : Fin n → ℝ) : MeetsSpecM level1tModel N Sp p v ↔ MeetsSpec N Sp p v := Iff.rfl

end Net
