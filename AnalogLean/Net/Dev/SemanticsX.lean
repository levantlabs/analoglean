import AnalogLean.Net.Dev.Semantics

/-!
# Semantics with vt0 offsets, ranged resistors and diodes (trusted definition; spec §16, §17)

`Net.IsDCSolutionX Md Dd N p v` and `Net.MeetsSpecX Md Dd N Sp p v` are `Net.IsDCSolutionM` and
`Net.MeetsSpecM` extended by the netlist's three §16 lists and its diodes (§17):

* `vtOff` (per-element vt0 offsets, positional over ALL of `N.elems`, `const 0` past the end;
  an entry at the index of a resistor, source or capacitor is ignored without trace): the MOS at
  index `j` of `N.elems` is the same device evaluated at the parameter point `p.vtAdd pol δ`, its
  polarity's `vt0` raised by `δ = (vtOff[j]).eval p`. The offset is therefore added to the process
  `vt0` before the model applies its temperature and body terms (for `Level1T`:
  `vt = (vt0 + δ) − κ·(T − T0) + body term`). Each MOS is evaluated at its own shifted point: the
  shift of one device does not reach any other device of the same polarity, in the KCL sum
  (`residualX`) and in the headroom spec (`MeetsSpecX`) alike. Temperature, the other process
  values and the external parameters are those of `p`.
* `betaOff` (per-element relative gain-factor offsets, positional like `vtOff`): the MOS at
  index `j` is evaluated at its vt0-shifted point with its polarity's µCox multiplied by `1 + β`,
  `β = (betaOff[j]).eval p` (`Params.muScale`). Under `Net.level1tModel` this is
  `k0 = µCox·(W/L)·(1 + β)`, Pelgrom's `δβ/β = β`; under another model it scales whatever the
  model reads as its first process slot, and means a gain factor only for a model with the
  slot-0 scaling lemma (`DevModel.Slot0Gain`). As with `vtOff`, the scale reaches no other
  device. If the slot is used as a width variable (`W = (1 + β)·W_nom`), the width scales the
  gain factor only: `L` is fixed, capacitances stay at the nominal `W`, and only the DC/X
  semantics (and the gain semantics over them, `GainSemX`) read it; with `β` within
  `[−1/2, 1/2]` a width spans at most 0.5–1.5× nominal. Each device has one entry, so sizing
  combined with mismatch is one expression (for example `s + δ`), and a fixed `±kσ` mismatch
  range across a sizing range is valid only with `σ` taken at the smallest `W`. The
  semantics does not bound `β` (for `β ≤ −1` the device has zero or negative gain factor); the
  checker's cover requires every entry's range to lie in `[−1/2, 1/2]`.
* `resx` (ranged resistors): each is a resistor between `a` and `b` whose conductance (µS) is
  `g.eval p`; its current from `a` to `b` is `g.eval p · (V a − V b)`. It is listed as an extra
  two-terminal branch (`brList`), summed into KCL after the elements.
* `diodes`: each is a branch from anode `a` to cathode `b` whose current is the diode model's
  `Dd.cur` (`Dd : DiodeModel`, swappable like `Md`; the Shockley law is
  `Net.Dev.Shockley.model`) of the diode's record, bound from its values at `p` (`dioVals`) and
  the netlist's `T0`, at temperature `p.T` and branch voltage `V a − V b`; listed in `brList`
  after the ranged resistors. Diodes have no headroom spec.

Everything else is `IsDCSolutionM` / `MeetsSpecM`. For a netlist with the four lists empty
(`plainVals`) they are equivalent to `IsDCSolutionM` / `MeetsSpecM` (`isDCSolutionX_iff_plain`,
`meetsSpecX_iff_plain`).
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- A two-terminal diode law (trusted definition, spec §17.2): the current from anode to cathode
of a diode whose record is bound from its netlist values. One law per netlist, like the MOS model.
Each diode is an extra branch of `brList` (after the ranged resistors). `bind` sees the diode's
values by position through `dioVals`, which reads a missing value as `0`: a short list is a
different diode, not an error. Each diode law's checker record says which lists it accepts
(`NetCheck.Dev.DioCheck.valsOk`), and the checks admitting diodes (`checkCertX`, `checkDeadX`)
require it; that is a checker rule, not part of what a theorem states. A theorem's meaning
rests on the `netlist` literal it names (visible in the module and value-audited), whatever its
lists are. The Shockley law
is the instance `Net.Dev.Shockley.model` (`AnalogLean/Net/Dev/Models/Shockley.lean`). -/
structure DiodeModel where
  /-- the per-diode parameter record -/
  P : Type
  /-- the record of a diode from its values (`Dio.vals` evaluated at the parameter point, each a
  constant or a ranged external parameter; `0` past the end) and the reference temperature `T0` -/
  bind : (ℕ → ℝ) → ℚ → P
  /-- current (µA) from anode to cathode at temperature `T` (K) and branch voltage
  `u = V a − V b` (V) -/
  cur : P → ℝ → ℝ → ℝ

/-- Value of a parameter expression at `p` (spec §16.1): a rational constant, external parameter
`k`'s value, the sum, difference or product of the operands' values. -/
def _root_.NetCheck.PExpr.eval (p : Params nx) : PExpr nx → ℝ
  | .const c => ((c : ℚ) : ℝ)
  | .ext k => p.ext k
  | .add a b => a.eval p + b.eval p
  | .sub a b => a.eval p - b.eval p
  | .mul a b => a.eval p * b.eval p

/-- The parameter point `p` with the process `vt0` of polarity `pol` raised by `δ`; everything
else (the other polarity, µCox, η, `T`, the external parameters) unchanged. -/
def Params.vtAdd (p : Params nx) (pol : Pol) (δ : ℝ) : Params nx :=
  match pol with
  | .n => { p with nmos := { p.nmos with vt0 := p.nmos.vt0 + δ } }
  | .p => { p with pmos := { p.pmos with vt0 := p.pmos.vt0 + δ } }

/-- The vt0 offset of element number `j` (spec §16.3): `vtOff[j]` evaluated at `p`, `0` past the
end of the list. `j` indexes all of `N.elems`; only a MOS reads its entry (`pAt`), so an offset at
any other element's index has no effect. -/
noncomputable def vtOffVal (N : Netlist n r nx) (p : Params nx) (j : ℕ) : ℝ :=
  (N.vtOff.getD j (.const 0)).eval p

/-- `p` with the `mucox` of polarity `pol` multiplied by `1 + δ`; everything else (the other
polarity, `vt0`, `η`, `T`, the external parameters) unchanged. -/
def Params.muScale (p : Params nx) (pol : Pol) (δ : ℝ) : Params nx :=
  match pol with
  | .n => { p with nmos := { p.nmos with mucox := p.nmos.mucox * (1 + δ) } }
  | .p => { p with pmos := { p.pmos with mucox := p.pmos.mucox * (1 + δ) } }

/-- The gain-factor offset of element `j` at `p`: entry `j` of `N.betaOff` evaluated at `p`,
`0` past the end of the list. Only a MOS reads its entry (`pAt`). -/
noncomputable def betaOffVal (N : Netlist n r nx) (p : Params nx) (j : ℕ) : ℝ :=
  (N.betaOff.getD j (.const 0)).eval p

/-- The parameter point at which element number `j` is evaluated: a MOS at its own offsets,
`(p.vtAdd pol (vtOffVal N p j)).muScale pol (betaOffVal N p j)`, every other element at `p`. -/
noncomputable def pAt (N : Netlist n r nx) (p : Params nx) (j : ℕ) : Elem n r nx → Params nx
  | .mos _ _ pol _ _ _ _ _ _ => (p.vtAdd pol (vtOffVal N p j)).muScale pol (betaOffVal N p j)
  | _ => p

/-- The values of diode `d` at `p` (spec §17.1): value `k` is `d.vals[k]` (a rational constant
or an external parameter) evaluated at `p`, `0` past the end. -/
noncomputable def dioVals (p : Params nx) (d : Dio n r nx) : ℕ → ℝ :=
  fun k => srcVal p (d.vals.getD k (.const 0))

/-- The extra two-terminal branches (spec §16.4, §17) as `(a, b, f)`, `f p u` the current from
`a` to `b` through the element at branch voltage `u = V a − V b`: the ranged resistors,
`g(p)·u`, in list order, then the diodes, `Dd.cur` of the diode's record (bound from its values
at `p` and the netlist's `T0`) at temperature `p.T` and `u`, in list order. -/
noncomputable def brList (Dd : DiodeModel) (N : Netlist n r nx) :
    List (Node n r × Node n r × (Params nx → ℝ → ℝ)) :=
  N.resx.map (fun x => (x.a, x.b, fun p u => x.g.eval p * u)) ++
    N.diodes.map fun d => (d.a, d.b, fun p u => Dd.cur (Dd.bind (dioVals p d) N.T0) p.T u)

/-- Current leaving free node `i` into a branch: `+f` at `a`, `−f` at `b`. -/
noncomputable def brOut (p : Params nx) (V : Node n r → ℝ) (i : Fin n)
    (br : Node n r × Node n r × (Params nx → ℝ → ℝ)) : ℝ :=
  (if br.1 = .free i then br.2.2 p (V br.1 - V br.2.1) else 0) -
    (if br.2.1 = .free i then br.2.2 p (V br.1 - V br.2.1) else 0)

/-- The KCL residual with offsets, ranged resistors and diodes: the current leaving free node `i` into
element number `j`, evaluated at `pAt N p j`, summed over the elements, plus the branches. The
node voltages `volt N p v` are those of `p` (rails read external parameters only). -/
noncomputable def residualX (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx)
    (p : Params nx) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (N.elems.mapIdx (fun j e => elemOutM Md N (pAt N p j e) (volt N p v) i e)).sum +
    ((brList Dd N).map (brOut p (volt N p v) i)).sum

/-- `v` is a DC solution of `N` at `p` under model `Md`, with the netlist's vt0 offsets and
ranged resistors, and diode model `Dd`: at every free node the currents leaving the node into the
elements, the ranged resistors and the diodes sum to zero. -/
def IsDCSolutionX (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, residualX Md Dd N p v i = 0

/-- The specs with offsets: windows, and element number `j` meets `MeetsHeadroomM` at its own
point `pAt N p j` (a MOS's `vdsat` with its offset). Diodes have no headroom spec (`Dd` is
unused: a diode enters only through the windows of the solution it shapes). -/
def MeetsSpecX (Md : DevModel) (_Dd : DiodeModel) (N : Netlist n r nx) (Sp : Spec n)
    (p : Params nx) (v : Fin n → ℝ) : Prop :=
  (∀ i, ((Sp.lo i : ℚ) : ℝ) ≤ v i ∧ v i ≤ ((Sp.hi i : ℚ) : ℝ)) ∧
    ∀ j (h : j < N.elems.length),
      MeetsHeadroomM Md N Sp (pAt N p j N.elems[j]) (volt N p v) N.elems[j]

/-! ## Plain netlists -/

/-- A window about the solution: its two terminals differ and at least one is a free node (a
window between rails, between grounds, or of a terminal with itself is a statement about the
parameters only). -/
def _root_.NetCheck.DiffWin.Proper (w : DiffWin n r) : Prop :=
  w.a ≠ w.b ∧ ((∃ i, w.a = .free i) ∨ ∃ i, w.b = .free i)

/-- **Difference windows at a solution.** The list is not empty, and every window is proper and
holds at `v`: `lo ≤ V a − V b ≤ hi` with the terminal voltages `V = volt N p v` at the point `p`
(a rail reads its source value at `p`, the same point the residual is evaluated at). An empty
list, an improper window or an empty window (`hi < lo`) makes it false.

What a designer may conclude, for a follower (output tied to the inverting input, window
`OUT − vcm` with `vcm` the non-inverting input's rail): its closed-loop output error is within
`[lo, hi]` at every point of the box, under the device model the theorem names. That error is the
total input offset through `A/(1+A)`, plus the finite-gain and common-mode terms, plus the
systematic offset. It is NOT an input-referred offset bound (the terms can cancel), and NOT a
yield or σ figure: the bound is a worst case over the box, each ranged parameter varied
independently. An input-referred offset (the nulling formulation, an X version of
`MeetsForced`) is not implemented. -/
def MeetsDiff (N : Netlist n r nx) (W : List (DiffWin n r)) (p : Params nx)
    (v : Fin n → ℝ) : Prop :=
  W ≠ [] ∧ ∀ w ∈ W, w.Proper ∧ ((w.lo : ℚ) : ℝ) ≤ volt N p v w.a - volt N p v w.b ∧
    volt N p v w.a - volt N p v w.b ≤ ((w.hi : ℚ) : ℝ)

theorem vtAdd_zero (p : Params nx) (pol : Pol) : p.vtAdd pol 0 = p := by
  cases pol <;> simp [Params.vtAdd]

theorem muScale_zero (p : Params nx) (pol : Pol) : p.muScale pol 0 = p := by
  cases pol <;> simp [Params.muScale]

theorem pAt_plain {N : Netlist n r nx} (hP : N.plainVals = true) (p : Params nx) (j : ℕ)
    (e : Elem n r nx) : pAt N p j e = p := by
  simp only [Netlist.plainVals, Bool.and_eq_true, List.isEmpty_iff] at hP
  cases e <;> simp [pAt, vtOffVal, betaOffVal, hP.1.1.2, hP.1.2, PExpr.eval, vtAdd_zero,
    muScale_zero]

theorem brList_plain (Dd : DiodeModel) {N : Netlist n r nx} (hP : N.plainVals = true) :
    brList Dd N = [] := by
  simp only [Netlist.plainVals, Bool.and_eq_true, List.isEmpty_iff] at hP
  simp [brList, hP.1.1.1, hP.2]

/-- For a plain netlist the residual is `residualM`'s. -/
theorem residualX_plain (Md : DevModel) (Dd : DiodeModel) {N : Netlist n r nx}
    (hP : N.plainVals = true) (p : Params nx) (v : Fin n → ℝ) :
    residualX Md Dd N p v = residualM Md N p v := by
  funext i
  have hm : N.elems.mapIdx (fun j e => elemOutM Md N (pAt N p j e) (volt N p v) i e) =
      N.elems.map (fun e => elemOutM Md N p (volt N p v) i e) := by
    apply List.ext_getElem <;> simp [pAt_plain hP]
  simp only [residualX, residualM, hm, brList_plain Dd hP, List.map_nil, List.sum_nil, add_zero]

theorem isDCSolutionX_iff_plain (Md : DevModel) (Dd : DiodeModel) {N : Netlist n r nx}
    (hP : N.plainVals = true) (p : Params nx) (v : Fin n → ℝ) :
    IsDCSolutionX Md Dd N p v ↔ IsDCSolutionM Md N p v := by
  rw [isDCSolutionM_iff, ← residualX_plain Md Dd hP]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem meetsSpecX_iff_plain (Md : DevModel) (Dd : DiodeModel) {N : Netlist n r nx}
    (hP : N.plainVals = true) (Sp : Spec n) (p : Params nx) (v : Fin n → ℝ) :
    MeetsSpecX Md Dd N Sp p v ↔ MeetsSpecM Md N Sp p v := by
  simp only [MeetsSpecX, MeetsSpecM, pAt_plain hP]
  refine and_congr_right fun _ => ⟨fun h e he => ?_, fun h j hj => h _ (List.getElem_mem hj)⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  exact h j hj

end Net
