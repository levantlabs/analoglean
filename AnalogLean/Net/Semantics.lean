import Mathlib
import AnalogLean.Models.Level1T
import NetCheck.Data

/-!
# Netlist semantics: parameters, KCL residual, `IsDCSolution`, specs

The meaning of a `NetCheck.Netlist` in real numbers. The netlist, ranges and specs are the
core-only data types of `NetCheck/Data.lean` (the same values the checker computes on); their
rational constants are cast to `ℝ` here.

`Net.IsDCSolution` is the trusted definition: its docstring says what is and is not modelled.
-/

namespace Net

open NetCheck

/-- `+1` for NMOS, `−1` for PMOS: multiplying every terminal voltage by the sign turns a PMOS
into an NMOS (sign normalisation). -/
def sgn : Pol → ℝ
  | .n => 1
  | .p => -1

/-! ## Parameters -/

/-- Process values varied by the theorem, one set per polarity (µCox in µA/V², vt0 in V,
eta dimensionless). -/
structure Process where
  mucox : ℝ
  vt0 : ℝ
  eta : ℝ

/-- A point of the parameter space: per-polarity process values, temperature `T` (K) and the
values of the `nx` external parameters: ranged sources (V or µA) or a ranged `lambda0` of a
polarity (µm/V, see `devParams`). -/
structure Params (nx : ℕ) where
  nmos : Process
  pmos : Process
  T : ℝ
  ext : Fin nx → ℝ

variable {n r nx : ℕ}

/-- Process values of a polarity. -/
def Params.proc (p : Params nx) : Pol → Process
  | .n => p.nmos
  | .p => p.pmos

/-- Parameter vector, in the order of `NetCheck.Ranges.params`: `mucox_n, vt0_n, eta_n,
mucox_p, vt0_p, eta_p, T`, then the external values. Index 6 is the temperature. -/
def Params.toVec (p : Params nx) : Fin (7 + nx) → ℝ :=
  Fin.append ![p.nmos.mucox, p.nmos.vt0, p.nmos.eta, p.pmos.mucox, p.pmos.vt0, p.pmos.eta, p.T]
    p.ext

/-- `x` lies in the closed interval `I` (its rational ends cast to `ℝ`). -/
def InI (I : Interval) (x : ℝ) : Prop := ((I.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((I.hi : ℚ) : ℝ)

/-- Range of external parameter `k` (`⟨0, 0⟩` if `R.ext` is too short; the checker rejects
such ranges). -/
def extRange (R : Ranges nx) (k : Fin nx) : Interval :=
  match R.ext[k.val]? with
  | some I => I
  | none => ⟨0, 0⟩

/-- `p` lies in the ranges `R`: every process value of each polarity, the temperature and
every external parameter lies in its closed rational interval. -/
def Params.In (R : Ranges nx) (p : Params nx) : Prop :=
  InI R.nmos.mucox p.nmos.mucox ∧ InI R.nmos.vt0 p.nmos.vt0 ∧ InI R.nmos.eta p.nmos.eta ∧
  InI R.pmos.mucox p.pmos.mucox ∧ InI R.pmos.vt0 p.pmos.vt0 ∧ InI R.pmos.eta p.pmos.eta ∧
  InI R.T p.T ∧ ∀ k : Fin nx, InI (extRange R k) (p.ext k)

/-- Vector form of `Params.In`: coordinate `j` of `p.toVec` lies in `R.param j` (`NetCheck.Ranges.param`, the accessor the checker uses). -/
theorem Params.In.toVec {R : Ranges nx} {p : Params nx} (h : p.In R) (j : Fin (7 + nx)) :
    InI (R.param j) (p.toVec j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hx⟩ := h
  refine Fin.addCases (fun j => ?_) (fun k => ?_) j
  · simp only [Params.toVec, Fin.append_left, Ranges.param, Fin.val_castAdd, Ranges.params]
    fin_cases j <;> simpa
  · simp only [Params.toVec, Fin.append_right, Ranges.param, Fin.val_natAdd, Ranges.params]
    have := hx k
    rw [List.getElem?_append_right (by simp)]
    simp only [extRange] at this
    convert this using 2
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
    cases R.ext[(k : ℕ)]? <;> rfl

/-- Value of an ideal source at parameters `p`. -/
def srcVal (p : Params nx) : SrcVal nx → ℝ
  | .const c => ((c : ℚ) : ℝ)
  | .ext k => p.ext k

/-! ## Voltages and device currents -/

/-- Voltage of a terminal given the free-node voltages `v`: ground `0`, rail `j` the value of
its source (`Netlist.railVal`), free node `i` `v i`. -/
def volt (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) : Node n r → ℝ
  | .gnd => 0
  | .rail j => srcVal p (N.railVal j)
  | .free i => v i

/-- `Level1T` parameters of one device: `k0 = mucox·wl`, `vt0` and `eta` of its polarity,
`lam = lambda0 / l` with `lambda0` of its polarity read like a source value (`srcVal`: a
constant, or external parameter `p.ext k` when it is ranged), `kappa` of its polarity, `T0` of
the netlist. -/
noncomputable def devParams (N : Netlist n r nx) (p : Params nx) (pol : Pol) (wl l : ℚ) :
    Level1T.Params where
  k0 := (p.proc pol).mucox * (wl : ℝ)
  vt0 := (p.proc pol).vt0
  lam := srcVal p (N.tech pol).lambda0 / (l : ℝ)
  eta := (p.proc pol).eta
  kappa := ((N.tech pol).kappa : ℝ)
  T0 := (N.T0 : ℝ)

/-- Channel current of an NMOS-normalised device from terminal `d` to terminal `s`. The terminal
at the lower voltage acts as the source: if `vs ≤ vd` it is `Level1T` at
`(vgs, vds, vsb) = (vg − vs, vd − vs, vs − vb)`, otherwise drain and source swap roles and the
current is negated. -/
noncomputable def chanCur (P : Level1T.Params) (T vd vg vs vb : ℝ) : ℝ :=
  if vs ≤ vd then (Level1T.device P T).id (vg - vs, vd - vs, vs - vb)
  else -(Level1T.device P T).id (vg - vd, vs - vd, vd - vb)

/-- Current flowing from the drain node into the device's drain terminal. A PMOS is evaluated
on negated voltages and its current negated. -/
noncomputable def mosDrainCur (P : Level1T.Params) (pol : Pol) (T vd vg vs vb : ℝ) : ℝ :=
  sgn pol * chanCur P T (sgn pol * vd) (sgn pol * vg) (sgn pol * vs) (sgn pol * vb)

/-- Current leaving free node `i` into element `e`, given all terminal voltages `V`. -/
noncomputable def elemOut (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) (i : Fin n) :
    Elem n r nx → ℝ
  | .mos _ _ pol d g s b wl l =>
      let I := mosDrainCur (devParams N p pol wl l) pol p.T (V d) (V g) (V s) (V b)
      (if d = .free i then I else 0) - (if s = .free i then I else 0)
  | .res _ a b g =>
      (if a = .free i then (g : ℝ) * (V a - V b) else 0) +
      (if b = .free i then (g : ℝ) * (V b - V a) else 0)
  | .isrc _ a b val =>
      (if a = .free i then srcVal p val else 0) - (if b = .free i then srcVal p val else 0)
  | .cap .. => 0

/-- The KCL residual: the sum of currents leaving each free node. -/
noncomputable def residual (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (N.elems.map (fun e => elemOut N p (volt N p v) i e)).sum

/-- `v` (the voltages of the `n` free nodes, V) is a DC solution of netlist `N` at parameters
`p`: at every free node the currents (µA) leaving the node into the elements sum to zero.

What is modelled:
* Ground is 0 V. Each rail (`N.rails`) is held by an ideal voltage source to ground at its value
  (`Netlist.railVal`: a rational constant or an external parameter `p.ext k`); KCL is not
  imposed at ground or at rails (the ideal source supplies any current). Floating voltage
  sources cannot be written: `NetCheck.Elem` has no voltage-source constructor. If `N.rails`
  is shorter than `r`, a rail past its end reads as the constant 0 V (`Netlist.railVal`'s
  default); the checker rejects such a netlist.
* Ideal current sources (SPICE direction: `val` flows from `a` through the source to `b`, so it
  leaves `a` and enters `b`), linear resistors (conductance `g` µS). Capacitors are open
  circuits.
* Every MOS uses `Level1T.device` with its polarity's process values from `p`
  (`k0 = mucox·wl`, `lam = lambda0/l` with `kappa` from `N.tech` and `lambda0` from `N.tech`:
  per polarity either a rational constant or one of the external parameters `p.ext k`, so a
  ranged `lambda0` is varied by `p` like a ranged source; threshold
  `vt0 − kappa·(T − T0) + eta·vsb`, gain factor `k0·(T/T0)^(−3/2)`, `T0 = N.T0`), with the bulk
  as a real terminal (`vsb = vs − vb`, sign-normalised for PMOS by negating all four terminal
  voltages). Gate and bulk draw no current. The card's model tag (`ModelId`) is not read: this
  is Level1T's law whatever the tag. The reference checker accepts any tag; the certificate
  audit pins `.level1t` on every card of a reference module.
* Source/drain orientation: the device is symmetric. If the labelled source is above the
  labelled drain (NMOS; below for PMOS) the two swap roles (`chanCur`). `Level1T.device` alone
  is not symmetric: for `vds < 0` and `vgs − vt > 0` it evaluates its triode polynomial
  `kT·(d·vds − vds²/2)·(1 + lam·vds)` (a negative current that does not match the swapped
  device, and whose `1 + lam·vds` factor turns negative below `−1/lam`), and for `vgs − vt ≤ 0`
  it returns 0 even when the gate-to-drain voltage would turn the reversed device on. The swap
  is here so that this definition is right for every `v`; at the solutions the theorems talk
  about every device has `vds > 0` (checked), where both readings agree. In the swapped
  orientation the bulk bias is taken from the labelled drain (`vsb = vd − vb`), which is then
  the source.
* Assumed, not stated in this definition: every MOS has `l > 0` and `wl > 0`, and `N.T0 > 0`.
  Lean's `x / 0 = 0` would otherwise apply silently (`lam = lambda0 / l`, and `T / T0` inside
  `theta`); the checker rejects a netlist that violates them.
* Names (`nodeNames`, rail and element names) play no role here; `Spec.triodeByDesign` refers
  to MOS names in `MeetsSpec`.

What is not modelled: subthreshold conduction (cutoff current is exactly 0), junction diodes
and leakage (a forward-biased bulk only shifts the threshold linearly, `eta·vsb`, even for
`vsb < 0`), gate current, velocity saturation and mobility degradation, mismatch,
self-heating, any physical limit on `vds`. -/
def IsDCSolution (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (N.elems.map (fun e => elemOut N p (volt N p v) i e)).sum = 0

theorem isDCSolution_iff (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) :
    IsDCSolution N p v ↔ residual N p v = 0 := by
  constructor
  · intro h; funext i; exact h i
  · intro h i; exact congrFun h i

/-- Sign-normalised bias of a MOS in its labelled orientation (no swap). -/
def orientedBias (pol : Pol) (vd vg vs vb : ℝ) : Env.Bias :=
  (sgn pol * vg - sgn pol * vs, sgn pol * vd - sgn pol * vs, sgn pol * vs - sgn pol * vb)

/-! ## Specs -/

/-- Headroom and overdrive spec of one element (`True` for non-MOS and for a MOS whose name is
in `Sp.triodeByDesign`): overdrive `vdsat = vgs − vt ≥ dMin` (Level1T's `vdsat`; over another
model `MeetsHeadroomM` bounds that model's `vdsat`) and `vdsat + margin ≤ vds`, in
the labelled orientation. Triode-by-design matches by name; MOS names are unique by
construction (the checker rejects duplicate MOS names), so a name exempts exactly one device. -/
def MeetsHeadroom (N : Netlist n r nx) (Sp : Spec n) (p : Params nx) (V : Node n r → ℝ) :
    Elem n r nx → Prop
  | .mos name _ pol d g s b wl l =>
      name ∈ Sp.triodeByDesign ∨
        (let P := devParams N p pol wl l
         let β := orientedBias pol (V d) (V g) (V s) (V b)
         ((Sp.dMin : ℚ) : ℝ) ≤ (Level1T.device P p.T).vdsat β ∧
           (Level1T.device P p.T).vdsat β + ((Sp.margin : ℚ) : ℝ) ≤ β.vds)
  | _ => True

/-- The specs: free node `i` lies in its window `[Sp.lo i, Sp.hi i]`, and every element meets
`MeetsHeadroom`. If `Sp.windows` is shorter than `n`, a missing window reads as `[0, 0]` (and a
missing radius `Sp.rad i` as 0); the checker rejects such a spec. The isolation clause of the
final theorems uses `Sp.rad`; `LeafSem` requires `0 ≤ Sp.rad i`, so it is never vacuous by a
negative radius. -/
def MeetsSpec (N : Netlist n r nx) (Sp : Spec n) (p : Params nx) (v : Fin n → ℝ) : Prop :=
  (∀ i, ((Sp.lo i : ℚ) : ℝ) ≤ v i ∧ v i ≤ ((Sp.hi i : ℚ) : ℝ)) ∧
    ∀ e ∈ N.elems, MeetsHeadroom N Sp p (volt N p v) e

end Net
