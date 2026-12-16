import AnalogLean.Net.Dev.Semantics
import AnalogLean.Net.States

/-!
# "Every MOS off" over a device model (trusted definition, generic)

`Net.OffAtM Md N p ε v`: at node voltages `v` every MOS of `N` carries at most `ε` µA in
magnitude, each MOS's current being the model's (`mosDrainCurM Md` with the record `devP Md`, as
in `IsDCSolutionM`). It is `Net.OffAt` with `Md` in place of `Level1T`: at the reference model
the two are the same proposition (`offAtM_level1t`, `Iff.rfl`).

The dead-state theorem over a model states `IsDCSolutionM Md N p v ∧ OffAtM Md N p 0 v`: a DC
solution in which every MOS current is exactly zero. What "off" means physically is the model's
(`Md.cur`); nothing here names a threshold. `OffAtM … 0` is reachable only for a model with an
exact-zero cutoff (`Level1T`, `Level1Lin`); a model with subthreshold conduction never has an
exactly-off MOS, and its dead-state statement needs `ε > 0`.
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- Drain current of element `e` under model `Md` (0 for an element that is not a MOS). -/
noncomputable def mosCurM (Md : DevModel) (N : Netlist n r nx) (p : Params nx)
    (V : Node n r → ℝ) : Elem n r nx → ℝ
  | .mos _ _ pol d g s b wl l => mosDrainCurM Md (devP Md N p pol wl l) pol p.T (V d) (V g) (V s) (V b)
  | _ => 0

/-- At node voltages `v` every MOS of `N` carries at most `ε` µA in magnitude under model `Md`. -/
def OffAtM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (ε : ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ e ∈ N.elems, |mosCurM Md N p (volt N p v) e| ≤ ε

theorem offAtM_level1t (N : Netlist n r nx) (p : Params nx) (ε : ℝ) (v : Fin n → ℝ) :
    OffAtM level1tModel N p ε v ↔ OffAt N p ε v := Iff.rfl

end Net
