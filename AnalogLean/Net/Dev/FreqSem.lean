import AnalogLean.Net.Dev.GainSem
import AnalogLean.Net.Freq

/-!
# Frequency semantics over a device model, stage S1 (trusted definition, generic)

`LoopGainAtM Md` and `MeetsUGFM Md` are `LoopGainAt` and `MeetsUGF` (whose docstrings state
what they mean) with the broken residual `residualBrkM Md` of the device model `Md`. The
capacitance matrix is `capM N` (capacitor elements and overlaps, no device model). At the
reference model they are the originals (`*_level1t`, `Iff.rfl`). Model-specific claims in the
originals' docstrings (the Level1T formulas and derivatives; the correspondence with SPICE
`.ac`, which states the intended meaning and is not a theorem) hold for `Md` only as far as
its own docstring and contract give them.
-/

namespace Net

open NetCheck Complex Matrix

variable {n r nx : ℕ}

/-- `LoopGainAt` under the model `Md`. -/
def LoopGainAtM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (dev : String) (ω : ℝ) (T : ℂ) : Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (x : Fin n → ℂ),
      HasFDerivAt (residualBrkM Md N p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrkM Md N p dev vt v) b (v g) ∧
      IsUnit (acM (clmMat J') (capM N) ω) ∧
      acM (clmMat J') (capM N) ω *ᵥ x = (fun i => -(b i : ℂ)) ∧ T = -x g

/-- `MeetsUGF` under the model `Md`. -/
def MeetsUGFM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (dev : String) (f : ℝ) : Prop :=
  0 < f ∧ ∀ ω : ℝ, 0 ≤ ω → ω ≤ 2 * Real.pi * f → ∃ T, LoopGainAtM Md N p v dev ω T ∧ 1 ≤ ‖T‖

theorem loopGainAtM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (ω : ℝ) (T : ℂ) : LoopGainAtM level1tModel N p v dev ω T ↔ LoopGainAt N p v dev ω T :=
  Iff.rfl

theorem meetsUGFM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (f : ℝ) : MeetsUGFM level1tModel N p v dev f ↔ MeetsUGF N p v dev f := Iff.rfl

end Net
