import AnalogLean.Net.Dev.FitPVTEmbed
import AnalogLeanCerts.Ota5UnityFitGainTt27

/-!
# The fitted gain theorem is an instance of the PVT-box gain template

`Net.gain_embed` applied to `Ota5UnityFitGainTt27.gain`: its netlist has no model lists and
every card name of its table is a MOS element's, so the fitted statement gives the
PVT-box statement over the converted table `Net.toCT fits`. The module is unchanged. Rests on that
module's `gchecked` (`native_decide`), so it is not in the axiom audit's list of results on the
three standard axioms.
-/

open Ota5UnityFitGainTt27 in
theorem ota5UnityFitGainTt27_pvt :
    (∃ p : Net.Params 3, p.In ranges) ∧
    (∃ D : Net.DevFamP, Net.FitsAllFP ranges netlist (Net.toCT fits) D) ∧
    ∀ D : Net.DevFamP, Net.FitsAllFP ranges netlist (Net.toCT fits) D → ∀ p : Net.Params 3,
      p.In ranges → ∃ v : Fin 4 → ℝ,
        Net.IsDCSolutionFP netlist D p v ∧ Net.MeetsWindowsFC netlist spec (Net.toCT fits) p v ∧
        (∀ v' : Fin 4 → ℝ, Net.IsDCSolutionFP netlist D p v' →
          (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧
        Net.MeetsGainFP netlist gainSpec D p v :=
  Net.gain_embed ranges netlist spec gainSpec fits ⟨rfl, rfl⟩ (by decide) gain
