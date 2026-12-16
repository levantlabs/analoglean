import AnalogLean.Net.Dev.GainSem
import AnalogLean.Net.Forced

/-!
# Output-forced gain over a device model (trusted definition, generic)

`MeetsForcedM Md` is `MeetsForced` (whose docstring states what it means) with
`IsDCSolutionM Md`, `MeetsSpecM Md` and `MeetsGainM Md` in place of the reference-model
definitions. At the reference model it is the original (`meetsForcedM_level1t`, `Iff.rfl`).
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- `MeetsForced` under the model `Md`. -/
def MeetsForcedM (Md : DevModel) (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) : Prop :=
  ∃ (hk : S.free < nx) (hj : S.ref < nx), S.free ≠ S.ref ∧ G.kind = .transfer S.free S.node ∧
    S.lo ≤ S.hi ∧ (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∀ Vo : ℝ, ((S.lo : ℚ) : ℝ) ≤ Vo → Vo ≤ ((S.hi : ℚ) : ℝ) →
      ∃ u : ℝ, |u - p.ext ⟨S.ref, hj⟩| ≤ ((S.offsetMax : ℚ) : ℝ) ∧
        ∃ v : Fin n → ℝ, v S.node = Vo ∧
          IsDCSolutionM Md N (p.setExt ⟨S.free, hk⟩ u) v ∧
          MeetsSpecM Md N Sp (p.setExt ⟨S.free, hk⟩ u) v ∧
          MeetsGainM Md N G (p.setExt ⟨S.free, hk⟩ u) v ∧
          ∀ (u' : ℝ) (v' : Fin n → ℝ), v' S.node = Vo →
            IsDCSolutionM Md N (p.setExt ⟨S.free, hk⟩ u') v' →
            |u' - u| ≤ ((Sp.rad S.node : ℚ) : ℝ) →
            (∀ i, i ≠ S.node → |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) →
            u' = u ∧ v' = v

theorem meetsForcedM_level1t (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) :
    MeetsForcedM level1tModel N R Sp G S ↔ MeetsForced N R Sp G S := Iff.rfl

end Net
