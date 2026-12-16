import AnalogLean.Net.Sound.Gain
import AnalogLean.Net.ForcedLeaf

/-!
# The final theorems are not vacuous

Every passing cover check runs `rangesOk` on the ranges (one interval per external parameter,
every interval `lo ≤ hi`), and `rangesOk` gives a parameter point of the ranges
(`Net.exists_in_of_rangesOk`). So a passing check proves `∃ p, p.In R`: the `∀ p, p.In R → …`
of the final theorems is never over an empty set. The `_nonvacuous` restatements carry both.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ}

theorem checkCover_nonempty {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {t : Tree}
    (h : checkCover N R Sp t = true) : ∃ p : Params nx, p.In R := by
  simp only [checkCover, Bool.and_eq_true] at h
  exact exists_in_of_rangesOk h.1.2

theorem checkCert_nonempty {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {s : String}
    (h : checkCert N R Sp s = true) : ∃ p : Params nx, p.In R := by
  unfold checkCert at h
  split at h
  · exact checkCover_nonempty h
  · exact absurd h (by simp)

theorem checkCoverGain_nonempty {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n}
    {G : GainSpec n} {t : GTree} (h : checkCoverGain N R Sp G t = true) :
    ∃ p : Params nx, p.In R := by
  simp only [checkCoverGain, Bool.and_eq_true] at h
  exact exists_in_of_rangesOk h.1.2

theorem checkGCert_nonempty {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n}
    {G : GainSpec n} {s : String} (h : checkGCert N R Sp G s = true) :
    ∃ p : Params nx, p.In R := by
  unfold checkGCert at h
  split at h
  · exact checkCoverGain_nonempty h
  · exact absurd h (by simp)

/-- `checkCert_sound` with non-emptiness of the ranges in the conclusion. -/
theorem checkCert_sound_nonvacuous (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (s : String) (h : checkCert N R Sp s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  ⟨checkCert_nonempty h, checkCert_sound N R Sp s h⟩

/-- `checkGCert_sound` with non-emptiness of the ranges in the conclusion. -/
theorem checkGCert_sound_nonvacuous (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (s : String) (h : checkGCert N R Sp G s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v :=
  ⟨checkGCert_nonempty h, checkGCert_sound N R Sp G s h⟩

end NetSound
