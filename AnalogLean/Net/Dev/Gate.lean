import AnalogLean.Net.Dev.Leaf
import AnalogLean.Net.Dev.GainSound
import NetCheck.Dev.BridgeGain
import AnalogLean.Net.Dev.ForcedSound
import NetCheck.Dev.BridgeForced
import AnalogLean.Net.Dev.FreqSound
import NetCheck.Dev.BridgeFreq
import AnalogLean.Net.Dev.Level1T
import NetCheck.Dev.Bridge

/-!
# Gate: the reference statement from the generic one

`checkCert_sound_level1tM` re-derives `NetSound.checkCert_sound`'s statement, verbatim, from the
generic `checkCert_soundM` at `level1tContract`, the checker bridge `checkCert_level1t` and the
semantics bridges `isDCSolutionM_level1t`, `meetsSpecM_level1t`. A short proof here means the
generic statement has not drifted from the reference one.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ}

theorem checkCert_sound_level1tM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (s : String)
    (h : NetCheck.checkCert N R Sp s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  checkCert_soundM level1tContract N R Sp s
    ((NetCheck.Dev.checkCert_level1t N R Sp s).trans h)

theorem checkCert_sound_nonvacuous_level1tM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (s : String) (h : NetCheck.checkCert N R Sp s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      ∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  checkCert_soundM_nonvacuous level1tContract N R Sp s
    ((NetCheck.Dev.checkCert_level1t N R Sp s).trans h)

theorem checkGCert_sound_level1tM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (s : String) (h : NetCheck.checkGCert N R Sp G s = true) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v :=
  checkGCert_soundM level1tContract N R Sp G s
    ((NetCheck.Dev.checkGCert_level1t N R Sp G s).trans h)

theorem checkGCert_sound_nonvacuous_level1tM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (s : String) (h : NetCheck.checkGCert N R Sp G s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v :=
  checkGCert_soundM_nonvacuous level1tContract N R Sp G s
    ((NetCheck.Dev.checkGCert_level1t N R Sp G s).trans h)

theorem checkFCert_sound_level1tM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (s : String) (h : NetCheck.checkFCert N R Sp G S s = true) :
    MeetsForced N R Sp G S :=
  checkFCert_soundM level1tContract N R Sp G S s
    ((NetCheck.Dev.checkFCert_level1t N R Sp G S s).trans h)

theorem checkUCert_sound_level1tM (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (U : UgfSpec) (dev : String) (hk : G.kind = .loop dev) (s : String)
    (h : NetCheck.checkUCert N R Sp G U s = true) :
    (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v ∧ MeetsUGF N p v dev (U.f : ℝ) :=
  checkUCert_soundM level1tContract N R Sp G U dev hk s
    ((NetCheck.Dev.checkUCert_level1t N R Sp G U s).trans h)

end NetSound
