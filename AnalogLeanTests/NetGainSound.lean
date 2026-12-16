import AnalogLean.Net.Sound.Gain

/-!
The final theorems of the gain checker (`AnalogLean/Net/Sound/Gain.lean`) restated in full:
the conclusion mentions no certificate data, and the only hypothesis is the check.
-/

namespace NetGainSoundTest

open NetCheck Net

/-- From a gain tree: `checkCoverGain N R Sp G t = true`. -/
example {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (t : GTree) (h : checkCoverGain N R Sp G t = true) :
    ∀ p : Params nx, p.In R → ∃ v : Fin n → ℝ, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v :=
  NetSound.checkCoverGain_sound N R Sp G t h

/-- From a gain certificate text (NC2, spec §8.4): `checkGCert N R Sp G s = true`. -/
example {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (s : String) (h : checkGCert N R Sp G s = true) :
    ∀ p : Params nx, p.In R → ∃ v : Fin n → ℝ, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v) ∧
      MeetsGain N G p v :=
  NetSound.checkGCert_sound N R Sp G s h

/-- The leaf: the DC structure stage and the gain stage give the gain contract. -/
example {n r nx : ℕ} {N : Netlist n r nx} {G : GainSpec n} {B : NetCheck.Box} {L : LeafData}
    {gd : GainData} {Sp : Spec n} (h : checkGLeaf N B L Sp G gd = true) :
    LeafSem N Sp (NetSound.ibox (7 + nx) B).toBox (NetSound.leafCert N B L) ∧
      GainLeafSem N G (NetSound.ibox (7 + nx) B).toBox (NetSound.leafCert N B L)
        (GainCert.ofData gd) :=
  NetSound.checkGLeaf_sound h

end NetGainSoundTest
