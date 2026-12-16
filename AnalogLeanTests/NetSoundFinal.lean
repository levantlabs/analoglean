import AnalogLean.Net.Sound.Leaf

/-!
Tests of the checker's soundness (`AnalogLean/Net/Sound/{Cover,Matrix,Leaf}.lean`): the
statement of the cover theorem restated with its type written out (a change of the statement
breaks this file), and the theorem applied to a two-element netlist (a resistor from a rail to
the one free node, a diode-connected NMOS from that node to ground). The checker is not
run here: the certificate `t` is a variable.
-/

namespace NetSoundFinalTest

open NetCheck

/-- One free node `X`, one rail `vdd` (external parameter 0). -/
def tnet : Netlist 1 1 1 where
  nodeNames := ["X"]
  rails := [⟨"vdd", "V1", .ext 0⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.free 0) .gnd .gnd 10 1,
      .res "R1" (.rail 0) (.free 0) 10 ]

/-- The final theorem, its type in full (shared reference): the only hypothesis is the
checker's verdict on the certificate tree `t`. -/
example : ∀ {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (t : Tree),
    checkCover N R Sp t = true →
    ∀ p : Net.Params nx, p.In R → ∃ v, Net.IsDCSolution N p v ∧ Net.MeetsSpec N Sp p v ∧
      ∀ v', Net.IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  NetSound.checkCover_sound

/-- The leaf theorem, its type in full. -/
example : ∀ {n r nx : ℕ} {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n},
    checkLeaf N B L Sp = true →
    Net.LeafSem N Sp (NetSound.ibox (7 + nx) B).toBox (NetSound.leafCert N B L) :=
  NetSound.checkLeaf_sound

/-- Applied to the two-element netlist: a passing cover check alone gives the theorem. -/
example (R : Ranges 1) (Sp : Spec 1) (t : Tree) (h : checkCover tnet R Sp t = true) :
    ∀ p : Net.Params 1, p.In R → ∃ v, Net.IsDCSolution tnet p v ∧ Net.MeetsSpec tnet Sp p v ∧
      ∀ v', Net.IsDCSolution tnet p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  NetSound.checkCover_sound tnet R Sp t h

/-- From a certificate text (as the generated modules use it), its type in full. -/
example : ∀ {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (s : String),
    checkCert N R Sp s = true →
    ∀ p : Net.Params nx, p.In R → ∃ v, Net.IsDCSolution N p v ∧ Net.MeetsSpec N Sp p v ∧
      ∀ v', Net.IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  NetSound.checkCert_sound

/-- Sharding: a split passes iff its split is valid and both children pass. -/
example (Sp : Spec 1) (k d : ℕ) (c : ℤ) (lo hi : Tree) (B : NetCheck.Box) :
    checkTree tnet Sp (k + 1) (.split d c lo hi) B = true ↔
      splitOk B d c = true ∧ checkTree tnet Sp k lo (lowerBox B d c) = true ∧
        checkTree tnet Sp k hi (upperBox B d c) = true :=
  NetSound.checkTree_split_iff tnet Sp k d c lo hi B

/-- The cover theorem relative to the circuit-form enclosures, its type in full. -/
example : ∀ {n r nx : ℕ} {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {t : Tree},
    (∀ B L, NetSound.LeafOK N B L → NetSound.LeafPasses N B L) →
    checkCover N R Sp t = true →
    ∀ p : Net.Params nx, p.In R → ∃ v, Net.IsDCSolution N p v ∧ Net.MeetsSpec N Sp p v ∧
      ∀ v', Net.IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  NetSound.checkCover_sound_of_passes

/-- The leaf theorem relative to the circuit-form enclosures, its type in full. -/
example : ∀ {n r nx : ℕ} {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {Sp : Spec n},
    (NetSound.LeafOK N B L → NetSound.LeafPasses N B L) → checkLeaf N B L Sp = true →
    Net.LeafSem N Sp (NetSound.ibox (7 + nx) B).toBox (NetSound.leafCert N B L) :=
  NetSound.checkLeaf_sound_of

/-- Applied to the two-element netlist: a passing cover gives, at every parameter point in the
ranges, a DC solution meeting the spec, isolated within the spec's radius. -/
example (R : Ranges 1) (Sp : Spec 1) (t : Tree)
    (hpass : ∀ B L, NetSound.LeafOK tnet B L → NetSound.LeafPasses tnet B L)
    (h : checkCover tnet R Sp t = true) (p : Net.Params 1) (hp : p.In R) :
    ∃ v, Net.IsDCSolution tnet p v ∧ Net.MeetsSpec tnet Sp p v :=
  let ⟨v, h1, h2, _⟩ := NetSound.checkCover_sound_of_passes hpass h p hp
  ⟨v, h1, h2⟩

/-- The cover part alone: every passing cover reduces to its leaves' contracts. -/
example (R : Ranges 1) (Sp : Spec 1) (t : Tree)
    (hleaf : ∀ B L, checkLeaf tnet B L Sp = true →
      Net.LeafSem tnet Sp (NetSound.ibox (7 + 1) B).toBox (NetSound.leafCert tnet B L))
    (h : checkCover tnet R Sp t = true) (p : Net.Params 1) (hp : p.In R) :
    ∃ v, Net.IsDCSolution tnet p v ∧ Net.MeetsSpec tnet Sp p v ∧
      ∀ v', Net.IsDCSolution tnet p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  NetSound.checkCover_sound_of hleaf h p hp

/-- The root box of the ranges contains the ranges. -/
example (R : Ranges 1) (h : rangesOk R = true) (p : Net.Params 1) (hp : p.In R) :
    (NetSound.ibox (7 + 1) (rootBox R)).toBox.Mem p.toVec :=
  NetSound.rootBox_mem h p hp

end NetSoundFinalTest
