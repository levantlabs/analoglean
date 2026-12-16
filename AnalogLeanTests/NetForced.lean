import AnalogLean.Net.Forced
import AnalogLean.Net.ForcedLeaf
import AnalogLean.Net.Sound
import AnalogLeanTests.NetGain

/-!
Tests of the output-forced statement (`AnalogLean/Net/Forced.lean`, gain form 3) on a
one-transistor common-source stage with a resistor load and a separate reference source:

* `MeetsForced` unfolds, at every `p` and `Vo`, to the gate voltage `u` that puts the drain at
  exactly `Vo` (the node equation of `OUT` with `v OUT = Vo`), within the offset bound of the
  reference source;
* the gain clause at that point is the common-source gain `−gm/(gds + G)` from the solved gate
  source, so a non-inverting spec needs a negative `min` and an inverting one bounds
  `gm/(gds + G)`;
* bad specs (`free = ref`, out-of-range index, wrong gain kind) are false.
-/

namespace NetForcedTest

open NetCheck Net

/-- One free node `OUT`; rails `vdd` (external parameter 0), `in` (1, the solved input) and
`ref` (2, the reference input; connected to nothing). `M1`: drain `OUT`, gate `in`, source and
bulk at ground, `W/L = 10`, `L = 1`; `R1` (10 µS) from `vdd` to `OUT`. -/
def cs3 : Netlist 1 3 3 where
  nodeNames := ["OUT"]
  rails := [⟨"vdd", "V1", .ext 0⟩, ⟨"in", "V2", .ext 1⟩, ⟨"ref", "V3", .ext 2⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.rail 1) .gnd .gnd 10 1,
      .res "R1" (.rail 0) (.free 0) 10 ]

theorem cs3_residual (p : Params 3) (v : Fin 1 → ℝ) :
    Net.residual cs3 p v = fun _ =>
      mosDrainCur (devParams cs3 p .n 10 1) .n p.T (v 0) (p.ext 1) 0 0 +
        10 * (v 0 - p.ext 0) := by
  funext i; fin_cases i
  simp [Net.residual, cs3, elemOut, volt, srcVal, Netlist.railVal]

/-- The solve spec: input 1 solved against reference 2, output `OUT` on `[lo, hi]`. -/
def S (lo hi Y : ℚ) : SolveSpec 1 := ⟨1, 2, 0, lo, hi, Y⟩

/-- **Pin (`v o = Vo`, the gate equation).** At the forced point the operating point is the
constant `Vo` at `OUT`, and the solved gate voltage `u` satisfies the node equation of `OUT`
with the drain at `Vo`: `I_D(Vo, u) + G·(Vo − V_dd) = 0`, within `Y` of the reference. -/
theorem cs3_forced_gate (R : Ranges 3) (Sp : Spec 1) (G : GainSpec 1) (lo hi Y : ℚ)
    (h : MeetsForced cs3 R Sp G (S lo hi Y)) (p : Params 3) (hp : p.In R) (Vo : ℝ)
    (h1 : (lo : ℝ) ≤ Vo) (h2 : Vo ≤ (hi : ℝ)) :
    ∃ u : ℝ, |u - p.ext 2| ≤ (Y : ℝ) ∧
      mosDrainCur (devParams cs3 p .n 10 1) .n p.T Vo u 0 0 + 10 * (Vo - p.ext 0) = 0 ∧
      IsDCSolution cs3 (p.setExt 1 u) (fun _ => Vo) := by
  obtain ⟨hk, hj, -, -, -, -, hall⟩ := h
  obtain ⟨u, hu, v, hvo, hsol, -, -, -⟩ := hall p hp Vo h1 h2
  change |u - p.ext 2| ≤ (Y : ℝ) at hu
  change IsDCSolution cs3 (p.setExt 1 u) v at hsol
  have hv : v = fun _ => Vo := by funext i; fin_cases i; exact hvo
  subst hv
  refine ⟨u, hu, ?_, hsol⟩
  have := congrFun ((isDCSolution_iff _ _ _).mp hsol) 0
  rw [cs3_residual] at this
  simpa [Params.setExt, devParams, Params.proc, srcVal, Netlist.tech, cs3] using this

/-- The converse direction of the pin: a gate voltage solving the `OUT` equation with the drain
at `Vo` gives a DC solution with `v OUT = Vo`. -/
example (p : Params 3) (Vo u : ℝ)
    (h : mosDrainCur (devParams cs3 p .n 10 1) .n p.T Vo u 0 0 + 10 * (Vo - p.ext 0) = 0) :
    IsDCSolution cs3 (p.setExt 1 u) (fun _ => Vo) := by
  rw [isDCSolution_iff, cs3_residual]
  funext i
  simpa [Params.setExt, devParams, Params.proc, srcVal, Netlist.tech, cs3] using h

/-- **Sign pin (gain at the forced point).** The gain clause is the transfer gain from the
solved input `in` with `ref` and `vdd` held: `−gm/(gds + G)` at the forced point `q`. -/
theorem cs3_transfer (q : Params 3) (v : Fin 1 → ℝ) (gm gds : ℝ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams cs3 q .n 10 1) .n q.T (v 0) vg 0 0)
      gm (q.ext 1))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams cs3 q .n 10 1) .n q.T vd (q.ext 1)
      0 0) gds (v 0))
    (h0 : gds + 10 ≠ 0) :
    TransferGain cs3 q v 1 0 (-gm / (gds + 10)) := by
  refine NetGainTest.transferGain_one_node cs3 q v 1
    (fun vd => mosDrainCur (devParams cs3 q .n 10 1) .n q.T vd (q.ext 1) 0 0 +
      10 * (vd - q.ext 0))
    (fun u => mosDrainCur (devParams cs3 q .n 10 1) .n q.T (v 0) u 0 0 +
      10 * (v 0 - q.ext 0)) (gds + 10) gm (fun v' => cs3_residual q v') (fun u => ?_)
    ?_ ?_ h0
  · rw [cs3_residual]
    simp [Params.setExt, devParams, Params.proc, srcVal, Netlist.tech, cs3]
  · exact hgds.add ((((hasDerivAt_id _).sub_const (q.ext 0)).const_mul 10).congr_deriv
      (by ring))
  · simpa using hgm.add_const (10 * (v 0 - q.ext 0))

/-- Inverting spec at the forced point: met iff `gm/(gds + G) ≥ min`. -/
example (q : Params 3) (v : Fin 1 → ℝ) (gm gds : ℝ) (m : ℚ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams cs3 q .n 10 1) .n q.T (v 0) vg 0 0)
      gm (q.ext 1))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams cs3 q .n 10 1) .n q.T vd (q.ext 1)
      0 0) gds (v 0))
    (h0 : gds + 10 ≠ 0) :
    MeetsGain cs3 ⟨.transfer 1 0, true, m⟩ q v ↔ (m : ℝ) ≤ gm / (gds + 10) := by
  have ht := cs3_transfer q v gm gds hgm hgds h0
  constructor
  · rintro ⟨_, a, ha, hm⟩
    rw [ha.unique ht] at hm
    simpa [Net.gainSign, neg_div] using hm
  · intro hm
    exact ⟨by norm_num, _, ht, by simpa [Net.gainSign, neg_div] using hm⟩

/-- Non-inverting spec at the forced point: met iff `−gm/(gds + G) ≥ min`. -/
example (q : Params 3) (v : Fin 1 → ℝ) (gm gds : ℝ) (m : ℚ)
    (hgm : HasDerivAt (fun vg => mosDrainCur (devParams cs3 q .n 10 1) .n q.T (v 0) vg 0 0)
      gm (q.ext 1))
    (hgds : HasDerivAt (fun vd => mosDrainCur (devParams cs3 q .n 10 1) .n q.T vd (q.ext 1)
      0 0) gds (v 0))
    (h0 : gds + 10 ≠ 0) :
    MeetsGain cs3 ⟨.transfer 1 0, false, m⟩ q v ↔ (m : ℝ) ≤ -gm / (gds + 10) := by
  have ht := cs3_transfer q v gm gds hgm hgds h0
  constructor
  · rintro ⟨_, a, ha, hm⟩
    rw [ha.unique ht] at hm
    simpa [Net.gainSign] using hm
  · intro hm
    exact ⟨by norm_num, _, ht, by simpa [Net.gainSign] using hm⟩

/-- `MeetsForced` names the gain at the forced point: the `MeetsGain` clause of the statement is
at `p.setExt 1 u` and `v` with `v OUT = Vo`, the same `u` as the offset. -/
example (R : Ranges 3) (Sp : Spec 1) (G : GainSpec 1) (lo hi Y : ℚ)
    (h : MeetsForced cs3 R Sp G (S lo hi Y)) (p : Params 3) (hp : p.In R) (Vo : ℝ)
    (h1 : (lo : ℝ) ≤ Vo) (h2 : Vo ≤ (hi : ℝ)) :
    ∃ u, |u - p.ext 2| ≤ (Y : ℝ) ∧ MeetsGain cs3 G (p.setExt 1 u) (fun _ => Vo) := by
  obtain ⟨hk, hj, -, -, -, -, hall⟩ := h
  obtain ⟨u, hu, v, hvo, -, -, hg, -⟩ := hall p hp Vo h1 h2
  change |u - p.ext 2| ≤ (Y : ℝ) at hu
  change MeetsGain cs3 G (p.setExt 1 u) v at hg
  have hv : v = fun _ => Vo := by funext i; fin_cases i; exact hvo
  subst hv
  exact ⟨u, hu, hg⟩

/-! ## Bad specs are false -/

example (R : Ranges 3) (Sp : Spec 1) (G : GainSpec 1) :
    ¬ MeetsForced cs3 R Sp G ⟨1, 1, 0, 0, 1, 1⟩ :=
  not_meetsForced_of_eq _ _ _ _ _ rfl

example (R : Ranges 3) (Sp : Spec 1) (G : GainSpec 1) :
    ¬ MeetsForced cs3 R Sp G ⟨3, 2, 0, 0, 1, 1⟩ :=
  not_meetsForced_of_free _ _ _ _ _ le_rfl

example (R : Ranges 3) (Sp : Spec 1) (G : GainSpec 1) :
    ¬ MeetsForced cs3 R Sp G ⟨1, 5, 0, 0, 1, 1⟩ :=
  not_meetsForced_of_ref _ _ _ _ _ (by norm_num)

/-- The gain must be `transfer free node`: a gain from the reference input does not count. -/
example (R : Ranges 3) (Sp : Spec 1) (m : ℚ) :
    ¬ MeetsForced cs3 R Sp ⟨.transfer 2 0, false, m⟩ ⟨1, 2, 0, 0, 1, 1⟩ :=
  not_meetsForced_of_kind _ _ _ _ _ (by simp)

/-! ## Non-vacuity: empty swing and empty ranges are false -/

example (R : Ranges 3) (Sp : Spec 1) (G : GainSpec 1) :
    ¬ MeetsForced cs3 R Sp G ⟨1, 2, 0, 1, 0, 1⟩ :=
  not_meetsForced_of_swing _ _ _ _ _ (by norm_num)

/-- An empty temperature range (`lo = 1 > hi = 0`): no parameter point, so `MeetsForced` is
false (not vacuously true). -/
example (Sp : Spec 1) (G : GainSpec 1) (I : Interval) :
    ¬ MeetsForced cs3 ⟨⟨I, I, I⟩, ⟨I, I, I⟩, ⟨1, 0⟩, [I, I, I]⟩ Sp G ⟨1, 2, 0, 0, 1, 1⟩ := by
  refine not_meetsForced_of_empty _ _ _ _ _ ?_
  rintro ⟨p, hp⟩
  obtain ⟨h1, h2⟩ := hp.2.2.2.2.2.2.1
  norm_num at h1 h2
  linarith

/-- Empty range of the solved source (overwritten in the conclusion, still required
non-empty). -/
example (Sp : Spec 1) (G : GainSpec 1) (I : Interval) :
    ¬ MeetsForced cs3 ⟨⟨I, I, I⟩, ⟨I, I, I⟩, I, [I, ⟨1, 0⟩, I]⟩ Sp G ⟨1, 2, 0, 0, 1, 1⟩ := by
  refine not_meetsForced_of_empty _ _ _ _ _ ?_
  rintro ⟨p, hp⟩
  obtain ⟨h1, h2⟩ := hp.2.2.2.2.2.2.2 1
  simp [extRange] at h1 h2
  linarith

/-- `rangesOk` gives a point of the ranges. -/
example (I : Interval) (hI : I.lo ≤ I.hi) :
    ∃ p : Params 3, p.In ⟨⟨I, I, I⟩, ⟨I, I, I⟩, I, [I, I, I]⟩ := by
  refine exists_in_of_rangesOk ?_
  have : intervalOk I = true := by
    simp only [intervalOk, decide_eq_true_eq]
    exact (Rat.le_iff _ _).mp hI
  simp [rangesOk, Ranges.params, this]

/-! ## Composition: the gain at the solved input with the drain at `Vo` -/

/-- From `MeetsForced` with the non-inverting spec `transfer in OUT ≥ m`: at every `p` and `Vo`
there is a gate voltage `u` within `Y` of the reference that puts the drain at `Vo`
(`I_D(Vo, u) + G·(Vo − V_dd) = 0`), and at that same `u` the common-source gain
`−gm/(gds + G)` (partials of the trusted current at `(Vo, u)`) is at least `m`. -/
example (R : Ranges 3) (Sp : Spec 1) (m lo hi Y : ℚ)
    (h : MeetsForced cs3 R Sp ⟨.transfer 1 0, false, m⟩ (S lo hi Y)) (p : Params 3)
    (hp : p.In R) (Vo : ℝ) (h1 : (lo : ℝ) ≤ Vo) (h2 : Vo ≤ (hi : ℝ)) :
    ∃ u : ℝ, |u - p.ext 2| ≤ (Y : ℝ) ∧
      mosDrainCur (devParams cs3 p .n 10 1) .n p.T Vo u 0 0 + 10 * (Vo - p.ext 0) = 0 ∧
      ∀ gm gds : ℝ,
        HasDerivAt (fun vg => mosDrainCur (devParams cs3 (p.setExt 1 u) .n 10 1) .n p.T Vo vg
          0 0) gm u →
        HasDerivAt (fun vd => mosDrainCur (devParams cs3 (p.setExt 1 u) .n 10 1) .n p.T vd u
          0 0) gds Vo →
        gds + 10 ≠ 0 → (m : ℝ) ≤ -gm / (gds + 10) := by
  obtain ⟨hk, hj, -, -, -, -, hall⟩ := h
  obtain ⟨u, hu, v, hvo, hsol, -, hg, -⟩ := hall p hp Vo h1 h2
  change |u - p.ext 2| ≤ (Y : ℝ) at hu
  change IsDCSolution cs3 (p.setExt 1 u) v at hsol
  change MeetsGain cs3 ⟨.transfer 1 0, false, m⟩ (p.setExt 1 u) v at hg
  have hv : v = fun _ => Vo := by funext i; fin_cases i; exact hvo
  subst hv
  refine ⟨u, hu, ?_, fun gm gds hgm hgds h0 => ?_⟩
  · have := congrFun ((isDCSolution_iff _ _ _).mp hsol) 0
    rw [cs3_residual] at this
    simpa [Params.setExt, devParams, Params.proc, srcVal, Netlist.tech, cs3] using this
  · have ht := cs3_transfer (p.setExt 1 u) (fun _ => Vo) gm gds (by simpa using hgm)
      (by simpa using hgds) h0
    obtain ⟨_, a, ha, hm⟩ := hg
    rw [ha.unique ht] at hm
    simpa [Net.gainSign] using hm

/-! ## The cover theorem, restated -/

/-- `Net.forced_gain_of_check` for any netlist, ranges, DC spec, gain spec and solve spec: a
well-formed spec, a leaf check whose `true` gives the form-3 leaf contract, a root box holding
`p.setExt free Vo` for every `p` in the ranges and `Vo` in the swing, and a passing cover give
`MeetsForced` (no certificate data in the conclusion). -/
example {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (hk : S.free < nx) (hj : S.ref < nx) (hne : S.free ≠ S.ref)
    (hG : G.kind = .transfer S.free S.node) (hsw : S.lo ≤ S.hi)
    (hne_R : ∃ p : Params nx, p.In R)
    (check : IBox (7 + nx) → LeafData → GainData → Bool)
    (check_sound : ∀ B d g, check B d g = true → ∃ (L : LeafCert n nx) (Gc : GainCert n),
      ForcedLeafSem N Sp G ⟨S.free, hk⟩ ⟨S.ref, hj⟩ S.node ((S.offsetMax : ℚ) : ℝ) B.toBox L Gc)
    (B0 : IBox (7 + nx))
    (hroot : ∀ p : Params nx, p.In R → ∀ Vo : ℝ, ((S.lo : ℚ) : ℝ) ≤ Vo → Vo ≤ ((S.hi : ℚ) : ℝ) →
      B0.toBox.Mem (p.setExt ⟨S.free, hk⟩ Vo).toVec)
    (cov : GTree) (hcov : GTree.AllLeaves (fun B d g => check B d g = true) cov B0) :
    MeetsForced N R Sp G S :=
  forced_gain_of_check N R Sp G S hk hj hne hG hsw hne_R check check_sound B0 hroot cov hcov

/-! ## The forced checker's soundness, restated -/

/-- `NetSound.checkFCert_sound`: a passing forced certificate check gives `MeetsForced`, with no
other hypothesis. -/
example {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (s : String) (h : checkFCert N R Sp G S s = true) :
    MeetsForced N R Sp G S :=
  NetSound.checkFCert_sound N R Sp G S s h

/-- On a tree (`checkCoverForced`). -/
example {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (t : GTree) (h : checkCoverForced N R Sp G S t = true) :
    MeetsForced N R Sp G S :=
  NetSound.checkCoverForced_sound N R Sp G S t h

/-- The conclusion is not vacuous: a passing check proves the ranges non-empty and the swing
`lo ≤ hi` (both are inside `MeetsForced`). -/
example {n r nx : ℕ} (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) (s : String) (h : checkFCert N R Sp G S s = true) :
    (∃ p : Params nx, p.In R) ∧ S.lo ≤ S.hi := by
  obtain ⟨-, -, -, -, hsw, hR, -⟩ := NetSound.checkFCert_sound N R Sp G S s h
  exact ⟨hR, hsw⟩

/-- A spec with `free = ref` fails every forced certificate text, through soundness and
`not_meetsForced_of_eq` (a check that accepted it would prove a false statement). -/
example (R : Ranges 3) (Sp : Spec 1) (G : GainSpec 1) (s : String) :
    checkFCert cs3 R Sp G ⟨1, 1, 0, 0, 1, 1⟩ s = false := by
  cases h : checkFCert cs3 R Sp G ⟨1, 1, 0, 0, 1, 1⟩ s
  · rfl
  · exact absurd (NetSound.checkFCert_sound _ _ _ _ _ s h)
      (not_meetsForced_of_eq _ _ _ _ _ rfl)

end NetForcedTest
