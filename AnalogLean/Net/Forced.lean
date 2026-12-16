import AnalogLean.Net.Gain

/-!
# Output-forced operating points and open-loop gain (gain form 3): trusted definitions

An open-loop high-gain stage has no useful operating point at a fixed input: a few microvolts
of input offset rail the output. The designer's statement is the other way round: **the output
is held at a voltage `Vo` of the swing by choosing the input**. For every process, supply and
temperature point and every `Vo` in the swing there is a value `u` of the solved input (external
parameter `free`, e.g. the non-inverting gate's source) such that

* the circuit has a DC operating point `v` with the output node at exactly `Vo`;
* the **offset** `u − (value of the reference input `ref`, e.g. the inverting gate)` is at most
  `offsetMax` in magnitude, at the same parameter point;
* the DC spec (windows, overdrive, headroom) holds at that operating point;
* the gain spec holds at that operating point: the DC transfer gain **from the solved input,
  with every other source (the reference input included) held**, to the output. This is the
  single-ended gain from one input, not the differential gain (they differ by the
  common-mode term);
* the operating point is isolated: no other solution `(u', v')` with the output at `Vo` lies
  within `Sp.rad node` in the input and within `Sp.rad i` at every other node.

Only the trusted `IsDCSolution`, `MeetsSpec`, `MeetsGain` (`transfer free node`) and
`Params.setExt` appear; there is no new residual.

**Bad specs are false, not vacuous**: an index out of range, `free = ref`, a gain spec that is
not `transfer free node`, an empty swing (`hi < lo`) or empty ranges (any empty interval,
including the overwritten range of `free`) make `MeetsForced` false; the proposition contains
`lo ≤ hi` and `∃ p, p.In R`, so a proof of it proves both.

**What it does not say.** The offset is the systematic offset of the mismatch-free model, and
it includes the `Vo/A` term needed to move the output across the swing. Nothing is claimed
about the stability of the operating point or whether it is reached without feedback. The
uniqueness is local: the radius on the solved input `u` is the output node's `Sp.rad`.
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- **Output-forced DC operating point with open-loop gain** (gain form 3). See the module
docstring. `S.free` is the solved source `k`, `S.ref` the reference source `j`, `S.node` the
output `o`. `k` and `j` are bare external-parameter indices: nothing here requires them to be
sources (a ranged `λ0` or a ranged model parameter is also an external parameter, and the
definition would accept it); the checker requires both to be sources (`modelFree`, the λ0
exclusion), so a reader of a theorem checks that `free` and `ref` name
sources of the netlist literal. -/
def MeetsForced (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n) (G : GainSpec n)
    (S : SolveSpec n) : Prop :=
  ∃ (hk : S.free < nx) (hj : S.ref < nx), S.free ≠ S.ref ∧ G.kind = .transfer S.free S.node ∧
    S.lo ≤ S.hi ∧ (∃ p : Params nx, p.In R) ∧
    ∀ p : Params nx, p.In R → ∀ Vo : ℝ, ((S.lo : ℚ) : ℝ) ≤ Vo → Vo ≤ ((S.hi : ℚ) : ℝ) →
      ∃ u : ℝ, |u - p.ext ⟨S.ref, hj⟩| ≤ ((S.offsetMax : ℚ) : ℝ) ∧
        ∃ v : Fin n → ℝ, v S.node = Vo ∧
          IsDCSolution N (p.setExt ⟨S.free, hk⟩ u) v ∧
          MeetsSpec N Sp (p.setExt ⟨S.free, hk⟩ u) v ∧
          MeetsGain N G (p.setExt ⟨S.free, hk⟩ u) v ∧
          ∀ (u' : ℝ) (v' : Fin n → ℝ), v' S.node = Vo →
            IsDCSolution N (p.setExt ⟨S.free, hk⟩ u') v' →
            |u' - u| ≤ ((Sp.rad S.node : ℚ) : ℝ) →
            (∀ i, i ≠ S.node → |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) →
            u' = u ∧ v' = v

/-- `free = ref` makes the statement false. -/
theorem not_meetsForced_of_eq (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (h : S.free = S.ref) : ¬ MeetsForced N R Sp G S :=
  fun ⟨_, _, hne, _⟩ => hne h

/-- An out-of-range solved source makes the statement false. -/
theorem not_meetsForced_of_free (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (h : nx ≤ S.free) : ¬ MeetsForced N R Sp G S :=
  fun ⟨hk, _⟩ => absurd hk (not_lt.mpr h)

/-- An out-of-range reference source makes the statement false. -/
theorem not_meetsForced_of_ref (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (h : nx ≤ S.ref) : ¬ MeetsForced N R Sp G S :=
  fun ⟨_, hj, _⟩ => absurd hj (not_lt.mpr h)

/-- A gain spec other than `transfer free node` makes the statement false. -/
theorem not_meetsForced_of_kind (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (h : G.kind ≠ .transfer S.free S.node) :
    ¬ MeetsForced N R Sp G S :=
  fun ⟨_, _, _, hG, _⟩ => h hG

/-- An empty swing makes the statement false. -/
theorem not_meetsForced_of_swing (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (h : S.hi < S.lo) : ¬ MeetsForced N R Sp G S :=
  fun ⟨_, _, _, _, hsw, _⟩ => absurd hsw (not_le.mpr h)

/-- Empty ranges make the statement false. -/
theorem not_meetsForced_of_empty (N : Netlist n r nx) (R : Ranges nx) (Sp : Spec n)
    (G : GainSpec n) (S : SolveSpec n) (h : ¬ ∃ p : Params nx, p.In R) :
    ¬ MeetsForced N R Sp G S :=
  fun ⟨_, _, _, _, _, hR, _⟩ => h hR

end Net
