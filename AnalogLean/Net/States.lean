import Mathlib
import AnalogLean.Net.Semantics

/-!
# All DC states of a netlist: trusted definitions

`Net.AllStates` says which DC states a circuit has over a whole parameter range, and that it has
no others inside a declared box of node voltages. `Net.AllStatesOff` is the variant for circuits
with a continuum of "dead" states (self-biased references without a start-up device): every other
state carries only negligible MOS currents.

Read the docstrings of `AllStates` and `AllStatesOff`; they
are what a designer audits.
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- `v` lies in the node box `B`: for every free node `i`, `B i` is a closed interval of
voltages (V, rational ends) and `v i` lies in it. -/
def InBox (B : Fin n → Interval) (v : Fin n → ℝ) : Prop := ∀ i, InI (B i) (v i)

/-- Two boxes are apart: in some node, one box lies strictly below the other. Apart boxes share
no point (`not_apart_of_inBox`). -/
def BoxApart (a b : Fin n → Interval) : Prop :=
  ∃ i, (((a i).hi : ℚ) : ℝ) < (((b i).lo : ℚ) : ℝ) ∨ (((b i).hi : ℚ) : ℝ) < (((a i).lo : ℚ) : ℝ)

/-- Box `a` lies inside box `b`, node by node. -/
def BoxSub (a b : Fin n → Interval) : Prop := ∀ i, (b i).lo ≤ (a i).lo ∧ (a i).hi ≤ (b i).hi

/-- The channel current of a MOS element (µA, from its drain node into its drain terminal, as in
`IsDCSolution`); `0` for any other element. -/
noncomputable def mosCur (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) :
    Elem n r nx → ℝ
  | .mos _ _ pol d g s b wl l => mosDrainCur (devParams N p pol wl l) pol p.T (V d) (V g) (V s) (V b)
  | _ => 0

/-- At node voltages `v` every MOS of `N` carries at most `ε` µA in magnitude ("off"). -/
def OffAt (N : Netlist n r nx) (p : Params nx) (ε : ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ e ∈ N.elems, |mosCur N p (volt N p v) e| ≤ ε

/-- **The circuit has exactly the DC states listed in `W`, over the whole range `R`.**

Data:
* `R`: the parameter ranges (process values per polarity, temperature, ranged sources), exactly as
  in the operating-point theorem `dc`.
* `B`: the **search box**, one closed voltage interval per free node (typically every node from
  the lowest rail minus δ to the highest rail plus δ). It is part of the statement: nothing is
  claimed about node voltages outside `B`.
* `W`: the **windows**, a list of boxes, one per DC state. Example for a cross-coupled latch:
  `[X ≥ 1.6 V and Y ≤ 0.2 V; X ≤ 0.2 V and Y ≥ 1.6 V; both in [0.5 V, 0.9 V]]`.

Claims:
1. The windows are pairwise apart (no voltage vector lies in two of them) and each lies inside
   `B`; the ranges `R` contain at least one parameter point and `B` is non-empty (every lower
   end at most its upper end), so the statement is never vacuously true.
2. For every parameter point `p` in `R`:
   * every DC solution (`IsDCSolution`, the same KCL semantics as the operating-point theorem)
     whose node voltages lie in `B` lies in one of the windows, and
   * every window contains exactly one DC solution.

So at every parameter point the DC solutions inside `B` are exactly `W.length` points, one in each
window (`AllStates.ncard`).

Not claimed:
* nothing about solutions outside `B`;
* nothing about dynamics: which state the circuit settles in, how fast, or whether a state is
  stable. A metastable (unstable) equilibrium is a DC solution and is counted as a state; a
  latch has three;
* everything `IsDCSolution` does not model (its docstring), e.g. subthreshold current, leakage,
  mismatch. -/
def AllStates (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) : Prop :=
  W.Pairwise BoxApart ∧ (∀ w ∈ W, BoxSub w B) ∧ (∃ p : Params nx, p.In R) ∧
    (∀ i, (B i).lo ≤ (B i).hi) ∧
    ∀ p : Params nx, p.In R →
      (∀ v, InBox B v → IsDCSolution N p v → ∃ w ∈ W, InBox w v) ∧
      (∀ w ∈ W, ∃! v, InBox w v ∧ IsDCSolution N p v)

/-- **The listed DC states, plus possibly "off" states.** As `AllStates` (including its
non-vacuity clauses), except that a DC solution in `B` outside every window is allowed when it is
*off*: every MOS carries at most `ε` µA in magnitude (`OffAt`), with `ε > 0` part of the
statement. Each window still contains exactly one DC solution.

What the designer gets: at every parameter point there is no DC state in `B` other than the
listed ones in which some MOS carries more than `ε` µA. Resistor and source currents are not
bounded in an off state. Self-biased references without a start-up circuit have a continuum of
off states, so `AllStates` is false for them and this is the strongest statement of its kind; a
start-up circuit is what removes the off states.

How to read `ε`:
* The off states of the model carry exactly zero MOS current. That is an artefact of the model
  (no subthreshold conduction, `IsDCSolution`), not a property of silicon.
* A legitimate operating state in which every MOS carries at most `ε` counts as off. `ε` must
  therefore be read against the smallest designed current: choose it well below that current.

Not claimed, in addition to `AllStates`'s list: how many off states there are, or that any exist;
that an off state is stable. -/
def AllStatesOff (N : Netlist n r nx) (R : Ranges nx) (B : Fin n → Interval)
    (W : List (Fin n → Interval)) (ε : ℝ) : Prop :=
  0 < ε ∧ W.Pairwise BoxApart ∧ (∀ w ∈ W, BoxSub w B) ∧ (∃ p : Params nx, p.In R) ∧
    (∀ i, (B i).lo ≤ (B i).hi) ∧
    ∀ p : Params nx, p.In R →
      (∀ v, InBox B v → IsDCSolution N p v → (∃ w ∈ W, InBox w v) ∨ OffAt N p ε v) ∧
      (∀ w ∈ W, ∃! v, InBox w v ∧ IsDCSolution N p v)

/-! ## Basic facts -/

theorem not_apart_of_inBox {a b : Fin n → Interval} {v : Fin n → ℝ} (ha : InBox a v)
    (hb : InBox b v) : ¬ BoxApart a b := by
  rintro ⟨i, h | h⟩
  · obtain ⟨_, h1⟩ := ha i
    obtain ⟨h2, _⟩ := hb i
    linarith
  · obtain ⟨_, h1⟩ := hb i
    obtain ⟨h2, _⟩ := ha i
    linarith

theorem InBox.mono {a b : Fin n → Interval} {v : Fin n → ℝ} (hab : BoxSub a b) (h : InBox a v) :
    InBox b v := by
  intro i
  obtain ⟨h1, h2⟩ := h i
  obtain ⟨c1, c2⟩ := hab i
  have d1 : (((b i).lo : ℚ) : ℝ) ≤ (((a i).lo : ℚ) : ℝ) := by exact_mod_cast c1
  have d2 : (((a i).hi : ℚ) : ℝ) ≤ (((b i).hi : ℚ) : ℝ) := by exact_mod_cast c2
  unfold InI
  exact ⟨d1.trans h1, h2.trans d2⟩

/-- Two different windows of a pairwise-apart list share no point. -/
theorem eq_of_inBox_getElem {W : List (Fin n → Interval)} (hW : W.Pairwise BoxApart)
    {a b : ℕ} (ha : a < W.length) (hb : b < W.length) {v : Fin n → ℝ}
    (hva : InBox W[a] v) (hvb : InBox W[b] v) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd ((List.pairwise_iff_getElem.1 hW) a b ha hb h) (not_apart_of_inBox hva hvb)
  · exact h
  · exact absurd ((List.pairwise_iff_getElem.1 hW) b a hb ha h) (not_apart_of_inBox hvb hva)

/-- "Exactly these states": under `AllStates`, at every parameter point in the ranges, the DC
solutions inside the search box are finitely many, exactly `W.length` points. -/
theorem AllStates.ncard {N : Netlist n r nx} {R : Ranges nx} {B : Fin n → Interval}
    {W : List (Fin n → Interval)} (h : AllStates N R B W) {p : Params nx} (hp : p.In R) :
    {v | InBox B v ∧ IsDCSolution N p v}.Finite ∧
      {v | InBox B v ∧ IsDCSolution N p v}.ncard = W.length := by
  obtain ⟨hdisj, hsub, -, -, hall⟩ := h
  obtain ⟨hcov, huniq⟩ := hall p hp
  have hex : ∀ k : Fin W.length, ∃ v, InBox W[k] v ∧ IsDCSolution N p v := fun k =>
    (huniq _ (List.getElem_mem k.isLt)).exists
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    have hb := (hf b).1
    rw [← hab] at hb
    exact Fin.ext (eq_of_inBox_getElem hdisj a.isLt b.isLt (hf a).1 hb)
  have hset : {v | InBox B v ∧ IsDCSolution N p v} = Set.range f := by
    ext v
    constructor
    · rintro ⟨hvB, hvs⟩
      obtain ⟨w, hw, hvw⟩ := hcov v hvB hvs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw
      refine ⟨⟨k, hk⟩, ?_⟩
      exact (huniq _ hw).unique (hf ⟨k, hk⟩) ⟨hvw, hvs⟩
    · rintro ⟨k, rfl⟩
      exact ⟨InBox.mono (hsub _ (List.getElem_mem k.isLt)) (hf k).1, (hf k).2⟩
  rw [hset]
  refine ⟨Set.finite_range f, ?_⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end Net
