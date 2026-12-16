import AnalogLean.Net.States
import AnalogLean.Net.Mono

/-!
# Dead states: node voltages at which no element carries current

A self-biased reference without a start-up device has DC states in which nothing conducts.
This file gives the generic fact behind such a statement, with no checker involved:
if every element of a netlist is *dead* at the node voltages `v` (`Net.DeadElem`), then `v` is a
DC solution (`Net.IsDCSolution`) and every MOS carries exactly 0 µA (`Net.OffAt N p 0 v`; the
bound is exactly zero, not a small `ε`). See `Net.dead_isDCSolution`.

What "dead at `v`" requires of each element kind, at parameters `p` (`DeadElem`):
* **MOS** (`d g s b`, polarity sign `σ = ±1`, all voltages multiplied by `σ` as in
  `IsDCSolution`): in **both** orientations the gate-to-source voltage is at most the threshold,
  `σ·(Vg − Vs) ≤ vt(σ·(Vs − Vb))` and `σ·(Vg − Vd) ≤ vt(σ·(Vd − Vb))`, where
  `vt(vsb) = vt0 − kappa·(T − T0) + eta·vsb` is `Level1T.vt` with the device's process values
  from `p` (so it depends on the parameter point: `vt0`, `eta` and `T` from the ranges, `kappa`
  and `T0` from the netlist). Then the channel current is 0 in either orientation (`chanCur_off`).
  The common case is `deadMos_of`: both gate-to-terminal voltages `≤ 0` and the threshold
  `≥ 0` at both terminals' bulk biases; a positive threshold over the whole temperature range is
  a property of the ranges (`vt0` lower end against `kappa·(T_hi − T0)`), checked per circuit.
* **Resistor**: equal voltages at its two ends (zero branch current).
* **Current source**: value 0 at `p` (zero branch current).
* **Capacitor**: always dead (open circuit at DC).

Nothing here says such a `v` exists for a given circuit; a circuit-specific theorem names the
`v` and proves `DeadElem` for each of its elements over the ranges.
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- The candidate point of a dead-state certificate at parameters `p`: free node `i` at the value
of source `cand[i]` (a rational constant, or a ranged source `p.ext k`); `0` if `cand` is too
short (the checker rejects that). For example `[.const 0, .ext 0, .const 0]` is
`(G, P, S) = (0, vdd, 0)` with `vdd` the ranged source 0. -/
noncomputable def candPt (cand : List (SrcVal nx)) (p : Params nx) : Fin n → ℝ :=
  fun i => srcVal p (cand.getD i.val (.const 0))

/-- A device is in cutoff in both orientations: the channel current is exactly 0. -/
theorem chanCur_off {P : Level1T.Params} {T vd vg vs vb : ℝ}
    (hs : vg - vs ≤ Level1T.vt P T (vs - vb)) (hd : vg - vd ≤ Level1T.vt P T (vd - vb)) :
    chanCur P T vd vg vs vb = 0 := by
  have h1 : Mono.ov P T vg vs vb ≤ 0 := by simp only [Mono.ov]; linarith
  have h2 : Mono.ov P T vg vd vb ≤ 0 := by simp only [Mono.ov]; linarith
  rw [Mono.chanCur_eq]
  simp only [Mono.core, h1, h2, ite_true, neg_zero, ite_self]

/-- Element `e` is dead at terminal voltages `V` (module docstring): a MOS is in cutoff in both
orientations, a resistor has equal end voltages, a current source has value 0, a capacitor is
always dead. -/
def DeadElem (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) : Elem n r nx → Prop
  | .mos _ _ pol d g s b wl l =>
      sgn pol * V g - sgn pol * V s ≤
          Level1T.vt (devParams N p pol wl l) p.T (sgn pol * V s - sgn pol * V b) ∧
        sgn pol * V g - sgn pol * V d ≤
          Level1T.vt (devParams N p pol wl l) p.T (sgn pol * V d - sgn pol * V b)
  | .res _ a b _ => V a = V b
  | .isrc _ _ _ val => srcVal p val = 0
  | .cap .. => True

/-- The common way a MOS is dead: gate at or below both channel terminals (sign-normalised) and
a non-negative threshold at both terminals' bulk biases. -/
theorem deadMos_of {N : Netlist n r nx} {p : Params nx} {V : Node n r → ℝ} {name : String}
    {m : ModelId} {pol : Pol} {d g s b : Node n r} {wl l : ℚ}
    (hgs : sgn pol * V g ≤ sgn pol * V s) (hgd : sgn pol * V g ≤ sgn pol * V d)
    (hvs : 0 ≤ Level1T.vt (devParams N p pol wl l) p.T (sgn pol * V s - sgn pol * V b))
    (hvd : 0 ≤ Level1T.vt (devParams N p pol wl l) p.T (sgn pol * V d - sgn pol * V b)) :
    DeadElem N p V (.mos name m pol d g s b wl l) :=
  ⟨by linarith, by linarith⟩

theorem mosCur_dead {N : Netlist n r nx} {p : Params nx} {V : Node n r → ℝ} {e : Elem n r nx}
    (h : DeadElem N p V e) : mosCur N p V e = 0 := by
  cases e with
  | mos _ _ pol d g s b wl l =>
      simp only [mosCur, mosDrainCur]
      rw [chanCur_off h.1 h.2, mul_zero]
  | _ => rfl

theorem elemOut_dead {N : Netlist n r nx} {p : Params nx} {V : Node n r → ℝ} {i : Fin n}
    {e : Elem n r nx} (h : DeadElem N p V e) : elemOut N p V i e = 0 := by
  cases e with
  | mos _ _ pol d g s b wl l =>
      have := mosCur_dead (N := N) (p := p) (V := V) h
      simp only [mosCur] at this
      simp only [elemOut, this]
      split_ifs <;> simp
  | res _ a b g =>
      simp only [DeadElem] at h
      simp only [elemOut, h, sub_self, mul_zero]
      split_ifs <;> simp
  | isrc _ a b val =>
      simp only [DeadElem] at h
      simp only [elemOut, h]
      split_ifs <;> simp
  | cap => rfl

/-- **Dead state.** If every element of `N` is dead at the free-node voltages `v` (`DeadElem`,
terminal voltages `volt N p v`: ground 0, rails at their source values), then `v` is a DC solution
of `N` at `p`, and every MOS carries exactly 0 µA (`OffAt N p 0 v`). -/
theorem dead_isDCSolution {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (h : ∀ e ∈ N.elems, DeadElem N p (volt N p v) e) :
    IsDCSolution N p v ∧ OffAt N p 0 v := by
  refine ⟨fun i => ?_, fun e he => by rw [mosCur_dead (h e he), abs_zero]⟩
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact elemOut_dead (h e he)

end Net
