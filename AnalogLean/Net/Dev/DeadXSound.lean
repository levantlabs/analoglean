import AnalogLean.Net.Dev.DeadSound
import AnalogLean.Net.Dev.SemanticsX
import NetCheck.Dev.DeadX

/-!
# Soundness of the dead-state check with extra branches

`checkDeadX_soundM`: a passing `checkDeadX C Dc` (any diode checker record `Dc`: its value-shape
conjunct is not needed here) with `ContractD Md C` gives, at every parameter point
of the ranges, `IsDCSolutionX Md Dd N p (candPt cand p)` (the KCL with the netlist's extra branches)
and `OffAtM Md N p 0 (candPt cand p)`. With no vt0 offsets (checked) every element is evaluated at
`p`, so `OffAtM` is the off statement of `IsDCSolutionX`'s devices.

The branch part rests on one two-terminal lemma (`brOut_zero`): a branch whose two ends are at the
same voltage and whose law carries no current at zero voltage contributes nothing to any KCL row.
`brList_zero` gives the second hypothesis for every listed branch: a ranged resistor by its law,
a diode by the diode model's contract `ContractDioD` (exactly zero current at zero voltage, at every
record and temperature; the Shockley law meets it, clamps included). A diode law without an exact
zero at equal end voltages has no dead statement of this form.
-/

namespace NetSound

open Net NetCheck NetCheck.Dead NetCheck.Dev

variable {n r nx : ℕ}

/-- The dead-state contract of a diode model: no current at zero branch voltage, for every record
and temperature. -/
structure ContractDioD (Dd : DiodeModel) : Prop where
  cur_zero : ∀ (q : Dd.P) (T : ℝ), Dd.cur q T 0 = 0

/-- A branch with equal end voltages and no current at zero voltage contributes nothing. -/
theorem brOut_zero {p : Params nx} {V : Node n r → ℝ} {i : Fin n}
    {br : Node n r × Node n r × (Params nx → ℝ → ℝ)} (hV : V br.1 = V br.2.1)
    (h0 : br.2.2 p 0 = 0) : brOut p V i br = 0 := by
  simp only [brOut, hV, sub_self, h0]
  split_ifs <;> simp

/-- Every listed branch carries no current at zero branch voltage. -/
theorem brList_zero {Dd : DiodeModel} (Kd : ContractDioD Dd) (N : Netlist n r nx)
    (p : Params nx) : ∀ br ∈ brList Dd N, br.2.2 p 0 = 0 := by
  intro br hbr
  simp only [brList, List.mem_append, List.mem_map] at hbr
  rcases hbr with ⟨x, -, rfl⟩ | ⟨d, -, rfl⟩
  · simp
  · exact Kd.cur_zero _ _

/-- `branchesDead`: both ends of every listed branch at the same candidate voltage. -/
theorem branchesDead_sound {N : Netlist n r nx} {cand : List (SrcVal nx)}
    (h : branchesDead N cand = true) (Dd : DiodeModel) (p : Params nx) :
    ∀ br ∈ brList Dd N, volt N p (candPt cand p) br.1 = volt N p (candPt cand p) br.2.1 := by
  intro br hbr
  simp only [branchesDead, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [brList, List.mem_append, List.mem_map] at hbr
  rcases hbr with ⟨x, hx, rfl⟩ | ⟨d, hd, rfl⟩
  · simp only [volt_eq, h.1 x hx]
  · simp only [volt_eq, h.2 d hd]

theorem pAt_noOff {N : Netlist n r nx} (h : N.vtOff = []) (hb : N.betaOff = []) (p : Params nx)
    (j : ℕ) (e : Elem n r nx) : pAt N p j e = p := by
  cases e <;> simp [pAt, vtOffVal, betaOffVal, h, hb, PExpr.eval, vtAdd_zero, muScale_zero]

/-- **Soundness of the dead-state check with extra branches.** -/
theorem checkDeadX_soundM {Md : DevModel} {C : DevCheckD} (Kt : ContractD Md C)
    {Dd : DiodeModel} (Kd : ContractDioD Dd) {Dc : DioCheck}
    (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx))
    (h : checkDeadX C Dc N R cand = true) :
    (∃ p : Params nx, p.In R) ∧
      ∀ p : Params nx, p.In R →
        IsDCSolutionX Md Dd N p (candPt cand p) ∧ OffAtM Md N p 0 (candPt cand p) := by
  simp only [checkDeadX, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hoff⟩, hboff⟩, -⟩, hbd⟩, -⟩, -⟩, -⟩, hne⟩, hall⟩ := h
  refine ⟨rangesNonempty_sound hne, fun p hp => ?_⟩
  have hd : ∀ e ∈ N.elems, DeadElemM Md N p (volt N p (candPt cand p)) e :=
    fun e he => deadElemBD_sound Kt hp (hall e he)
  obtain ⟨hsol, hoffM⟩ := dead_isDCSolutionM hd
  refine ⟨fun i => ?_, hoffM⟩
  have hm : N.elems.mapIdx (fun j e => elemOutM Md N (pAt N p j e) (volt N p (candPt cand p)) i e) =
      N.elems.map (fun e => elemOutM Md N p (volt N p (candPt cand p)) i e) := by
    apply List.ext_getElem <;> simp [pAt_noOff hoff hboff]
  have hb : ((brList Dd N).map (brOut p (volt N p (candPt cand p)) i)).sum = 0 := by
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hx
    exact brOut_zero (branchesDead_sound hbd Dd p br hbr) (brList_zero Kd N p br hbr)
  simp only [residualX, hm, hb, add_zero]
  exact hsol i

end NetSound
