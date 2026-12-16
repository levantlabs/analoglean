import AnalogLean.Net.Dev.LeafX
import AnalogLean.Net.Dev.Models.ShockleyDead

/-!
# Two DC states with extra branches

A passing X DC check (`checkCertX`, an on-state meeting a DC spec) and a passing dead check with
extra branches (`checkDeadX`, every element dead at a candidate point) whose candidate lies
outside the spec's windows at some node (`apartDC`) give two different DC solutions of
`IsDCSolutionX` at every parameter point: one meeting the spec, and the candidate point
`candPt cand p`, with every MOS off. Generic
in the MOS model (a `Contract` for the DC check, a `ContractD` for the dead check) and over the
Shockley diode law; no circuit appears here.
-/

namespace NetSound

open Net NetCheck NetCheck.Dead NetCheck.Dev

variable {n r nx : ℕ}

/-- An on-state meeting the spec and a dead candidate apart from its windows give two DC
solutions (any diode model). -/
theorem two_states_ofX {Md : DevModel} {C : DevCheckD} (Kt : ContractD Md C)
    {Dd : DiodeModel} (Kd : ContractDioD Dd) {Dc : DioCheck}
    {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {cand : List (SrcVal nx)}
    (hdc : ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionX Md Dd N p v ∧ MeetsSpecX Md Dd N Sp p v)
    (hd : checkDeadX C Dc N R cand = true) (ha : apartDC Sp R cand = true) :
    ∀ p : Params nx, p.In R → ∃ v v' : Fin n → ℝ, v ≠ v' ∧ IsDCSolutionX Md Dd N p v ∧
      MeetsSpecX Md Dd N Sp p v ∧ IsDCSolutionX Md Dd N p v' ∧ OffAtM Md N p 0 v' ∧
      v' = candPt cand p := by
  intro p hp
  obtain ⟨v, hv, hspec⟩ := hdc p hp
  obtain ⟨hdv, hoff⟩ := (checkDeadX_soundM Kt Kd N R cand hd).2 p hp
  refine ⟨v, candPt cand p, fun h => ?_, hv, hspec, hdv, hoff, rfl⟩
  simp only [apartDC, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
  obtain ⟨i, -, hi⟩ := ha
  have hm := ivOf_mem hp (cand.getD i.val (.const 0))
  have hw := hspec.1 i
  have hc : v i = srcVal p (cand.getD i.val (.const 0)) := by rw [h]; rfl
  obtain ⟨hm1, hm2⟩ := hm
  rw [← hc] at hm1 hm2
  rcases hi with hi | hi
  · have : (((ivOf R (cand.getD i.val (.const 0))).hi : ℚ) : ℝ) < ((Sp.lo i : ℚ) : ℝ) := by
      exact_mod_cast hi
    linarith [hw.1]
  · have : ((Sp.hi i : ℚ) : ℝ) < (((ivOf R (cand.getD i.val (.const 0))).lo : ℚ) : ℝ) := by
      exact_mod_cast hi
    linarith [hw.2]

/-- **Two DC states, Shockley diodes**: a passing `checkCertX` and a passing
`checkDeadX` apart from the spec's windows give, at every parameter point of the ranges, two
different solutions of `IsDCSolutionX Md Shockley.model`: one meeting the spec, one with every
MOS off. -/
theorem two_states_ofX_shockley {Md : DevModel} {Cd : DevCheck} {C : DevCheckD}
    (Kt : Contract Md Cd) (KtD : ContractD Md C)
    {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {s : String} {cand : List (SrcVal nx)}
    {Dc : DioCheck} (h : checkCertX Cd shockleyDio N R Sp s = true)
    (hd : checkDeadX C Dc N R cand = true) (ha : apartDC Sp R cand = true) :
    ∀ p : Params nx, p.In R → ∃ v v' : Fin n → ℝ, v ≠ v' ∧
      IsDCSolutionX Md Net.Dev.Shockley.model N p v ∧
      MeetsSpecX Md Net.Dev.Shockley.model N Sp p v ∧
      IsDCSolutionX Md Net.Dev.Shockley.model N p v' ∧ OffAtM Md N p 0 v' ∧
      v' = candPt cand p :=
  two_states_ofX KtD shockleyContractDioD
    (fun p hp => (checkCertX_soundM Kt N R Sp s h p hp).imp fun _ hv => ⟨hv.1, hv.2.1⟩)
    hd ha

end NetSound
