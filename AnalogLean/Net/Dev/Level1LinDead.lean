import AnalogLean.Net.Dev.DeadSound
import AnalogLean.Net.Dev.Models.Level1Lin
import NetCheck.Dev.Level1LinDead

/-!
# `Level1Lin` meets the dead-state contract

`NetSound.level1linContractD : ContractD Net.Dev.Level1Lin.model NetCheck.Dev.level1linD`: a
passing off rule (both orientations at or below `Level1T`'s threshold lower bound, the threshold
`Level1Lin` shares) gives exactly zero `Level1Lin` current (`cur_off`).
-/

namespace Net.Dev.Level1Lin

/-- Zero current when the device is off in both orientations (overdrive `≤ 0` from the labelled
source and from the labelled drain). -/
theorem cur_off {P : Params} {T vd vg vs vb : ℝ}
    (hs : vg - vs ≤ Level1T.vt P.base T (vs - vb)) (hd : vg - vd ≤ Level1T.vt P.base T (vd - vb)) :
    cur P T vd vg vs vb = 0 := by
  unfold cur
  split_ifs
  · have h0 : vg - vs - Level1T.vt P.base T (vs - vb) ≤ 0 := by linarith
    exact (by simp only [id]; exact if_pos h0 : id P T (vg - vs, vd - vs, vs - vb) = 0)
  · have h0 : vg - vd - Level1T.vt P.base T (vd - vb) ≤ 0 := by linarith
    rw [show id P T (vg - vd, vs - vd, vd - vb) = 0 from by simp only [id]; exact if_pos h0,
      neg_zero]

end Net.Dev.Level1Lin

namespace NetSound

open NetCheck NetCheck.Dev Net

theorem level1linContractD : ContractD Net.Dev.Level1Lin.model level1linD where
  nq_eq := rfl
  off_cur := by
    intro di s tc T vd vg vs vb h hok
    simp only [level1linD, level1tD] at h
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨tc', rfl⟩ : ∃ tc', tc = (k : ℝ) :: tc' := by
        have hf := hok.tc
        cases hd : di.tc with
        | nil => simp [hd] at hk
        | cons a rest =>
            simp only [hd, List.head?_cons, Option.some.injEq] at hk
            rw [hd] at hf
            cases hf with
            | cons hab _ =>
                subst hk
                simp only [TechQOK] at hab
                exact ⟨_, by rw [← hab]⟩
      set P := level1tModel.bind s ((k : ℝ) :: tc') di.wl di.l ((di.T0 : ℚ) : ℝ) with hP
      have hv0 : P.vt0 = s 1 := rfl
      have he : P.eta = s 2 := rfl
      have hkap : P.kappa = (k : ℝ) := rfl
      have hT0 : P.T0 = ((di.T0 : ℚ) : ℝ) := rfl
      have hb := vtLoQ_le (P := P) (k := k) (hv0 ▸ hok.slots 1) (he ▸ hok.slots 2) hkap hT0
        hok.T hok.sb
      have hd := vtLoQ_le (P := P) (k := k) (hv0 ▸ hok.slots 1) (he ▸ hok.slots 2) hkap hT0
        hok.T hok.db
      have h1 : ((di.gs.hi : ℚ) : ℝ) ≤ ((vtLoQ di k di.sb : ℚ) : ℝ) := by exact_mod_cast h.1
      have h2 : ((di.gd.hi : ℚ) : ℝ) ≤ ((vtLoQ di k di.db : ℚ) : ℝ) := by exact_mod_cast h.2
      have g1 := hok.gs.2
      have g2 := hok.gd.2
      exact Net.Dev.Level1Lin.cur_off (P := ⟨P, ((k : ℝ) :: tc').getD 2 0⟩)
        (by simp only; linarith) (by simp only; linarith)
    · exact absurd h (by simp)

end NetSound
