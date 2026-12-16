import AnalogLean.Net.Dev.ConfineSound
import NetCheck.Dev.ConfineSlice

/-!
# Soundness of the slice cover

`confinedSliced_of`: a passing `NetCheck.checkSliceCover R (S.map Prod.fst) t` and
`Confined N R_k B Rg_k` for every slice give `Net.ConfinedSliced N R B S` (`…M` likewise). The
cover: a point of `R` has its parameter vector in `R.params` (`Params.In.toVec`); the slice tree
keeps it in one of its leaf boxes (`pcoverOk_cover`); a leaf box is a slice's `params`, so the
point lies in that slice (`Params.In_of_param`).
-/

namespace NetSound.States

open NetCheck Net

variable {n r nx : ℕ}

theorem param_eq (R : Ranges nx) (j : Fin (7 + nx)) :
    R.param j = (R.params[j.val]?).getD ⟨0, 0⟩ := by
  unfold Ranges.param
  cases R.params[j.val]? <;> rfl

/-- The converse of `Params.In.toVec` (with `nx` external ranges). -/
theorem Params.In_of_param {R : Ranges nx} {p : Params nx} (hl : R.ext.length = nx)
    (h : ∀ j, InI (R.param j) (p.toVec j)) : p.In R := by
  have hc : ∀ (i : Fin 7), InI (R.param (Fin.castAdd nx i)) (p.toVec (Fin.castAdd nx i)) :=
    fun i => h _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k => ?_⟩
  all_goals try first
    | (have := hc 0; simpa [Ranges.param, Ranges.params, Params.toVec] using this)
    | (have := hc 1; simpa [Ranges.param, Ranges.params, Params.toVec] using this)
    | (have := hc 2; simpa [Ranges.param, Ranges.params, Params.toVec] using this)
    | (have := hc 3; simpa [Ranges.param, Ranges.params, Params.toVec] using this)
    | (have := hc 4; simpa [Ranges.param, Ranges.params, Params.toVec] using this)
    | (have := hc 5; simpa [Ranges.param, Ranges.params, Params.toVec] using this)
    | (have := hc 6; simpa [Ranges.param, Ranges.params, Params.toVec] using this)
  have := h (Fin.natAdd 7 k)
  simp only [Params.toVec, Fin.append_right, Ranges.param, Ranges.params, Fin.val_natAdd] at this
  rw [List.getElem?_append_right (by simp)] at this
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left] at this
  simp only [extRange]
  have hk : k.val < R.ext.length := by rw [hl]; exact k.isLt
  rw [List.getElem?_eq_getElem hk] at this ⊢
  exact this

/-- The slice tree keeps a point of its box in some slice's `params`. -/
theorem pcoverOk_cover (Rs : List (Ranges nx)) :
    ∀ (f : ℕ) (t : SliceTree) (Bx : List Interval), pcoverOk Rs f t Bx = true →
      ∀ x : Fin (7 + nx) → ℝ, (∀ j : Fin (7 + nx), InI ((Bx[j.val]?).getD ⟨0, 0⟩) (x j)) →
      ∃ Rk ∈ Rs, Rk.ext.length = nx ∧ ∀ j, InI ((Rk.params[j.val]?).getD ⟨0, 0⟩) (x j)
  | _, .leaf k, Bx, h, x, hx => by
    simp only [pcoverOk] at h
    split at h
    · rename_i Rk hk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hp, hl⟩ := h
      exact ⟨Rk, List.mem_of_getElem? hk, hl, by rw [hp]; exact hx⟩
    · exact absurd h (by simp)
  | 0, .split _ _ _ _, _, h, _, _ => by simp [pcoverOk] at h
  | f + 1, .split dim cut lo hi, Bx, h, x, hx => by
    simp only [pcoverOk] at h
    split at h
    · rename_i I hI
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, hlo⟩, hhi⟩ := h
      have hd : dim < Bx.length := by
        by_contra hn
        rw [List.getElem?_eq_none (by omega)] at hI
        exact absurd hI (by simp)
      have key : ∀ J : Interval, (∀ j : Fin (7 + nx), j.val = dim → InI J (x j)) →
          ∀ j : Fin (7 + nx), InI (((Bx.set dim J)[j.val]?).getD ⟨0, 0⟩) (x j) := by
        intro J hJ j
        by_cases hj : j.val = dim
        · rw [hj, List.getElem?_set_self hd]
          exact hJ j hj
        · rw [List.getElem?_set_ne (Ne.symm hj)]
          exact hx j
      have hxI : ∀ j : Fin (7 + nx), j.val = dim → InI I (x j) := fun j hj => by
        have := hx j
        rwa [hj, hI] at this
      by_cases hc : ∀ j : Fin (7 + nx), j.val = dim → x j ≤ ((cut : ℚ) : ℝ)
      · exact pcoverOk_cover Rs f lo _ hlo x (key _ fun j hj => ⟨(hxI j hj).1, hc j hj⟩)
      · obtain ⟨j0, hj0, hlt⟩ : ∃ j : Fin (7 + nx), j.val = dim ∧ ((cut : ℚ) : ℝ) < x j := by
          by_contra hn
          exact hc fun j hj => le_of_not_gt fun hl => hn ⟨j, hj, hl⟩
        refine pcoverOk_cover Rs f hi _ hhi x (key _ fun j hj => ?_)
        have : j = j0 := Fin.ext (hj.trans hj0.symm)
        subst this
        exact ⟨hlt.le, (hxI j hj).2⟩
    · exact absurd h (by simp)

/-- The slices cover the ranges. -/
theorem sliceCover_sound {R : Ranges nx} {Rs : List (Ranges nx)} {t : SliceTree}
    (h : checkSliceCover R Rs t = true) :
    (∃ p : Params nx, p.In R) ∧ ∀ p : Params nx, p.In R → ∃ Rk ∈ Rs, p.In Rk := by
  simp only [checkSliceCover, Bool.and_eq_true] at h
  obtain ⟨hR, ht⟩ := h
  refine ⟨exists_in_of_rangesOk hR, fun p hp => ?_⟩
  obtain ⟨Rk, hk, hl, hin⟩ := pcoverOk_cover Rs _ t _ ht p.toVec fun j => by
    rw [← param_eq]; exact hp.toVec j
  exact ⟨Rk, hk, Params.In_of_param hl fun j => by rw [param_eq]; exact hin j⟩

/-- **Sliced confinement from its parts**: the slice cover and every slice's confinement. -/
theorem confinedSliced_of {N : Netlist n r nx} {R : Ranges nx} {B : Fin n → Interval}
    {S : List (Ranges nx × (Fin n → Interval))} {t : SliceTree}
    (hc : checkSliceCover R (S.map Prod.fst) t = true) (h : ∀ s ∈ S, Confined N s.1 B s.2) :
    ConfinedSliced N R B S := by
  obtain ⟨hex, hcov⟩ := sliceCover_sound hc
  refine ⟨hex, fun p hp => ?_, h⟩
  obtain ⟨Rk, hk, hin⟩ := hcov p hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
  exact ⟨s, hs, hin⟩

/-- `confinedSliced_of` under a device model. -/
theorem confinedSlicedM_of {Md : DevModel} {N : Netlist n r nx} {R : Ranges nx}
    {B : Fin n → Interval} {S : List (Ranges nx × (Fin n → Interval))} {t : SliceTree}
    (hc : checkSliceCover R (S.map Prod.fst) t = true) (h : ∀ s ∈ S, ConfinedM Md N s.1 B s.2) :
    ConfinedSlicedM Md N R B S := by
  obtain ⟨hex, hcov⟩ := sliceCover_sound hc
  refine ⟨hex, fun p hp => ?_, h⟩
  obtain ⟨Rk, hk, hin⟩ := hcov p hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
  exact ⟨s, hs, hin⟩

/-- **One region for the whole range** (the hull corollary): a region containing every slice's
region, inside `B`, well formed and narrower than `B` somewhere, confines the DC solutions over
all of `R`. -/
theorem confined_of_confinedSliced {N : Netlist n r nx} {R : Ranges nx} {B Rg : Fin n → Interval}
    {S : List (Ranges nx × (Fin n → Interval))} (h : ConfinedSliced N R B S)
    (hS : ∀ s ∈ S, BoxSub s.2 Rg) (hwf : ∀ i, (Rg i).lo ≤ (Rg i).hi) (hsub : BoxSub Rg B)
    (hne : ∃ i, Rg i ≠ B i) : Confined N R B Rg := by
  obtain ⟨hex, hcov, hall⟩ := h
  obtain ⟨p0, hp0⟩ := hex
  obtain ⟨s0, hs0, -⟩ := hcov p0 hp0
  refine ⟨⟨p0, hp0⟩, (hall s0 hs0).2.1, hwf, hsub, hne, fun p hp v hv hsol => ?_⟩
  obtain ⟨s, hs, hps⟩ := hcov p hp
  have hvs := (hall s hs).2.2.2.2.2 p hps v hv hsol
  intro i
  obtain ⟨h1, h2⟩ := hvs i
  obtain ⟨s1, s2⟩ := hS s hs i
  exact ⟨le_trans (by exact_mod_cast s1) h1, le_trans h2 (by exact_mod_cast s2)⟩

end NetSound.States
