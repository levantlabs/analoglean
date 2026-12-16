import AnalogLean.Net.Dead
import NetCheck.Dead

/-!
# Soundness of the dead-state check

`NetSound.checkDead_sound`: if `NetCheck.Dead.checkDead N R cand = true`, the ranges contain a
parameter point, and at every parameter point `p` of `R` the point `Net.candPt cand p` (each free
node at its candidate source value) is a DC solution of `N` with every MOS current exactly 0.
-/

namespace NetSound

open Net NetCheck NetCheck.Dead

variable {n r nx : ℕ}

theorem ivOf_mem {R : Ranges nx} {p : Params nx} (hp : p.In R) (a : SrcVal nx) :
    InI (ivOf R a) (srcVal p a) := by
  cases a with
  | const c => exact ⟨le_refl _, le_refl _⟩
  | ext k =>
      have hk : ivOf R (.ext k) = extRange R k := by
        simp only [ivOf, extIv, extRange]
        cases R.ext[k.val]? <;> rfl
      rw [hk]
      exact hp.2.2.2.2.2.2.2 k

theorem subIv_mem {A B : Interval} {x y : ℝ} (hx : InI A x) (hy : InI B y) :
    InI (subIv A B) (x - y) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [subIv] <;> push_cast <;> linarith

theorem diffIv_mem {R : Ranges nx} {p : Params nx} (hp : p.In R) (pol : Pol) (a b : SrcVal nx) :
    InI (diffIv R pol a b) (sgn pol * srcVal p a - sgn pol * srcVal p b) := by
  unfold diffIv
  split_ifs with h
  · subst h; simp [InI]
  · cases pol with
    | n =>
        have := subIv_mem (ivOf_mem hp a) (ivOf_mem hp b)
        simpa [sgn] using this
    | p =>
        have := subIv_mem (ivOf_mem hp b) (ivOf_mem hp a)
        simp only [sgn]
        convert this using 1; ring

theorem rmin_le_left (a b : ℚ) : rmin a b ≤ a := by
  unfold rmin; split_ifs with h <;> [exact le_refl _; exact le_of_lt (not_le.mp h)]

theorem rmin_le_right (a b : ℚ) : rmin a b ≤ b := by
  unfold rmin; split_ifs with h <;> [exact h; exact le_refl _]

theorem rmin_cast_le {a b : ℚ} {x : ℝ} (h : (a : ℝ) ≤ x ∨ (b : ℝ) ≤ x) : ((rmin a b : ℚ) : ℝ) ≤ x := by
  rcases h with h | h
  · exact le_trans (by exact_mod_cast rmin_le_left a b) h
  · exact le_trans (by exact_mod_cast rmin_le_right a b) h

/-- `e·v ≥ min(a·v, b·v)` for `e ∈ [a, b]`. -/
theorem mul_ge_ends {a b e v : ℝ} (ha : a ≤ e) (hb : e ≤ b) : a * v ≤ e * v ∨ b * v ≤ e * v := by
  rcases le_total 0 v with hv | hv
  · left; exact mul_le_mul_of_nonneg_right ha hv
  · right; exact mul_le_mul_of_nonpos_right hb hv

theorem mulLo_le {E V : Interval} {e v : ℝ} (he : InI E e) (hv : InI V v) :
    ((mulLo E V : ℚ) : ℝ) ≤ e * v := by
  obtain ⟨he1, he2⟩ := he
  obtain ⟨hv1, hv2⟩ := hv
  unfold mulLo
  have hlo : ((E.lo : ℚ) : ℝ) * ((V.lo : ℚ) : ℝ) ≤ e * v ∨ ((E.lo : ℚ) : ℝ) * ((V.hi : ℚ) : ℝ) ≤ e * v ∨
      ((E.hi : ℚ) : ℝ) * ((V.lo : ℚ) : ℝ) ≤ e * v ∨ ((E.hi : ℚ) : ℝ) * ((V.hi : ℚ) : ℝ) ≤ e * v := by
    rcases mul_ge_ends (v := v) he1 he2 with h | h
    · rcases mul_ge_ends (v := ((E.lo : ℚ) : ℝ)) hv1 hv2 with h' | h'
      · left; linarith [mul_comm ((E.lo : ℚ) : ℝ) ((V.lo : ℚ) : ℝ), mul_comm ((E.lo : ℚ) : ℝ) v]
      · right; left; linarith [mul_comm ((E.lo : ℚ) : ℝ) ((V.hi : ℚ) : ℝ), mul_comm ((E.lo : ℚ) : ℝ) v]
    · rcases mul_ge_ends (v := ((E.hi : ℚ) : ℝ)) hv1 hv2 with h' | h'
      · right; right; left; linarith [mul_comm ((E.hi : ℚ) : ℝ) ((V.lo : ℚ) : ℝ), mul_comm ((E.hi : ℚ) : ℝ) v]
      · right; right; right; linarith [mul_comm ((E.hi : ℚ) : ℝ) ((V.hi : ℚ) : ℝ), mul_comm ((E.hi : ℚ) : ℝ) v]
  rcases hlo with h | h | h | h
  · exact rmin_cast_le (Or.inl (rmin_cast_le (Or.inl (by push_cast; exact h))))
  · exact rmin_cast_le (Or.inl (rmin_cast_le (Or.inr (by push_cast; exact h))))
  · exact rmin_cast_le (Or.inr (rmin_cast_le (Or.inl (by push_cast; exact h))))
  · exact rmin_cast_le (Or.inr (rmin_cast_le (Or.inr (by push_cast; exact h))))

theorem proc_mem {R : Ranges nx} {p : Params nx} (hp : p.In R) (pol : Pol) :
    InI (procR R pol).vt0 (p.proc pol).vt0 ∧ InI (procR R pol).eta (p.proc pol).eta := by
  obtain ⟨-, h1, h2, -, h4, h5, -⟩ := hp
  cases pol
  · exact ⟨h1, h2⟩
  · exact ⟨h4, h5⟩

theorem vtLo_le {N : Netlist n r nx} {R : Ranges nx} {p : Params nx} (hp : p.In R) (pol : Pol)
    (wl l : ℚ) {S : Interval} {vsb : ℝ} (hs : InI S vsb) :
    ((vtLo N R pol S : ℚ) : ℝ) ≤ Level1T.vt (devParams N p pol wl l) p.T vsb := by
  obtain ⟨⟨hv1, -⟩, he⟩ := proc_mem hp pol
  obtain ⟨hT1, hT2⟩ := hp.2.2.2.2.2.2.1
  have hm := mulLo_le he hs
  have hk : ((if 0 ≤ (N.tech pol).kappa then (N.tech pol).kappa * (R.T.hi - N.T0)
      else (N.tech pol).kappa * (R.T.lo - N.T0) : ℚ) : ℝ) ≥
      ((N.tech pol).kappa : ℝ) * (p.T - (N.T0 : ℝ)) := by
    split_ifs with h
    · have h' : (0 : ℝ) ≤ ((N.tech pol).kappa : ℝ) := by exact_mod_cast h
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hT2 h']
    · have h' : ((N.tech pol).kappa : ℝ) < 0 := by exact_mod_cast not_le.mp h
      push_cast
      nlinarith [mul_le_mul_of_nonpos_left hT1 h'.le]
  simp only [vtLo, Level1T.vt, devParams]
  push_cast at hk hm ⊢
  linarith

theorem volt_eq (N : Netlist n r nx) (p : Params nx) (cand : List (SrcVal nx)) (x : Node n r) :
    volt N p (candPt cand p) x = srcVal p (termVal N cand x) := by
  cases x with
  | gnd => simp [volt, termVal, srcVal]
  | rail j => rfl
  | free i => rfl

theorem offSide_sound {N : Netlist n r nx} {R : Ranges nx} {p : Params nx} (hp : p.In R)
    {pol : Pol} {g x b : SrcVal nx} {wl l : ℚ} (h : offSide N R pol g x b = true) :
    sgn pol * srcVal p g - sgn pol * srcVal p x ≤
      Level1T.vt (devParams N p pol wl l) p.T (sgn pol * srcVal p x - sgn pol * srcVal p b) := by
  simp only [offSide, decide_eq_true_eq] at h
  have h1 := (diffIv_mem hp pol g x).2
  have h2 := vtLo_le (N := N) hp pol wl l (S := diffIv R pol x b) (diffIv_mem hp pol x b)
  have h3 : ((diffIv R pol g x).hi : ℝ) ≤ ((vtLo N R pol (diffIv R pol x b) : ℚ) : ℝ) := by
    exact_mod_cast h
  linarith

theorem deadElemB_sound {N : Netlist n r nx} {R : Ranges nx} {cand : List (SrcVal nx)}
    {p : Params nx} (hp : p.In R) {e : Elem n r nx} (h : deadElemB N R cand e = true) :
    DeadElem N p (volt N p (candPt cand p)) e := by
  cases e with
  | mos _ _ pol d g s b wl l =>
      simp only [deadElemB, Bool.and_eq_true] at h
      simp only [DeadElem, volt_eq]
      exact ⟨offSide_sound hp h.1, offSide_sound hp h.2⟩
  | res _ a b _ =>
      simp only [deadElemB, decide_eq_true_eq] at h
      simp only [DeadElem, volt_eq, h]
  | isrc _ _ _ val =>
      simp only [deadElemB, decide_eq_true_eq] at h
      simp [DeadElem, h, srcVal]
  | cap => trivial

theorem rangesNonempty_sound {R : Ranges nx} (h : rangesNonempty R = true) :
    ∃ p : Params nx, p.In R := by
  simp only [rangesNonempty, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨⟨R.nmos.mucox.lo, R.nmos.vt0.lo, R.nmos.eta.lo⟩,
    ⟨R.pmos.mucox.lo, R.pmos.vt0.lo, R.pmos.eta.lo⟩, R.T.lo, fun k => (extRange R k).lo⟩,
    ⟨le_refl _, by dsimp only; exact_mod_cast h1⟩, ⟨le_refl _, by dsimp only; exact_mod_cast h2⟩,
    ⟨le_refl _, by dsimp only; exact_mod_cast h3⟩, ⟨le_refl _, by dsimp only; exact_mod_cast h4⟩,
    ⟨le_refl _, by dsimp only; exact_mod_cast h5⟩, ⟨le_refl _, by dsimp only; exact_mod_cast h6⟩,
    ⟨le_refl _, by dsimp only; exact_mod_cast h7⟩, fun k => ⟨le_refl _, ?_⟩⟩
  show (((extRange R k).lo : ℚ) : ℝ) ≤ (((extRange R k).hi : ℚ) : ℝ)
  unfold extRange
  rcases hI : R.ext[k.val]? with _ | I
  · simp
  · exact_mod_cast h8 I (List.mem_of_getElem? hI)

/-- **Soundness of the dead-state check.** If `checkDead N R cand = true`, the ranges contain a
parameter point, and at every parameter point `p` of `R` the candidate point `candPt cand p` is a
DC solution of `N` in which every MOS carries exactly 0 µA. -/
theorem checkDead_sound (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx))
    (h : checkDead N R cand = true) :
    (∃ p : Params nx, p.In R) ∧
      ∀ p : Params nx, p.In R →
        IsDCSolution N p (candPt cand p) ∧ OffAt N p 0 (candPt cand p) := by
  simp only [checkDead, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hne⟩, hall⟩ := h
  exact ⟨rangesNonempty_sound hne, fun p hp =>
    dead_isDCSolution fun e he => deadElemB_sound hp (hall e he)⟩

/-- **Two DC solutions.** If every parameter point of `R` has a DC solution meeting the spec `Sp`
(e.g. from a generated `dc` theorem), the dead-state check passes, and the candidate lies outside
`Sp`'s windows at some node (`apartDC`), then at every parameter point there are two different
DC solutions: the first meets `Sp` (windows, overdrive, headroom), the second is the candidate
point `candPt cand p`, where every MOS current is exactly 0. -/
theorem two_states_of {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n}
    {cand : List (SrcVal nx)}
    (hdc : ∀ p : Params nx, p.In R → ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v)
    (hd : checkDead N R cand = true) (ha : apartDC Sp R cand = true) :
    ∀ p : Params nx, p.In R → ∃ v v' : Fin n → ℝ, v ≠ v' ∧ IsDCSolution N p v ∧
      MeetsSpec N Sp p v ∧ IsDCSolution N p v' ∧ OffAt N p 0 v' ∧ v' = candPt cand p := by
  intro p hp
  obtain ⟨v, hv, hspec⟩ := hdc p hp
  obtain ⟨hdv, hoff⟩ := (checkDead_sound N R cand hd).2 p hp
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

end NetSound
