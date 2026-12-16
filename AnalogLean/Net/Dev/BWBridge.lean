import AnalogLean.Net.Dev.StabSem

/-!
# Bandwidth under a device model: the bridge to the reference model (proof side)

`MeetsBW2M level1tModel level1tCap` is `MeetsBW2` (`meetsBW2M_level1t`): at the reference model
the admissible pairs `(C, c_u)` of `CapAdmUM` are `CapAdmU`'s (`capAdmUM_level1t`). The pieces:
the source-coupling stamp of Meyer's terminal matrix is the three two-terminal `stampU`s
(`termStampU_meyerTerm`, as `termStampM_meyerTerm`), so an element's two stamps of a choice
`meyerTerm c` are `meyerM` and `meyerU` of `c` (`elemAdmM_level1t_fwd2`, `_bwd2`), and one
choice list is carried across with both sums (`forall₂_transfer2`).
-/

namespace Net

open NetCheck Matrix

variable {n r nx : ℕ}

/-- The source-coupling stamp of Meyer's terminal matrix is the three two-terminal stamps. -/
theorem termStampU_meyerTerm (N : Netlist n r nx) (k : Fin nx) (dn gn sn bn : Node n r)
    (c : ℝ × ℝ × ℝ) :
    termStampU N k ![dn, gn, sn, bn] (meyerTerm c) =
      stampU N k gn sn c.1 + stampU N k gn dn c.2.1 + stampU N k gn bn c.2.2 := by
  funext i
  simp only [termStampU, meyerTerm, capPat, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, stampU, Pi.add_apply]
  simp
  ring

/-- A MOS's source-coupling stamp of Meyer's matrix is `meyerU`'s (acting orientation). -/
theorem elemStampU_meyer_mos (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (nm : String) (md : ModelId) (pol : Pol) (d g s b : Node n r) (wl l : ℚ) (c : ℝ × ℝ × ℝ) :
    elemStampU N p v k (.mos nm md pol d g s b wl l) (meyerTerm c) =
      meyerU N p v k (.mos nm md pol d g s b wl l) c := by
  simp only [elemStampU, actNodes, meyerU]
  split_ifs
  · exact termStampU_meyerTerm N k d g s b c
  · exact termStampU_meyerTerm N k s g d b c

theorem elemAdmM_level1t_fwd2 (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (e : Elem n r nx) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ElemAdmM level1tModel level1tCap N p v e M) :
    ∃ c, ElemAdm N p v e c ∧ elemStampM N p v e M = meyerM N p v e c ∧
      elemStampU N p v k e M = meyerU N p v k e c := by
  cases e with
  | mos nm md pol d g s b wl l =>
    obtain ⟨cg, hcg, c, hc, rfl⟩ := h
    have hcg' : capGeoOf 1 0 wl l (capVals N pol) [] = some cg := hcg
    rw [capGeoOf_cox] at hcg'
    cases Option.some.inj hcg'
    exact ⟨c, (meyerAdm_act_iff N p v nm md pol d g s b wl l c).mp hc,
      elemStampM_meyer_mos N p v nm md pol d g s b wl l c,
      elemStampU_meyer_mos N p v k nm md pol d g s b wl l c⟩
  | res => exact ⟨(0, 0, 0), rfl, by simp [elemStampM, meyerM], by simp [elemStampU, meyerU]⟩
  | isrc => exact ⟨(0, 0, 0), rfl, by simp [elemStampM, meyerM], by simp [elemStampU, meyerU]⟩
  | cap => exact ⟨(0, 0, 0), rfl, by simp [elemStampM, meyerM], by simp [elemStampU, meyerU]⟩

theorem elemAdmM_level1t_bwd2 (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (e : Elem n r nx) (c : ℝ × ℝ × ℝ) (h : ElemAdm N p v e c) :
    ∃ M, ElemAdmM level1tModel level1tCap N p v e M ∧ meyerM N p v e c = elemStampM N p v e M ∧
      meyerU N p v k e c = elemStampU N p v k e M := by
  cases e with
  | mos nm md pol d g s b wl l =>
    exact ⟨meyerTerm c, ⟨_, capGeoOf_cox N pol wl l,
      c, (meyerAdm_act_iff N p v nm md pol d g s b wl l c).mpr h, rfl⟩,
      (elemStampM_meyer_mos N p v nm md pol d g s b wl l c).symm,
      (elemStampU_meyer_mos N p v k nm md pol d g s b wl l c).symm⟩
  | res => exact ⟨0, rfl, by simp [elemStampM, meyerM], by simp [elemStampU, meyerU]⟩
  | isrc => exact ⟨0, rfl, by simp [elemStampM, meyerM], by simp [elemStampU, meyerU]⟩
  | cap => exact ⟨0, rfl, by simp [elemStampM, meyerM], by simp [elemStampU, meyerU]⟩

/-- Transfer of an element-wise choice along aligned lists, keeping both sums (the matrix
stamps and the source-coupling stamps of one choice list). -/
theorem forall₂_transfer2 {E α β : Type*} {R : E → α → Prop} {R' : E → β → Prop}
    (f : E → α → Matrix (Fin n) (Fin n) ℝ) (g : E → β → Matrix (Fin n) (Fin n) ℝ)
    (f' : E → α → Fin n → ℝ) (g' : E → β → Fin n → ℝ)
    (h : ∀ e a, R e a → ∃ b, R' e b ∧ f e a = g e b ∧ f' e a = g' e b) :
    ∀ {l : List E} {as : List α}, List.Forall₂ R l as →
      ∃ bs, List.Forall₂ R' l bs ∧
        ((l.zip as).map fun ea => f ea.1 ea.2).sum = ((l.zip bs).map fun eb => g eb.1 eb.2).sum ∧
        ((l.zip as).map fun ea => f' ea.1 ea.2).sum =
          ((l.zip bs).map fun eb => g' eb.1 eb.2).sum
  | [], [], .nil => ⟨[], .nil, rfl, rfl⟩
  | e :: l, a :: as, .cons hr hrest => by
    obtain ⟨b, hb, hfg, hfg'⟩ := h e a hr
    obtain ⟨bs, hbs, hsum, hsum'⟩ := forall₂_transfer2 f g f' g' h hrest
    exact ⟨b :: bs, .cons hb hbs,
      by simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hfg, hsum],
      by simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hfg', hsum']⟩

/-- **At the reference model the admissible pairs are `CapAdmU`'s.** -/
theorem capAdmUM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (C : Matrix (Fin n) (Fin n) ℝ) (cu : Fin n → ℝ) :
    CapAdmUM level1tModel level1tCap N p v k C cu ↔ CapAdmU N p v k C cu := by
  constructor
  · rintro ⟨Ms, hF, rfl, rfl⟩
    obtain ⟨cs, hcs, hsum, hsum'⟩ := forall₂_transfer2 (R' := ElemAdm N p v)
      (elemStampM N p v) (meyerM N p v) (elemStampU N p v k) (meyerU N p v k)
      (elemAdmM_level1t_fwd2 N p v k) hF
    exact ⟨cs, hcs, by rw [hsum]; rfl, by rw [hsum']⟩
  · rintro ⟨cs, hF, rfl, rfl⟩
    obtain ⟨Ms, hMs, hsum, hsum'⟩ := forall₂_transfer2
      (R' := ElemAdmM level1tModel level1tCap N p v)
      (meyerM N p v) (elemStampM N p v) (meyerU N p v k) (elemStampU N p v k)
      (elemAdmM_level1t_bwd2 N p v k) hF
    exact ⟨Ms, hMs, by rw [← hsum]; rfl, by rw [← hsum']⟩

theorem capAdmUM_level1t_eq (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx) :
    CapAdmUM level1tModel level1tCap N p v k = CapAdmU N p v k := by
  funext C cu
  exact propext (capAdmUM_level1t N p v k C cu)

/-- **At the reference model `MeetsBW2M` is `MeetsBW2`.** -/
theorem meetsBW2M_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (o : Fin n) (f : ℝ) (a b : ℚ) :
    MeetsBW2M level1tModel level1tCap N p v k o f a b ↔ MeetsBW2 N p v k o f a b := by
  simp only [MeetsBW2M, MeetsBW2, capAdmUM_level1t_eq]
  exact Iff.rfl

end Net
