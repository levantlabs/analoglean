import AnalogLean.Net.Dev.DeadSem
import AnalogLean.Net.Sound.Dead
import NetCheck.Dev.Dead

/-!
# Dead-state check over a device model: contract and soundness

`NetSound.ContractD M C`: the obligation of a dead-state checker record `C` against a trusted
model `M` (`off_cur`: a passing off rule means the model's channel current is exactly zero for
every value its inputs enclose). With it, `NetSound.checkDeadD_soundM`: a passing generic check
gives, at every parameter point, a DC solution under `M` with every MOS current exactly zero
(`IsDCSolutionM ∧ OffAtM … 0`). `level1tContractD` is the reference instance (from `chanCur_off`
and the threshold lower bound `vtLoQ_le`), and `checkDead_sound_level1tD` re-derives
`checkDead_sound`'s statement from the generic theorem.

Everything above the device (resistors, current sources, the candidate point, the intervals of
terminal differences, non-empty ranges) reuses the lemmas of `Sound/Dead.lean`.
-/

namespace NetSound

open Net NetCheck NetCheck.Dead NetCheck.Dev

variable {n r nx : ℕ}

/-- A tech value encloses a real: an exact rational equal to it, or an interval containing it. -/
def TechQOK : TechQ → ℝ → Prop
  | .q x, v => (x : ℝ) = v
  | .iv I, v => InI I v

/-- A device input encloses the device's data: the four oriented differences, the process slots
`s`, the temperature `T` and the tech values `tc`. -/
structure DevInQOK (di : DevInQ) (s : ℕ → ℝ) (tc : List ℝ) (T vd vg vs vb : ℝ) : Prop where
  gs : InI di.gs (vg - vs)
  gd : InI di.gd (vg - vd)
  sb : InI di.sb (vs - vb)
  db : InI di.db (vd - vb)
  slots : ∀ j, InI (di.slots.getD j ⟨0, 0⟩) (s j)
  T : InI di.T T
  tc : List.Forall₂ TechQOK di.tc tc

/-- The dead-state contract of a checker record against a model. -/
structure ContractD (M : DevModel) (C : DevCheckD) : Prop where
  nq_eq : C.nq = M.nq
  /-- a passing off rule: the model's channel current is exactly zero on every enclosed value -/
  off_cur : ∀ (di : DevInQ) (s : ℕ → ℝ) (tc : List ℝ) (T vd vg vs vb : ℝ),
    C.offQ di = true → DevInQOK di s tc T vd vg vs vb →
      M.cur (M.bind s tc di.wl di.l ((di.T0 : ℚ) : ℝ)) T vd vg vs vb = 0

/-! ## The device inputs enclose the semantics' values -/

theorem techQ_ok {R : Ranges nx} {p : Params nx} (hp : p.In R) (a : SrcVal nx) :
    TechQOK (techQ R a) (srcVal p a) := by
  cases a with
  | const c => rfl
  | ext k =>
      have h := ivOf_mem hp (.ext k)
      exact h

theorem techIvs_ok {N : Netlist n r nx} {R : Ranges nx} {p : Params nx} (hp : p.In R)
    (nq : ℕ) (pol : Pol) :
    List.Forall₂ TechQOK (techIvs nq N R pol) (techVals nq N p pol) := by
  simp only [techIvs, techVals]
  refine List.Forall₂.cons rfl (List.Forall₂.cons (techQ_ok hp _) ?_)
  generalize (N.model pol).take nq = L
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a t ih => exact List.Forall₂.cons (techQ_ok hp a) ih

theorem slotIvs_ok {R : Ranges nx} {p : Params nx} (hp : p.In R) (pol : Pol) :
    ∀ j, InI ((slotIvs R pol).getD j ⟨0, 0⟩) (procSlots p pol j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hp
  intro j
  rcases j with _ | _ | _ | j
  · cases pol <;> assumption
  · cases pol <;> assumption
  · cases pol <;> assumption
  · simp [slotIvs, procSlots, InI]

theorem devInQ_ok (C : DevCheckD) {N : Netlist n r nx} {R : Ranges nx} {p : Params nx}
    (hp : p.In R) (cand : List (SrcVal nx)) (pol : Pol) (d g s b : Node n r) (wl l : ℚ) :
    let V := volt N p (candPt cand p)
    DevInQOK (devInQ C N R cand pol d g s b wl l) (procSlots p pol) (techVals C.nq N p pol) p.T
      (sgn pol * V d) (sgn pol * V g) (sgn pol * V s) (sgn pol * V b) := by
  intro V
  simp only [V, volt_eq]
  exact { gs := diffIv_mem hp pol _ _, gd := diffIv_mem hp pol _ _, sb := diffIv_mem hp pol _ _,
          db := diffIv_mem hp pol _ _, slots := slotIvs_ok hp pol, T := hp.2.2.2.2.2.2.1,
          tc := techIvs_ok hp C.nq pol }

/-! ## Dead elements under a model (proof side) -/

/-- Element `e` carries no current at terminal voltages `V` under model `Md`. Not trusted: the
theorem states `IsDCSolutionM ∧ OffAtM`. -/
def DeadElemM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (V : Node n r → ℝ) :
    Elem n r nx → Prop
  | .mos _ _ pol d g s b wl l =>
      mosDrainCurM Md (devP Md N p pol wl l) pol p.T (V d) (V g) (V s) (V b) = 0
  | .res _ a b _ => V a = V b
  | .isrc _ _ _ val => srcVal p val = 0
  | .cap .. => True

theorem elemOutM_dead {Md : DevModel} {N : Netlist n r nx} {p : Params nx} {V : Node n r → ℝ}
    {i : Fin n} {e : Elem n r nx} (h : DeadElemM Md N p V e) : elemOutM Md N p V i e = 0 := by
  cases e with
  | mos _ _ pol d g s b wl l =>
      simp only [DeadElemM] at h
      simp only [elemOutM, h]
      split_ifs <;> simp
  | res _ a b g =>
      simp only [DeadElemM] at h
      simp only [elemOutM, h, sub_self, mul_zero]
      split_ifs <;> simp
  | isrc _ a b val =>
      simp only [DeadElemM] at h
      simp only [elemOutM, h]
      split_ifs <;> simp
  | cap => rfl

theorem mosCurM_dead {Md : DevModel} {N : Netlist n r nx} {p : Params nx} {V : Node n r → ℝ}
    {e : Elem n r nx} (h : DeadElemM Md N p V e) : mosCurM Md N p V e = 0 := by
  cases e with
  | mos _ _ pol d g s b wl l => exact h
  | _ => rfl

theorem dead_isDCSolutionM {Md : DevModel} {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    (h : ∀ e ∈ N.elems, DeadElemM Md N p (volt N p v) e) :
    IsDCSolutionM Md N p v ∧ OffAtM Md N p 0 v := by
  refine ⟨fun i => ?_, fun e he => by rw [mosCurM_dead (h e he), abs_zero]⟩
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact elemOutM_dead (h e he)

theorem deadElemBD_sound {Md : DevModel} {C : DevCheckD} (Kt : ContractD Md C)
    {N : Netlist n r nx} {R : Ranges nx} {cand : List (SrcVal nx)} {p : Params nx} (hp : p.In R)
    {e : Elem n r nx} (h : deadElemBD C N R cand e = true) :
    DeadElemM Md N p (volt N p (candPt cand p)) e := by
  cases e with
  | mos _ _ pol d g s b wl l =>
      simp only [deadElemBD] at h
      have hok := devInQ_ok C (N := N) hp cand pol d g s b wl l
      rw [Kt.nq_eq] at hok
      have h0 := Kt.off_cur _ _ _ _ _ _ _ _ h hok
      simp only [DeadElemM, mosDrainCurM, devP]
      simp only [devInQ] at h0
      rw [h0, mul_zero]
  | res nm a b g =>
      exact deadElemB_sound (N := N) (cand := cand) hp (e := .res nm a b g) h
  | isrc nm a b val =>
      exact deadElemB_sound (N := N) (cand := cand) hp (e := .isrc nm a b val) h
  | cap => trivial

/-- **Soundness of the generic dead-state check.** If `checkDeadD C N R cand = true` and `C`
meets the dead-state contract against `Md`, the ranges contain a parameter point, and at every
parameter point `p` of `R` the candidate point is a DC solution under `Md` in which every MOS
carries exactly 0 µA. -/
theorem checkDeadD_soundM {Md : DevModel} {C : DevCheckD} (Kt : ContractD Md C)
    (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx))
    (h : checkDeadD C N R cand = true) :
    (∃ p : Params nx, p.In R) ∧
      ∀ p : Params nx, p.In R →
        IsDCSolutionM Md N p (candPt cand p) ∧ OffAtM Md N p 0 (candPt cand p) := by
  simp only [checkDeadD, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hne⟩, hall⟩ := h
  exact ⟨rangesNonempty_sound hne, fun p hp =>
    dead_isDCSolutionM fun e he => deadElemBD_sound Kt hp (hall e he)⟩

/-- **Two DC solutions under a model** (`two_states_of` over `Md`). -/
theorem two_states_ofM {Md : DevModel} {C : DevCheckD} (Kt : ContractD Md C)
    {N : Netlist n r nx} {R : Ranges nx} {Sp : Spec n} {cand : List (SrcVal nx)}
    (hdc : ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v)
    (hd : checkDeadD C N R cand = true) (ha : apartDC Sp R cand = true) :
    ∀ p : Params nx, p.In R → ∃ v v' : Fin n → ℝ, v ≠ v' ∧ IsDCSolutionM Md N p v ∧
      MeetsSpecM Md N Sp p v ∧ IsDCSolutionM Md N p v' ∧ OffAtM Md N p 0 v' ∧
      v' = candPt cand p := by
  intro p hp
  obtain ⟨v, hv, hspec⟩ := hdc p hp
  obtain ⟨hdv, hoff⟩ := (checkDeadD_soundM Kt N R cand hd).2 p hp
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

/-! ## The reference instance -/

/-- `Level1T`'s threshold at an enclosed point is at least `vtLoQ`. The one `Level1T` fact about
the threshold this file uses. -/
theorem vtLoQ_le {di : DevInQ} {P : Level1T.Params} {k : ℚ} {T : ℝ} {S : Interval} {vsb : ℝ}
    (hs1 : InI (di.slots.getD 1 ⟨0, 0⟩) P.vt0) (hs2 : InI (di.slots.getD 2 ⟨0, 0⟩) P.eta)
    (hkap : P.kappa = (k : ℝ)) (hT0 : P.T0 = ((di.T0 : ℚ) : ℝ))
    (hT : InI di.T T) (hS : InI S vsb) :
    ((vtLoQ di k S : ℚ) : ℝ) ≤ Level1T.vt P T vsb := by
  obtain ⟨hv1, -⟩ := hs1
  obtain ⟨hT1, hT2⟩ := hT
  have hm := mulLo_le hs2 hS
  have hk : ((if 0 ≤ k then k * (di.T.hi - di.T0) else k * (di.T.lo - di.T0) : ℚ) : ℝ) ≥
      (k : ℝ) * (T - (di.T0 : ℝ)) := by
    split_ifs with h
    · have h' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hT2 h']
    · have h' : (k : ℝ) < 0 := by exact_mod_cast not_le.mp h
      push_cast
      nlinarith [mul_le_mul_of_nonpos_left hT1 h'.le]
  simp only [vtLoQ, Level1T.vt, hkap, hT0]
  push_cast at hk hm ⊢
  linarith

theorem level1tContractD : ContractD level1tModel level1tD where
  nq_eq := rfl
  off_cur := by
    intro di s tc T vd vg vs vb h hok
    simp only [level1tD] at h
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      -- κ: the head tech value is the exact `k`, and it is `tc`'s head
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
      exact chanCur_off (by linarith) (by linarith)
    · exact absurd h (by simp)

/-- `checkDead_sound`'s statement, re-derived from the generic theorem at the reference record
(bridge `checkDead_level1tD`, `Iff.rfl` of the semantics). -/
theorem checkDead_sound_level1tD (N : Netlist n r nx) (R : Ranges nx) (cand : List (SrcVal nx))
    (h : checkDead N R cand = true) :
    (∃ p : Params nx, p.In R) ∧
      ∀ p : Params nx, p.In R →
        IsDCSolution N p (candPt cand p) ∧ OffAt N p 0 (candPt cand p) :=
  checkDeadD_soundM level1tContractD N R cand (by rw [checkDead_level1tD]; exact h)

end NetSound
