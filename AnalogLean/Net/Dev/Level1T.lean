import AnalogLean.Net.Dev.Contract

/-!
# The Level1T device contract

`NetSound.level1tContract : Contract level1tModel level1t`: the checker record's formulas
(`NetCheck.Dev.level1t`) are sound for the reference model (`Net.level1tModel`). Every field is
an existing lemma of `Region.lean` / `Sound/Device.lean` restated on a device's inputs
(`DevInOK`) instead of a netlist pass.
-/

namespace NetSound

open NetCheck NetCheck.Dev Net Filter Topology

theorem forall₂_getD {α β : Type} {R : α → β → Prop} {d1 : α} {d2 : β} (hd : R d1 d2) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ i, R (l1.getD i d1) (l2.getD i d2)
  | [], [], _, _ => by simpa using hd
  | _ :: _, _ :: _, .cons h hs, 0 => by simpa using h
  | _ :: _, _ :: _, .cons _ hs, i + 1 => by simpa using forall₂_getD hd hs i

section Forms

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}

theorem l1vt_ok (hok : ArOK ar σ Lb G) {vt0 Tm eta vsb : α} {a t e v κ : ℝ} {tv : TechVal α}
    (hkp : TechValOK G tv κ) (h0 : G vt0 a) (hT : G Tm t) (he : G eta e) (hv : G vsb v) :
    G (l1vt ar vt0 Tm eta vsb tv) (a - κ * t + e * v) := by
  cases tv with
  | q k =>
    have := vtForm_ok hok k h0 hT he hv
    simp only [TechValOK] at hkp
    rw [← hkp]; exact this
  | f K =>
    simp only [TechValOK] at hkp
    exact G_congr (hok.add (hok.sub h0 (hok.mul hkp hT)) (hok.mul he hv)) (by ring)

theorem l1lam_ok (hok : ArOK ar σ Lb G) {di : DevIn α} {v : ℝ}
    (hv : TechValOK G (di.tc.getD 1 (.q 0)) v) (hl : 0 < di.l) :
    LamOK ar G (l1lam ar di) (v / (di.l : ℝ)) := by
  have hln : (0 : ℤ) < di.l.num := Rat.num_pos.mpr hl
  have hlnr : (0 : ℝ) < di.l.num := by exact_mod_cast hln
  have hld : (0 : ℝ) < di.l.den := by exact_mod_cast di.l.den_pos
  unfold l1lam
  cases h : di.tc.getD 1 (.q 0) with
  | q q =>
    rw [h] at hv
    simp only [TechValOK] at hv
    simp only [LamOK]
    refine ⟨mul_pos (by exact_mod_cast q.den_pos) hln, ?_⟩
    rw [← hv, Rat.cast_def q, Rat.cast_def di.l]
    push_cast
    field_simp
  | f F =>
    rw [h] at hv
    simp only [TechValOK] at hv
    simp only [LamOK]
    refine G_congr (hok.scale _ hln hv) ?_
    rw [Rat.cast_def di.l]
    push_cast
    field_simp

end Forms

/-- The Level1T contract. -/
noncomputable def level1tContract : Contract level1tModel level1t where
  nq_eq := rfl
  rv P T b := (b.vgs - Level1T.vt P T b.vsb, b.vds)
  guard := regionGuard
  br := regionId
  gm := regionGm
  gds := regionGds
  gsb := regionGsb
  br_cutoff _ _ _ := rfl
  gm_cutoff _ _ _ := rfl
  gds_cutoff _ _ _ := rfl
  gsb_cutoff _ _ _ := by simp [regionGsb, regionGm]
  br_deriv P T b tag := regionId_hasFDerivAt P T b tag
  cur_eventuallyEq P pol tag T fd fg fs fb hd hg hs hb x0 h :=
    mosDrainCur_eventuallyEq P pol tag T fd fg fs fb hd hg hs hb x0 h
  forms_ok := by
    intro α ar σ Lb G hok di s tc T0 T vd vg vs vb h
    have h0 : TechValOK G (TechVal.q 0) 0 := by simp [TechValOK]
    have hkp : TechValOK G (di.tc.getD 0 (.q 0)) (tc.getD 0 0) := forall₂_getD h0 h.tc 0
    have hlm : TechValOK G (di.tc.getD 1 (.q 0)) (tc.getD 1 0) := forall₂_getD h0 h.tc 1
    set P : Level1T.Params := level1tModel.bind s tc di.wl di.l T0 with hP
    set b := orientedBias di.pol vd vg vs vb
    obtain ⟨b1, b2, b3⟩ := biasForms_ok hok di.pol h.xd h.xg h.xs h.xb
    have hvt := l1vt_ok hok hkp (h.P 1 (by decide)) h.tm (h.P 2 (by decide)) b3
    have hd : G (level1t.dv ar di).1 (b.vgs - Level1T.vt P T b.vsb) :=
      G_congr (hok.sub b1 hvt) (by simp [P, level1tModel, Level1T.vt, b])
    have hv : G (level1t.dv ar di).2 b.vds := b2
    refine ⟨hd, hv, fun tag htag => ?_⟩
    have hk : G (kForm ar (di.P.getD 0 ar.zero) (di.Dv.getD 0 ar.zero) di.wl)
        (Level1T.kT P T) := by
      refine G_congr (hok.scale _ (by exact_mod_cast di.wl.den_pos)
        (hok.mul (h.P 0 (by decide)) h.th)) ?_
      simp only [Level1T.kT, P, level1tModel]
      rw [Rat.cast_def di.wl]; push_cast; ring
    have hl : LamOK ar G (l1lam ar di) P.lam := l1lam_ok hok hlm h.l_pos
    have hs : G (sForm ar (level1t.dv ar di).2 (l1lam ar di)) (1 + P.lam * b.vds) :=
      sForm_ok hok hl hv
    obtain ⟨hgm, hgds⟩ := devG_ok hok P T b htag hl hk hd hv hs
    refine ⟨devI_ok hok P T b htag hk hd hv hs, hgm, hgds, ?_⟩
    exact gsb_ok hok P T b tag (G_congr (h.P 2 (by decide)) rfl) hgm
  guards_ok := by
    intro σ hσ L0 dv P T b tag hd hv hg
    exact guards_sound hσ hd hv hg
  spec_ok := by
    intro σ hσ L0 dv P T b dmin margin hd hv hs
    simp only [level1t, l1spec, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hdl := Form.lo_le hσ hd.1
    have hsub := Form.lo_le hσ (Form.sub_encl (hv.2.trans hd.2.symm) hv.1 hd.1)
    have f1 : ofFx dmin ≤ ofFx dv.1.lo := ofFx_le.mpr hs.1
    have f2 : ofFx margin ≤ ofFx (dv.2.sub dv.1).lo := ofFx_le.mpr hs.2
    refine ⟨?_, ?_⟩
    · simp only [level1tModel, Level1T.device]
      exact f1.trans hdl
    · simp only [level1tModel, Level1T.device]
      have := f2.trans hsub
      simp only at this
      linarith

end NetSound
