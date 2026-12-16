import AnalogLean.Net.Dev.Level1T
import AnalogLean.Net.Dev.Models.Level1BD
import NetCheck.Dev.Level1BD

/-!
# The Level1BD device contract

`NetSound.level1bdContract : Contract Net.Dev.Level1BD.model NetCheck.Dev.level1bd`. The region
values are `(vdsat, vds)` of the model (`vdsat = d/m`, the trusted law's own boundary); the
checker's region form `u = d·(1/m)` (`bdOver`) encloses `vdsat` (`bdOver_ok`), so the guards and
specs on `(u, vds)` are statements about the model's `vdsat`. New against Level1T: the threshold
with DIBL (`σ·vds`), the region currents in `d` and `m`, their derivatives (`gds` gains `σ·gm`),
and the enclosures of the record's forms.
-/

namespace NetSound

open NetCheck NetCheck.Dev Net Filter Topology

namespace Level1BD

open Net.Dev.Level1BD

/-- The region guards on `(u, vds)`, `u` the saturation voltage. -/
def guardU (u v : ℝ) : Region → Prop
  | .cutoff => u < 0 ∧ 0 < v
  | .triode => 0 < v ∧ v < u
  | .sat => 0 < u ∧ u < v

theorem guardU.vds_pos {u v : ℝ} {tag : Region} (h : guardU u v tag) : 0 < v := by
  cases tag with
  | cutoff => exact h.2
  | triode => exact h.1
  | sat => exact h.1.trans h.2

/-- The region currents. -/
noncomputable def br (P : Net.Dev.Level1BD.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode => triId P T b
  | .sat => satId P T b

/-- `∂ br / ∂ d` (= `∂ br / ∂ vgs`). -/
noncomputable def gm (P : Net.Dev.Level1BD.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode => Level1T.kT P.base T * b.vds * (1 + P.base.lam * b.vds)
  | .sat => Level1T.kT P.base T * (ov P T b * recipM P) * (1 + P.base.lam * b.vds)

/-- `∂ br / ∂ vds = σ·gm + ∂ br / ∂ vds` at fixed `d`. -/
noncomputable def gds (P : Net.Dev.Level1BD.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode => P.sigma * gm P T b .triode +
      Level1T.kT P.base T * ((ov P T b - P.m * b.vds) * (1 + P.base.lam * b.vds) +
        (ov P T b * b.vds - P.m * (b.vds * b.vds) / 2) * P.base.lam)
  | .sat => P.sigma * gm P T b .sat +
      Level1T.kT P.base T * (ov P T b * (ov P T b * recipM P)) * P.base.lam / 2

/-- `∂ br / ∂ vsb = −η·gm`. -/
noncomputable def gsb (P : Net.Dev.Level1BD.Params) (T : ℝ) (b : Env.Bias) (tag : Region) : ℝ :=
  -(P.base.eta * gm P T b tag)

theorem br_hasFDerivAt (P : Net.Dev.Level1BD.Params) (T : ℝ) (b : Env.Bias) (tag : Region) :
    HasFDerivAt (fun x => br P T x tag) (biasDeriv (gm P T b tag) (gds P T b tag) (gsb P T b tag))
      b := by
  have h2 : HasFDerivAt (fun x : Env.Bias => x.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) b :=
    hasFDerivAt_snd
  have hv : HasFDerivAt (fun x : Env.Bias => x.2.1) _ b := h2.fst
  have hd : HasFDerivAt (fun x : Env.Bias =>
      x.1 - ((P.base.vt0 - P.base.kappa * (T - P.base.T0) + P.base.eta * x.2.2) -
        P.sigma * x.2.1)) _ b :=
    hasFDerivAt_fst.sub (((h2.snd.const_mul P.base.eta).const_add _).sub (hv.const_mul P.sigma))
  have hs : HasFDerivAt (fun x : Env.Bias => 1 + P.base.lam * x.2.1) _ b :=
    (hv.const_mul P.base.lam).const_add 1
  cases tag with
  | cutoff =>
    refine (hasFDerivAt_const (0 : ℝ) b).congr_fderiv ?_
    ext <;> simp [gm, gds, gsb]
  | triode =>
    have h := (((hd.mul hv).sub (((hv.mul hv).const_mul P.m).mul_const (1 / 2 : ℝ))).const_mul
      (Level1T.kT P.base T)).mul hs
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · show br P T x .triode = _
      simp only [br, triId, ov, vt, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt,
        Pi.mul_apply, Pi.sub_apply]
      try ring
    · ext <;> simp [gm, gds, gsb, ov, vt, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt] <;>
        ring
  | sat =>
    have h := (((hd.mul hd).const_mul (Level1T.kT P.base T / 2)).mul_const (recipM P)).mul hs
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · show br P T x .sat = _
      simp only [br, satId, ov, vt, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt,
        Pi.mul_apply, Pi.sub_apply]
      try ring
    · ext <;> simp [gm, gds, gsb, ov, vt, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt] <;>
        ring

theorem ov_pos_of_vdsat_pos (P : Net.Dev.Level1BD.Params) (T : ℝ) (b : Env.Bias)
    (h : 0 < vdsat P T b) : 0 < ov P T b :=
  pos_of_mul_pos_left h (recipM_pos P).le

theorem ov_neg_of_vdsat_neg (P : Net.Dev.Level1BD.Params) (T : ℝ) (b : Env.Bias)
    (h : vdsat P T b < 0) : ov P T b < 0 := by
  by_contra hc
  have : 0 ≤ vdsat P T b := mul_nonneg (not_lt.mp hc) (recipM_pos P).le
  linarith

theorem id_of_guard (P : Net.Dev.Level1BD.Params) (T : ℝ) (reg : Region) (b : Env.Bias)
    (h : guardU (vdsat P T b) b.vds reg) : id P T b = br P T b reg := by
  cases reg with
  | cutoff =>
    simp only [Net.Dev.Level1BD.id, br]
    rw [ite_eq_left (ov_neg_of_vdsat_neg P T b h.1).le]
  | triode => exact id_tri P T b h.1 h.2
  | sat => exact id_sat P T b (ov_pos_of_vdsat_pos P T b h.1) h.2.le

theorem guard_eventually {X : Type*} [TopologicalSpace X] (P : Net.Dev.Level1BD.Params) (T : ℝ)
    (reg : Region) (β : X → Env.Bias) (hβ : Continuous β) (x0 : X)
    (h : guardU (vdsat P T (β x0)) (β x0).vds reg) :
    ∀ᶠ x in 𝓝 x0, guardU (vdsat P T (β x)) (β x).vds reg := by
  have hcu : Continuous (fun x => vdsat P T (β x)) := by
    simp only [vdsat, ov, vt, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt]; fun_prop
  have hcv : Continuous (fun x => (β x).vds) := by simp only [Env.Bias.vds]; fun_prop
  cases reg with
  | cutoff =>
    filter_upwards [(isOpen_lt hcu continuous_const).mem_nhds h.1,
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hcv).mem_nhds h.2] with x hx hx'
    exact ⟨hx, hx'⟩
  | triode =>
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) hcv).mem_nhds h.1,
      (isOpen_lt hcv hcu).mem_nhds h.2] with x hx hx'
    exact ⟨hx, hx'⟩
  | sat =>
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) hcu).mem_nhds h.1,
      (isOpen_lt hcu hcv).mem_nhds h.2] with x hx hx'
    exact ⟨hx, hx'⟩

theorem cur_eventuallyEq {X : Type} [TopologicalSpace X] (P : Net.Dev.Level1BD.Params) (pol : Pol)
    (reg : Region) (T : ℝ) (fd fg fs fb : X → ℝ) (hd : Continuous fd) (hg : Continuous fg)
    (hs : Continuous fs) (hb : Continuous fb) (x0 : X)
    (h : guardU (vdsat P T (orientedBias pol (fd x0) (fg x0) (fs x0) (fb x0)))
      (orientedBias pol (fd x0) (fg x0) (fs x0) (fb x0)).vds reg) :
    (fun x => mosDrainCurM model P pol T (fd x) (fg x) (fs x) (fb x)) =ᶠ[𝓝 x0]
      fun x => sgn pol * br P T (orientedBias pol (fd x) (fg x) (fs x) (fb x)) reg := by
  set β : X → Env.Bias := fun x => orientedBias pol (fd x) (fg x) (fs x) (fb x) with hβdef
  have hβ : Continuous β := by
    simp only [hβdef, orientedBias]; fun_prop
  filter_upwards [guard_eventually P T reg β hβ x0 h] with x hx
  have hv := hx.vds_pos
  have hx' := id_of_guard P T reg _ hx
  simp only [hβdef, orientedBias, Env.Bias.vds] at hv hx'
  simp only [mosDrainCurM, model, cur, orientedBias]
  rw [ite_eq_left (by linarith), hx']

section Forms

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}

theorem bdTimes_ok (hok : ArOK ar σ Lb G) {X : α} {x v : ℝ} {tv : TechVal α}
    (hv : TechValOK G tv v) (hX : G X x) : G (bdTimes ar X tv) (v * x) := by
  cases tv with
  | q q =>
    simp only [TechValOK] at hv
    refine G_congr (hok.scale q.num (by exact_mod_cast q.den_pos) hX) ?_
    rw [← hv, Rat.cast_def q]; push_cast; ring
  | f F =>
    simp only [TechValOK] at hv
    exact hok.mul hv hX

theorem bdOver_ok (hok : ArOK ar σ Lb G) {X : α} {x v : ℝ} {tv : TechVal α}
    (hv : TechValOK G tv v) (hX : G X x) :
    G (bdOver ar X tv) (x * UFun.eval (.recip 0) v) := by
  cases tv with
  | q q =>
    simp only [TechValOK] at hv
    subst hv
    simp only [bdOver]
    split_ifs with h
    · have hd : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
      have hn : (0 : ℤ) < q.num := lt_of_lt_of_le hd h
      refine G_congr (hok.scale (q.den : ℤ) hn hX) ?_
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
        rw [Rat.cast_def q, le_div_iff₀ (by exact_mod_cast q.den_pos)]
        exact_mod_cast (by simpa using h)
      simp only [UFun.eval]
      rw [max_eq_left (by norm_num; linarith), Rat.cast_def q]
      push_cast
      field_simp
    · exact hok.mul hX (hok.una _ (hok.constQ q))
  | f F =>
    simp only [TechValOK] at hv
    exact hok.mul hX (hok.una _ hv)

end Forms

theorem guards_sound {σ : ℕ → ℝ} (hσ : Val σ) {L0 : ℕ} {dv : NetCheck.Form × NetCheck.Form}
    {u v : ℝ} {tag : Region} (hd : TubeG σ L0 dv.1 u) (hv : TubeG σ L0 dv.2 v)
    (hg : ∀ x ∈ guardLos tag dv, 0 < x) : guardU u v tag := by
  have hl : dv.1.a.length = dv.2.a.length := hd.2.trans hv.2.symm
  cases tag with
  | cutoff =>
    simp only [guardLos, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hg
    have h1 := pos_of_lo hσ (Form.neg_encl hd.1) hg.1
    exact ⟨by linarith, pos_of_lo hσ hv.1 hg.2⟩
  | triode =>
    simp only [guardLos, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hg
    have h2 := pos_of_lo hσ (Form.sub_encl hl hd.1 hv.1) hg.2.1
    exact ⟨pos_of_lo hσ hv.1 hg.2.2, by linarith⟩
  | sat =>
    simp only [guardLos, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hg
    have h2 := pos_of_lo hσ (Form.sub_encl hl.symm hv.1 hd.1) hg.2
    exact ⟨pos_of_lo hσ hd.1 hg.1, by linarith⟩

end Level1BD

open Level1BD Net.Dev.Level1BD in
/-- The Level1BD contract. -/
noncomputable def level1bdContract : Contract Net.Dev.Level1BD.model level1bd where
  nq_eq := rfl
  rv P T b := (Net.Dev.Level1BD.vdsat P T b, b.vds)
  guard P T b tag := guardU (Net.Dev.Level1BD.vdsat P T b) b.vds tag
  br := br
  gm := gm
  gds := gds
  gsb := gsb
  br_cutoff _ _ _ := rfl
  gm_cutoff _ _ _ := rfl
  gds_cutoff _ _ _ := rfl
  gsb_cutoff _ _ _ := by simp [gsb, gm]
  br_deriv P T b tag := br_hasFDerivAt P T b tag
  cur_eventuallyEq P pol tag T fd fg fs fb hd hg hs hb x0 h :=
    Level1BD.cur_eventuallyEq P pol tag T fd fg fs fb hd hg hs hb x0 h
  forms_ok := by
    intro α ar σ Lb G hok di s tc T0 T vd vg vs vb h
    have h0 : TechValOK G (TechVal.q 0) 0 := by simp [TechValOK]
    have hkp : TechValOK G (di.tc.getD 0 (.q 0)) (tc.getD 0 0) := forall₂_getD h0 h.tc 0
    have hlm : TechValOK G (di.tc.getD 1 (.q 0)) (tc.getD 1 0) := forall₂_getD h0 h.tc 1
    have hmm : TechValOK G (di.tc.getD 2 (.q 0)) (tc.getD 2 0) := forall₂_getD h0 h.tc 2
    have hsg : TechValOK G (di.tc.getD 3 (.q 0)) (tc.getD 3 0) := forall₂_getD h0 h.tc 3
    set P : Net.Dev.Level1BD.Params := Net.Dev.Level1BD.model.bind s tc di.wl di.l T0 with hP
    set b := orientedBias di.pol vd vg vs vb
    obtain ⟨b1, b2, b3⟩ := biasForms_ok hok di.pol h.xd h.xg h.xs h.xb
    have hvt := l1vt_ok hok hkp (h.P 1 (by decide)) h.tm (h.P 2 (by decide)) b3
    have hsv := bdTimes_ok hok hsg b2
    have hd : G (bdDev ar di) (ov P T b) :=
      G_congr (hok.sub b1 (hok.sub hvt hsv))
        (by simp [P, b, ov, vt, Net.Dev.Level1BD.model, level1tModel, Level1T.vt])
    have hu : G (level1bd.dv ar di).1 (Net.Dev.Level1BD.vdsat P T b) :=
      G_congr (bdOver_ok hok hmm hd) (by simp [P, Net.Dev.Level1BD.vdsat, recipM,
        Net.Dev.Level1BD.model])
    have hv : G (level1bd.dv ar di).2 b.vds := b2
    refine ⟨hu, hv, fun tag htag => ?_⟩
    have hk : G (bdK ar di) (Level1T.kT P.base T) := by
      refine G_congr (hok.scale _ (by exact_mod_cast di.wl.den_pos)
        (hok.mul (h.P 0 (by decide)) h.th)) ?_
      simp only [Level1T.kT, P, Net.Dev.Level1BD.model, level1tModel]
      rw [Rat.cast_def di.wl]; push_cast; ring
    have hl : LamOK ar G (l1lam ar di) P.base.lam := l1lam_ok hok hlm h.l_pos
    have hs : G (sForm ar (level1bd.dv ar di).2 (l1lam ar di)) (1 + P.base.lam * b.vds) :=
      sForm_ok hok hl hv
    have he : G (di.P.getD 2 ar.zero) P.base.eta := h.P 2 (by decide)
    have hm' : TechValOK G (di.tc.getD 2 (.q 0)) P.m := hmm
    have hs' : TechValOK G (di.tc.getD 3 (.q 0)) P.sigma := hsg
    cases tag with
    | cutoff => exact absurd rfl htag
    | sat =>
      have hgm := hok.mul (hok.mul hk hu) hs
      have hgl := satGds_ok hok hl (hok.mul hk (hok.mul hd hu))
      refine ⟨G_congr (hok.scale 1 (by norm_num) (hok.mul (hok.mul hk (hok.mul hd hu)) hs)) ?_,
        G_congr hgm ?_, G_congr (hok.add (bdTimes_ok hok hs' hgm) hgl) ?_,
        G_congr (hok.neg (hok.mul he hgm)) ?_⟩
      · simp only [br, satId, Net.Dev.Level1BD.vdsat]; push_cast; ring
      · simp only [gm, Net.Dev.Level1BD.vdsat]
      · simp only [gds, gm, Net.Dev.Level1BD.vdsat]
      · simp only [gsb, gm, Net.Dev.Level1BD.vdsat]
    | triode =>
      have hgm := hok.mul (hok.mul hk hv) hs
      have hq := hok.sub (hok.mul hd hv) (hok.scale 1 (den := 2) (by norm_num) (bdTimes_ok hok hm' (hok.sqr hv)))
      have hgl := hok.mul hk (hok.add (hok.mul (hok.sub hd (bdTimes_ok hok hm' hv)) hs)
        (lamAct_ok hok hl hq))
      refine ⟨G_congr (hok.mul (hok.mul hk hq) hs) ?_, G_congr hgm ?_,
        G_congr (hok.add (bdTimes_ok hok hs' hgm) hgl) ?_, G_congr (hok.neg (hok.mul he hgm)) ?_⟩
      · simp only [br, triId]; push_cast; ring
      · simp only [gm]
      · simp only [gds, gm]; push_cast; ring
      · simp only [gsb, gm]
  guards_ok := by
    intro σ hσ L0 dv P T b tag hd hv hg
    show guardU (Net.Dev.Level1BD.vdsat P T b) b.vds tag
    have hd' : TubeG σ L0 dv.1 (Net.Dev.Level1BD.vdsat P T b) := hd
    have hv' : TubeG σ L0 dv.2 b.vds := hv
    have hg' : ∀ x ∈ guardLos tag dv, 0 < x := hg
    exact NetSound.Level1BD.guards_sound hσ hd' hv' hg'
  spec_ok := by
    intro σ hσ L0 dv P T b dmin margin hd hv hs
    rw [show level1bd.spec = l1spec from rfl] at hs
    simp only [l1spec, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hdl := Form.lo_le hσ hd.1
    have hsub := Form.lo_le hσ (Form.sub_encl (hv.2.trans hd.2.symm) hv.1 hd.1)
    have f1 : ofFx dmin ≤ ofFx dv.1.lo := ofFx_le.mpr hs.1
    have f2 : ofFx margin ≤ ofFx (dv.2.sub dv.1).lo := ofFx_le.mpr hs.2
    refine ⟨?_, ?_⟩
    · exact f1.trans hdl
    · have := f2.trans hsub
      simp only at this
      show Net.Dev.Level1BD.vdsat P T b + ofFx margin ≤ b.vds
      linarith

end NetSound
