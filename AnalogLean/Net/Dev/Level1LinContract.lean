import AnalogLean.Net.Dev.Level1T
import AnalogLean.Net.Dev.Models.Level1Lin
import NetCheck.Dev.Level1Lin

/-!
# The Level1Lin device contract

`NetSound.level1linContract : Contract Net.Dev.Level1Lin.model NetCheck.Dev.level1lin`. The
threshold, region forms, guards and specs are `Level1T`'s (fields taken from
`level1tContract`); new are the region currents of the second law, their derivatives, the
local agreement with the piecewise current, and the enclosures of the checker's forms.
-/

namespace NetSound

open NetCheck NetCheck.Dev Net Filter Topology

namespace Level1Lin

open Net.Dev.Level1Lin

/-- The region currents. -/
noncomputable def br (P : Net.Dev.Level1Lin.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode => kT P T * ((b.vgs - Level1T.vt P.base T b.vsb) * b.vds - b.vds * b.vds / 2)
  | .sat => kT P T / 2 * ((b.vgs - Level1T.vt P.base T b.vsb) * (b.vgs - Level1T.vt P.base T b.vsb)) *
      (1 + P.base.lam * (b.vds - (b.vgs - Level1T.vt P.base T b.vsb)))

/-- `∂ br / ∂ vgs`. -/
noncomputable def gm (P : Net.Dev.Level1Lin.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode => kT P T * b.vds
  | .sat => kT P T * (b.vgs - Level1T.vt P.base T b.vsb) *
      (1 + P.base.lam * (b.vds - (b.vgs - Level1T.vt P.base T b.vsb))) -
      kT P T * ((b.vgs - Level1T.vt P.base T b.vsb) * (b.vgs - Level1T.vt P.base T b.vsb)) * P.base.lam / 2

/-- `∂ br / ∂ vds`. -/
noncomputable def gds (P : Net.Dev.Level1Lin.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode => kT P T * (b.vgs - Level1T.vt P.base T b.vsb - b.vds)
  | .sat => kT P T * ((b.vgs - Level1T.vt P.base T b.vsb) * (b.vgs - Level1T.vt P.base T b.vsb)) * P.base.lam / 2

/-- `∂ br / ∂ vsb = −η·gm`. -/
noncomputable def gsb (P : Net.Dev.Level1Lin.Params) (T : ℝ) (b : Env.Bias) (tag : Region) : ℝ :=
  -(P.base.eta * gm P T b tag)

theorem br_hasFDerivAt (P : Net.Dev.Level1Lin.Params) (T : ℝ) (b : Env.Bias) (tag : Region) :
    HasFDerivAt (fun x => br P T x tag) (biasDeriv (gm P T b tag) (gds P T b tag) (gsb P T b tag))
      b := by
  have h2 : HasFDerivAt (fun x : Env.Bias => x.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) b :=
    hasFDerivAt_snd
  have hd : HasFDerivAt (fun x : Env.Bias =>
      x.1 - (P.base.vt0 - P.base.kappa * (T - P.base.T0) + P.base.eta * x.2.2)) _ b :=
    hasFDerivAt_fst.sub ((h2.snd.const_mul P.base.eta).const_add _)
  have hv : HasFDerivAt (fun x : Env.Bias => x.2.1) _ b := h2.fst
  cases tag with
  | cutoff =>
    refine (hasFDerivAt_const (0 : ℝ) b).congr_fderiv ?_
    ext <;> simp [gm, gds, gsb]
  | triode =>
    have h := ((hd.mul hv).sub ((hv.mul hv).mul_const (1 / 2 : ℝ))).const_mul (kT P T)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · show br P T x .triode = _
      simp only [br, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt, Pi.mul_apply,
        Pi.sub_apply]
      ring
    · ext <;> simp [gm, gds, gsb, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt] <;>
        first | ring1 | (left; ring1)
  | sat =>
    have h := ((hd.mul hd).const_mul (kT P T / 2)).mul ((hv.sub hd).const_mul P.base.lam |>.const_add 1)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · show br P T x .sat = _
      simp only [br, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt, Pi.mul_apply,
        Pi.sub_apply]
    · ext <;> simp [gm, gds, gsb, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt] <;> ring1

theorem id_of_guard (P : Net.Dev.Level1Lin.Params) (T : ℝ) (reg : Region) (b : Env.Bias)
    (h : regionGuard P.base T b reg) : id P T b = br P T b reg := by
  cases reg with
  | cutoff =>
    simp only [Net.Dev.Level1Lin.id, br]
    rw [ite_eq_left h.1.le]
  | triode =>
    simp only [Net.Dev.Level1Lin.id, br]
    rw [ite_eq_right (by linarith [h.1, h.2]), ite_eq_left h.2]
  | sat =>
    simp only [Net.Dev.Level1Lin.id, br]
    rw [ite_eq_right (not_le.mpr h.1), ite_eq_right (not_lt.mpr h.2.le)]

theorem cur_eventuallyEq {X : Type} [TopologicalSpace X] (P : Net.Dev.Level1Lin.Params) (pol : Pol)
    (reg : Region) (T : ℝ) (fd fg fs fb : X → ℝ) (hd : Continuous fd) (hg : Continuous fg)
    (hs : Continuous fs) (hb : Continuous fb) (x0 : X)
    (h : regionGuard P.base T (orientedBias pol (fd x0) (fg x0) (fs x0) (fb x0)) reg) :
    (fun x => mosDrainCurM model P pol T (fd x) (fg x) (fs x) (fb x)) =ᶠ[𝓝 x0]
      fun x => sgn pol * br P T (orientedBias pol (fd x) (fg x) (fs x) (fb x)) reg := by
  set β : X → Env.Bias := fun x => orientedBias pol (fd x) (fg x) (fs x) (fb x) with hβdef
  have hβ : Continuous β := by
    simp only [hβdef, orientedBias]; fun_prop
  filter_upwards [regionGuard_eventually P.base T reg β hβ x0 h] with x hx
  have hv := hx.vds_pos
  have hx' := id_of_guard P T reg _ hx
  simp only [hβdef, orientedBias, Env.Bias.vds] at hv hx'
  simp only [mosDrainCurM, model, cur, orientedBias]
  rw [ite_eq_left (by linarith), hx']

section Forms

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}

theorem llSTm_ok (hok : ArOK ar σ Lb G) {di : DevIn α} {sv tm : ℝ}
    (hs : TechValOK G (di.tc.getD 2 (.q 0)) sv) (htm : G (di.Dv.getD 1 ar.zero) tm) :
    G (llSTm ar di) (-(sv * tm)) := by
  unfold llSTm
  cases h : di.tc.getD 2 (.q 0) with
  | q q =>
    rw [h] at hs
    simp only [TechValOK] at hs
    refine G_congr (hok.scale (-q.num) (by exact_mod_cast q.den_pos) htm) ?_
    rw [← hs, Rat.cast_def q]; push_cast; ring
  | f F =>
    rw [h] at hs
    simp only [TechValOK] at hs
    exact G_congr (hok.neg (hok.mul htm hs)) (by ring)

theorem llK_ok (hok : ArOK ar σ Lb G) {di : DevIn α} {mu sv tm : ℝ}
    (hmu : G (di.P.getD 0 ar.zero) mu) (hs : TechValOK G (di.tc.getD 2 (.q 0)) sv)
    (htm : G (di.Dv.getD 1 ar.zero) tm) :
    G (llK ar di) (mu * (di.wl : ℝ) * (1 - sv * tm)) := by
  refine G_congr (hok.scale _ (by exact_mod_cast di.wl.den_pos)
    (hok.mul hmu (hok.addConst _ (llSTm_ok hok hs htm)))) ?_
  rw [ofFx_D, Rat.cast_def di.wl]; push_cast; ring

end Forms

end Level1Lin

open Level1Lin in
/-- The Level1Lin contract. -/
noncomputable def level1linContract : Contract Net.Dev.Level1Lin.model level1lin where
  nq_eq := rfl
  rv P := level1tContract.rv P.base
  guard P := regionGuard P.base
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
    Level1Lin.cur_eventuallyEq P pol tag T fd fg fs fb hd hg hs hb x0 h
  forms_ok := by
    intro α ar σ Lb G hok di s tc T0 T vd vg vs vb h
    have h0 : TechValOK G (TechVal.q 0) 0 := by simp [TechValOK]
    have hlm : TechValOK G (di.tc.getD 1 (.q 0)) (tc.getD 1 0) := forall₂_getD h0 h.tc 1
    have hsl : TechValOK G (di.tc.getD 2 (.q 0)) (tc.getD 2 0) := forall₂_getD h0 h.tc 2
    set P : Net.Dev.Level1Lin.Params := Net.Dev.Level1Lin.model.bind s tc di.wl di.l T0 with hP
    set b := orientedBias di.pol vd vg vs vb
    have h1 : DevInOK level1tModel ar G di s tc T0 T vd vg vs vb :=
      ⟨h.xd, h.xg, h.xs, h.xb, h.P, h.th, h.tm, h.tT, h.tc, h.l_pos, h.wl_pos⟩
    obtain ⟨hd, hv, -⟩ := level1tContract.forms_ok hok h1
    have hd : G (level1lin.dv ar di).1 (b.vgs - Level1T.vt P.base T b.vsb) := hd
    have hv : G (level1lin.dv ar di).2 b.vds := hv
    refine ⟨hd, hv, fun tag htag => ?_⟩
    have hk : G (llK ar di) (Net.Dev.Level1Lin.kT P T) := by
      refine G_congr (llK_ok hok (h.P 0 (by decide)) hsl h.tm) ?_
      simp only [Net.Dev.Level1Lin.kT, P, Net.Dev.Level1Lin.model, level1tModel]
    have hl : LamOK ar G (l1lam ar di) P.base.lam := l1lam_ok hok hlm h.l_pos
    have hs : G (llS ar di (level1lin.dv ar di))
        (1 + P.base.lam * (b.vds - (b.vgs - Level1T.vt P.base T b.vsb))) :=
      sForm_ok hok hl (hok.sub hv hd)
    have he : G (di.P.getD 2 ar.zero) P.base.eta := h.P 2 (by decide)
    cases tag with
    | cutoff => exact absurd rfl htag
    | sat =>
      have hgds := satGds_ok hok hl (hok.mul hk (hok.sqr hd))
      have hgm := hok.sub (hok.mul (hok.mul hk hd) hs) hgds
      refine ⟨G_congr (hok.scale 1 (by norm_num) (hok.mul (hok.mul hk (hok.sqr hd)) hs)) ?_,
        G_congr hgm ?_, G_congr hgds ?_, G_congr (hok.neg (hok.mul he hgm)) ?_⟩
      · simp only [br]; push_cast; ring
      · simp only [gm]
      · simp only [gds]
      · simp only [gsb, gm]
    | triode =>
      have hgm := hok.mul hk hv
      refine ⟨G_congr (hok.mul hk (triQ_ok hok hd hv)) ?_, G_congr hgm ?_,
        G_congr (hok.mul hk (hok.sub hd hv)) ?_, G_congr (hok.neg (hok.mul he hgm)) ?_⟩
      · simp only [br]
      · simp only [gm]
      · simp only [gds]
      · simp only [gsb, gm]
  guards_ok := by
    intro σ hσ L0 dv P T b tag hd hv hg
    exact level1tContract.guards_ok (P := P.base) hσ hd hv hg
  spec_ok := by
    intro σ hσ L0 dv P T b dmin margin hd hv hs
    exact level1tContract.spec_ok (P := P.base) hσ hd hv hs

end NetSound
