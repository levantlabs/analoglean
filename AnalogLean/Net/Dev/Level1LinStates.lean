import Mathlib
import AnalogLean.Net.Dev.SlopeSchema
import AnalogLean.Net.Sound.States2
import AnalogLean.Net.Dev.Models.Level1Lin
import NetCheck.Dev.Level1LinS

/-!
# States v2 over `Level1Lin`: the contract `level1linContractS`

`NetSound.States.level1linContractS : ContractS Net.Dev.Level1Lin.model NetCheck.Dev.level1linS`.

* **The law** (`linLaw k λ`, an instance of `Net.SlopeSchema.Law`): triode piece
  `k/2·(pos a² − pos (a − x)²)`, saturation piece that plus `k/2·λ·pos a²·(x − a)`; their partials;
  `Level1Lin.cur` is the schema's channel of it (`lin_cur_eq`) with `C = −vt0 + κ·(T − T0) + η·vb`.
* **Slopes**: the partials' ranges from `k`, `λ` and the orientation's `(a, x, a − x)` ranges
  (`lin_gradOK`), the record's `linGmGd` and `etaGm` round outward from them (`linGmGd_wider`,
  `etaGm_ok`), the box bounds from `ovUp`/`ovDn` (`lin_boxOK`), then `termSlope2_schema` and the
  integer hull (`linMvt_wider`).
* **Current**: the triode term is `Level1T`'s `core` at `λ = 0`, monotone in `a`, `x` and `k`;
  the saturation term is non-negative and bounded by its factors' ends (`lin_in_corner`).
* **Numbers**: `linNum` encloses `k = µCox·W/L·(1 − s·(T − T0))` (`linNum_k`); `λ`, `vt0`, `η`,
  `κ·(T − T0)` as `Level1T`'s `l1num` (`l1num_in`).
-/

namespace NetSound.States

open NetCheck NetCheck.States Net Net.SlopeHull Net.SlopeSchema NetCheck.Dev

/-! ## The law -/

/-- `Level1Lin`'s oriented current as a `Law` (module docstring). -/
noncomputable def linLaw (k lam : ℝ) : Law where
  ΦT a x := k / 2 * (pos a ^ 2 - pos (a - x) ^ 2)
  ΦS a x := k / 2 * (pos a ^ 2 - pos (a - x) ^ 2) + k / 2 * lam * pos a ^ 2 * (x - a)
  gaT a x := k * (pos a - pos (a - x))
  gxT a x := k * pos (a - x)
  gaS a x := k * (pos a - pos (a - x)) + k * lam * (pos a * (x - a) - pos a ^ 2 / 2)
  gxS a x := k * pos (a - x) + k * lam * pos a ^ 2 / 2
  dT u x u1 x1 t hu hx := by
    have hU : HasDerivAt (fun s => pos (u s) ^ 2) (2 * pos (u t) * u1) t :=
      (hasDerivAt_pos_sq (u t)).comp t hu
    have hux : HasDerivAt (fun s => u s - x s) (u1 - x1) t := hu.sub hx
    have hP := hasDerivAt_pos_sq (u t - x t)
    have hV' := hP.comp t hux
    have hV : HasDerivAt (fun s => pos (u s - x s) ^ 2) (2 * pos (u t - x t) * (u1 - x1)) t := hV'
    exact ((hU.sub hV).const_mul (k / 2)).congr_deriv (by ring)
  dS u x u1 x1 t hu hx := by
    have hU : HasDerivAt (fun s => pos (u s) ^ 2) (2 * pos (u t) * u1) t :=
      (hasDerivAt_pos_sq (u t)).comp t hu
    have hux : HasDerivAt (fun s => u s - x s) (u1 - x1) t := hu.sub hx
    have hxu : HasDerivAt (fun s => x s - u s) (x1 - u1) t := hx.sub hu
    have hP := hasDerivAt_pos_sq (u t - x t)
    have hV' := hP.comp t hux
    have hV : HasDerivAt (fun s => pos (u s - x s) ^ 2) (2 * pos (u t - x t) * (u1 - x1)) t := hV'
    have h1 := (hU.sub hV).const_mul (k / 2)
    have h2 := (hU.const_mul (k / 2 * lam)).mul hxu
    exact (h1.add h2).congr_deriv (by ring)
  agree a := by simp
  zeroT a h := by simp [SlopeHull.pos, max_eq_left h]
  zeroS a h := by simp [SlopeHull.pos, max_eq_right h]

/-- `Level1Lin.id` in the law's terms (`x = vds ≥ 0`). -/
theorem lin_id_eq (P : Net.Dev.Level1Lin.Params) (T vgs x vsb : ℝ) (hx : 0 ≤ x) :
    Net.Dev.Level1Lin.id P T (vgs, x, vsb) =
      (linLaw (Net.Dev.Level1Lin.kT P T) P.base.lam).φ (vgs - Level1T.vt P.base T vsb) x := by
  set a := vgs - Level1T.vt P.base T vsb with ha
  set k := Net.Dev.Level1Lin.kT P T
  simp only [Net.Dev.Level1Lin.id, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, ← ha]
  by_cases h0 : a ≤ 0
  · rw [if_pos h0]
    have hpa : pos a = 0 := by simp [SlopeHull.pos, max_eq_right h0]
    have hpax : pos (a - x) = 0 := by simp [SlopeHull.pos, max_eq_right (by linarith : a - x ≤ 0)]
    unfold Law.φ
    split_ifs <;> simp [linLaw, hpa, hpax]
  · rw [if_neg h0]
    have hpa : pos a = a := by simp [SlopeHull.pos, max_eq_left (by linarith : 0 ≤ a)]
    by_cases h1 : x < a
    · rw [if_pos h1, Law.φ_T _ h1.le]
      have hpax : pos (a - x) = a - x := by simp [SlopeHull.pos, max_eq_left (by linarith : 0 ≤ a - x)]
      simp only [linLaw, hpa, hpax]
      ring
    · rw [if_neg h1, Law.φ_S _ (not_lt.1 h1)]
      have hpax : pos (a - x) = 0 := by
        simp [SlopeHull.pos, max_eq_right (by linarith [not_lt.1 h1] : a - x ≤ 0)]
      simp only [linLaw, hpa, hpax]
      ring

/-- **`Level1Lin`'s channel is the schema's channel of `linLaw`.** -/
theorem lin_cur_eq (P : Net.Dev.Level1Lin.Params) (T vd vg vs vb : ℝ) :
    Net.Dev.Level1Lin.cur P T vd vg vs vb =
      (linLaw (Net.Dev.Level1Lin.kT P T) P.base.lam).chan P.base.eta
        (-P.base.vt0 + P.base.kappa * (T - P.base.T0) + P.base.eta * vb) vd vg vs := by
  unfold Net.Dev.Level1Lin.cur Law.chan
  by_cases h : vs ≤ vd
  · rw [if_pos h, if_pos h, lin_id_eq _ _ _ _ _ (by linarith)]
    congr 1
    simp only [Level1T.vt]; ring
  · rw [if_neg h, if_neg h, lin_id_eq _ _ _ _ _ (by linarith)]
    congr 2
    simp only [Level1T.vt]; ring

/-! ## The partials' ranges -/

/-- Lower end of `gm` (module docstring of `NetCheck/Dev/Level1LinS.lean`). -/
noncomputable def gmLoL (kL kH lH mL mH cL : ℝ) : ℝ :=
  kL * mL - (if cL ≤ 0 then kH * lH * (mH * mH) / 2 else 0)

noncomputable def gmHiL (kH lH mH cL : ℝ) : ℝ :=
  kH * (mH + (if cL ≤ 0 then lH * mH * pos (-cL) else 0))

noncomputable def gdLoL (kL cL : ℝ) : ℝ := kL * pos cL

noncomputable def gdHiL (kH lH mH cL cH : ℝ) : ℝ :=
  kH * (pos cH + (if cL ≤ 0 then lH * (mH * mH) / 2 else 0))

/-- **The partials' ranges.** For `k ∈ [kL, kH]` (`kL ≥ 0`) and `λ ∈ [0, lH]`, the partials of the
piece that holds on an orientation's ranges lie in `[gmLoL, gmHiL] × [gdLoL, gdHiL]`. -/
theorem lin_gradOK {k lam kL kH lH aL aH cL cH xL xH : ℝ} (hkL0 : 0 ≤ kL) (hkL : kL ≤ k)
    (hkH : k ≤ kH) (hl0 : 0 ≤ lam) (hlH : lam ≤ lH) :
    GradOK (linLaw k lam) aL aH cL cH xL xH
      (gmLoL kL kH lH (pos (min aL xL)) (pos (min aH xH)) cL,
        gmHiL kH lH (pos (min aH xH)) cL)
      (gdLoL kL cL, gdHiL kH lH (pos (min aH xH)) cL cH) := by
  intro a x hR hx0 ga gx hg
  obtain ⟨haL, haH, hcL, hcH, hxL, hxH⟩ := hR
  have hk0 : 0 ≤ k := hkL0.trans hkL
  have hkH0 : 0 ≤ kH := hk0.trans hkH
  have hlH0 : 0 ≤ lH := hl0.trans hlH
  set mL := pos (min aL xL)
  set mH := pos (min aH xH)
  set m := pos (min a x) with hm
  have hmL : mL ≤ m := pos_mono (min_le_min haL hxL)
  have hmH : m ≤ mH := pos_mono (min_le_min haH hxH)
  have hmL0 : 0 ≤ mL := pos_nonneg _
  have hm0 : 0 ≤ m := pos_nonneg _
  have km1 : kL * mL ≤ k * m := mul_le_mul hkL hmL hmL0 hk0
  have km2 : k * m ≤ kH * mH := mul_le_mul hkH hmH hm0 hkH0
  have hmm : lam * (m * m) ≤ lH * (mH * mH) :=
    mul_le_mul hlH (mul_le_mul hmH hmH hm0 (hm0.trans hmH)) (mul_nonneg hm0 hm0) hlH0
  have kmm : k * (lam * (m * m)) ≤ kH * (lH * (mH * mH)) :=
    mul_le_mul hkH hmm (mul_nonneg hl0 (mul_nonneg hm0 hm0)) hkH0
  have hS0 : 0 ≤ kH * lH * (mH * mH) / 2 := by
    have := mul_nonneg (mul_nonneg hkH0 hlH0) (mul_nonneg (hm0.trans hmH) (hm0.trans hmH))
    linarith
  have hS1 : 0 ≤ lH * mH * pos (-cL) :=
    mul_nonneg (mul_nonneg hlH0 (hm0.trans hmH)) (pos_nonneg _)
  have hS2 : 0 ≤ lH * (mH * mH) / 2 := by
    have := mul_nonneg hlH0 (mul_nonneg (hm0.trans hmH) (hm0.trans hmH)); linarith
  rcases hg with ⟨hxa, rfl, rfl⟩ | ⟨hax, rfl, rfl⟩
  · -- triode piece: gm = k·x = k·m, gds = k·(a − x)
    have hpa : pos a = a := by simp [SlopeHull.pos, max_eq_left (by linarith : 0 ≤ a)]
    have hpax : pos (a - x) = a - x := by simp [SlopeHull.pos, max_eq_left (by linarith : 0 ≤ a - x)]
    have hmx : m = x := by rw [hm, min_eq_right hxa]; simp [SlopeHull.pos, max_eq_left hx0]
    have hq1 : pos cL ≤ pos (a - x) := pos_mono hcL
    have hq2 : pos (a - x) ≤ pos cH := pos_mono hcH
    have kq1 : kL * pos cL ≤ k * pos (a - x) := mul_le_mul hkL hq1 (pos_nonneg _) hk0
    have kq2 : k * pos (a - x) ≤ kH * pos cH := mul_le_mul hkH hq2 (pos_nonneg _) hkH0
    simp only [linLaw, gmLoL, gmHiL, gdLoL, gdHiL]
    have ega : k * (pos a - pos (a - x)) = k * m := by rw [hpa, hpax, hmx]; ring
    rw [ega]
    refine ⟨⟨?_, ?_⟩, ⟨kq1, ?_⟩⟩
    · split_ifs <;> linarith
    · split_ifs
      · have : kH * mH ≤ kH * (mH + lH * mH * pos (-cL)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS1) hkH0
        linarith
      · linarith
    · split_ifs
      · have : kH * pos cH ≤ kH * (pos cH + lH * (mH * mH) / 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS2) hkH0
        linarith
      · linarith
  · -- saturation piece: `a ≤ x`, so `cL ≤ 0`
    have hc0 : cL ≤ 0 := by linarith
    have hpax : pos (a - x) = 0 := by simp [SlopeHull.pos, max_eq_right (by linarith : a - x ≤ 0)]
    have hma : m = pos a := by rw [hm, min_eq_left hax]
    have hxa0 : 0 ≤ x - a := by linarith
    have hxa1 : x - a ≤ pos (-cL) := le_trans (by linarith) (le_max_left _ _)
    simp only [linLaw, gmLoL, gmHiL, gdLoL, gdHiL, if_pos hc0, hpax, ← hma]
    have t1 : 0 ≤ k * lam * (m * (x - a)) := mul_nonneg (mul_nonneg hk0 hl0) (mul_nonneg hm0 hxa0)
    have t2 : k * lam * (m * (x - a)) ≤ kH * (lH * mH * pos (-cL)) := by
      have := mul_le_mul hmH hxa1 hxa0 (hm0.trans hmH)
      have h3 : lam * (m * (x - a)) ≤ lH * (mH * pos (-cL)) :=
        mul_le_mul hlH this (mul_nonneg hm0 hxa0) hlH0
      have h4 := mul_le_mul hkH h3 (mul_nonneg hl0 (mul_nonneg hm0 hxa0)) hkH0
      calc k * lam * (m * (x - a)) = k * (lam * (m * (x - a))) := by ring
        _ ≤ kH * (lH * (mH * pos (-cL))) := h4
        _ = kH * (lH * mH * pos (-cL)) := by ring
    have t3 : 0 ≤ k * lam * (m * m) := mul_nonneg (mul_nonneg hk0 hl0) (mul_nonneg hm0 hm0)
    have hpc : pos cL = 0 := by simp [SlopeHull.pos, max_eq_right hc0]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have e : k * (m - 0) + k * lam * (m * (x - a) - m ^ 2 / 2) =
          k * m + k * lam * (m * (x - a)) - k * (lam * (m * m)) / 2 := by ring
      rw [e]; linarith
    · have e : k * (m - 0) + k * lam * (m * (x - a) - m ^ 2 / 2) =
          k * m + k * lam * (m * (x - a)) - k * lam * (m * m) / 2 := by ring
      rw [e]; nlinarith
    · rw [hpc]; nlinarith
    · have e : k * 0 + k * lam * m ^ 2 / 2 = k * (lam * (m * m)) / 2 := by ring
      rw [e]
      have := pos_nonneg cH
      nlinarith

/-! ## The record's rounded ranges -/

theorem ofFx_zero' : ofFx (0 : ℤ) = 0 := by simp [NetSound.ofFx_def]

/-- `linGmGd` rounds outward from the real `gmLoL/gmHiL/gdLoL/gdHiL`. -/
theorem linGmGd_wider (nm : LinNum) (xL xH aL aH cL cH : ℤ) :
    let G := linGmGd nm xL xH aL aH cL cH
    ofFx G.1.1 ≤ gmLoL (ofFx nm.k.1) (ofFx nm.k.2) (ofFx nm.lam.2)
        (pos (min (ofFx aL) (ofFx xL))) (pos (min (ofFx aH) (ofFx xH))) (ofFx cL) ∧
      gmHiL (ofFx nm.k.2) (ofFx nm.lam.2) (pos (min (ofFx aH) (ofFx xH))) (ofFx cL) ≤
        ofFx G.1.2 ∧
      ofFx G.2.1 ≤ gdLoL (ofFx nm.k.1) (ofFx cL) ∧
      gdHiL (ofFx nm.k.2) (ofFx nm.lam.2) (pos (min (ofFx aH) (ofFx xH))) (ofFx cL) (ofFx cH) ≤
        ofFx G.2.2 := by
  intro G
  have hD : (0 : ℤ) < NetCheck.D := NetSound.D_pos
  have hD3 : (0 : ℤ) < D3 := by simp [D3, NetCheck.D]
  have h2D3 : (0 : ℤ) < 2 * D3 := by simp [D3, NetCheck.D]
  have hc : ofFx cL ≤ 0 ↔ cL ≤ 0 := by
    rw [← ofFx_zero', NetSound.ofFx_le]
  have hneg : pos (-ofFx cL) = ofFx (States.pos (-cL)) := by
    rw [ofFx_pos, NetSound.ofFx_neg]
  simp only [G, linGmGd, gmLoL, gmHiL, gdLoL, gdHiL, ← ofFx_pos_min, ← ofFx_pos, hneg]
  by_cases h : cL ≤ 0
  · have h' : ofFx cL ≤ 0 := hc.2 h
    simp only [h, h', decide_true, if_true]
    refine ⟨(floorDiv_ofFx _ _ h2D3).trans (le_of_eq ?_),
      le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ hD3), (floorDiv_ofFx _ _ hD).trans (le_of_eq ?_),
      le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ h2D3)⟩ <;>
    · simp only [NetSound.ofFx_def, D2, D3, NetSound.D_eq]
      push_cast
      field_simp
      ring
  · have h' : ¬ ofFx cL ≤ 0 := fun h'' => h (hc.1 h'')
    simp only [h, h', decide_false, if_false]
    refine ⟨(floorDiv_ofFx _ _ h2D3).trans (le_of_eq ?_),
      le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ hD3), (floorDiv_ofFx _ _ hD).trans (le_of_eq ?_),
      le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ h2D3)⟩ <;>
    · simp only [NetSound.ofFx_def, D2, D3, NetSound.D_eq]
      push_cast
      field_simp
      ring

/-- `etaGm` encloses `(1 + η)·gm` for `η ∈ eta`, `gm ∈ gm`. -/
theorem etaGm_ok {eta gm : Iv} {η : ℝ} (he : ofFx eta.1 ≤ η ∧ η ≤ ofFx eta.2) :
    EtaOK η (ofFx gm.1, ofFx gm.2) (ofFx (etaGm eta gm).1, ofFx (etaGm eta gm).2) := by
  intro g hg1 hg2
  have h1 : ofFx (NetCheck.D + eta.1) ≤ 1 + η ∧ 1 + η ≤ ofFx (NetCheck.D + eta.2) := by
    have e : ∀ z : ℤ, ofFx (NetCheck.D + z) = 1 + ofFx z := fun z => by
      simp only [NetSound.ofFx_def, NetSound.D_eq]; push_cast; field_simp; norm_num
    rw [e, e]; constructor <;> linarith [he.1, he.2]
  have hm := mul_between h1 ⟨hg1, hg2⟩
  simp only [ofFx_mul] at hm
  have hD : (0 : ℤ) < NetCheck.D := NetSound.D_pos
  simp only [etaGm]
  constructor
  · refine le_trans ?_ hm.1
    have := floorDiv_ofFx (min (min ((NetCheck.D + eta.1) * gm.1) ((NetCheck.D + eta.1) * gm.2))
      (min ((NetCheck.D + eta.2) * gm.1) ((NetCheck.D + eta.2) * gm.2))) NetCheck.D hD
    simp only [NetSound.D_eq] at this hm ⊢
    refine this.trans (le_of_eq ?_)
    push_cast
    simp only [min_div_div_right (by positivity : (0 : ℝ) ≤ 10 ^ 24)]
    field_simp
    ring_nf
  · refine hm.2.trans ?_
    have := ceilDiv_ofFx (max (max ((NetCheck.D + eta.1) * gm.1) ((NetCheck.D + eta.1) * gm.2))
      (max ((NetCheck.D + eta.2) * gm.1) ((NetCheck.D + eta.2) * gm.2))) NetCheck.D hD
    simp only [NetSound.D_eq] at this hm ⊢
    refine le_trans (le_of_eq ?_) this
    push_cast
    simp only [max_div_div_right (by positivity : (0 : ℝ) ≤ 10 ^ 24)]
    field_simp
    ring_nf

/-- `GradOK` for wider intervals. -/
theorem gradOK_widen {L : Law} {aL aH cL cH xL xH : ℝ} {GM GD GM' GD' : ℝ × ℝ}
    (h : GradOK L aL aH cL cH xL xH GM GD) (h1 : GM'.1 ≤ GM.1) (h2 : GM.2 ≤ GM'.2)
    (h3 : GD'.1 ≤ GD.1) (h4 : GD.2 ≤ GD'.2) : GradOK L aL aH cL cH xL xH GM' GD' := by
  intro a x hR hx ga gx hg
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h a x hR hx ga gx hg
  exact ⟨⟨h1.trans a1, a2.trans h2⟩, ⟨h3.trans b1, b2.trans h4⟩⟩

/-- The record's `(gm, gds)` of one orientation are the partials' ranges there. -/
theorem linGmGd_gradOK (nm : LinNum) {k lam : ℝ} (hkL0 : 0 ≤ ofFx nm.k.1)
    (hk : ofFx nm.k.1 ≤ k ∧ k ≤ ofFx nm.k.2) (hl0 : 0 ≤ lam) (hlH : lam ≤ ofFx nm.lam.2)
    (xL xH aL aH cL cH : ℤ) :
    let G := linGmGd nm xL xH aL aH cL cH
    GradOK (linLaw k lam) (ofFx aL) (ofFx aH) (ofFx cL) (ofFx cH) (ofFx xL) (ofFx xH)
      (ofFx G.1.1, ofFx G.1.2) (ofFx G.2.1, ofFx G.2.2) := by
  intro G
  obtain ⟨w1, w2, w3, w4⟩ := linGmGd_wider nm xL xH aL aH cL cH
  exact gradOK_widen (lin_gradOK hkL0 hk.1 hk.2 hl0 hlH) w1 w2 w3 w4

/-! ## The leaf numbers -/

theorem level1linS_ok {nm : LinNum} (h : level1linS.ok nm = true) :
    0 ≤ nm.f.1 ∧ 0 ≤ nm.k.1 ∧ 0 ≤ nm.lam.1 ∧ 0 ≤ nm.eta.1 := by
  simpa [level1linS, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- The `Level1T` part of `Level1Lin`'s record is `level1tModel`'s. -/
theorem lin_bind_base (s : ℕ → ℝ) (tc : List ℝ) (wl l : ℚ) (T0 : ℝ) :
    (Net.Dev.Level1Lin.model.bind s tc wl l T0).base = level1tModel.bind s tc wl l T0 := rfl

theorem linTechIv_ok {t : TechS} {v : ℝ} (h : TechSOK t v) : InFx (linTechIv t) v := by
  cases t with
  | q a =>
    simp only [TechSOK] at h
    have hden : (0 : ℤ) < (a.den : ℤ) := by exact_mod_cast a.den_pos
    have e : ((a.num * NetCheck.D : ℤ) : ℝ) / ((a.den : ℤ) : ℝ) / 10 ^ 12 = v := by
      rw [← h, Rat.cast_def a, NetSound.D_eq]; push_cast; field_simp; norm_num
    exact ⟨(floorDiv_ofFx _ _ hden).trans (le_of_eq e),
      le_trans (le_of_eq e.symm) (ceilDiv_ofFx _ _ hden)⟩
  | iv I => exact h

/-- `linF` encloses `1 − s·(T − T0)`. -/
theorem linF_ok {sI TI : Iv} {T0i : ℤ} {σ T T0 : ℝ} (hs : InFx sI σ) (hT : InFx TI T)
    (h0 : ofFx T0i = T0) : InFx (linF sI TI T0i) (1 - σ * (T - T0)) := by
  have hu : ofFx (TI.1 - T0i) ≤ T - T0 ∧ T - T0 ≤ ofFx (TI.2 - T0i) := by
    rw [NetSound.ofFx_sub, NetSound.ofFx_sub, h0]; constructor <;> linarith [hT.1, hT.2]
  have hm := mul_between hs hu
  simp only [ofFx_mul] at hm
  have hD : (0 : ℤ) < NetCheck.D := NetSound.D_pos
  set p1 := sI.1 * (TI.1 - T0i)
  set p2 := sI.1 * (TI.2 - T0i)
  set p3 := sI.2 * (TI.1 - T0i)
  set p4 := sI.2 * (TI.2 - T0i)
  have e : ∀ M : ℤ, ((D2 - M : ℤ) : ℝ) / ((NetCheck.D : ℤ) : ℝ) / 10 ^ 12 =
      1 - (M : ℝ) / 10 ^ 24 := fun M => by
    simp only [D2, NetSound.D_eq]; push_cast; field_simp; ring
  have hp : (0 : ℝ) ≤ 10 ^ 24 := by positivity
  simp only [linF, InFx]
  constructor
  · refine (floorDiv_ofFx _ _ hD).trans (le_of_eq (e _) |>.trans ?_)
    have hM : (((max (max p1 p2) (max p3 p4) : ℤ)) : ℝ) / 10 ^ 24 =
        max (max ((p1 : ℝ) / 10 ^ 24) ((p2 : ℝ) / 10 ^ 24))
          (max ((p3 : ℝ) / 10 ^ 24) ((p4 : ℝ) / 10 ^ 24)) := by
      simp only [Int.cast_max, max_div_div_right hp]
    rw [hM]; linarith [hm.2]
  · refine le_trans ?_ ((ceilDiv_ofFx _ _ hD).trans' (le_of_eq (e _).symm))
    have hM : (((min (min p1 p2) (min p3 p4) : ℤ)) : ℝ) / 10 ^ 24 =
        min (min ((p1 : ℝ) / 10 ^ 24) ((p2 : ℝ) / 10 ^ 24))
          (min ((p3 : ℝ) / 10 ^ 24) ((p4 : ℝ) / 10 ^ 24)) := by
      simp only [Int.cast_min, min_div_div_right hp]
    rw [hM]; linarith [hm.1]

/-- The slope of the leaf input is the record's first model parameter. -/
theorem slope_in {di : DevInS} {s : ℕ → ℝ} {tc : List ℝ} {T0 T : ℝ} (h : DevInSOK di s tc T0 T) :
    InFx (linTechIv (di.mp.getD 0 (.q 0))) (tc.getD 2 0) := by
  obtain ⟨κ, lv, rest, rfl, hmp⟩ : ∃ κ lv rest, tc = κ :: lv :: rest ∧
      List.Forall₂ TechSOK di.mp rest := by
    have htc := h.tc
    rcases htc with _ | ⟨_, htc'⟩
    rcases htc' with _ | ⟨_, hmp⟩
    exact ⟨_, _, _, rfl, hmp⟩
  generalize di.mp = mp at hmp ⊢
  cases hmp with
  | nil => exact linTechIv_ok (t := .q 0) (v := 0) (by simp [TechSOK])
  | cons hm _ => simpa using linTechIv_ok hm

/-- **`linNum` encloses `Level1Lin`'s `k`.** -/
theorem linNum_k {di : DevInS} {s : ℕ → ℝ} {tc : List ℝ} {T0 T : ℝ} (h : DevInSOK di s tc T0 T)
    (hf0 : 0 ≤ (linNum di).f.1) :
    InFx (linNum di).k (Net.Dev.Level1Lin.kT (Net.Dev.Level1Lin.model.bind s tc di.wl di.l T0) T) := by
  have hf := linF_ok (slope_in h) h.temp h.t0
  have hmu' := h.slots 0 (by norm_num)
  have hmu0 : (0 : ℝ) ≤ ofFx (di.slots.getD 0 (0, 0)).1 := NetSound.ofFx_nonneg.2 h.mu0
  have hwl' : (0 : ℝ) < (di.wl : ℝ) := by exact_mod_cast Rat.num_pos.1 h.wl
  have hwlc : (di.wl : ℝ) = (di.wl.num : ℝ) / (di.wl.den : ℝ) := by rw [Rat.cast_def]
  have hf0' : (0 : ℝ) ≤ ofFx (linNum di).f.1 := NetSound.ofFx_nonneg.2 hf0
  set f := linF (linTechIv (di.mp.getD 0 (.q 0))) di.T di.T0 with hfdef
  have hff : (linNum di).f = f := rfl
  rw [hff] at hf0'
  have hkT : Net.Dev.Level1Lin.kT (Net.Dev.Level1Lin.model.bind s tc di.wl di.l T0) T =
      s 0 * (di.wl : ℝ) * (1 - tc.getD 2 0 * (T - T0)) := rfl
  rw [hkT]
  have hD : (0 : ℤ) < di.wl.den * NetCheck.D := mul_pos (by exact_mod_cast di.wl.den_pos) NetSound.D_pos
  constructor
  · refine (floorDiv_ofFx _ _ hD).trans ?_
    have e : (((di.slots.getD 0 (0, 0)).1 * di.wl.num * f.1 : ℤ) : ℝ) /
        ((di.wl.den * NetCheck.D : ℤ) : ℝ) / 10 ^ 12 =
        ofFx (di.slots.getD 0 (0, 0)).1 * (di.wl : ℝ) * ofFx f.1 := by
      rw [hwlc, NetSound.ofFx_def, NetSound.ofFx_def, NetSound.D_eq]
      push_cast
      field_simp
      norm_num
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right hmu'.1 hwl'.le
    exact mul_le_mul h1 hf.1 hf0' (mul_nonneg (hmu0.trans hmu'.1) hwl'.le)
  · refine le_trans ?_ (ceilDiv_ofFx _ _ hD)
    have e : (((di.slots.getD 0 (0, 0)).2 * di.wl.num * f.2 : ℤ) : ℝ) /
        ((di.wl.den * NetCheck.D : ℤ) : ℝ) / 10 ^ 12 =
        ofFx (di.slots.getD 0 (0, 0)).2 * (di.wl : ℝ) * ofFx f.2 := by
      rw [hwlc, NetSound.ofFx_def, NetSound.ofFx_def, NetSound.D_eq]
      push_cast
      field_simp
      norm_num
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right hmu'.2 hwl'.le
    exact mul_le_mul h1 hf.2 (hf0'.trans hf.1)
      (mul_nonneg (hmu0.trans (hmu'.1.trans hmu'.2)) hwl'.le)

/-! ## The box -/

/-- `ovUp`/`ovDn` see only `vt`, `η`, `K`, which `linNum` shares with `l1num`. -/
theorem ovUp_lin (di : DevInS) (g : Iv) (v : ℤ) (b : Iv) :
    ovUp (linDev (linNum di)) g v b = ovUp (l1dev (l1num di)) g v b := rfl

theorem ovDn_lin (di : DevInS) (g : Iv) (v : ℤ) (b : Iv) :
    ovDn (linDev (linNum di)) g v b = ovDn (l1dev (l1num di)) g v b := rfl

theorem etaU_lin (di : DevInS) (v : ℤ) (b : Iv) :
    etaU (linDev (linNum di)) v b = etaU (l1dev (l1num di)) v b := rfl

/-- The record's overdrive ends bound the schema's box. -/
theorem lin_boxOK {di : DevInS} {s : ℕ → ℝ} {tc : List ℝ} {T0 T : ℝ} (h : DevInSOK di s tc T0 T)
    (he0 : 0 ≤ (linNum di).eta.1) (d g s' b : Iv) {vb : ℝ} (hvb : InFx b vb) :
    let P := level1tModel.bind s tc di.wl di.l T0
    let nm := linNum di
    let dv := linDev nm
    BoxOK P.eta (-P.vt0 + P.kappa * (T - P.T0) + P.eta * vb)
      (ofFx d.1) (ofFx d.2) (ofFx g.1) (ofFx g.2) (ofFx s'.1) (ofFx s'.2)
      (ofFx (ovDn dv g s'.2 b)) (ofFx (ovUp dv g s'.1 b))
      (ofFx (g.1 - d.2 - nm.vt.2 + nm.K.1 - (etaU dv s'.2 b).2))
      (ofFx (g.2 - d.1 - nm.vt.1 + nm.K.2 - (etaU dv s'.1 b).1))
      (ofFx (ovDn dv g d.2 b)) (ofFx (ovUp dv g d.1 b))
      (ofFx (g.1 - s'.2 - nm.vt.2 + nm.K.1 - (etaU dv d.2 b).2))
      (ofFx (g.2 - s'.1 - nm.vt.1 + nm.K.2 - (etaU dv d.1 b).1)) := by
  intro P nm dv
  have hd := l1num_in h
  have hη : 0 ≤ P.eta := (NetSound.ofFx_nonneg.2 he0).trans hd.eta.1
  set C := -P.vt0 + P.kappa * (T - P.T0) + P.eta * vb
  have up : ∀ v : ℤ, ofFx g.2 - (1 + P.eta) * ofFx v + C ≤ ofFx (ovUp dv g v b) := fun v => by
    have := ovUp_sound (v := v) hd (le_refl (ofFx g.2)) hvb
    have e : Mono.ov P T (ofFx g.2) (ofFx v) vb = ofFx g.2 - (1 + P.eta) * ofFx v + C := by
      simp only [Mono.ov, Level1T.vt, C]; ring
    rw [e] at this
    exact this
  have dn : ∀ v : ℤ, ofFx (ovDn dv g v b) ≤ ofFx g.1 - (1 + P.eta) * ofFx v + C := fun v => by
    have := ovDn_sound (v := v) hd (le_refl (ofFx g.1)) hvb
    have e : Mono.ov P T (ofFx g.1) (ofFx v) vb = ofFx g.1 - (1 + P.eta) * ofFx v + C := by
      simp only [Mono.ov, Level1T.vt, C]; ring
    rw [e] at this
    exact this
  have eUp : ∀ v w : ℤ, g.2 - w - nm.vt.1 + nm.K.2 - (etaU dv v b).1 =
      ovUp dv g v b - (w - v) := fun v w => by simp only [ovUp, dv, linDev]; ring
  have eDn : ∀ v w : ℤ, g.1 - w - nm.vt.2 + nm.K.1 - (etaU dv v b).2 =
      ovDn dv g v b - (w - v) := fun v w => by simp only [ovDn, dv, linDev]; ring
  refine ⟨hη, up s'.1, dn s'.2, ?_, ?_, up d.1, dn d.2, ?_, ?_⟩
  · rw [eUp, NetSound.ofFx_sub, NetSound.ofFx_sub]; linarith [up s'.1]
  · rw [eDn, NetSound.ofFx_sub, NetSound.ofFx_sub]; linarith [dn s'.2]
  · rw [eUp, NetSound.ofFx_sub, NetSound.ofFx_sub]; linarith [up d.1]
  · rw [eDn, NetSound.ofFx_sub, NetSound.ofFx_sub]; linarith [dn d.2]

/-! ## The slopes -/

/-- The forward orientation of `linFwd`, as reals. -/
theorem linFwd_eq (nm : LinNum) (d g s b : Iv) :
    let dv := linDev nm
    let G := linGmGd nm (max 0 (d.1 - s.2)) (d.2 - s.1) (ovDn dv g s.2 b) (ovUp dv g s.1 b)
      (g.1 - d.2 - nm.vt.2 + nm.K.1 - (etaU dv s.2 b).2)
      (g.2 - d.1 - nm.vt.1 + nm.K.2 - (etaU dv s.1 b).1)
    let e := etaGm nm.eta G.1
    let q := linFwd nm d g s b
    Wider q.1 (ofFx G.2.1, ofFx G.2.2) ∧ Wider q.2.1 (ofFx G.1.1, ofFx G.1.2) ∧
      Wider q.2.2 (-ofFx G.2.2 - ofFx e.2, -ofFx G.2.1 - ofFx e.1) := by
  intro dv G e q
  simp only [Wider, q, linFwd, G, e, dv, NetSound.ofFx_sub, NetSound.ofFx_neg]
  exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

theorem linRev_eq (nm : LinNum) (d g s b : Iv) :
    let dv := linDev nm
    let G := linGmGd nm (max 0 (s.1 - d.2)) (s.2 - d.1) (ovDn dv g d.2 b) (ovUp dv g d.1 b)
      (g.1 - s.2 - nm.vt.2 + nm.K.1 - (etaU dv d.2 b).2)
      (g.2 - s.1 - nm.vt.1 + nm.K.2 - (etaU dv d.1 b).1)
    let e := etaGm nm.eta G.1
    let q := linRev nm d g s b
    Wider q.1 (ofFx G.2.1 + ofFx e.1, ofFx G.2.2 + ofFx e.2) ∧
      Wider q.2.1 (-ofFx G.1.2, -ofFx G.1.1) ∧ Wider q.2.2 (-ofFx G.2.2, -ofFx G.2.1) := by
  intro dv G e q
  simp only [Wider, q, linRev, G, e, dv, negIv, NetSound.ofFx_add, NetSound.ofFx_neg]
  exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

/-- `linMvt` contains the schema's hull intervals. -/
theorem linMvt_wider (nm : LinNum) (d g s b : Iv) {q : Iv × Iv × Iv}
    (hq : linMvt nm d g s b = some q) :
    let dv := linDev nm
    let Gf := linGmGd nm (max 0 (d.1 - s.2)) (d.2 - s.1) (ovDn dv g s.2 b) (ovUp dv g s.1 b)
      (g.1 - d.2 - nm.vt.2 + nm.K.1 - (etaU dv s.2 b).2)
      (g.2 - d.1 - nm.vt.1 + nm.K.2 - (etaU dv s.1 b).1)
    let ef := etaGm nm.eta Gf.1
    let Gr := linGmGd nm (max 0 (s.1 - d.2)) (s.2 - d.1) (ovDn dv g d.2 b) (ovUp dv g d.1 b)
      (g.1 - s.2 - nm.vt.2 + nm.K.1 - (etaU dv d.2 b).2)
      (g.2 - s.1 - nm.vt.1 + nm.K.2 - (etaU dv d.1 b).1)
    let er := etaGm nm.eta Gr.1
    Wider q.1 (ivD (ofFx d.1) (ofFx d.2) (ofFx s.1) (ofFx s.2) (ofFx Gf.2.1, ofFx Gf.2.2)
        (ofFx Gr.2.1, ofFx Gr.2.2) (ofFx er.1, ofFx er.2)) ∧
      Wider q.2.1 (ivG (ofFx d.1) (ofFx d.2) (ofFx s.1) (ofFx s.2) (ofFx Gf.1.1, ofFx Gf.1.2)
        (ofFx Gr.1.1, ofFx Gr.1.2)) ∧
      Wider q.2.2 (ivS (ofFx d.1) (ofFx d.2) (ofFx s.1) (ofFx s.2) (ofFx Gf.2.1, ofFx Gf.2.2)
        (ofFx ef.1, ofFx ef.2) (ofFx Gr.2.1, ofFx Gr.2.2)) := by
  intro dv Gf ef Gr er
  obtain ⟨f1, f2, f3⟩ := linFwd_eq nm d g s b
  obtain ⟨r1, r2, r3⟩ := linRev_eq nm d g s b
  simp only [SlopeSchema.ivD, SlopeSchema.ivG, SlopeSchema.ivS, Net.SlopeHull.hull]
  unfold linMvt at hq
  by_cases hf : s.1 ≤ d.2
  · have hf' : ofFx s.1 ≤ ofFx d.2 := NetSound.ofFx_le.2 hf
    rw [if_pos hf] at hq
    by_cases hr : d.1 ≤ s.2
    · have hr' : ofFx d.1 ≤ ofFx s.2 := NetSound.ofFx_le.2 hr
      rw [if_pos hr, Option.some.injEq] at hq
      subst hq
      rw [if_pos ⟨hf', hr'⟩, if_pos ⟨hf', hr'⟩, if_pos ⟨hf', hr'⟩]
      exact ⟨hull_wider f1 r1, hull_wider f2 r2, hull_wider f3 r3⟩
    · have hr' : ¬ ofFx d.1 ≤ ofFx s.2 := fun h => hr (NetSound.ofFx_le.1 h)
      rw [if_neg hr, Option.some.injEq] at hq
      subst hq
      rw [if_neg (fun h => hr' h.2), if_pos hf', if_neg (fun h => hr' h.2), if_pos hf',
        if_neg (fun h => hr' h.2), if_pos hf']
      exact ⟨f1, f2, f3⟩
  · have hf' : ¬ ofFx s.1 ≤ ofFx d.2 := fun h => hf (NetSound.ofFx_le.1 h)
    rw [if_neg hf] at hq
    by_cases hr : d.1 ≤ s.2
    · rw [if_pos hr, Option.some.injEq] at hq
      subst hq
      rw [if_neg (fun h => hf' h.1), if_neg hf', if_neg (fun h => hf' h.1), if_neg hf',
        if_neg (fun h => hf' h.1), if_neg hf']
      exact ⟨r1, r2, r3⟩
    · rw [if_neg hr] at hq
      exact absurd hq (by simp)

/-- **The slope part of the contract.** -/
theorem lin_slope_ok {di : DevInS} {s : ℕ → ℝ} {tc : List ℝ} {T0 T : ℝ}
    (h : DevInSOK di s tc T0 T) (hok : level1linS.ok (linNum di) = true) (d g s' b : Iv)
    {vb : ℝ} {q : Iv × Iv × Iv} (hvb : InFx b vb) (hq : linMvt (linNum di) d g s' b = some q) :
    Net.SlopeHull.TermSlope2
      (fun vd vg vs => Net.Dev.Level1Lin.cur (Net.Dev.Level1Lin.model.bind s tc di.wl di.l T0) T
        vd vg vs vb)
      (ofFx d.1) (ofFx d.2) (ofFx g.1) (ofFx g.2) (ofFx s'.1) (ofFx s'.2)
      (ofFx q.1.1, ofFx q.1.2) (ofFx q.2.1.1, ofFx q.2.1.2) (ofFx q.2.2.1, ofFx q.2.2.2) := by
  obtain ⟨hf0, hk0, hl0, he0⟩ := level1linS_ok hok
  set P := Net.Dev.Level1Lin.model.bind s tc di.wl di.l T0 with hP
  set nm := linNum di with hnm
  have hd := l1num_in h
  have hk := linNum_k h hf0
  have hlam : ofFx nm.lam.1 ≤ P.base.lam ∧ P.base.lam ≤ ofFx nm.lam.2 := hd.lam
  have hl0' : 0 ≤ P.base.lam := (NetSound.ofFx_nonneg.2 hl0).trans hlam.1
  have hkL0 : (0 : ℝ) ≤ ofFx nm.k.1 := NetSound.ofFx_nonneg.2 hk0
  have he : ofFx nm.eta.1 ≤ P.base.eta ∧ P.base.eta ≤ ofFx nm.eta.2 := hd.eta
  have hB := lin_boxOK h he0 d g s' b hvb
  obtain ⟨w1, w2, w3⟩ := linMvt_wider nm d g s' b hq
  have xlf : ofFx (max 0 (d.1 - s'.2)) = max 0 (ofFx d.1 - ofFx s'.2) := by
    rw [ofFx_max0, NetSound.ofFx_sub]
  have xhf : ofFx (d.2 - s'.1) = ofFx d.2 - ofFx s'.1 := NetSound.ofFx_sub _ _
  have xlr : ofFx (max 0 (s'.1 - d.2)) = max 0 (ofFx s'.1 - ofFx d.2) := by
    rw [ofFx_max0, NetSound.ofFx_sub]
  have xhr : ofFx (s'.2 - d.1) = ofFx s'.2 - ofFx d.1 := NetSound.ofFx_sub _ _
  have hGf := linGmGd_gradOK nm hkL0 hk hl0' hlam.2 (max 0 (d.1 - s'.2)) (d.2 - s'.1)
    (ovDn (linDev nm) g s'.2 b) (ovUp (linDev nm) g s'.1 b)
    (g.1 - d.2 - nm.vt.2 + nm.K.1 - (etaU (linDev nm) s'.2 b).2)
    (g.2 - d.1 - nm.vt.1 + nm.K.2 - (etaU (linDev nm) s'.1 b).1)
  have hGr := linGmGd_gradOK nm hkL0 hk hl0' hlam.2 (max 0 (s'.1 - d.2)) (s'.2 - d.1)
    (ovDn (linDev nm) g d.2 b) (ovUp (linDev nm) g d.1 b)
    (g.1 - s'.2 - nm.vt.2 + nm.K.1 - (etaU (linDev nm) d.2 b).2)
    (g.2 - s'.1 - nm.vt.1 + nm.K.2 - (etaU (linDev nm) d.1 b).1)
  rw [xlf, xhf] at hGf
  rw [xlr, xhr] at hGr
  have hS := termSlope2_schema (linLaw (Net.Dev.Level1Lin.kT P T) P.base.lam) hB hGf hGr
    (etaGm_ok he) (etaGm_ok he)
  have hfun : (fun vd vg vs => Net.Dev.Level1Lin.cur P T vd vg vs vb) =
      fun vd vg vs => (linLaw (Net.Dev.Level1Lin.kT P T) P.base.lam).chan P.base.eta
        (-P.base.vt0 + P.base.kappa * (T - P.base.T0) + P.base.eta * vb) vd vg vs := by
    funext vd vg vs; exact lin_cur_eq P T vd vg vs vb
  rw [hfun]
  exact termSlope2_widen hS w1 w2 w3

/-! ## The current -/

/-- The oriented current as `Level1T`'s `core` at `λ = 0` plus the saturation term. -/
noncomputable def linTerm (k lam a x : ℝ) : ℝ :=
  Mono.core k a x 0 + k / 2 * lam * pos a ^ 2 * pos (x - a)

theorem lin_id_term (P : Net.Dev.Level1Lin.Params) (T vgs x vsb : ℝ) (hx : 0 ≤ x) :
    Net.Dev.Level1Lin.id P T (vgs, x, vsb) =
      linTerm (Net.Dev.Level1Lin.kT P T) P.base.lam (vgs - Level1T.vt P.base T vsb) x := by
  set a := vgs - Level1T.vt P.base T vsb with ha
  simp only [Net.Dev.Level1Lin.id, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, ← ha, linTerm,
    Mono.core]
  by_cases h0 : a ≤ 0
  · have hpa : pos a = 0 := by simp [SlopeHull.pos, max_eq_right h0]
    simp [h0, hpa]
  · have hpa : pos a = a := by simp [SlopeHull.pos, max_eq_left (by linarith : 0 ≤ a)]
    simp only [h0, if_false, hpa]
    by_cases h1 : x < a
    · have hpx : pos (x - a) = 0 := by simp [SlopeHull.pos, max_eq_right (by linarith : x - a ≤ 0)]
      simp only [h1, if_true, hpx]; ring
    · have hpx : pos (x - a) = x - a := by
        simp [SlopeHull.pos, max_eq_left (by linarith [not_lt.1 h1] : 0 ≤ x - a)]
      simp only [h1, if_false, hpx]; ring

theorem lin_cur_fwd (P : Net.Dev.Level1Lin.Params) {T vd vg vs vb : ℝ} (h : vs ≤ vd) :
    Net.Dev.Level1Lin.cur P T vd vg vs vb =
      linTerm (Net.Dev.Level1Lin.kT P T) P.base.lam (Mono.ov P.base T vg vs vb) (vd - vs) := by
  rw [Net.Dev.Level1Lin.cur, if_pos h, lin_id_term _ _ _ _ _ (by linarith)]
  rfl

theorem lin_cur_rev (P : Net.Dev.Level1Lin.Params) {T vd vg vs vb : ℝ} (h : vd < vs) :
    Net.Dev.Level1Lin.cur P T vd vg vs vb =
      -linTerm (Net.Dev.Level1Lin.kT P T) P.base.lam (Mono.ov P.base T vg vd vb) (vs - vd) := by
  rw [Net.Dev.Level1Lin.cur, if_neg (not_le.2 h), lin_id_term _ _ _ _ _ (by linarith)]
  rfl

theorem linTerm_nonneg {k lam a x : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ linTerm k lam a x := by
  unfold linTerm
  have h1 := Mono.core_nonneg (d := a) hk le_rfl hx
  have h2 : 0 ≤ k / 2 * lam * pos a ^ 2 * pos (x - a) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hl) (sq_nonneg _)) (pos_nonneg _)
  linarith

theorem sat_mono {k1 k2 l1 l2 a1 a2 y1 y2 : ℝ} (hk1 : 0 ≤ k1) (hk : k1 ≤ k2) (hl1 : 0 ≤ l1)
    (hl : l1 ≤ l2) (ha : a1 ≤ a2) (hy : y1 ≤ y2) :
    k1 / 2 * l1 * pos a1 ^ 2 * pos y1 ≤ k2 / 2 * l2 * pos a2 ^ 2 * pos y2 := by
  have p1 : pos a1 ^ 2 ≤ pos a2 ^ 2 := pow_le_pow_left₀ (pos_nonneg _) (pos_mono ha) 2
  have p2 : pos y1 ≤ pos y2 := pos_mono hy
  have q0 : 0 ≤ k2 / 2 * l2 := mul_nonneg (by linarith) (hl1.trans hl)
  have q1 : k1 / 2 * l1 ≤ k2 / 2 * l2 := mul_le_mul (by linarith) hl hl1 (by linarith)
  have q2 : k1 / 2 * l1 * pos a1 ^ 2 ≤ k2 / 2 * l2 * pos a2 ^ 2 :=
    mul_le_mul q1 p1 (sq_nonneg _) q0
  exact mul_le_mul q2 p2 (pos_nonneg _) (mul_nonneg q0 (sq_nonneg _))

theorem linTerm_le {k lam a x kH lH aH aL xH : ℝ} (hk0 : 0 ≤ k) (hkH : k ≤ kH) (hl0 : 0 ≤ lam)
    (hlH : lam ≤ lH) (hx0 : 0 ≤ x) (haH : a ≤ aH) (haL : aL ≤ a) (hx : x ≤ xH) :
    linTerm k lam a x ≤ Mono.core kH aH xH 0 + kH / 2 * lH * pos aH ^ 2 * pos (xH - aL) := by
  unfold linTerm
  have c1 : Mono.core k a x 0 ≤ Mono.core kH a x 0 := Mono.core_mono_k le_rfl hx0 hkH
  have c2 : Mono.core kH a x 0 ≤ Mono.core kH aH x 0 :=
    Mono.core_mono_d (hk0.trans hkH) le_rfl hx0 haH
  have c3 : Mono.core kH aH x 0 ≤ Mono.core kH aH xH 0 :=
    Mono.core_mono_x (hk0.trans hkH) le_rfl hx0 hx
  linarith [sat_mono hk0 hkH hl0 hlH haH (by linarith : x - a ≤ xH - aL)]

theorem linTerm_ge {k lam a x kL lL aL aH xL : ℝ} (hkL0 : 0 ≤ kL) (hkL : kL ≤ k) (hlL0 : 0 ≤ lL)
    (hlL : lL ≤ lam) (hxL0 : 0 ≤ xL) (haL : aL ≤ a) (haH : a ≤ aH) (hx : xL ≤ x) :
    Mono.core kL aL xL 0 + kL / 2 * lL * pos aL ^ 2 * pos (xL - aH) ≤ linTerm k lam a x := by
  unfold linTerm
  have c1 : Mono.core kL aL xL 0 ≤ Mono.core k aL xL 0 := Mono.core_mono_k le_rfl hxL0 hkL
  have c2 : Mono.core k aL xL 0 ≤ Mono.core k a xL 0 :=
    Mono.core_mono_d (hkL0.trans hkL) le_rfl hxL0 haL
  have c3 : Mono.core k a xL 0 ≤ Mono.core k a x 0 :=
    Mono.core_mono_x (hkL0.trans hkL) le_rfl hxL0 hx
  linarith [sat_mono hkL0 hkL hlL0 hlL haL (by linarith : xL - aH ≤ x - a)]

theorem coreUp0 (k d x : ℤ) : Mono.core (ofFx k) (ofFx d) (ofFx x) 0 ≤ ofFx (coreUp k d x 0) := by
  have := coreUp_sound k d x 0
  rwa [ofFx_zero'] at this

theorem coreDn0 (k d x : ℤ) : ofFx (coreDn k d x 0) ≤ Mono.core (ofFx k) (ofFx d) (ofFx x) 0 := by
  have := coreDn_sound k d x 0
  rwa [ofFx_zero'] at this

theorem lam_fx (k l a y : ℤ) :
    ofFx k / 2 * ofFx l * pos (ofFx a) ^ 2 * pos (ofFx y) =
      ((k * l * (States.pos a * States.pos a) * States.pos y : ℤ) : ℝ) / ((2 * D4 : ℤ) : ℝ) /
        10 ^ 12 := by
  rw [← ofFx_pos, ← ofFx_pos]
  simp only [NetSound.ofFx_def, D4, NetSound.D_eq]
  push_cast
  field_simp
  ring

theorem lamUp_sound (k l a y : ℤ) :
    ofFx k / 2 * ofFx l * pos (ofFx a) ^ 2 * pos (ofFx y) ≤ ofFx (lamUp k l a y) := by
  rw [lam_fx]
  exact ceilDiv_ofFx _ _ (by simp [D4, NetCheck.D])

theorem lamDn_sound (k l a y : ℤ) :
    ofFx (lamDn k l a y) ≤ ofFx k / 2 * ofFx l * pos (ofFx a) ^ 2 * pos (ofFx y) := by
  rw [lam_fx]
  exact floorDiv_ofFx _ _ (by simp [D4, NetCheck.D])

/-- **The corner part of the contract.** -/
theorem lin_in_corner {di : DevInS} {s : ℕ → ℝ} {tc : List ℝ} {T0 T : ℝ}
    (h : DevInSOK di s tc T0 T) (hok : level1linS.ok (linNum di) = true) {d g s' b : Iv}
    {vd vg vs vb : ℝ} (hvd : InFx d vd) (hvg : InFx g vg) (hvs : InFx s' vs) (hvb : InFx b vb) :
    InFx (linCorner (linNum di) d g s' b)
      (Net.Dev.Level1Lin.cur (Net.Dev.Level1Lin.model.bind s tc di.wl di.l T0) T vd vg vs vb) := by
  obtain ⟨hf0, hk0, hl0, he0⟩ := level1linS_ok hok
  set P := Net.Dev.Level1Lin.model.bind s tc di.wl di.l T0 with hP
  set nm := linNum di with hnm
  have hd := l1num_in h
  have hk := linNum_k h hf0
  have hlam : ofFx nm.lam.1 ≤ P.base.lam ∧ P.base.lam ≤ ofFx nm.lam.2 := hd.lam
  have hlL0 : (0 : ℝ) ≤ ofFx nm.lam.1 := NetSound.ofFx_nonneg.2 hl0
  have hl0' : 0 ≤ P.base.lam := hlL0.trans hlam.1
  have hkL0 : (0 : ℝ) ≤ ofFx nm.k.1 := NetSound.ofFx_nonneg.2 hk0
  have hk0' : 0 ≤ Net.Dev.Level1Lin.kT P T := hkL0.trans hk.1
  have hη : 0 ≤ P.base.eta := (NetSound.ofFx_nonneg.2 he0).trans hd.eta.1
  set k := Net.Dev.Level1Lin.kT P T
  set lam := P.base.lam
  -- overdrive bounds with source `v ∈ [vlo, vhi]`
  have oU : ∀ (v : ℤ) (w : ℝ), ofFx v ≤ w →
      Mono.ov P.base T vg w vb ≤ ofFx (ovUp (linDev nm) g v b) := fun v w hw =>
    (Mono.ov_anti hη hw).trans (ovUp_sound (v := v) hd hvg.2 hvb)
  have oD : ∀ (v : ℤ) (w : ℝ), w ≤ ofFx v →
      ofFx (ovDn (linDev nm) g v b) ≤ Mono.ov P.base T vg w vb := fun v w hw =>
    (ovDn_sound (v := v) hd hvg.1 hvb).trans (Mono.ov_anti hη hw)
  have hkH0 : 0 ≤ ofFx nm.k.2 := hk0'.trans hk.2
  have hlH0 : 0 ≤ ofFx nm.lam.2 := hl0'.trans hlam.2
  set dv := linDev nm
  unfold linCorner InFx
  simp only []
  constructor
  · -- lower end
    by_cases hc : s'.2 ≤ d.1
    · rw [if_pos hc]
      have hc' : ofFx s'.2 ≤ ofFx d.1 := NetSound.ofFx_le.2 hc
      have ho : vs ≤ vd := by linarith [hvs.2, hvd.1]
      rw [lin_cur_fwd P ho, NetSound.ofFx_add]
      set xi := d.1 - s'.2 with hxi
      have hxe : ofFx xi = ofFx d.1 - ofFx s'.2 := NetSound.ofFx_sub _ _
      have hg := linTerm_ge (k := k) (lam := lam) (kL := ofFx nm.k.1) (lL := ofFx nm.lam.1)
        (aL := ofFx (ovDn dv g s'.2 b)) (aH := ofFx (ovUp dv g s'.1 b)) (xL := ofFx xi)
        (a := Mono.ov P.base T vg vs vb) (x := vd - vs) hkL0 hk.1 hlL0 hlam.1
        (by rw [hxe]; linarith) (oD s'.2 vs hvs.2) (oU s'.1 vs hvs.1)
        (by rw [hxe]; linarith [hvs.2, hvd.1])
      have h1 := coreDn0 nm.k.1 (ovDn dv g s'.2 b) xi
      have h2 := lamDn_sound nm.k.1 nm.lam.1 (ovDn dv g s'.2 b) (xi - ovUp dv g s'.1 b)
      rw [NetSound.ofFx_sub xi] at h2
      linarith
    · rw [if_neg hc, NetSound.ofFx_neg, NetSound.ofFx_add]
      have hc' : ofFx d.1 < ofFx s'.2 := not_le.1 (fun h' => hc (NetSound.ofFx_le.1 h'))
      set xi := s'.2 - d.1 with hxi
      have hxe : ofFx xi = ofFx s'.2 - ofFx d.1 := NetSound.ofFx_sub _ _
      have hx0 : (0 : ℝ) ≤ ofFx xi := by rw [hxe]; linarith
      have hU := coreUp0 nm.k.2 (ovUp dv g d.1 b) xi
      have hL := lamUp_sound nm.k.2 nm.lam.2 (ovUp dv g d.1 b) (xi - ovDn dv g d.2 b)
      rw [NetSound.ofFx_sub xi] at hL
      by_cases ho : vs ≤ vd
      · rw [lin_cur_fwd P ho]
        have h1 := linTerm_nonneg (a := Mono.ov P.base T vg vs vb) hk0' hl0'
          (by linarith : 0 ≤ vd - vs)
        have h2 := linTerm_nonneg (a := ofFx (ovUp dv g d.1 b)) (x := ofFx xi) hkH0 hlH0 hx0
        have h3 : 0 ≤ ofFx nm.k.2 / 2 * ofFx nm.lam.2 * pos (ofFx (ovUp dv g d.1 b)) ^ 2 *
            pos (ofFx xi - ofFx (ovDn dv g d.2 b)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hlH0) (sq_nonneg _)) (pos_nonneg _)
        have h4 := Mono.core_nonneg (d := ofFx (ovUp dv g d.1 b)) hkH0 le_rfl hx0
        linarith
      · rw [not_le] at ho
        rw [lin_cur_rev P ho]
        have hle := linTerm_le (k := k) (lam := lam) (kH := ofFx nm.k.2) (lH := ofFx nm.lam.2)
          (aH := ofFx (ovUp dv g d.1 b)) (aL := ofFx (ovDn dv g d.2 b)) (xH := ofFx xi)
          (a := Mono.ov P.base T vg vd vb) (x := vs - vd) hk0' hk.2 hl0' hlam.2 (by linarith)
          (oU d.1 vd hvd.1) (oD d.2 vd hvd.2) (by rw [hxe]; linarith [hvs.2, hvd.1])
        linarith
  · -- upper end
    by_cases hc : s'.1 ≤ d.2
    · rw [if_pos hc, NetSound.ofFx_add]
      have hc' : ofFx s'.1 ≤ ofFx d.2 := NetSound.ofFx_le.2 hc
      set xi := d.2 - s'.1 with hxi
      have hxe : ofFx xi = ofFx d.2 - ofFx s'.1 := NetSound.ofFx_sub _ _
      have hx0 : (0 : ℝ) ≤ ofFx xi := by rw [hxe]; linarith
      have hU := coreUp0 nm.k.2 (ovUp dv g s'.1 b) xi
      have hL := lamUp_sound nm.k.2 nm.lam.2 (ovUp dv g s'.1 b) (xi - ovDn dv g s'.2 b)
      rw [NetSound.ofFx_sub xi] at hL
      by_cases ho : vs ≤ vd
      · rw [lin_cur_fwd P ho]
        have hle := linTerm_le (k := k) (lam := lam) (kH := ofFx nm.k.2) (lH := ofFx nm.lam.2)
          (aH := ofFx (ovUp dv g s'.1 b)) (aL := ofFx (ovDn dv g s'.2 b)) (xH := ofFx xi)
          (a := Mono.ov P.base T vg vs vb) (x := vd - vs) hk0' hk.2 hl0' hlam.2 (by linarith)
          (oU s'.1 vs hvs.1) (oD s'.2 vs hvs.2) (by rw [hxe]; linarith [hvs.1, hvd.2])
        linarith
      · rw [not_le] at ho
        rw [lin_cur_rev P ho]
        have h1 := linTerm_nonneg (a := Mono.ov P.base T vg vd vb) hk0' hl0'
          (by linarith : 0 ≤ vs - vd)
        have h3 : 0 ≤ ofFx nm.k.2 / 2 * ofFx nm.lam.2 * pos (ofFx (ovUp dv g s'.1 b)) ^ 2 *
            pos (ofFx xi - ofFx (ovDn dv g s'.2 b)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hlH0) (sq_nonneg _)) (pos_nonneg _)
        have h4 := Mono.core_nonneg (d := ofFx (ovUp dv g s'.1 b)) hkH0 le_rfl hx0
        linarith
    · rw [if_neg hc, NetSound.ofFx_neg, NetSound.ofFx_add]
      have hc' : ofFx d.2 < ofFx s'.1 := not_le.1 (fun h' => hc (NetSound.ofFx_le.1 h'))
      have ho : vd < vs := by linarith [hvs.1, hvd.2]
      rw [lin_cur_rev P ho]
      set xi := s'.1 - d.2 with hxi
      have hxe : ofFx xi = ofFx s'.1 - ofFx d.2 := NetSound.ofFx_sub _ _
      have hg := linTerm_ge (k := k) (lam := lam) (kL := ofFx nm.k.1) (lL := ofFx nm.lam.1)
        (aL := ofFx (ovDn dv g d.2 b)) (aH := ofFx (ovUp dv g d.1 b)) (xL := ofFx xi)
        (a := Mono.ov P.base T vg vd vb) (x := vs - vd) hkL0 hk.1 hlL0 hlam.1
        (by rw [hxe]; linarith) (oD d.2 vd hvd.2) (oU d.1 vd hvd.1)
        (by rw [hxe]; linarith [hvs.1, hvd.2])
      have h1 := coreDn0 nm.k.1 (ovDn dv g d.2 b) xi
      have h2 := lamDn_sound nm.k.1 nm.lam.1 (ovDn dv g d.2 b) (xi - ovUp dv g d.1 b)
      rw [NetSound.ofFx_sub xi] at h2
      linarith

/-! ## The contract -/

/-- **`Level1Lin` meets the states contract** with the record `level1linS`. -/
theorem level1linContractS : ContractS Net.Dev.Level1Lin.model level1linS where
  nq_eq := rfl
  cur_mem di s tc T0 T h hok d g s' b vd vg vs vb hd hg hs hb :=
    lin_in_corner h hok hd hg hs hb
  slope_ok di s tc T0 T h hok d g s' b vb q hvb hq :=
    lin_slope_ok h hok d g s' b hvb hq

end NetSound.States
