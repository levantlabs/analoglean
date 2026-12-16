import AnalogLean.Net.Sound.States2
import AnalogLean.Net.Dev.Level1BDLaw
import NetCheck.Dev.Level1BDStates

/-!
# The states v2 record of `Level1BD` meets the states contract (proof side)

`level1bdS` (`NetCheck/Dev/Level1BDStates.lean`, spec §14.14.9) against the trusted model
`Net.Dev.Level1BD.model`. The leaf numbers enclose the model's record (`bdnum_in`: `Level1T`'s
part by `l1num_in`, `m` and `σ` by `techIv_in`); the corner current encloses the channel current
(`bd_in_corner`: the law's monotonicity `law_le`/`le_law` at the overdrive bounds `ovUp_bd`,
`ovDn_bd`, then the rounding `bdCore_up`/`bdCore_dn`); the slope hull bounds every terminal step
(`bd_termSlope`: the law in `pos²` form `lawP`, its derivative `a′·gm + x′·gx` along a terminal
(`hasDerivAt_lawP`), the per-orientation bounds `bdG_sound`/`orient_sound`, the hull
`mvt_fwd_sub`/`mvt_rev_sub`, the mean value theorem by `SlopeHull.slope_split`). Together:
`level1bdContractS : ContractS Net.Dev.Level1BD.model level1bdS`. Nothing here is trusted.
-/

namespace NetSound.BDStates

open NetCheck NetCheck.States NetCheck.Dev Net NetSound.States
open Net.Dev.Level1BD (law law_le le_law law_nonneg cur_eq_law ov_eq Params)

/-! ## Leaf numbers -/

theorem techIv_in {t : TechS} {v : ℝ} (h : TechSOK t v) : InFx (techIv t) v := by
  cases t with
  | q a =>
    simp only [TechSOK] at h
    simp only [techIv, InFx]
    have hden : (0 : ℤ) < (a.den : ℤ) := by exact_mod_cast a.den_pos
    have hc : ((a : ℚ) : ℝ) = (a.num : ℝ) / (a.den : ℝ) := by rw [Rat.cast_def]
    constructor
    · refine (floorDiv_ofFx _ _ hden).trans (le_of_eq ?_)
      rw [← h, hc, NetSound.D_eq]; push_cast; field_simp <;> norm_num
    · refine le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ hden)
      rw [← h, hc, NetSound.D_eq]; push_cast; field_simp <;> norm_num
  | iv I => exact h

theorem forall₂_getD {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ {d1 : α} {d2 : β} (i : ℕ), R d1 d2 → R (l1.getD i d1) (l2.getD i d2)
  | _, _, .nil, _, _, _, h => by simpa using h
  | _, _, .cons hab _, _, _, 0, _ => by simpa using hab
  | _, _, .cons _ hl, _, _, i + 1, h => by simpa using forall₂_getD hl i h

/-- The model's record at a leaf input. -/
noncomputable abbrev bdP (di : DevInS) (s : ℕ → ℝ) (tc : List ℝ) (T0 : ℝ) : Params :=
  Net.Dev.Level1BD.model.bind s tc di.wl di.l T0

/-- What `bd_in_corner` and the slopes need of the leaf numbers. -/
structure BDIn (P : Params) (T : ℝ) (nm : BDNum) : Prop where
  k : InFx nm.k (Level1T.kT P.base T)
  lam : InFx nm.lam P.base.lam
  vt : InFx nm.vt P.base.vt0
  eta : InFx nm.eta P.base.eta
  K : InFx nm.K (P.base.kappa * (T - P.base.T0))
  m : InFx nm.m P.m
  sig : InFx nm.sig P.sigma

theorem bdnum_in {di : DevInS} {s : ℕ → ℝ} {tc : List ℝ} {T0 T : ℝ}
    (h : DevInSOK di s tc T0 T) : BDIn (bdP di s tc T0) T (bdnum di) := by
  have hb := l1num_in h
  have h0 : TechSOK (TechS.q 0) (0 : ℝ) := by simp [TechSOK]
  have hm := forall₂_getD h.tc 2 h0
  have hs := forall₂_getD h.tc 3 h0
  exact ⟨hb.k, hb.lam, hb.vt, hb.eta, hb.K, techIv_in hm, techIv_in hs⟩

theorem bdOk_spec {nm : BDNum} (h : bdOk nm = true) :
    0 ≤ nm.k.1 ∧ 0 ≤ nm.lam.1 ∧ 0 ≤ nm.eta.1 ∧ 0 ≤ nm.sig.1 ∧ D ≤ nm.m.1 := by
  simpa [bdOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-! ## Overdrive bounds -/

/-- `bdEtaU` is `etaU` of a `Dev` with the same `η`. -/
theorem bdEtaU_sound {nm : BDNum} {v : ℤ} {b : Iv} {η vb : ℝ} (he : InFx nm.eta η)
    (hb : InFx b vb) :
    ofFx (bdEtaU nm v b).1 ≤ η * (ofFx v - vb) ∧ η * (ofFx v - vb) ≤ ofFx (bdEtaU nm v b).2 :=
  etaU_sound (dv := l1dev ⟨nm.k, nm.lam, nm.vt, nm.eta, nm.K⟩) (v := v) he hb

theorem sigx_up {σL σH : ℤ} {σ X : ℝ} (x : ℤ) (hσ : InFx (σL, σH) σ) (hσ0 : 0 ≤ σ)
    (hx0 : 0 ≤ ofFx x) (hX : X ≤ ofFx x) : σ * X ≤ ofFx (ceilDiv (σH * x) D) := by
  have h1 : σ * X ≤ σ * ofFx x := mul_le_mul_of_nonneg_left hX hσ0
  have h2 : σ * ofFx x ≤ ofFx σH * ofFx x := mul_le_mul_of_nonneg_right hσ.2 hx0
  refine h1.trans (h2.trans (le_trans (le_of_eq ?_) (ceilDiv_ofFx _ _ NetSound.D_pos)))
  rw [ofFx_mul, NetSound.D_cast]; ring

theorem sigx_dn {σL σH : ℤ} {σ X : ℝ} (x : ℤ) (hσ : InFx (σL, σH) σ) (hσL : 0 ≤ ofFx σL)
    (hx0 : 0 ≤ ofFx x) (hX : ofFx x ≤ X) : ofFx (floorDiv (σL * x) D) ≤ σ * X := by
  have hσ0 : 0 ≤ σ := hσL.trans hσ.1
  have h1 : ofFx σL * ofFx x ≤ σ * ofFx x := mul_le_mul_of_nonneg_right hσ.1 hx0
  have h2 : σ * ofFx x ≤ σ * X := mul_le_mul_of_nonneg_left hX hσ0
  refine le_trans (floorDiv_ofFx _ _ NetSound.D_pos) (le_trans (le_of_eq ?_) (h1.trans h2))
  rw [ofFx_mul, NetSound.D_cast]; ring

/-- Upper bound of the overdrive of one orientation (source value `vs`, drain value `vd`). -/
theorem ovUp_bd {P : Params} {T : ℝ} {nm : BDNum} (hn : BDIn P T nm) (he0 : 0 ≤ P.base.eta)
    (hσ0 : 0 ≤ P.sigma) {g b : Iv} {v x : ℤ} {vd vg vs vb : ℝ} (hg : vg ≤ ofFx g.2)
    (hb : InFx b vb) (hv : ofFx v ≤ vs) (hx0 : 0 ≤ vd - vs) (hx : vd - vs ≤ ofFx x) :
    Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb) ≤ ofFx (bdOvUp nm g v x b) := by
  have he := (bdEtaU_sound (v := v) hn.eta hb).1
  have hη : P.base.eta * (ofFx v - vb) ≤ P.base.eta * (vs - vb) :=
    mul_le_mul_of_nonneg_left (by linarith) he0
  have hs := sigx_up (σL := nm.sig.1) (σH := nm.sig.2) x hn.sig hσ0 (hx0.trans hx) hx
  rw [ov_eq]
  simp only [Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt, bdOvUp, NetSound.ofFx_sub, NetSound.ofFx_add]
  linarith [hn.vt.1, hn.K.2]

/-- Lower bound of the overdrive of one orientation. -/
theorem ovDn_bd {P : Params} {T : ℝ} {nm : BDNum} (hn : BDIn P T nm) (he0 : 0 ≤ P.base.eta)
    (hσL : 0 ≤ ofFx nm.sig.1) {g b : Iv} {v x : ℤ} {vd vg vs vb : ℝ} (hg : ofFx g.1 ≤ vg)
    (hb : InFx b vb) (hv : vs ≤ ofFx v) (hx0 : 0 ≤ ofFx x) (hx : ofFx x ≤ vd - vs) :
    ofFx (bdOvDn nm g v x b) ≤ Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb) := by
  have he := (bdEtaU_sound (v := v) hn.eta hb).2
  have hη : P.base.eta * (vs - vb) ≤ P.base.eta * (ofFx v - vb) :=
    mul_le_mul_of_nonneg_left (by linarith) he0
  have hs := sigx_dn (σL := nm.sig.1) (σH := nm.sig.2) x hn.sig hσL hx0 hx
  rw [ov_eq]
  simp only [Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt, bdOvDn, NetSound.ofFx_sub, NetSound.ofFx_add]
  linarith [hn.vt.2, hn.K.1]

/-! ## The rounded law -/

theorem D5_eq : D5 = 10 ^ 60 := by simp only [D5, NetSound.D_eq]; norm_num

theorem bdCore_fx (k a x lam m : ℤ) (hm : 0 < m) :
    law (ofFx k) (ofFx lam) (ofFx m) (ofFx a) (ofFx x) =
      if a ≤ 0 then 0
      else if m * x < a * D then
        ((k * (2 * a * x * D - m * x * x) * (D2 + lam * x) : ℤ) : ℝ) / ((2 * D5 : ℤ) : ℝ) / 10 ^ 12
      else ((k * a * a * (D2 + lam * x) : ℤ) : ℝ) / ((2 * m * D3 : ℤ) : ℝ) / 10 ^ 12 := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ha : ofFx a ≤ 0 ↔ a ≤ 0 := by
    rw [← NetSound.ofFx_le (b := 0)]; simp [NetSound.ofFx_def]
  have hx : ofFx m * ofFx x < ofFx a ↔ m * x < a * D := by
    rw [ofFx_mul, NetSound.ofFx_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [show ((10 : ℝ) ^ 24) = 10 ^ 12 * 10 ^ 12 by norm_num, ← mul_assoc,
      mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 10 ^ 12)]
    rw [NetSound.D_eq]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  simp only [law, Mono.core]
  by_cases h1 : a ≤ 0
  · simp [h1, ha.2 h1]
  · rw [ite_eq_right (fun h => h1 (ha.1 h)), ite_eq_right h1]
    by_cases h2 : m * x < a * D
    · rw [ite_eq_left (by rw [show ofFx m * ofFx x = ofFx m * ofFx x from rfl]; exact hx.2 h2),
        ite_eq_left h2]
      simp only [NetSound.ofFx_def, D2, D5_eq, NetSound.D_eq]
      push_cast
      field_simp
      ring
    · rw [ite_eq_right (fun h => h2 (hx.1 h)), ite_eq_right h2]
      simp only [NetSound.ofFx_def, D2, D3, NetSound.D_eq]
      push_cast
      field_simp
      ring

theorem bdCore_up (k a x lam m : ℤ) (hm : 0 < m) :
    law (ofFx k) (ofFx lam) (ofFx m) (ofFx a) (ofFx x) ≤ ofFx (bdCore true k a x lam m) := by
  rw [bdCore_fx k a x lam m hm]
  simp only [bdCore, ↓reduceIte]
  split_ifs
  · simp
  · exact ceilDiv_ofFx _ _ (by rw [D5_eq]; norm_num)
  · exact ceilDiv_ofFx _ _ (by simp only [D3, NetSound.D_eq]; positivity)

theorem bdCore_dn (k a x lam m : ℤ) (hm : 0 < m) :
    ofFx (bdCore false k a x lam m) ≤ law (ofFx k) (ofFx lam) (ofFx m) (ofFx a) (ofFx x) := by
  rw [bdCore_fx k a x lam m hm]
  simp only [bdCore, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · simp
  · exact floorDiv_ofFx _ _ (by rw [D5_eq]; norm_num)
  · exact floorDiv_ofFx _ _ (by simp only [D3, NetSound.D_eq]; positivity)

/-! ## The corner current -/

/-- **The NMOS-normalised channel current on a terminal box lies in `bdCorner`.** -/
theorem bd_in_corner {P : Params} {T : ℝ} {nm : BDNum} (hn : BDIn P T nm)
    (hok : bdOk nm = true) {d g s b : Iv} {vd vg vs vb : ℝ} (hd : InFx d vd) (hg : InFx g vg)
    (hs : InFx s vs) (hb : InFx b vb) :
    InFx (bdCorner nm d g s b) (Net.Dev.Level1BD.cur P T vd vg vs vb) := by
  obtain ⟨hk0, hl0, he0, hσ0, hm1⟩ := bdOk_spec hok
  have hkL : (0 : ℝ) ≤ ofFx nm.k.1 := NetSound.ofFx_nonneg.2 hk0
  have hlL : (0 : ℝ) ≤ ofFx nm.lam.1 := NetSound.ofFx_nonneg.2 hl0
  have hσL : (0 : ℝ) ≤ ofFx nm.sig.1 := NetSound.ofFx_nonneg.2 hσ0
  have hk : 0 ≤ Level1T.kT P.base T := hkL.trans hn.k.1
  have hl : 0 ≤ P.base.lam := hlL.trans hn.lam.1
  have he : 0 ≤ P.base.eta := (NetSound.ofFx_nonneg.2 he0).trans hn.eta.1
  have hσ : 0 ≤ P.sigma := hσL.trans hn.sig.1
  have hmL1 : (1 : ℝ) ≤ ofFx nm.m.1 := by
    have := NetSound.ofFx_le.2 hm1
    rwa [show ofFx D = 1 by simp [NetSound.ofFx_def, NetSound.D_eq]; norm_num] at this
  have hmL : (0 : ℝ) < ofFx nm.m.1 := by linarith
  have hm : 1 ≤ P.m := hmL1.trans hn.m.1
  have hm0 : 0 < P.m := by linarith
  have hmLi : 0 < nm.m.1 := by have := hm1; simp only [NetSound.D_eq] at this; omega
  have hmHi : 0 < nm.m.2 := lt_of_lt_of_le hmLi (NetSound.ofFx_le.1 (hn.m.1.trans hn.m.2))
  have hkH : (0 : ℝ) ≤ ofFx nm.k.2 := hk.trans hn.k.2
  have hlH : (0 : ℝ) ≤ ofFx nm.lam.2 := hl.trans hn.lam.2
  rw [cur_eq_law P T vd vg vs vb hm]
  simp only [bdCorner, InFx]
  constructor
  · -- lower bound, at the corner (dL, sH)
    by_cases h : s.2 ≤ d.1
    · rw [ite_eq_left h]
      have hsd : vs ≤ vd := by linarith [hs.2, hd.1, NetSound.ofFx_le.2 h]
      rw [ite_eq_left hsd]
      have hx0 : (0 : ℝ) ≤ ofFx (d.1 - s.2) := by
        rw [NetSound.ofFx_sub]; linarith [NetSound.ofFx_le.2 h]
      have hxv : ofFx (d.1 - s.2) ≤ vd - vs := by rw [NetSound.ofFx_sub]; linarith [hs.2, hd.1]
      refine (bdCore_dn _ _ _ _ _ hmHi).trans ?_
      exact le_law hkL hlL hx0 hm0 hn.k.1 hn.lam.1 hn.m.2
        (ovDn_bd hn he hσL hg.1 hb hs.2 hx0 hxv) hxv
    · rw [ite_eq_right h]
      have hx0 : (0 : ℝ) ≤ ofFx (s.2 - d.1) := by
        rw [NetSound.ofFx_sub]; linarith [NetSound.ofFx_le.2 (le_of_not_ge h)]
      by_cases hsd : vs ≤ vd
      · rw [ite_eq_left hsd, NetSound.ofFx_neg]
        have h0 := law_nonneg (a := Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb)) hk hl
          (by linarith : 0 ≤ vd - vs) hm0
        have h1 := law_nonneg (a := ofFx (bdOvUp nm g d.1 (s.2 - d.1) b)) hkH hlH hx0 hmL
        linarith [bdCore_up nm.k.2 (bdOvUp nm g d.1 (s.2 - d.1) b) (s.2 - d.1) nm.lam.2 nm.m.1
          hmLi]
      · rw [ite_eq_right hsd, NetSound.ofFx_neg, neg_le_neg_iff]
        have hx : vs - vd ≤ ofFx (s.2 - d.1) := by rw [NetSound.ofFx_sub]; linarith [hs.2, hd.1]
        refine le_trans ?_ (bdCore_up _ _ _ _ _ hmLi)
        exact law_le hk hl (by linarith) hmL hn.k.2 hn.lam.2 hn.m.1
          (ovUp_bd hn he hσ hg.2 hb hd.1 (by linarith) hx) hx
  · -- upper bound, at the corner (dH, sL)
    by_cases h : s.1 ≤ d.2
    · rw [ite_eq_left h]
      have hx0 : (0 : ℝ) ≤ ofFx (d.2 - s.1) := by
        rw [NetSound.ofFx_sub]; linarith [NetSound.ofFx_le.2 h]
      by_cases hsd : vs ≤ vd
      · rw [ite_eq_left hsd]
        have hx : vd - vs ≤ ofFx (d.2 - s.1) := by rw [NetSound.ofFx_sub]; linarith [hs.1, hd.2]
        refine le_trans ?_ (bdCore_up _ _ _ _ _ hmLi)
        exact law_le hk hl (by linarith) hmL hn.k.2 hn.lam.2 hn.m.1
          (ovUp_bd hn he hσ hg.2 hb hs.1 (by linarith) hx) hx
      · rw [ite_eq_right hsd]
        have h0 := law_nonneg (a := Net.Dev.Level1BD.ov P T (vg - vd, vs - vd, vd - vb)) hk hl
          (by linarith : 0 ≤ vs - vd) hm0
        have h1 := law_nonneg (a := ofFx (bdOvUp nm g s.1 (d.2 - s.1) b)) hkH hlH hx0 hmL
        linarith [bdCore_up nm.k.2 (bdOvUp nm g s.1 (d.2 - s.1) b) (d.2 - s.1) nm.lam.2 nm.m.1
          hmLi]
    · rw [ite_eq_right h, NetSound.ofFx_neg]
      have hsd : ¬ vs ≤ vd := by
        intro h'; exact h (NetSound.ofFx_le.1 (by linarith [hs.1, hd.2]))
      rw [ite_eq_right hsd, neg_le_neg_iff]
      have hx0 : (0 : ℝ) ≤ ofFx (s.1 - d.2) := by
        rw [NetSound.ofFx_sub]; linarith [NetSound.ofFx_le.2 (le_of_not_ge h)]
      have hxv : ofFx (s.1 - d.2) ≤ vs - vd := by rw [NetSound.ofFx_sub]; linarith [hs.1, hd.2]
      refine (bdCore_dn _ _ _ _ _ hmHi).trans ?_
      exact le_law hkL hlL hx0 hm0 hn.k.1 hn.lam.1 hn.m.2
        (ovDn_bd hn he hσL hg.1 hb hd.2 hx0 hxv) hxv


/-! ## Slopes: the law in `pos²` form and its derivative -/

open Net.SlopeHull (pos pos_nonneg pos_mono pos_sub_eq hasDerivAt_F slope_of_deriv slope_split
  TermSlope2)

/-- The law in `pos²` form (`core_eq_pos` at `k/m`, `m·x`, `λ/m`). -/
noncomputable def lawP (k lam m a x : ℝ) : ℝ :=
  k / m / 2 * (1 + lam / m * (m * x)) * (pos a ^ 2 - pos (a - m * x) ^ 2)

theorem law_eq_lawP (k lam a : ℝ) {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    law k lam m a x = lawP k lam m a x :=
  Net.SlopeHull.core_eq_pos _ _ _ _ (mul_nonneg hm hx)

theorem lawP_zero (k lam m a : ℝ) : lawP k lam m a 0 = 0 := by simp [lawP]

/-- The gate slope of one orientation. -/
noncomputable def gmB (k lam m a x : ℝ) : ℝ := k / m * (1 + lam * x) * (pos a - pos (a - m * x))

/-- The `vds`-slope of one orientation at fixed overdrive. -/
noncomputable def gxB (k lam m a x : ℝ) : ℝ :=
  k * (1 + lam * x) * pos (a - m * x) + k * lam * (pos a ^ 2 - pos (a - m * x) ^ 2) / (2 * m)

theorem hasDerivAt_lawP (k lam : ℝ) {m : ℝ} (hm : m ≠ 0) {a x : ℝ → ℝ} {a1 x1 t : ℝ}
    (ha : HasDerivAt a a1 t) (hx : HasDerivAt x x1 t) :
    HasDerivAt (fun t => lawP k lam m (a t) (x t))
      (a1 * gmB k lam m (a t) (x t) + x1 * gxB k lam m (a t) (x t)) t := by
  have h := hasDerivAt_F (k / m) (lam / m) (u := a) (v := fun t => a t - m * x t)
    (x := fun t => m * x t) ha (ha.sub (hx.const_mul m)) (hx.const_mul m)
  have e : k / m / 2 * (lam / m * (m * x1) * (pos (a t) ^ 2 - pos (a t - m * x t) ^ 2) +
      (1 + lam / m * (m * x t)) * (2 * pos (a t) * a1 - 2 * pos (a t - m * x t) * (a1 - m * x1))) =
      a1 * gmB k lam m (a t) (x t) + x1 * gxB k lam m (a t) (x t) := by
    simp only [gmB, gxB]
    field_simp
    ring
  exact h.congr_deriv e

theorem hasDerivAt_ov_d (P : Params) (T vg vs vb t : ℝ) :
    HasDerivAt (fun t => Net.Dev.Level1BD.ov P T (vg - vs, t - vs, vs - vb)) P.sigma t := by
  have e : (fun t => Net.Dev.Level1BD.ov P T (vg - vs, t - vs, vs - vb)) =
      fun t => (vg - vs - Level1T.vt P.base T (vs - vb) - P.sigma * vs) + P.sigma * t := by
    funext t
    rw [ov_eq]
    simp only [Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb]
    ring
  rw [e]
  exact (((hasDerivAt_id' t).const_mul P.sigma).const_add _).congr_deriv (mul_one _)

theorem hasDerivAt_ov_g (P : Params) (T vd vs vb t : ℝ) :
    HasDerivAt (fun t => Net.Dev.Level1BD.ov P T (t - vs, vd - vs, vs - vb)) 1 t := by
  have e : (fun t => Net.Dev.Level1BD.ov P T (t - vs, vd - vs, vs - vb)) =
      fun t => t + (-vs - Level1T.vt P.base T (vs - vb) + P.sigma * (vd - vs)) := by
    funext t
    rw [ov_eq]
    simp only [Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb]
    ring
  rw [e]
  exact (hasDerivAt_id' t).add_const _

theorem hasDerivAt_ov_s (P : Params) (T vg vd vb t : ℝ) :
    HasDerivAt (fun t => Net.Dev.Level1BD.ov P T (vg - t, vd - t, t - vb))
      (-1 - P.base.eta - P.sigma) t := by
  have e : (fun t => Net.Dev.Level1BD.ov P T (vg - t, vd - t, t - vb)) =
      fun t => (vg - P.base.vt0 + P.base.kappa * (T - P.base.T0) + P.base.eta * vb +
        P.sigma * vd) + (-1 - P.base.eta - P.sigma) * t := by
    funext t
    rw [ov_eq]
    simp only [Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt]
    ring
  rw [e]
  exact (((hasDerivAt_id' t).const_mul _).const_add _).congr_deriv (mul_one _)

/-! ## Slope bounds of one orientation -/

theorem pos_min_mul {a m x : ℝ} (hm : 0 < m) : pos (min a (m * x)) = m * pos (min (a / m) x) := by
  have h1 : min a (m * x) = m * min (a / m) x := by
    rw [mul_min_of_nonneg _ _ hm.le, mul_div_cancel₀ _ hm.ne']
  rw [h1]
  unfold Net.SlopeHull.pos
  rw [mul_max_of_nonneg _ _ hm.le, mul_zero]

theorem gmB_eq (k lam a : ℝ) {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    gmB k lam m a x = k * (1 + lam * x) * pos (min (a / m) x) := by
  rw [gmB, pos_sub_eq (mul_nonneg hm.le hx), pos_min_mul hm]
  field_simp

theorem gxB_eq (k lam a : ℝ) {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    gxB k lam m a x = k * ((1 + lam * x) * pos (a - m * x) +
      lam * (pos (min a (m * x)) * (pos (min a (m * x)) + 2 * pos (a - m * x))) / (2 * m)) := by
  have h := pos_sub_eq (a := a) (mul_nonneg hm hx)
  have e : pos a = pos (min a (m * x)) + pos (a - m * x) := by linarith
  rw [gxB, e]
  ring

theorem gmB_nonneg {k lam m a x : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hm : 0 < m) (hx : 0 ≤ x) :
    0 ≤ gmB k lam m a x := by
  rw [gmB_eq k lam a hm hx]
  exact mul_nonneg (mul_nonneg hk (by nlinarith [mul_nonneg hl hx])) (pos_nonneg _)

theorem posmin_lo {u aL mH a m xL x : ℝ} (hu : u ≤ aL / mH) (hm : 0 < m) (hmH : m ≤ mH)
    (ha : aL ≤ a) (hx : xL ≤ x) : pos (min u xL) ≤ pos (min (a / m) x) := by
  by_cases hu0 : u ≤ 0
  · have : pos (min u xL) = 0 := by
      unfold Net.SlopeHull.pos; exact max_eq_right ((min_le_left _ _).trans hu0)
    rw [this]; exact pos_nonneg _
  · have hmH0 : 0 < mH := lt_of_lt_of_le hm hmH
    have haL : 0 < aL := by
      by_contra h
      exact hu0 (hu.trans (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hmH0.le))
    have h1 : aL / mH ≤ aL / m := div_le_div_of_nonneg_left haL.le hm hmH
    have h2 : aL / m ≤ a / m := div_le_div_of_nonneg_right ha hm.le
    exact pos_mono (min_le_min (hu.trans (h1.trans h2)) hx)

theorem posmin_hi {u aH mL a m xH x : ℝ} (hu : aH / mL ≤ u) (hmL : 0 < mL) (hm : mL ≤ m)
    (ha : a ≤ aH) (hx : x ≤ xH) : pos (min (a / m) x) ≤ pos (min u xH) := by
  have hm0 : 0 < m := lt_of_lt_of_le hmL hm
  by_cases ha0 : a ≤ 0
  · have : pos (min (a / m) x) = 0 := by
      unfold Net.SlopeHull.pos
      exact max_eq_right ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg ha0 hm0.le))
    rw [this]; exact pos_nonneg _
  · have haH : 0 < aH := lt_of_lt_of_le (lt_of_not_ge ha0) ha
    have h1 : a / m ≤ aH / m := div_le_div_of_nonneg_right ha hm0.le
    have h2 : aH / m ≤ aH / mL := div_le_div_of_nonneg_left haH.le hmL hm
    exact pos_mono (min_le_min (h1.trans (h2.trans hu)) hx)

theorem cast_gm (kL lL xL uL : ℤ) :
    ((kL * (D2 + lL * xL) * uL : ℤ) : ℝ) / ((D3 : ℤ) : ℝ) / 10 ^ 12 =
      ofFx kL * (1 + ofFx lL * ofFx xL) * ofFx uL := by
  simp only [NetSound.ofFx_def, D2, D3, NetSound.D_eq]
  push_cast
  field_simp
  ring

theorem cast_gx (kL lL xL qL mH ML : ℤ) (hm : mH ≠ 0) :
    ((kL * (2 * (D2 + lL * xL) * qL * mH + lL * ML * (ML + 2 * qL) * D) : ℤ) : ℝ) /
        ((2 * mH * D3 : ℤ) : ℝ) / 10 ^ 12 =
      ofFx kL * ((1 + ofFx lL * ofFx xL) * ofFx qL +
        ofFx lL * (ofFx ML * (ofFx ML + 2 * ofFx qL)) / (2 * ofFx mH)) := by
  have hm' : (mH : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [NetSound.ofFx_def, D2, D3, NetSound.D_eq]
  push_cast
  field_simp
  ring

theorem cast_div (aL mH : ℤ) (hm : mH ≠ 0) :
    ((aL * D : ℤ) : ℝ) / (mH : ℝ) / 10 ^ 12 = ofFx aL / ofFx mH := by
  have hm' : (mH : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [NetSound.ofFx_def, NetSound.D_eq]
  push_cast
  field_simp
  norm_num

theorem cast_mulD (a b : ℤ) : ((a * b : ℤ) : ℝ) / ((D : ℤ) : ℝ) / 10 ^ 12 = ofFx a * ofFx b := by
  rw [ofFx_mul, NetSound.D_cast]; ring

/-- **`bdG` rounds outward**: the gate slope and the drain slope `gx + σ·gm` of one orientation
lie in its intervals, from the ranges of `k, λ, m, σ`, `x`, the overdrive `a` and `a − m·x`. -/
theorem bdG_sound {nm : BDNum} {k lam m σ a x : ℝ} (hk : InFx nm.k k) (hl : InFx nm.lam lam)
    (hm : InFx nm.m m) (hσ : InFx nm.sig σ) (hk0 : 0 ≤ nm.k.1) (hl0 : 0 ≤ nm.lam.1)
    (hσ0 : 0 ≤ nm.sig.1) (hm1 : D ≤ nm.m.1) {xL xH aL aH cL cH : ℤ} (hxL0 : 0 ≤ ofFx xL)
    (hx : InFx (xL, xH) x) (ha : InFx (aL, aH) a) (hc : InFx (cL, cH) (a - m * x)) :
    InFx (bdG nm xL xH aL aH cL cH).1 (gmB k lam m a x) ∧
      InFx (bdG nm xL xH aL aH cL cH).2 (gxB k lam m a x + σ * gmB k lam m a x) := by
  have hkL : (0 : ℝ) ≤ ofFx nm.k.1 := NetSound.ofFx_nonneg.2 hk0
  have hlL : (0 : ℝ) ≤ ofFx nm.lam.1 := NetSound.ofFx_nonneg.2 hl0
  have hσL : (0 : ℝ) ≤ ofFx nm.sig.1 := NetSound.ofFx_nonneg.2 hσ0
  have hk' : 0 ≤ k := hkL.trans hk.1
  have hl' : 0 ≤ lam := hlL.trans hl.1
  have hσ' : 0 ≤ σ := hσL.trans hσ.1
  have hmL1 : (1 : ℝ) ≤ ofFx nm.m.1 := by
    have := NetSound.ofFx_le.2 hm1
    rwa [show ofFx D = 1 by simp [NetSound.ofFx_def, NetSound.D_eq]; norm_num] at this
  have hmL : (0 : ℝ) < ofFx nm.m.1 := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le hmL hm.1
  have hmH : (0 : ℝ) < ofFx nm.m.2 := lt_of_lt_of_le hm0 hm.2
  have hmLi : nm.m.1 ≠ 0 := by
    intro h; rw [h] at hmL; simp at hmL
  have hmHi : nm.m.2 ≠ 0 := by
    intro h; rw [h] at hmH; simp at hmH
  have hmHp : (0 : ℤ) < 2 * nm.m.2 * D3 := by
    have : (0 : ℤ) < nm.m.2 := by
      have := hmH; rw [NetSound.ofFx_def] at this
      exact_mod_cast (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 10 ^ 12)).1 this
    simp only [D3, NetSound.D_eq]; positivity
  have hmLp : (0 : ℤ) < 2 * nm.m.1 * D3 := by
    have : (0 : ℤ) < nm.m.1 := by
      have := hmL; rw [NetSound.ofFx_def] at this
      exact_mod_cast (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 10 ^ 12)).1 this
    simp only [D3, NetSound.D_eq]; positivity
  have hmLz : (0 : ℤ) < nm.m.1 := by
    have := hmL; rw [NetSound.ofFx_def] at this
    exact_mod_cast (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 10 ^ 12)).1 this
  have hmHz : (0 : ℤ) < nm.m.2 := lt_of_lt_of_le hmLz (NetSound.ofFx_le.1 (hm.1.trans hm.2))
  have hD3 : (0 : ℤ) < D3 := by simp only [D3, NetSound.D_eq]; norm_num
  have hx0 : 0 ≤ x := hxL0.trans hx.1
  have f0 : 0 ≤ 1 + ofFx nm.lam.1 * ofFx xL := by nlinarith [mul_nonneg hlL hxL0]
  have f1 : 1 + ofFx nm.lam.1 * ofFx xL ≤ 1 + lam * x := by
    nlinarith [mul_le_mul hl.1 hx.1 hxL0 hl']
  have f2 : 1 + lam * x ≤ 1 + ofFx nm.lam.2 * ofFx xH := by
    nlinarith [mul_le_mul hl.2 hx.2 hx0 (hl'.trans hl.2)]
  -- the gate slope
  have gL : ofFx (floorDiv (nm.k.1 * (D2 + nm.lam.1 * xL) *
      States.pos (min (floorDiv (aL * D) nm.m.2) xL)) D3) ≤ gmB k lam m a x := by
    refine ((floorDiv_ofFx _ _ hD3).trans (le_of_eq (cast_gm _ _ _ _))).trans ?_
    rw [gmB_eq k lam a hm0 hx0, ofFx_pos_min]
    have hu : ofFx (floorDiv (aL * D) nm.m.2) ≤ ofFx aL / ofFx nm.m.2 :=
      (floorDiv_ofFx _ _ hmHz).trans (le_of_eq (cast_div _ _ hmHi))
    exact mul_le_mul (mul_le_mul hk.1 f1 f0 hk') (posmin_lo hu hm0 hm.2 ha.1 hx.1)
      (pos_nonneg _) (mul_nonneg hk' (f0.trans f1))
  have gH : gmB k lam m a x ≤ ofFx (ceilDiv (nm.k.2 * (D2 + nm.lam.2 * xH) *
      States.pos (min (ceilDiv (aH * D) nm.m.1) xH)) D3) := by
    refine le_trans ?_ (le_trans (le_of_eq (cast_gm _ _ _ _).symm) (ceilDiv_ofFx _ _ hD3))
    rw [gmB_eq k lam a hm0 hx0, ofFx_pos_min]
    have hu : ofFx aH / ofFx nm.m.1 ≤ ofFx (ceilDiv (aH * D) nm.m.1) :=
      le_trans (le_of_eq (cast_div _ _ hmLi).symm) (ceilDiv_ofFx _ _ hmLz)
    exact mul_le_mul (mul_le_mul hk.2 f2 (f0.trans f1) (hk'.trans hk.2))
      (posmin_hi hu hmL hm.1 ha.2 hx.2) (pos_nonneg _)
      (mul_nonneg (hk'.trans hk.2) ((f0.trans f1).trans f2))
  -- the drain slope at fixed overdrive
  have hq := pos_mono hc.1
  have hq' := pos_mono hc.2
  have hM0 := pos_nonneg (min a (m * x))
  have hqp := pos_nonneg (a - m * x)
  have xL_le : ofFx nm.m.1 * ofFx xL ≤ m * x := mul_le_mul hm.1 hx.1 hxL0 hm0.le
  have xH_ge : m * x ≤ ofFx nm.m.2 * ofFx xH := mul_le_mul hm.2 hx.2 hx0 hmH.le
  have xL' : ofFx (floorDiv (nm.m.1 * xL) D) ≤ m * x :=
    ((floorDiv_ofFx _ _ NetSound.D_pos).trans (le_of_eq (cast_mulD _ _))).trans xL_le
  have xH' : m * x ≤ ofFx (ceilDiv (nm.m.2 * xH) D) :=
    xH_ge.trans (le_trans (le_of_eq (cast_mulD _ _).symm) (ceilDiv_ofFx _ _ NetSound.D_pos))
  have hML : pos (min (ofFx aL) (ofFx (floorDiv (nm.m.1 * xL) D))) ≤ pos (min a (m * x)) :=
    pos_mono (min_le_min ha.1 xL')
  have hMH : pos (min a (m * x)) ≤ pos (min (ofFx aH) (ofFx (ceilDiv (nm.m.2 * xH) D))) :=
    pos_mono (min_le_min ha.2 xH')
  have xL_ : ofFx (floorDiv (nm.m.1 * xL) D) ≤ m * x := xL'
  have gxL : ofFx (floorDiv (nm.k.1 * (2 * (D2 + nm.lam.1 * xL) * States.pos cL * nm.m.2 +
      nm.lam.1 * States.pos (min aL (floorDiv (nm.m.1 * xL) D)) *
        (States.pos (min aL (floorDiv (nm.m.1 * xL) D)) + 2 * States.pos cL) * D))
      (2 * nm.m.2 * D3)) ≤ gxB k lam m a x := by
    refine ((floorDiv_ofFx _ _ hmHp).trans (le_of_eq (cast_gx _ _ _ _ _ _ hmHi))).trans ?_
    rw [gxB_eq k lam a hm0.le hx0, ofFx_pos_min, ofFx_pos]
    set ML := pos (min (ofFx aL) (ofFx (floorDiv (nm.m.1 * xL) D)))
    set qL := pos (ofFx cL)
    have hML0 : 0 ≤ ML := pos_nonneg _
    have hqL0 : 0 ≤ qL := pos_nonneg _
    have t1 : (1 + ofFx nm.lam.1 * ofFx xL) * qL ≤ (1 + lam * x) * pos (a - m * x) :=
      mul_le_mul f1 hq hqL0 (f0.trans f1)
    have u1 : ML * (ML + 2 * qL) ≤ pos (min a (m * x)) * (pos (min a (m * x)) +
        2 * pos (a - m * x)) := mul_le_mul hML (by linarith) (by linarith) hM0
    have v1 : ofFx nm.lam.1 * (ML * (ML + 2 * qL)) ≤ lam * (pos (min a (m * x)) *
        (pos (min a (m * x)) + 2 * pos (a - m * x))) :=
      mul_le_mul hl.1 u1 (mul_nonneg hML0 (by linarith)) hl'
    have w1 : ofFx nm.lam.1 * (ML * (ML + 2 * qL)) / (2 * ofFx nm.m.2) ≤
        lam * (pos (min a (m * x)) * (pos (min a (m * x)) + 2 * pos (a - m * x))) / (2 * m) :=
      div_le_div₀ (mul_nonneg (hlL.trans hl.1) (mul_nonneg hM0 (by linarith))) v1
        (by linarith) (by linarith [hm.2])
    have w0 : 0 ≤ (1 + ofFx nm.lam.1 * ofFx xL) * qL +
        ofFx nm.lam.1 * (ML * (ML + 2 * qL)) / (2 * ofFx nm.m.2) :=
      add_nonneg (mul_nonneg f0 hqL0)
        (div_nonneg (mul_nonneg hlL (mul_nonneg hML0 (by linarith))) (by linarith))
    exact mul_le_mul hk.1 (by linarith) w0 hk'
  have gxH : gxB k lam m a x ≤ ofFx (ceilDiv (nm.k.2 * (2 * (D2 + nm.lam.2 * xH) *
      States.pos cH * nm.m.1 + nm.lam.2 * States.pos (min aH (ceilDiv (nm.m.2 * xH) D)) *
        (States.pos (min aH (ceilDiv (nm.m.2 * xH) D)) + 2 * States.pos cH) * D))
      (2 * nm.m.1 * D3)) := by
    refine le_trans ?_ (le_trans (le_of_eq (cast_gx _ _ _ _ _ _ hmLi).symm)
      (ceilDiv_ofFx _ _ hmLp))
    rw [gxB_eq k lam a hm0.le hx0, ofFx_pos_min, ofFx_pos]
    set MH := pos (min (ofFx aH) (ofFx (ceilDiv (nm.m.2 * xH) D)))
    set qH := pos (ofFx cH)
    have hlH : 0 ≤ ofFx nm.lam.2 := hl'.trans hl.2
    have t2 : (1 + lam * x) * pos (a - m * x) ≤ (1 + ofFx nm.lam.2 * ofFx xH) * qH :=
      mul_le_mul f2 hq' hqp ((f0.trans f1).trans f2)
    have u2 : pos (min a (m * x)) * (pos (min a (m * x)) + 2 * pos (a - m * x)) ≤
        MH * (MH + 2 * qH) := mul_le_mul hMH (by linarith) (by linarith) (hM0.trans hMH)
    have v2 : lam * (pos (min a (m * x)) * (pos (min a (m * x)) + 2 * pos (a - m * x))) ≤
        ofFx nm.lam.2 * (MH * (MH + 2 * qH)) :=
      mul_le_mul hl.2 u2 (mul_nonneg hM0 (by linarith)) hlH
    have w2 : lam * (pos (min a (m * x)) * (pos (min a (m * x)) + 2 * pos (a - m * x))) /
        (2 * m) ≤ ofFx nm.lam.2 * (MH * (MH + 2 * qH)) / (2 * ofFx nm.m.1) :=
      div_le_div₀ (mul_nonneg hlH (mul_nonneg (hM0.trans hMH) (by linarith))) v2
        (by linarith) (by linarith [hm.1])
    have w0 : 0 ≤ (1 + lam * x) * pos (a - m * x) +
        lam * (pos (min a (m * x)) * (pos (min a (m * x)) + 2 * pos (a - m * x))) / (2 * m) :=
      add_nonneg (mul_nonneg (f0.trans f1) hqp)
        (div_nonneg (mul_nonneg hl' (mul_nonneg hM0 (by linarith))) (by linarith))
    exact mul_le_mul hk.2 (by linarith) w0 (hk'.trans hk.2)
  have hg0 : 0 ≤ gmB k lam m a x := gmB_nonneg hk' hl' hm0 hx0
  dsimp only [bdG]
  refine ⟨⟨gL, gH⟩, ⟨?_, ?_⟩⟩
  · rw [NetSound.ofFx_add]
    have hs : ofFx (floorDiv (nm.sig.1 * floorDiv (nm.k.1 * (D2 + nm.lam.1 * xL) *
        States.pos (min (floorDiv (aL * D) nm.m.2) xL)) D3) D) ≤ σ * gmB k lam m a x := by
      refine ((floorDiv_ofFx _ _ NetSound.D_pos).trans (le_of_eq (cast_mulD _ _))).trans ?_
      exact (mul_le_mul_of_nonneg_left gL hσL).trans (mul_le_mul_of_nonneg_right hσ.1 hg0)
    linarith
  · rw [NetSound.ofFx_add]
    have hs : σ * gmB k lam m a x ≤ ofFx (ceilDiv (nm.sig.2 * ceilDiv (nm.k.2 *
        (D2 + nm.lam.2 * xH) * States.pos (min (ceilDiv (aH * D) nm.m.1) xH)) D3) D) := by
      refine le_trans ?_ (le_trans (le_of_eq (cast_mulD _ _).symm)
        (ceilDiv_ofFx _ _ NetSound.D_pos))
      exact (mul_le_mul_of_nonneg_right hσ.2 hg0).trans
        (mul_le_mul_of_nonneg_left gH (hσ'.trans hσ.2))
    linarith


/-! ## One orientation on the terminal box -/

theorem prodB {f1 f2 xL xH : ℤ} {f x : ℝ} (hf : InFx (f1, f2) f) (hx : InFx (xL, xH) x) :
    ofFx (floorDiv (min (min (f1 * xL) (f1 * xH)) (min (f2 * xL) (f2 * xH))) D) ≤ f * x ∧
      f * x ≤ ofFx (ceilDiv (max (max (f1 * xL) (f1 * xH)) (max (f2 * xL) (f2 * xH))) D) := by
  have hb : ofFx ((-xH, -xL) : Iv).1 ≤ -x ∧ -x ≤ ofFx ((-xH, -xL) : Iv).2 := by
    simp only [NetSound.ofFx_neg]; constructor <;> linarith [hx.1, hx.2]
  have h := etaU_sound (dv := l1dev ⟨(0, 0), (0, 0), (0, 0), (f1, f2), (0, 0)⟩) (v := 0) hf hb
  simp only [etaU, l1dev, zero_sub, neg_neg, NetSound.ofFx_zero] at h
  exact h

theorem ofFx_D : ofFx D = 1 := by simp [NetSound.ofFx_def, NetSound.D_eq]; norm_num

/-- **One orientation** (source `S`, drain `Dd`, at a point with `vS ≤ vD`): `bdOrient` encloses
the gate slope and the drain slope `gx + σ·gm`. -/
theorem orient_sound {P : Params} {T : ℝ} {nm : BDNum} (hn : BDIn P T nm)
    (hok : bdOk nm = true) {Dd g S b : Iv} {vD vg vS vb : ℝ} (hD : InFx Dd vD) (hg : InFx g vg)
    (hS : InFx S vS) (hb : InFx b vb) (h : vS ≤ vD) :
    InFx (bdOrient nm Dd g S b).1 (gmB (Level1T.kT P.base T) P.base.lam P.m
        (Net.Dev.Level1BD.ov P T (vg - vS, vD - vS, vS - vb)) (vD - vS)) ∧
      InFx (bdOrient nm Dd g S b).2 (gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vS, vD - vS, vS - vb)) (vD - vS) +
        P.sigma * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vS, vD - vS, vS - vb)) (vD - vS)) := by
  obtain ⟨hk0, hl0, he0, hσ0, hm1⟩ := bdOk_spec hok
  have he : 0 ≤ P.base.eta := (NetSound.ofFx_nonneg.2 he0).trans hn.eta.1
  have hσL : (0 : ℝ) ≤ ofFx nm.sig.1 := NetSound.ofFx_nonneg.2 hσ0
  have hσ : 0 ≤ P.sigma := hσL.trans hn.sig.1
  have hxL0 : 0 ≤ ofFx (max 0 (Dd.1 - S.2)) := by rw [ofFx_max0]; exact le_max_left _ _
  have hxl : ofFx (max 0 (Dd.1 - S.2)) ≤ vD - vS := by
    rw [ofFx_max0, NetSound.ofFx_sub]; exact max_le (by linarith) (by linarith [hD.1, hS.2])
  have hxh : vD - vS ≤ ofFx (Dd.2 - S.1) := by rw [NetSound.ofFx_sub]; linarith [hD.2, hS.1]
  have ha1 := ovDn_bd hn he hσL hg.1 hb hS.2 hxL0 hxl
  have ha2 := ovUp_bd hn he hσ hg.2 hb hS.1 (by linarith) hxh
  have hf : InFx (D + nm.sig.1 - nm.m.2, D + nm.sig.2 - nm.m.1) (1 + P.sigma - P.m) := by
    simp only [InFx, NetSound.ofFx_sub, NetSound.ofFx_add, ofFx_D]
    constructor <;> linarith [hn.sig.1, hn.sig.2, hn.m.1, hn.m.2]
  have hP := prodB hf (x := vD - vS) ⟨hxl, hxh⟩
  have hce : Net.Dev.Level1BD.ov P T (vg - vS, vD - vS, vS - vb) - P.m * (vD - vS) =
      (vg - vD) - P.base.vt0 + P.base.kappa * (T - P.base.T0) - P.base.eta * (vS - vb) +
        (1 + P.sigma - P.m) * (vD - vS) := by
    rw [ov_eq]; simp only [Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt]; ring
  have he1 := (bdEtaU_sound (v := S.1) hn.eta hb).1
  have he2 := (bdEtaU_sound (v := S.2) hn.eta hb).2
  have hη1 : P.base.eta * (ofFx S.1 - vb) ≤ P.base.eta * (vS - vb) :=
    mul_le_mul_of_nonneg_left (by linarith [hS.1]) he
  have hη2 : P.base.eta * (vS - vb) ≤ P.base.eta * (ofFx S.2 - vb) :=
    mul_le_mul_of_nonneg_left (by linarith [hS.2]) he
  dsimp only [bdOrient]
  refine bdG_sound hn.k hn.lam hn.m hn.sig hk0 hl0 hσ0 hm1 hxL0 ⟨hxl, hxh⟩ ⟨ha1, ha2⟩ ?_
  refine ⟨?_, ?_⟩ <;> dsimp only <;> rw [hce] <;>
    simp only [NetSound.ofFx_add, NetSound.ofFx_sub]
  · linarith [hg.1, hD.2, hn.vt.2, hn.K.1, hP.1]
  · linarith [hg.2, hD.1, hn.vt.1, hn.K.2, hP.2]

/-! ## The slope hull -/

/-- `Q` contains `I` (integers). -/
def Sub (Q I : Iv) : Prop := Q.1 ≤ I.1 ∧ I.2 ≤ Q.2

theorem inFx_sub {Q I : Iv} {v : ℝ} (h : Sub Q I) (hv : InFx I v) : InFx Q v :=
  ⟨(NetSound.ofFx_le.2 h.1).trans hv.1, hv.2.trans (NetSound.ofFx_le.2 h.2)⟩

theorem mvt_fwd_sub {nm : BDNum} {d g s b : Iv} {q : Iv × Iv × Iv}
    (hq : bdMvt nm d g s b = some q) (h : s.1 ≤ d.2) :
    Sub q.1 (bdMvtFwd nm d g s b).1 ∧ Sub q.2.1 (bdMvtFwd nm d g s b).2.1 ∧
      Sub q.2.2 (bdMvtFwd nm d g s b).2.2 := by
  by_cases hr : d.1 ≤ s.2
  · simp only [bdMvt, ite_eq_left h, ite_eq_left hr, Option.some.injEq] at hq
    subst hq
    exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩,
      ⟨min_le_left _ _, le_max_left _ _⟩⟩
  · simp only [bdMvt, ite_eq_left h, ite_eq_right hr, Option.some.injEq] at hq
    subst hq
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

theorem mvt_rev_sub {nm : BDNum} {d g s b : Iv} {q : Iv × Iv × Iv}
    (hq : bdMvt nm d g s b = some q) (h : d.1 ≤ s.2) :
    Sub q.1 (bdMvtRev nm d g s b).1 ∧ Sub q.2.1 (bdMvtRev nm d g s b).2.1 ∧
      Sub q.2.2 (bdMvtRev nm d g s b).2.2 := by
  by_cases hf : s.1 ≤ d.2
  · simp only [bdMvt, ite_eq_left hf, ite_eq_left h, Option.some.injEq] at hq
    subst hq
    exact ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩,
      ⟨min_le_right _ _, le_max_right _ _⟩⟩
  · simp only [bdMvt, ite_eq_right hf, ite_eq_left h, Option.some.injEq] at hq
    subst hq
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

theorem bd_facts {P : Params} {T : ℝ} {nm : BDNum} (hn : BDIn P T nm) (hok : bdOk nm = true) :
    0 ≤ Level1T.kT P.base T ∧ 0 ≤ P.base.lam ∧ 0 ≤ P.base.eta ∧ 1 ≤ P.m ∧
      0 ≤ 1 + ofFx nm.eta.1 ∧ 0 ≤ 1 + ofFx nm.eta.2 := by
  obtain ⟨hk0, hl0, he0, -, hm1⟩ := bdOk_spec hok
  have hmL1 : (1 : ℝ) ≤ ofFx nm.m.1 := by
    have := NetSound.ofFx_le.2 hm1; rwa [ofFx_D] at this
  have he := NetSound.ofFx_nonneg.2 he0
  exact ⟨(NetSound.ofFx_nonneg.2 hk0).trans hn.k.1, (NetSound.ofFx_nonneg.2 hl0).trans hn.lam.1,
    he.trans hn.eta.1, hmL1.trans hn.m.1, by linarith, by linarith [hn.eta.1, hn.eta.2]⟩

/-- At a forward point of the box the slope hull encloses the three terminal slopes. -/
theorem fwd_pt {P : Params} {T : ℝ} {nm : BDNum} (hn : BDIn P T nm) (hok : bdOk nm = true)
    {d g s b : Iv} {vb : ℝ} (hb : InFx b vb) {q : Iv × Iv × Iv} (hq : bdMvt nm d g s b = some q)
    {vd vg vs : ℝ} (hd : InFx d vd) (hg : InFx g vg) (hs : InFx s vs) (h : vs ≤ vd) :
    InFx q.1 (gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb)) (vd - vs) +
        P.sigma * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb)) (vd - vs)) ∧
      InFx q.2.1 (gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb)) (vd - vs)) ∧
      InFx q.2.2 (-(gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb)) (vd - vs) +
        P.sigma * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb)) (vd - vs)) -
        (1 + P.base.eta) * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb)) (vd - vs)) := by
  obtain ⟨hk, hl, he, hm1, heL, heH⟩ := bd_facts hn hok
  have hsd : s.1 ≤ d.2 := NetSound.ofFx_le.1 (by linarith [hs.1, hd.2])
  obtain ⟨u1, u2, u3⟩ := mvt_fwd_sub hq hsd
  obtain ⟨o1, o2⟩ := orient_sound hn hok hd hg hs hb h
  have hG0 := gmB_nonneg (a := Net.Dev.Level1BD.ov P T (vg - vs, vd - vs, vs - vb)) hk hl
    (by linarith : (0 : ℝ) < P.m) (by linarith : 0 ≤ vd - vs)
  refine ⟨inFx_sub u1 o2, inFx_sub u2 o1, inFx_sub u3 ?_⟩
  have m1 := etaMul_hi heH o1.2
  have m2 := etaMul_lo heL o1.1
  have m3 := mul_le_mul_of_nonneg_right (by linarith [hn.eta.2] :
    1 + P.base.eta ≤ 1 + ofFx nm.eta.2) hG0
  have m4 := mul_le_mul_of_nonneg_right (by linarith [hn.eta.1] :
    1 + ofFx nm.eta.1 ≤ 1 + P.base.eta) hG0
  dsimp only [bdMvtFwd]
  simp only [InFx, NetSound.ofFx_sub, NetSound.ofFx_neg]
  constructor <;> linarith [o2.1, o2.2]

/-- At a reverse point (`vd ≤ vs`) the slope hull encloses the three terminal slopes. -/
theorem rev_pt {P : Params} {T : ℝ} {nm : BDNum} (hn : BDIn P T nm) (hok : bdOk nm = true)
    {d g s b : Iv} {vb : ℝ} (hb : InFx b vb) {q : Iv × Iv × Iv} (hq : bdMvt nm d g s b = some q)
    {vd vg vs : ℝ} (hd : InFx d vd) (hg : InFx g vg) (hs : InFx s vs) (h : vd ≤ vs) :
    InFx q.1 (gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vd, vs - vd, vd - vb)) (vs - vd) +
        P.sigma * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vd, vs - vd, vd - vb)) (vs - vd) +
        (1 + P.base.eta) * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vd, vs - vd, vd - vb)) (vs - vd)) ∧
      InFx q.2.1 (-gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vd, vs - vd, vd - vb)) (vs - vd)) ∧
      InFx q.2.2 (-(gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vd, vs - vd, vd - vb)) (vs - vd) +
        P.sigma * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vd, vs - vd, vd - vb)) (vs - vd))) := by
  obtain ⟨hk, hl, he, hm1, heL, heH⟩ := bd_facts hn hok
  have hds : d.1 ≤ s.2 := NetSound.ofFx_le.1 (by linarith [hd.1, hs.2])
  obtain ⟨u1, u2, u3⟩ := mvt_rev_sub hq hds
  obtain ⟨o1, o2⟩ := orient_sound hn hok hs hg hd hb h
  have hG0 := gmB_nonneg (a := Net.Dev.Level1BD.ov P T (vg - vd, vs - vd, vd - vb)) hk hl
    (by linarith : (0 : ℝ) < P.m) (by linarith : 0 ≤ vs - vd)
  have m1 := etaMul_hi heH o1.2
  have m2 := etaMul_lo heL o1.1
  have m3 := mul_le_mul_of_nonneg_right (by linarith [hn.eta.2] :
    1 + P.base.eta ≤ 1 + ofFx nm.eta.2) hG0
  have m4 := mul_le_mul_of_nonneg_right (by linarith [hn.eta.1] :
    1 + ofFx nm.eta.1 ≤ 1 + P.base.eta) hG0
  refine ⟨inFx_sub u1 ?_, inFx_sub u2 ?_, inFx_sub u3 ?_⟩ <;> dsimp only [bdMvtRev] <;>
    simp only [InFx, negIv, NetSound.ofFx_add, NetSound.ofFx_neg]
  · constructor <;> linarith [o2.1, o2.2]
  · constructor <;> linarith [o1.1, o1.2]
  · constructor <;> linarith [o2.1, o2.2]

/-! ## Terminal slopes on the box -/

/-- **The slope hull of `level1bdS` bounds the terminal steps of the channel current.** -/
theorem bd_termSlope {P : Params} {T : ℝ} {nm : BDNum} (hn : BDIn P T nm) (hok : bdOk nm = true)
    {d g s b : Iv} {vb : ℝ} (hb : InFx b vb) {q : Iv × Iv × Iv} (hq : bdMvt nm d g s b = some q) :
    TermSlope2 (fun vd vg vs => Net.Dev.Level1BD.cur P T vd vg vs vb)
      (ofFx d.1) (ofFx d.2) (ofFx g.1) (ofFx g.2) (ofFx s.1) (ofFx s.2)
      (ofFx q.1.1, ofFx q.1.2) (ofFx q.2.1.1, ofFx q.2.1.2) (ofFx q.2.2.1, ofFx q.2.2.2) := by
  obtain ⟨-, -, -, hm1, -, -⟩ := bd_facts hn hok
  have hm0 : 0 < P.m := by linarith
  have hmne : P.m ≠ 0 := hm0.ne'
  refine ⟨fun vg vs u w hg1 hg2 hs1 hs2 hu huw hw => ?_,
    fun vd vs u w hd1 hd2 hs1 hs2 hu huw hw => ?_,
    fun vd vg u w hd1 hd2 hg1 hg2 hu huw hw => ?_⟩
  · -- drain: forward right of `vs`, reverse left of it
    refine slope_split (f := fun t => Net.Dev.Level1BD.cur P T t vg vs vb) (m := vs)
      (F := fun t => lawP (Level1T.kT P.base T) P.base.lam P.m
        (Net.Dev.Level1BD.ov P T (vg - vs, t - vs, vs - vb)) (t - vs))
      (R := fun t => -lawP (Level1T.kT P.base T) P.base.lam P.m
        (Net.Dev.Level1BD.ov P T (vg - t, vs - t, t - vb)) (vs - t))
      (F' := fun t => P.sigma * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vs, t - vs, vs - vb)) (t - vs) +
        1 * gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vs, t - vs, vs - vb)) (t - vs))
      (R' := fun t => -((-1 - P.base.eta - P.sigma) * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - t, vs - t, t - vb)) (vs - t) +
        -1 * gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - t, vs - t, t - vb)) (vs - t)))
      huw (fun t ht => ?_) (fun t ht => ?_) (fun t => ?_) (fun t => ?_)
      (fun t t1 t2 t3 => ?_) (fun t t1 t2 t3 => ?_)
    · rw [cur_eq_law P T t vg vs vb hm1, ite_eq_left ht,
        law_eq_lawP _ _ _ hm0.le (sub_nonneg.2 ht)]
    · rcases ht.lt_or_eq with ht | ht
      · rw [cur_eq_law P T t vg vs vb hm1, ite_eq_right (not_le.2 ht),
          law_eq_lawP _ _ _ hm0.le (sub_nonneg.2 ht.le)]
      · subst ht
        rw [cur_eq_law P T t vg t vb hm1, ite_eq_left le_rfl, sub_self,
          law_eq_lawP _ _ _ hm0.le le_rfl, lawP_zero, neg_zero]
    · exact hasDerivAt_lawP _ _ hmne (hasDerivAt_ov_d P T vg vs vb t)
        ((hasDerivAt_id' t).sub_const vs)
    · exact (hasDerivAt_lawP _ _ hmne (hasDerivAt_ov_s P T vg vs vb t)
        ((hasDerivAt_id' t).const_sub vs)).neg
    · obtain ⟨p, -, -⟩ := fwd_pt hn hok hb hq (vd := t) ⟨hu.trans t1, t2.trans hw⟩ ⟨hg1, hg2⟩
        ⟨hs1, hs2⟩ t3
      refine ⟨?_, ?_⟩ <;> dsimp only <;> linarith [p.1, p.2]
    · obtain ⟨p, -, -⟩ := rev_pt hn hok hb hq (vd := t) ⟨hu.trans t1, t2.trans hw⟩ ⟨hg1, hg2⟩
        ⟨hs1, hs2⟩ t3
      refine ⟨?_, ?_⟩ <;> dsimp only <;> linarith [p.1, p.2]
  · -- gate: one orientation for the whole step
    by_cases hsd : vs ≤ vd
    · have hF : ∀ t, Net.Dev.Level1BD.cur P T vd t vs vb = lawP (Level1T.kT P.base T)
          P.base.lam P.m (Net.Dev.Level1BD.ov P T (t - vs, vd - vs, vs - vb)) (vd - vs) := by
        intro t
        rw [cur_eq_law P T vd t vs vb hm1, ite_eq_left hsd,
          law_eq_lawP _ _ _ hm0.le (sub_nonneg.2 hsd)]
      show _ ≤ Net.Dev.Level1BD.cur P T vd w vs vb - Net.Dev.Level1BD.cur P T vd u vs vb ∧
        Net.Dev.Level1BD.cur P T vd w vs vb - Net.Dev.Level1BD.cur P T vd u vs vb ≤ _
      rw [hF u, hF w]
      refine slope_of_deriv huw
        (F := fun t => lawP (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (t - vs, vd - vs, vs - vb)) (vd - vs))
        (F' := fun t => 1 * gmB (Level1T.kT P.base T) P.base.lam P.m
            (Net.Dev.Level1BD.ov P T (t - vs, vd - vs, vs - vb)) (vd - vs) +
          0 * gxB (Level1T.kT P.base T) P.base.lam P.m
            (Net.Dev.Level1BD.ov P T (t - vs, vd - vs, vs - vb)) (vd - vs))
        (fun t => ?_) (fun t t1 t2 => ?_)
      · exact hasDerivAt_lawP _ _ hmne (hasDerivAt_ov_g P T vd vs vb t)
          (hasDerivAt_const t (vd - vs))
      · obtain ⟨-, p, -⟩ := fwd_pt hn hok hb hq ⟨hd1, hd2⟩ (vg := t) ⟨hu.trans t1, t2.trans hw⟩
          ⟨hs1, hs2⟩ hsd
        refine ⟨?_, ?_⟩ <;> dsimp only <;> linarith [p.1, p.2]
    · have hds : vd ≤ vs := le_of_lt (not_le.1 hsd)
      have hR : ∀ t, Net.Dev.Level1BD.cur P T vd t vs vb = -lawP (Level1T.kT P.base T)
          P.base.lam P.m (Net.Dev.Level1BD.ov P T (t - vd, vs - vd, vd - vb)) (vs - vd) := by
        intro t
        rw [cur_eq_law P T vd t vs vb hm1, ite_eq_right hsd,
          law_eq_lawP _ _ _ hm0.le (sub_nonneg.2 hds)]
      show _ ≤ Net.Dev.Level1BD.cur P T vd w vs vb - Net.Dev.Level1BD.cur P T vd u vs vb ∧
        Net.Dev.Level1BD.cur P T vd w vs vb - Net.Dev.Level1BD.cur P T vd u vs vb ≤ _
      rw [hR u, hR w]
      refine slope_of_deriv huw
        (F := fun t => -lawP (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (t - vd, vs - vd, vd - vb)) (vs - vd))
        (F' := fun t => -(1 * gmB (Level1T.kT P.base T) P.base.lam P.m
            (Net.Dev.Level1BD.ov P T (t - vd, vs - vd, vd - vb)) (vs - vd) +
          0 * gxB (Level1T.kT P.base T) P.base.lam P.m
            (Net.Dev.Level1BD.ov P T (t - vd, vs - vd, vd - vb)) (vs - vd)))
        (fun t => ?_) (fun t t1 t2 => ?_)
      · exact (hasDerivAt_lawP _ _ hmne (hasDerivAt_ov_g P T vs vd vb t)
          (hasDerivAt_const t (vs - vd))).neg
      · obtain ⟨-, p, -⟩ := rev_pt hn hok hb hq ⟨hd1, hd2⟩ (vg := t) ⟨hu.trans t1, t2.trans hw⟩
          ⟨hs1, hs2⟩ hds
        refine ⟨?_, ?_⟩ <;> dsimp only <;> linarith [p.1, p.2]
  · -- source: forward left of `vd`, reverse right of it
    refine slope_split (f := fun t => Net.Dev.Level1BD.cur P T vd vg t vb) (m := vd)
      (F := fun t => -lawP (Level1T.kT P.base T) P.base.lam P.m
        (Net.Dev.Level1BD.ov P T (vg - vd, t - vd, vd - vb)) (t - vd))
      (R := fun t => lawP (Level1T.kT P.base T) P.base.lam P.m
        (Net.Dev.Level1BD.ov P T (vg - t, vd - t, t - vb)) (vd - t))
      (F' := fun t => -(P.sigma * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vd, t - vd, vd - vb)) (t - vd) +
        1 * gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - vd, t - vd, vd - vb)) (t - vd)))
      (R' := fun t => (-1 - P.base.eta - P.sigma) * gmB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - t, vd - t, t - vb)) (vd - t) +
        -1 * gxB (Level1T.kT P.base T) P.base.lam P.m
          (Net.Dev.Level1BD.ov P T (vg - t, vd - t, t - vb)) (vd - t))
      huw (fun t ht => ?_) (fun t ht => ?_) (fun t => ?_) (fun t => ?_)
      (fun t t1 t2 t3 => ?_) (fun t t1 t2 t3 => ?_)
    · rcases ht.lt_or_eq with ht | ht
      · rw [cur_eq_law P T vd vg t vb hm1, ite_eq_right (not_le.2 ht),
          law_eq_lawP _ _ _ hm0.le (sub_nonneg.2 ht.le)]
      · subst ht
        rw [cur_eq_law P T vd vg vd vb hm1, ite_eq_left le_rfl, sub_self,
          law_eq_lawP _ _ _ hm0.le le_rfl, lawP_zero, neg_zero]
    · rw [cur_eq_law P T vd vg t vb hm1, ite_eq_left ht,
        law_eq_lawP _ _ _ hm0.le (sub_nonneg.2 ht)]
    · exact (hasDerivAt_lawP _ _ hmne (hasDerivAt_ov_d P T vg vd vb t)
        ((hasDerivAt_id' t).sub_const vd)).neg
    · exact hasDerivAt_lawP _ _ hmne (hasDerivAt_ov_s P T vg vd vb t)
        ((hasDerivAt_id' t).const_sub vd)
    · obtain ⟨-, -, p⟩ := rev_pt hn hok hb hq ⟨hd1, hd2⟩ ⟨hg1, hg2⟩ (vs := t)
        ⟨hu.trans t1, t2.trans hw⟩ t3
      refine ⟨?_, ?_⟩ <;> dsimp only <;> linarith [p.1, p.2]
    · obtain ⟨-, -, p⟩ := fwd_pt hn hok hb hq ⟨hd1, hd2⟩ ⟨hg1, hg2⟩ (vs := t)
        ⟨hu.trans t1, t2.trans hw⟩ t3
      refine ⟨?_, ?_⟩ <;> dsimp only <;> linarith [p.1, p.2]

/-! ## The contract -/

/-- **The states v2 record of `Level1BD` meets the states contract** (corner by `bd_in_corner`,
slopes by `bd_termSlope`). -/
theorem level1bdContractS : ContractS Net.Dev.Level1BD.model level1bdS where
  nq_eq := rfl
  cur_mem _ _ _ _ _ h hok _ _ _ _ _ _ _ _ hd hg hs hb := bd_in_corner (bdnum_in h) hok hd hg hs hb
  slope_ok _ _ _ _ _ h hok _ _ _ _ _ _ hvb hq := bd_termSlope (bdnum_in h) hok hvb hq

end NetSound.BDStates
