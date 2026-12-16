import Mathlib
import AnalogLean.Net.SlopeNet

/-!
# Slope-matrix uniqueness (route B) with derivative-interval slopes (spec §14.13)

`SlopeNet` bounds every terminal slope of a MOS by one constant `L` (drain `[0, L]`, gate
`[−L, L]`, source `[−L, 0]`). That cannot contract a circuit with gain. Here each terminal gets
its own two-sided interval: the hull, over the orientations possible on the box, of interval
bounds on the partial derivatives.

* For `x ≥ 0`, `core k a x lam = k/2·(1+lam·x)·(pos a² − pos (a−x)²)` with `pos u = max u 0`
  (`core_eq_pos`). `pos²` is differentiable (`hasDerivAt_pos_sq`), so each orientation of
  `chanCur` is a differentiable function of each terminal voltage (`hasDerivAt_F`).
* One-terminal difference quotients lie in the derivative bounds by the mean value theorem,
  piece by piece across the swap (`slope_of_deriv`, `slope_split`).
* With `m = pos (min a x)` and `q = pos (a − x)`: `gm = k(1+lam·x)·m` and
  `gds = k((1+lam·x)·q + lam·m(m+2q)/2)`. Both are monotone in `k, lam, a, a − x, x`, so the
  box gives their ranges (`gm_bounds`, `gd_bounds`).
  - Forward orientation (`vs ≤ vd`): drain `gds`, gate `gm`, source `−gds − (1+eta)·gm`.
  - Reverse orientation (`vd ≤ vs`, primed values): drain `gds' + (1+eta)·gm'`, gate `−gm'`,
    source `−gds'`.
* `termSlope2_mos_n`, `termSlope2_mos_p` give the per-device contract. `DevOK2`, `hrow2`,
  `unique_of_netlist2` are the netlist instance (as `SlopeNet`, with per-terminal intervals).
-/

namespace Net.SlopeHull

open Net Net.Mono Net.Slope Net.SlopeNet NetCheck Matrix Filter Topology

variable {n r nx : ℕ}

/-! ## `pos²` -/

/-- `max u 0`. -/
noncomputable def pos (u : ℝ) : ℝ := max u 0

theorem pos_nonneg (u : ℝ) : 0 ≤ pos u := le_max_right _ _

theorem pos_mono {u v : ℝ} (h : u ≤ v) : pos u ≤ pos v := max_le_max h le_rfl

theorem hasDerivAt_pos_sq (u : ℝ) : HasDerivAt (fun t => pos t ^ 2) (2 * pos u) u := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have he : (fun t => pos t ^ 2) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      simp [pos, max_eq_right (le_of_lt (Set.mem_Iio.1 ht))]
    have hp : pos u = 0 := by simp [pos, max_eq_right hu.le]
    rw [hp, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq he
  · subst hu
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hp : pos 0 = 0 := by simp [pos]
    have hf : (fun h : ℝ => pos (0 + h) ^ 2 - pos 0 ^ 2 - h • (2 * pos 0)) =
        fun h => pos h ^ 2 := by
      funext h
      simp [hp]
    show (fun h : ℝ => pos (0 + h) ^ 2 - pos 0 ^ 2 - h • (2 * pos 0)) =o[𝓝 0] fun h => h
    rw [hf]
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO
      (Asymptotics.isLittleO_pow_id (n := 2) (by norm_num))
    filter_upwards with h
    simp only [Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ pos h := pos_nonneg h
    have h2 : pos h ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)
    nlinarith [sq_abs h, mul_le_mul h2 h2 h1 (abs_nonneg h)]
  · have he : (fun t => pos t ^ 2) =ᶠ[𝓝 u] fun t => t * t := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      simp [pos, max_eq_left (le_of_lt (Set.mem_Ioi.1 ht)), sq]
    have hp : pos u = u := by simp [pos, max_eq_left hu.le]
    have hd : HasDerivAt (fun t => t * t) (1 * u + u * 1) u :=
      (hasDerivAt_id' u).mul (hasDerivAt_id' u)
    rw [hp]
    exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq he

/-- `pos a − pos (a − x) = pos (min a x)` for `x ≥ 0`. -/
theorem pos_sub_eq {a x : ℝ} (hx : 0 ≤ x) : pos a - pos (a - x) = pos (min a x) := by
  unfold pos
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, max_eq_right (by linarith : a - x ≤ 0),
      max_eq_right (min_le_of_left_le ha)]
    ring
  · rcases le_total a x with hax | hax
    · rw [max_eq_left ha, max_eq_right (by linarith : a - x ≤ 0), min_eq_left hax,
        max_eq_left ha]
      ring
    · rw [max_eq_left ha, max_eq_left (by linarith : 0 ≤ a - x), min_eq_right hax,
        max_eq_left hx]
      ring

/-- `core` in `pos²` form (`x ≥ 0`). -/
theorem core_eq_pos (k d x lam : ℝ) (hx : 0 ≤ x) :
    core k d x lam = k / 2 * (1 + lam * x) * (pos d ^ 2 - pos (d - x) ^ 2) := by
  unfold core pos
  by_cases hd : d ≤ 0
  · rw [if_pos hd, max_eq_right hd, max_eq_right (by linarith : d - x ≤ 0)]
    ring
  · rw [if_neg hd]
    have hd' : 0 ≤ d := by linarith [not_le.1 hd]
    by_cases hxd : x < d
    · rw [if_pos hxd, max_eq_left hd', max_eq_left (by linarith : 0 ≤ d - x)]
      ring
    · rw [if_neg hxd, max_eq_left hd', max_eq_right (by linarith [not_lt.1 hxd] : d - x ≤ 0)]
      ring

/-! ## Derivatives -/

/-- `gm` of one orientation at overdrive `a` and `vds = x`. -/
noncomputable def gmF (k lam a x : ℝ) : ℝ := k * (1 + lam * x) * (pos a - pos (a - x))

/-- `gds` of one orientation. -/
noncomputable def gdF (k lam a x : ℝ) : ℝ :=
  k * ((1 + lam * x) * pos (a - x) + lam * (pos a ^ 2 - pos (a - x) ^ 2) / 2)

theorem hasDerivAt_F (k lam : ℝ) {u v x : ℝ → ℝ} {u1 v1 x1 t : ℝ}
    (hu : HasDerivAt u u1 t) (hv : HasDerivAt v v1 t) (hx : HasDerivAt x x1 t) :
    HasDerivAt (fun t => k / 2 * (1 + lam * x t) * (pos (u t) ^ 2 - pos (v t) ^ 2))
      (k / 2 * (lam * x1 * (pos (u t) ^ 2 - pos (v t) ^ 2) +
        (1 + lam * x t) * (2 * pos (u t) * u1 - 2 * pos (v t) * v1))) t := by
  have hU : HasDerivAt (fun s => pos (u s) ^ 2) (2 * pos (u t) * u1) t :=
    (hasDerivAt_pos_sq (u t)).comp t hu
  have hV : HasDerivAt (fun s => pos (v s) ^ 2) (2 * pos (v t) * v1) t :=
    (hasDerivAt_pos_sq (v t)).comp t hv
  have hX : HasDerivAt (fun s => 1 + lam * x s) (lam * x1) t := (hx.const_mul lam).const_add 1
  have h : HasDerivAt (fun s => k / 2 * (1 + lam * x s) * (pos (u s) ^ 2 - pos (v s) ^ 2))
      (k / 2 * (lam * x1) * (pos (u t) ^ 2 - pos (v t) ^ 2) +
        k / 2 * (1 + lam * x t) * (2 * pos (u t) * u1 - 2 * pos (v t) * v1)) t :=
    (hX.const_mul (k / 2)).mul (hU.sub hV)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_ov_src (P : Level1T.Params) (T vg vb t : ℝ) :
    HasDerivAt (fun s => ov P T vg s vb) (-1 - P.eta) t := by
  have e : (fun s => ov P T vg s vb) =
      fun s => (vg - P.vt0 + P.kappa * (T - P.T0) + P.eta * vb) + (-1 - P.eta) * s := by
    funext s
    simp only [ov, Level1T.vt]
    ring
  rw [e]
  exact (((hasDerivAt_id' t).const_mul (-1 - P.eta)).const_add _).congr_deriv (mul_one _)

theorem hasDerivAt_ov_gate (P : Level1T.Params) (T vs vb t : ℝ) :
    HasDerivAt (fun s => ov P T s vs vb) 1 t := by
  have e : (fun s => ov P T s vs vb) = fun s => s + (-vs - Level1T.vt P T (vs - vb)) := by
    funext s
    simp only [ov]
    ring
  rw [e]
  exact (hasDerivAt_id' t).add_const _

/-! ## `chanCur` per orientation -/

theorem chan_fwd (P : Level1T.Params) {T vd vg vs vb : ℝ} (h : vs ≤ vd) :
    chanCur P T vd vg vs vb = Level1T.kT P T / 2 * (1 + P.lam * (vd - vs)) *
      (pos (ov P T vg vs vb) ^ 2 - pos (ov P T vg vs vb - (vd - vs)) ^ 2) := by
  rw [chanCur_eq, if_pos h, core_eq_pos _ _ _ _ (sub_nonneg.2 h)]

theorem chan_rev (P : Level1T.Params) {T vd vg vs vb : ℝ} (h : vd ≤ vs) :
    chanCur P T vd vg vs vb = -(Level1T.kT P T / 2 * (1 + P.lam * (vs - vd)) *
      (pos (ov P T vg vd vb) ^ 2 - pos (ov P T vg vd vb - (vs - vd)) ^ 2)) := by
  rcases h.lt_or_eq with h | h
  · rw [chanCur_eq, if_neg (not_le.2 h), core_eq_pos _ _ _ _ (sub_nonneg.2 h.le)]
  · subst h
    rw [chanCur_eq, if_pos le_rfl]
    simp only [sub_self]
    rw [core_eq_pos _ _ _ _ le_rfl]
    simp

/-! ## Mean value pieces -/

theorem slope_of_deriv {F F' : ℝ → ℝ} {a b lo hi : ℝ} (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt F (F' t) t) (hb : ∀ t, a ≤ t → t ≤ b → lo ≤ F' t ∧ F' t ≤ hi) :
    lo * (b - a) ≤ F b - F a ∧ F b - F a ≤ hi * (b - a) := by
  rcases hab.lt_or_eq with h | h
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F F' h
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    have hba : 0 < b - a := sub_pos.2 h
    have e : F b - F a = F' c * (b - a) := by rw [he, div_mul_cancel₀ _ (ne_of_gt hba)]
    obtain ⟨l, u⟩ := hb c hc.1.le hc.2.le
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right l hba.le, mul_le_mul_of_nonneg_right u hba.le⟩
  · subst h
    simp

/-- A function equal to `R` left of `m` and to `F` right of `m`, both differentiable: the
quotient over `[a, b]` lies in `[lo, hi]` when each piece's derivative does on its part. -/
theorem slope_split {f F R F' R' : ℝ → ℝ} {a b m lo hi : ℝ} (hab : a ≤ b)
    (hF : ∀ t, m ≤ t → f t = F t) (hR : ∀ t, t ≤ m → f t = R t)
    (hdF : ∀ t, HasDerivAt F (F' t) t) (hdR : ∀ t, HasDerivAt R (R' t) t)
    (hbF : ∀ t, a ≤ t → t ≤ b → m ≤ t → lo ≤ F' t ∧ F' t ≤ hi)
    (hbR : ∀ t, a ≤ t → t ≤ b → t ≤ m → lo ≤ R' t ∧ R' t ≤ hi) :
    lo * (b - a) ≤ f b - f a ∧ f b - f a ≤ hi * (b - a) := by
  rcases le_total b m with hbm | hmb
  · rw [hR a (hab.trans hbm), hR b hbm]
    exact slope_of_deriv hab hdR fun t h1 h2 => hbR t h1 h2 (h2.trans hbm)
  rcases le_total m a with hma | ham
  · rw [hF a hma, hF b (hma.trans hab)]
    exact slope_of_deriv hab hdF fun t h1 h2 => hbF t h1 h2 (hma.trans h1)
  have h1 := slope_of_deriv ham hdR fun t t1 t2 => hbR t t1 (t2.trans hmb) t2
  have h2 := slope_of_deriv hmb hdF fun t t1 t2 => hbF t (ham.trans t1) t2 t1
  have em : F m = R m := by rw [← hF m le_rfl, hR m le_rfl]
  rw [em] at h2
  rw [hR a ham, hF b hmb]
  have e1 : lo * (b - a) = lo * (m - a) + lo * (b - m) := by ring
  have e2 : hi * (b - a) = hi * (m - a) + hi * (b - m) := by ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Derivative bounds from the box -/

theorem gmF_eq (k lam a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gmF k lam a x = k * (1 + lam * x) * pos (min a x) := by
  rw [gmF, pos_sub_eq hx]

theorem gdF_eq (k lam a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gdF k lam a x = k * ((1 + lam * x) * pos (a - x) +
      lam * (pos (min a x) * (pos (min a x) + 2 * pos (a - x))) / 2) := by
  have h := pos_sub_eq (a := a) hx
  have e : pos a = pos (min a x) + pos (a - x) := by linarith
  rw [gdF, e]
  ring

/-- Lower end of `gm` (spec §14.13 `GmL`). -/
noncomputable def gmLo (kL lL aL xL : ℝ) : ℝ := kL * (1 + lL * xL) * pos (min aL xL)

/-- Upper end of `gm` (`GmH`). -/
noncomputable def gmHi (kH lH aH xH : ℝ) : ℝ := kH * (1 + lH * xH) * pos (min aH xH)

/-- Lower end of `gds` (`GdL`). -/
noncomputable def gdLo (kL lL aL cL xL : ℝ) : ℝ :=
  kL * ((1 + lL * xL) * pos cL + lL * (pos (min aL xL) * (pos (min aL xL) + 2 * pos cL)) / 2)

/-- Upper end of `gds` (`GdH`). -/
noncomputable def gdHi (kH lH aH cH xH : ℝ) : ℝ :=
  kH * ((1 + lH * xH) * pos cH + lH * (pos (min aH xH) * (pos (min aH xH) + 2 * pos cH)) / 2)

/-- The ranges of `k`, `lam` and the orientation's `a`, `c = a − x`, `x`. -/
structure Rng (k lam a x kL kH lL lH aL aH cL cH xL xH : ℝ) : Prop where
  kL0 : 0 ≤ kL
  kL_le : kL ≤ k
  le_kH : k ≤ kH
  lL0 : 0 ≤ lL
  lL_le : lL ≤ lam
  le_lH : lam ≤ lH
  xL0 : 0 ≤ xL
  xL_le : xL ≤ x
  le_xH : x ≤ xH
  aL_le : aL ≤ a
  le_aH : a ≤ aH
  cL_le : cL ≤ a - x
  le_cH : a - x ≤ cH

theorem gm_bounds {k lam a x kL kH lL lH aL aH cL cH xL xH : ℝ}
    (h : Rng k lam a x kL kH lL lH aL aH cL cH xL xH) :
    gmLo kL lL aL xL ≤ gmF k lam a x ∧ gmF k lam a x ≤ gmHi kH lH aH xH := by
  have hx : 0 ≤ x := h.xL0.trans h.xL_le
  have hk : 0 ≤ k := h.kL0.trans h.kL_le
  have hl : 0 ≤ lam := h.lL0.trans h.lL_le
  rw [gmF_eq k lam a hx]
  have f1 : 1 + lL * xL ≤ 1 + lam * x := by
    nlinarith [mul_le_mul h.lL_le h.xL_le h.xL0 hl]
  have f2 : 1 + lam * x ≤ 1 + lH * xH := by
    nlinarith [mul_le_mul h.le_lH h.le_xH hx (h.lL0.trans (h.lL_le.trans h.le_lH))]
  have f0 : 0 ≤ 1 + lL * xL := by nlinarith [mul_nonneg h.lL0 h.xL0]
  have p1 : pos (min aL xL) ≤ pos (min a x) := pos_mono (min_le_min h.aL_le h.xL_le)
  have p2 : pos (min a x) ≤ pos (min aH xH) := pos_mono (min_le_min h.le_aH h.le_xH)
  constructor
  · exact mul_le_mul (mul_le_mul h.kL_le f1 f0 hk) p1 (pos_nonneg _)
      (mul_nonneg hk (f0.trans f1))
  · exact mul_le_mul (mul_le_mul h.le_kH f2 (f0.trans f1) (hk.trans h.le_kH)) p2 (pos_nonneg _)
      (mul_nonneg (hk.trans h.le_kH) ((f0.trans f1).trans f2))

theorem gd_bounds {k lam a x kL kH lL lH aL aH cL cH xL xH : ℝ}
    (h : Rng k lam a x kL kH lL lH aL aH cL cH xL xH) :
    gdLo kL lL aL cL xL ≤ gdF k lam a x ∧ gdF k lam a x ≤ gdHi kH lH aH cH xH := by
  have hx : 0 ≤ x := h.xL0.trans h.xL_le
  have hk : 0 ≤ k := h.kL0.trans h.kL_le
  have hl : 0 ≤ lam := h.lL0.trans h.lL_le
  have hlH : 0 ≤ lH := hl.trans h.le_lH
  rw [gdF_eq k lam a hx]
  have f1 : 1 + lL * xL ≤ 1 + lam * x := by
    nlinarith [mul_le_mul h.lL_le h.xL_le h.xL0 hl]
  have f2 : 1 + lam * x ≤ 1 + lH * xH := by
    nlinarith [mul_le_mul h.le_lH h.le_xH hx hlH]
  have f0 : 0 ≤ 1 + lL * xL := by nlinarith [mul_nonneg h.lL0 h.xL0]
  have m1 : pos (min aL xL) ≤ pos (min a x) := pos_mono (min_le_min h.aL_le h.xL_le)
  have m2 : pos (min a x) ≤ pos (min aH xH) := pos_mono (min_le_min h.le_aH h.le_xH)
  have q1 : pos cL ≤ pos (a - x) := pos_mono h.cL_le
  have q2 : pos (a - x) ≤ pos cH := pos_mono h.le_cH
  have hmL := pos_nonneg (min aL xL)
  have hm := pos_nonneg (min a x)
  have hqL := pos_nonneg cL
  have hq := pos_nonneg (a - x)
  -- the two terms, each monotone with non-negative factors
  have t1 : (1 + lL * xL) * pos cL ≤ (1 + lam * x) * pos (a - x) :=
    mul_le_mul f1 q1 hqL (f0.trans f1)
  have t2 : (1 + lam * x) * pos (a - x) ≤ (1 + lH * xH) * pos cH :=
    mul_le_mul f2 q2 hq ((f0.trans f1).trans f2)
  have s1 : pos (min aL xL) + 2 * pos cL ≤ pos (min a x) + 2 * pos (a - x) := by linarith
  have s2 : pos (min a x) + 2 * pos (a - x) ≤ pos (min aH xH) + 2 * pos cH := by linarith
  have u1 : pos (min aL xL) * (pos (min aL xL) + 2 * pos cL) ≤
      pos (min a x) * (pos (min a x) + 2 * pos (a - x)) :=
    mul_le_mul m1 s1 (by linarith) hm
  have u2 : pos (min a x) * (pos (min a x) + 2 * pos (a - x)) ≤
      pos (min aH xH) * (pos (min aH xH) + 2 * pos cH) :=
    mul_le_mul m2 s2 (by linarith) (hm.trans m2)
  have v1 : lL * (pos (min aL xL) * (pos (min aL xL) + 2 * pos cL)) ≤
      lam * (pos (min a x) * (pos (min a x) + 2 * pos (a - x))) :=
    mul_le_mul h.lL_le u1 (mul_nonneg hmL (by linarith)) hl
  have v2 : lam * (pos (min a x) * (pos (min a x) + 2 * pos (a - x))) ≤
      lH * (pos (min aH xH) * (pos (min aH xH) + 2 * pos cH)) :=
    mul_le_mul h.le_lH u2 (mul_nonneg hm (by linarith)) hlH
  have w0 : 0 ≤ (1 + lL * xL) * pos cL + lL * (pos (min aL xL) *
      (pos (min aL xL) + 2 * pos cL)) / 2 := by
    have := mul_nonneg f0 hqL
    have := mul_nonneg h.lL0 (mul_nonneg hmL (by linarith : 0 ≤ pos (min aL xL) + 2 * pos cL))
    linarith
  constructor
  · exact mul_le_mul h.kL_le (by linarith) w0 hk
  · exact mul_le_mul h.le_kH (by linarith) (by linarith) (hk.trans h.le_kH)

theorem gmLo_nonneg {kL lL aL xL : ℝ} (hk : 0 ≤ kL) (hl : 0 ≤ lL) (hx : 0 ≤ xL) :
    0 ≤ gmLo kL lL aL xL :=
  mul_nonneg (mul_nonneg hk (by nlinarith [mul_nonneg hl hx])) (pos_nonneg _)

/-- `(1 + eta)·gm` from the ranges of both factors (`0 ≤ eL ≤ eta ≤ eH`, `0 ≤ GmL`). -/
theorem eta_gm {e g eL eH gL gH : ℝ} (he0 : 0 ≤ eL) (heL : eL ≤ e) (heH : e ≤ eH)
    (hg0 : 0 ≤ gL) (hgL : gL ≤ g) (hgH : g ≤ gH) :
    (1 + eL) * gL ≤ (1 + e) * g ∧ (1 + e) * g ≤ (1 + eH) * gH :=
  ⟨mul_le_mul (by linarith) hgL hg0 (by linarith),
    mul_le_mul (by linarith) hgH (hg0.trans hgL) (by linarith)⟩

/-! ## Terminal intervals of one device -/

/-- What the checker supplies for one NMOS-normalised device on its terminal box: bounds of
`kT`, `lam`, `eta`, and of `a`, `c` for each orientation. -/
structure HullData where
  kL : ℝ
  kH : ℝ
  lL : ℝ
  lH : ℝ
  eL : ℝ
  eH : ℝ
  aL : ℝ
  aH : ℝ
  cL : ℝ
  cH : ℝ
  aL' : ℝ
  aH' : ℝ
  cL' : ℝ
  cH' : ℝ

/-- The conditions on `HullData` at one parameter point, for the box
`[dL, dH] × [gL, gH] × [sL, sH]` and bulk `vb` (spec §14.13: `aH = ovUp(sL)`, …). -/
structure HullOK (P : Level1T.Params) (T vb dL dH gL gH sL sH : ℝ) (H : HullData) : Prop where
  kL0 : 0 ≤ H.kL
  kL_le : H.kL ≤ Level1T.kT P T
  le_kH : Level1T.kT P T ≤ H.kH
  lL0 : 0 ≤ H.lL
  lL_le : H.lL ≤ P.lam
  le_lH : P.lam ≤ H.lH
  eL0 : 0 ≤ H.eL
  eL_le : H.eL ≤ P.eta
  le_eH : P.eta ≤ H.eH
  aH : ov P T gH sL vb ≤ H.aH
  aL : H.aL ≤ ov P T gL sH vb
  cH : ov P T gH sL vb - (dL - sL) ≤ H.cH
  cL : H.cL ≤ ov P T gL sH vb - (dH - sH)
  aH' : ov P T gH dL vb ≤ H.aH'
  aL' : H.aL' ≤ ov P T gL dH vb
  cH' : ov P T gH dL vb - (sL - dL) ≤ H.cH'
  cL' : H.cL' ≤ ov P T gL dH vb - (sH - dH)

/-- Hull of the forward and reverse intervals over the orientations possible on the box. -/
noncomputable def hull (pf pr : Prop) [Decidable pf] [Decidable pr] (F R : ℝ × ℝ) : ℝ × ℝ :=
  if pf ∧ pr then (min F.1 R.1, max F.2 R.2) else if pf then F else R

theorem hull_F {pf pr : Prop} [Decidable pf] [Decidable pr] {F R : ℝ × ℝ} {v : ℝ} (hp : pf)
    (h : F.1 ≤ v ∧ v ≤ F.2) : (hull pf pr F R).1 ≤ v ∧ v ≤ (hull pf pr F R).2 := by
  unfold hull
  by_cases hr : pr
  · rw [if_pos ⟨hp, hr⟩]
    exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  · rw [if_neg (fun h' => hr h'.2), if_pos hp]
    exact h

theorem hull_R {pf pr : Prop} [Decidable pf] [Decidable pr] {F R : ℝ × ℝ} {v : ℝ} (hp : pr)
    (h : R.1 ≤ v ∧ v ≤ R.2) : (hull pf pr F R).1 ≤ v ∧ v ≤ (hull pf pr F R).2 := by
  unfold hull
  by_cases hf : pf
  · rw [if_pos ⟨hf, hp⟩]
    exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
  · rw [if_neg (fun h' => hf h'.1), if_neg hf]
    exact h

section Ivs

variable (H : HullData) (dL dH sL sH : ℝ)

/-- Forward `x` range: `[max 0 (dL − sH), dH − sL]`. -/
noncomputable def xLf : ℝ := max 0 (dL - sH)
noncomputable def xHf : ℝ := dH - sL
/-- Reverse `x'` range: `[max 0 (sL − dH), sH − dL]`. -/
noncomputable def xLr : ℝ := max 0 (sL - dH)
noncomputable def xHr : ℝ := sH - dL

noncomputable def gmF_lo : ℝ := gmLo H.kL H.lL H.aL (xLf dL sH)
noncomputable def gmF_hi : ℝ := gmHi H.kH H.lH H.aH (xHf dH sL)
noncomputable def gdF_lo : ℝ := gdLo H.kL H.lL H.aL H.cL (xLf dL sH)
noncomputable def gdF_hi : ℝ := gdHi H.kH H.lH H.aH H.cH (xHf dH sL)
noncomputable def gmR_lo : ℝ := gmLo H.kL H.lL H.aL' (xLr dH sL)
noncomputable def gmR_hi : ℝ := gmHi H.kH H.lH H.aH' (xHr dL sH)
noncomputable def gdR_lo : ℝ := gdLo H.kL H.lL H.aL' H.cL' (xLr dH sL)
noncomputable def gdR_hi : ℝ := gdHi H.kH H.lH H.aH' H.cH' (xHr dL sH)

/-- Drain interval (hull of forward `gds` and reverse `gds' + (1+eta)·gm'`). -/
noncomputable def ivD : ℝ × ℝ :=
  hull (sL ≤ dH) (dL ≤ sH) (gdF_lo H dL sH, gdF_hi H dH sL)
    (gdR_lo H dH sL + (1 + H.eL) * gmR_lo H dH sL, gdR_hi H dL sH + (1 + H.eH) * gmR_hi H dL sH)

/-- Gate interval (hull of forward `gm` and reverse `−gm'`). -/
noncomputable def ivG : ℝ × ℝ :=
  hull (sL ≤ dH) (dL ≤ sH) (gmF_lo H dL sH, gmF_hi H dH sL) (-gmR_hi H dL sH, -gmR_lo H dH sL)

/-- Source interval (hull of forward `−gds − (1+eta)·gm` and reverse `−gds'`). -/
noncomputable def ivS : ℝ × ℝ :=
  hull (sL ≤ dH) (dL ≤ sH)
    (-gdF_hi H dH sL - (1 + H.eH) * gmF_hi H dH sL, -gdF_lo H dL sH - (1 + H.eL) * gmF_lo H dL sH)
    (-gdR_hi H dL sH, -gdR_lo H dH sL)

end Ivs

/-! ## Pointwise ranges at a box point -/

section Point

variable {P : Level1T.Params} {T vb dL dH gL gH sL sH : ℝ} {H : HullData}

/-- At a forward point of the box, `(a, x) = (ov vg vs, vd − vs)` meets the forward ranges. -/
theorem rng_fwd (hOK : HullOK P T vb dL dH gL gH sL sH H) {vd vg vs : ℝ}
    (hd : dL ≤ vd ∧ vd ≤ dH) (hg : gL ≤ vg ∧ vg ≤ gH) (hs : sL ≤ vs ∧ vs ≤ sH) (h : vs ≤ vd) :
    Rng (Level1T.kT P T) P.lam (ov P T vg vs vb) (vd - vs) H.kL H.kH H.lL H.lH H.aL H.aH H.cL
      H.cH (xLf dL sH) (xHf dH sL) := by
  have he : 0 ≤ P.eta := hOK.eL0.trans hOK.eL_le
  have m1 : P.eta * (sL - vb) ≤ P.eta * (vs - vb) :=
    mul_le_mul_of_nonneg_left (by linarith [hs.1]) he
  have m2 : P.eta * (vs - vb) ≤ P.eta * (sH - vb) :=
    mul_le_mul_of_nonneg_left (by linarith [hs.2]) he
  have o1 : ov P T vg vs vb ≤ ov P T gH sL vb := by
    simp only [ov, Level1T.vt]; linarith [hg.1, hg.2, hd.1, hd.2, hs.1, hs.2]
  have o2 : ov P T gL sH vb ≤ ov P T vg vs vb := by
    simp only [ov, Level1T.vt]; linarith [hg.1, hg.2, hd.1, hd.2, hs.1, hs.2]
  have c1 : ov P T vg vs vb - (vd - vs) ≤ ov P T gH sL vb - (dL - sL) := by
    simp only [ov, Level1T.vt]; linarith [hg.1, hg.2, hd.1, hd.2, hs.1, hs.2]
  have c2 : ov P T gL sH vb - (dH - sH) ≤ ov P T vg vs vb - (vd - vs) := by
    simp only [ov, Level1T.vt]; linarith [hg.1, hg.2, hd.1, hd.2, hs.1, hs.2]
  exact
    { kL0 := hOK.kL0, kL_le := hOK.kL_le, le_kH := hOK.le_kH
      lL0 := hOK.lL0, lL_le := hOK.lL_le, le_lH := hOK.le_lH
      xL0 := le_max_left _ _
      xL_le := max_le (sub_nonneg.2 h) (by linarith [hd.1, hs.2])
      le_xH := by simp only [xHf]; linarith [hd.2, hs.1]
      aL_le := hOK.aL.trans o2, le_aH := o1.trans hOK.aH
      cL_le := hOK.cL.trans c2, le_cH := c1.trans hOK.cH }

/-- At a reverse point, `(a', x') = (ov vg vd, vs − vd)` meets the reverse ranges. -/
theorem rng_rev (hOK : HullOK P T vb dL dH gL gH sL sH H) {vd vg vs : ℝ}
    (hd : dL ≤ vd ∧ vd ≤ dH) (hg : gL ≤ vg ∧ vg ≤ gH) (hs : sL ≤ vs ∧ vs ≤ sH) (h : vd ≤ vs) :
    Rng (Level1T.kT P T) P.lam (ov P T vg vd vb) (vs - vd) H.kL H.kH H.lL H.lH H.aL' H.aH'
      H.cL' H.cH' (xLr dH sL) (xHr dL sH) := by
  have he : 0 ≤ P.eta := hOK.eL0.trans hOK.eL_le
  have m1 : P.eta * (dL - vb) ≤ P.eta * (vd - vb) :=
    mul_le_mul_of_nonneg_left (by linarith [hd.1]) he
  have m2 : P.eta * (vd - vb) ≤ P.eta * (dH - vb) :=
    mul_le_mul_of_nonneg_left (by linarith [hd.2]) he
  have o1 : ov P T vg vd vb ≤ ov P T gH dL vb := by
    simp only [ov, Level1T.vt]; linarith [hg.1, hg.2, hd.1, hd.2, hs.1, hs.2]
  have o2 : ov P T gL dH vb ≤ ov P T vg vd vb := by
    simp only [ov, Level1T.vt]; linarith [hg.1, hg.2, hd.1, hd.2, hs.1, hs.2]
  have c1 : ov P T vg vd vb - (vs - vd) ≤ ov P T gH dL vb - (sL - dL) := by
    simp only [ov, Level1T.vt]; linarith [hg.1, hg.2, hd.1, hd.2, hs.1, hs.2]
  have c2 : ov P T gL dH vb - (sH - dH) ≤ ov P T vg vd vb - (vs - vd) := by
    simp only [ov, Level1T.vt]; linarith [hg.1, hg.2, hd.1, hd.2, hs.1, hs.2]
  exact
    { kL0 := hOK.kL0, kL_le := hOK.kL_le, le_kH := hOK.le_kH
      lL0 := hOK.lL0, lL_le := hOK.lL_le, le_lH := hOK.le_lH
      xL0 := le_max_left _ _
      xL_le := max_le (sub_nonneg.2 h) (by linarith [hs.1, hd.2])
      le_xH := by simp only [xHr]; linarith [hs.2, hd.1]
      aL_le := hOK.aL'.trans o2, le_aH := o1.trans hOK.aH'
      cL_le := hOK.cL'.trans c2, le_cH := c1.trans hOK.cH' }

end Point

/-! ## The device contract -/

/-- One-terminal slope bounds of `f vd vg vs` on the box with one interval per terminal: a step
of terminal `t` from `a` to `b ≥ a` changes `f` by between `S_t.1·(b − a)` and `S_t.2·(b − a)`. -/
def TermSlope2 (f : ℝ → ℝ → ℝ → ℝ) (dL dH gL gH sL sH : ℝ) (Sd Sg Ss : ℝ × ℝ) : Prop :=
  (∀ vg vs a b, gL ≤ vg → vg ≤ gH → sL ≤ vs → vs ≤ sH → dL ≤ a → a ≤ b → b ≤ dH →
      Sd.1 * (b - a) ≤ f b vg vs - f a vg vs ∧ f b vg vs - f a vg vs ≤ Sd.2 * (b - a)) ∧
  (∀ vd vs a b, dL ≤ vd → vd ≤ dH → sL ≤ vs → vs ≤ sH → gL ≤ a → a ≤ b → b ≤ gH →
      Sg.1 * (b - a) ≤ f vd b vs - f vd a vs ∧ f vd b vs - f vd a vs ≤ Sg.2 * (b - a)) ∧
  (∀ vd vg a b, dL ≤ vd → vd ≤ dH → gL ≤ vg → vg ≤ gH → sL ≤ a → a ≤ b → b ≤ sH →
      Ss.1 * (b - a) ≤ f vd vg b - f vd vg a ∧ f vd vg b - f vd vg a ≤ Ss.2 * (b - a))

/-- **The NMOS-normalised channel.** Under `HullOK`, `chanCur` has the hull intervals. -/
theorem termSlope2_chan (P : Level1T.Params) (T vb dL dH gL gH sL sH : ℝ) (H : HullData)
    (hOK : HullOK P T vb dL dH gL gH sL sH H) :
    TermSlope2 (fun vd vg vs => chanCur P T vd vg vs vb) dL dH gL gH sL sH
      (ivD H dL dH sL sH) (ivG H dL dH sL sH) (ivS H dL dH sL sH) := by
  have he0 : 0 ≤ H.eL := hOK.eL0
  refine ⟨fun vg vs a b hg1 hg2 hs1 hs2 ha hab hb => ?_,
    fun vd vs a b hd1 hd2 hs1 hs2 ha hab hb => ?_,
    fun vd vg a b hd1 hd2 hg1 hg2 ha hab hb => ?_⟩
  · -- drain: forward right of `vs`, reverse left of it
    refine slope_split (f := fun t => chanCur P T t vg vs vb) (m := vs)
      (F := fun t => Level1T.kT P T / 2 * (1 + P.lam * (t - vs)) *
        (pos (ov P T vg vs vb) ^ 2 - pos (ov P T vg vs vb - (t - vs)) ^ 2))
      (R := fun t => -(Level1T.kT P T / 2 * (1 + P.lam * (vs - t)) *
        (pos (ov P T vg t vb) ^ 2 - pos (ov P T vg t vb - (vs - t)) ^ 2)))
      (F' := fun t => gdF (Level1T.kT P T) P.lam (ov P T vg vs vb) (t - vs))
      (R' := fun t => gdF (Level1T.kT P T) P.lam (ov P T vg t vb) (vs - t) +
        (1 + P.eta) * gmF (Level1T.kT P T) P.lam (ov P T vg t vb) (vs - t))
      hab (fun t ht => chan_fwd P ht) (fun t ht => chan_rev P ht) (fun t => ?_) (fun t => ?_)
      (fun t t1 t2 t3 => ?_) (fun t t1 t2 t3 => ?_)
    · have h := hasDerivAt_F (Level1T.kT P T) P.lam (u := fun _ => ov P T vg vs vb)
        (v := fun t => ov P T vg vs vb - (t - vs)) (x := fun t => t - vs) (t := t)
        (hasDerivAt_const t _) (((hasDerivAt_id' t).sub_const vs).const_sub _)
        ((hasDerivAt_id' t).sub_const vs)
      exact h.congr_deriv (by simp only [gdF]; ring)
    · have h := (hasDerivAt_F (Level1T.kT P T) P.lam (u := fun t => ov P T vg t vb)
        (v := fun t => ov P T vg t vb - (vs - t)) (x := fun t => vs - t) (t := t)
        (hasDerivAt_ov_src P T vg vb t)
        ((hasDerivAt_ov_src P T vg vb t).sub ((hasDerivAt_id' t).const_sub vs))
        ((hasDerivAt_id' t).const_sub vs)).neg
      exact h.congr_deriv (by simp only [gdF, gmF]; ring)
    · have hr := rng_fwd hOK ⟨ha.trans t1, t2.trans hb⟩ ⟨hg1, hg2⟩ ⟨hs1, hs2⟩ t3
      exact hull_F (by linarith) (gd_bounds hr)
    · have hr := rng_rev hOK ⟨ha.trans t1, t2.trans hb⟩ ⟨hg1, hg2⟩ ⟨hs1, hs2⟩ t3
      have g1 := gd_bounds hr
      have g2 := gm_bounds hr
      have g3 := eta_gm he0 hOK.eL_le hOK.le_eH (gmLo_nonneg hOK.kL0 hOK.lL0 hr.xL0) g2.1 g2.2
      refine hull_R (by linarith) ⟨?_, ?_⟩
      · dsimp only [gdR_lo, gmR_lo]
        linarith [g1.1, g3.1]
      · dsimp only [gdR_hi, gmR_hi]
        linarith [g1.2, g3.2]
  · -- gate: one orientation for the whole step
    rcases le_total vs vd with hsd | hds
    · have hF : ∀ t, chanCur P T vd t vs vb = Level1T.kT P T / 2 * (1 + P.lam * (vd - vs)) *
          (pos (ov P T t vs vb) ^ 2 - pos (ov P T t vs vb - (vd - vs)) ^ 2) :=
        fun t => chan_fwd P hsd
      show _ ≤ chanCur P T vd b vs vb - chanCur P T vd a vs vb ∧
        chanCur P T vd b vs vb - chanCur P T vd a vs vb ≤ _
      rw [hF a, hF b]
      refine slope_of_deriv hab
        (F := fun t => Level1T.kT P T / 2 * (1 + P.lam * (vd - vs)) *
          (pos (ov P T t vs vb) ^ 2 - pos (ov P T t vs vb - (vd - vs)) ^ 2))
        (F' := fun t => gmF (Level1T.kT P T) P.lam (ov P T t vs vb) (vd - vs))
        (fun t => ?_) (fun t t1 t2 => ?_)
      · have h := hasDerivAt_F (Level1T.kT P T) P.lam (u := fun t => ov P T t vs vb)
          (v := fun t => ov P T t vs vb - (vd - vs)) (x := fun _ => vd - vs) (t := t)
          (hasDerivAt_ov_gate P T vs vb t) ((hasDerivAt_ov_gate P T vs vb t).sub_const _)
          (hasDerivAt_const t _)
        exact h.congr_deriv (by simp only [gmF]; ring)
      · have hr := rng_fwd hOK ⟨hd1, hd2⟩ ⟨ha.trans t1, t2.trans hb⟩ ⟨hs1, hs2⟩ hsd
        exact hull_F (by linarith) (gm_bounds hr)
    · have hR : ∀ t, chanCur P T vd t vs vb = -(Level1T.kT P T / 2 * (1 + P.lam * (vs - vd)) *
          (pos (ov P T t vd vb) ^ 2 - pos (ov P T t vd vb - (vs - vd)) ^ 2)) :=
        fun t => chan_rev P hds
      show _ ≤ chanCur P T vd b vs vb - chanCur P T vd a vs vb ∧
        chanCur P T vd b vs vb - chanCur P T vd a vs vb ≤ _
      rw [hR a, hR b]
      refine slope_of_deriv hab
        (F := fun t => -(Level1T.kT P T / 2 * (1 + P.lam * (vs - vd)) *
          (pos (ov P T t vd vb) ^ 2 - pos (ov P T t vd vb - (vs - vd)) ^ 2)))
        (F' := fun t => -gmF (Level1T.kT P T) P.lam (ov P T t vd vb) (vs - vd))
        (fun t => ?_) (fun t t1 t2 => ?_)
      · have h := (hasDerivAt_F (Level1T.kT P T) P.lam (u := fun t => ov P T t vd vb)
          (v := fun t => ov P T t vd vb - (vs - vd)) (x := fun _ => vs - vd) (t := t)
          (hasDerivAt_ov_gate P T vd vb t) ((hasDerivAt_ov_gate P T vd vb t).sub_const _)
          (hasDerivAt_const t _)).neg
        exact h.congr_deriv (by simp only [gmF]; ring)
      · have hr := rng_rev hOK ⟨hd1, hd2⟩ ⟨ha.trans t1, t2.trans hb⟩ ⟨hs1, hs2⟩ hds
        have g := gm_bounds hr
        refine hull_R (by linarith) ⟨?_, ?_⟩
        · dsimp only [gmR_hi]
          linarith [g.2]
        · dsimp only [gmR_lo]
          linarith [g.1]
  · -- source: forward left of `vd`, reverse right of it
    refine slope_split (f := fun t => chanCur P T vd vg t vb) (m := vd)
      (F := fun t => -(Level1T.kT P T / 2 * (1 + P.lam * (t - vd)) *
        (pos (ov P T vg vd vb) ^ 2 - pos (ov P T vg vd vb - (t - vd)) ^ 2)))
      (R := fun t => Level1T.kT P T / 2 * (1 + P.lam * (vd - t)) *
        (pos (ov P T vg t vb) ^ 2 - pos (ov P T vg t vb - (vd - t)) ^ 2))
      (F' := fun t => -gdF (Level1T.kT P T) P.lam (ov P T vg vd vb) (t - vd))
      (R' := fun t => -gdF (Level1T.kT P T) P.lam (ov P T vg t vb) (vd - t) -
        (1 + P.eta) * gmF (Level1T.kT P T) P.lam (ov P T vg t vb) (vd - t))
      hab (fun t ht => chan_rev P ht) (fun t ht => chan_fwd P ht) (fun t => ?_) (fun t => ?_)
      (fun t t1 t2 t3 => ?_) (fun t t1 t2 t3 => ?_)
    · have h := (hasDerivAt_F (Level1T.kT P T) P.lam (u := fun _ => ov P T vg vd vb)
        (v := fun t => ov P T vg vd vb - (t - vd)) (x := fun t => t - vd) (t := t)
        (hasDerivAt_const t _) (((hasDerivAt_id' t).sub_const vd).const_sub _)
        ((hasDerivAt_id' t).sub_const vd)).neg
      exact h.congr_deriv (by simp only [gdF]; ring)
    · have h := hasDerivAt_F (Level1T.kT P T) P.lam (u := fun t => ov P T vg t vb)
        (v := fun t => ov P T vg t vb - (vd - t)) (x := fun t => vd - t) (t := t)
        (hasDerivAt_ov_src P T vg vb t)
        ((hasDerivAt_ov_src P T vg vb t).sub ((hasDerivAt_id' t).const_sub vd))
        ((hasDerivAt_id' t).const_sub vd)
      exact h.congr_deriv (by simp only [gdF, gmF]; ring)
    · have hr := rng_rev hOK ⟨hd1, hd2⟩ ⟨hg1, hg2⟩ ⟨ha.trans t1, t2.trans hb⟩ t3
      have g := gd_bounds hr
      refine hull_R (by linarith) ⟨?_, ?_⟩
      · dsimp only [gdR_hi]
        linarith [g.2]
      · dsimp only [gdR_lo]
        linarith [g.1]
    · have hr := rng_fwd hOK ⟨hd1, hd2⟩ ⟨hg1, hg2⟩ ⟨ha.trans t1, t2.trans hb⟩ t3
      have g1 := gd_bounds hr
      have g2 := gm_bounds hr
      have g3 := eta_gm he0 hOK.eL_le hOK.le_eH (gmLo_nonneg hOK.kL0 hOK.lL0 hr.xL0) g2.1 g2.2
      refine hull_F (by linarith) ⟨?_, ?_⟩
      · dsimp only [gdF_hi, gmF_hi]
        linarith [g1.2, g3.2]
      · dsimp only [gdF_lo, gmF_lo]
        linarith [g1.1, g3.1]

/-- Sign normalisation: the intervals of the negated box carry over to `−f(−·)` unchanged. -/
theorem termSlope2_neg {f : ℝ → ℝ → ℝ → ℝ} {dL dH gL gH sL sH : ℝ} {Sd Sg Ss : ℝ × ℝ}
    (h : TermSlope2 f (-dH) (-dL) (-gH) (-gL) (-sH) (-sL) Sd Sg Ss) :
    TermSlope2 (fun vd vg vs => -f (-vd) (-vg) (-vs)) dL dH gL gH sL sH Sd Sg Ss := by
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨fun vg vs a b h1 h2 h3 h4 h5 h6 h7 => ?_, fun vd vs a b h1 h2 h3 h4 h5 h6 h7 => ?_,
    fun vd vg a b h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · obtain ⟨l, u⟩ := c1 (-vg) (-vs) (-b) (-a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have e : -a - -b = b - a := by ring
    rw [e] at l u
    show _ ≤ -f (-b) (-vg) (-vs) - -f (-a) (-vg) (-vs) ∧ _
    constructor <;> linarith
  · obtain ⟨l, u⟩ := c2 (-vd) (-vs) (-b) (-a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have e : -a - -b = b - a := by ring
    rw [e] at l u
    show _ ≤ -f (-vd) (-b) (-vs) - -f (-vd) (-a) (-vs) ∧ _
    constructor <;> linarith
  · obtain ⟨l, u⟩ := c3 (-vd) (-vg) (-b) (-a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have e : -a - -b = b - a := by ring
    rw [e] at l u
    show _ ≤ -f (-vd) (-vg) (-b) - -f (-vd) (-vg) (-a) ∧ _
    constructor <;> linarith

theorem termSlope2_mos_n (P : Level1T.Params) (T vb dL dH gL gH sL sH : ℝ) (H : HullData)
    (hOK : HullOK P T vb dL dH gL gH sL sH H) :
    TermSlope2 (fun vd vg vs => mosDrainCur P .n T vd vg vs vb) dL dH gL gH sL sH
      (ivD H dL dH sL sH) (ivG H dL dH sL sH) (ivS H dL dH sL sH) := by
  have hf : (fun vd vg vs => mosDrainCur P .n T vd vg vs vb) =
      fun vd vg vs => chanCur P T vd vg vs vb := by
    funext vd vg vs
    simp [mosDrainCur, sgn]
  rw [hf]
  exact termSlope2_chan P T vb dL dH gL gH sL sH H hOK

/-- PMOS: `HullOK` and the intervals are those of the negated box (`d ↦ −d`, bulk `−vb`). -/
theorem termSlope2_mos_p (P : Level1T.Params) (T vb dL dH gL gH sL sH : ℝ) (H : HullData)
    (hOK : HullOK P T (-vb) (-dH) (-dL) (-gH) (-gL) (-sH) (-sL) H) :
    TermSlope2 (fun vd vg vs => mosDrainCur P .p T vd vg vs vb) dL dH gL gH sL sH
      (ivD H (-dH) (-dL) (-sH) (-sL)) (ivG H (-dH) (-dL) (-sH) (-sL))
      (ivS H (-dH) (-dL) (-sH) (-sL)) := by
  have h := termSlope2_chan P T (-vb) (-dH) (-dL) (-gH) (-gL) (-sH) (-sL) H hOK
  have hf : (fun vd vg vs => mosDrainCur P .p T vd vg vs vb) =
      fun vd vg vs => -(fun vd vg vs => chanCur P T vd vg vs (-vb)) (-vd) (-vg) (-vs) := by
    funext vd vg vs
    simp [mosDrainCur, sgn]
  rw [hf]
  exact termSlope2_neg h

/-! ## Netlist instance -/

/-- Moving any subset of the three terminals by the same step `Δ ≥ 0`, one at a time. -/
theorem step3_2 {f : ℝ → ℝ → ℝ → ℝ} {dL dH gL gH sL sH Δ d1 g1 s1 ed eg es : ℝ}
    {Sd Sg Ss : ℝ × ℝ} (hf : TermSlope2 f dL dH gL gH sL sH Sd Sg Ss) (hΔ : 0 ≤ Δ)
    (hed : ed = 0 ∨ ed = 1) (heg : eg = 0 ∨ eg = 1) (hes : es = 0 ∨ es = 1)
    (hd1 : dL ≤ d1 ∧ d1 ≤ dH) (hd2 : dL ≤ d1 + ed * Δ ∧ d1 + ed * Δ ≤ dH)
    (hg1 : gL ≤ g1 ∧ g1 ≤ gH) (hg2 : gL ≤ g1 + eg * Δ ∧ g1 + eg * Δ ≤ gH)
    (hs1 : sL ≤ s1 ∧ s1 ≤ sH) (hs2 : sL ≤ s1 + es * Δ ∧ s1 + es * Δ ≤ sH) :
    (ed * Sd.1 + eg * Sg.1 + es * Ss.1) * Δ ≤
        f (d1 + ed * Δ) (g1 + eg * Δ) (s1 + es * Δ) - f d1 g1 s1 ∧
      f (d1 + ed * Δ) (g1 + eg * Δ) (s1 + es * Δ) - f d1 g1 s1 ≤
        (ed * Sd.2 + eg * Sg.2 + es * Ss.2) * Δ := by
  obtain ⟨c1, c2, c3⟩ := hf
  have t1 : ed * Sd.1 * Δ ≤
        f (d1 + ed * Δ) (g1 + eg * Δ) (s1 + es * Δ) - f d1 (g1 + eg * Δ) (s1 + es * Δ) ∧
      f (d1 + ed * Δ) (g1 + eg * Δ) (s1 + es * Δ) - f d1 (g1 + eg * Δ) (s1 + es * Δ) ≤
        ed * Sd.2 * Δ := by
    rcases hed with h | h
    · subst h
      simp
    · subst h
      have hc := c1 _ _ d1 (d1 + 1 * Δ) hg2.1 hg2.2 hs2.1 hs2.2 hd1.1 (by linarith) hd2.2
      have e : d1 + 1 * Δ - d1 = Δ := by ring
      rw [e] at hc
      constructor <;> linarith [hc.1, hc.2]
  have t2 : eg * Sg.1 * Δ ≤ f d1 (g1 + eg * Δ) (s1 + es * Δ) - f d1 g1 (s1 + es * Δ) ∧
      f d1 (g1 + eg * Δ) (s1 + es * Δ) - f d1 g1 (s1 + es * Δ) ≤ eg * Sg.2 * Δ := by
    rcases heg with h | h
    · subst h
      simp
    · subst h
      have hc := c2 d1 (s1 + es * Δ) g1 (g1 + 1 * Δ) hd1.1 hd1.2 hs2.1 hs2.2 hg1.1
        (by linarith) hg2.2
      have e : g1 + 1 * Δ - g1 = Δ := by ring
      rw [e] at hc
      constructor <;> linarith [hc.1, hc.2]
  have t3 : es * Ss.1 * Δ ≤ f d1 g1 (s1 + es * Δ) - f d1 g1 s1 ∧
      f d1 g1 (s1 + es * Δ) - f d1 g1 s1 ≤ es * Ss.2 * Δ := by
    rcases hes with h | h
    · subst h
      simp
    · subst h
      have hc := c3 d1 g1 s1 (s1 + 1 * Δ) hd1.1 hd1.2 hg1.1 hg1.2 hs1.1 (by linarith) hs2.2
      have e : s1 + 1 * Δ - s1 = Δ := by ring
      rw [e] at hc
      constructor <;> linarith [hc.1, hc.2]
  constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- `c·X` for `X ∈ [lo·Δ, hi·Δ]`, by the sign of `c` (no `lo ≤ hi` needed). -/
theorem scale_bound2 {c lo hi X Δ : ℝ} (hΔ : 0 ≤ Δ) (h1 : lo * Δ ≤ X) (h2 : X ≤ hi * Δ) :
    (if 0 ≤ c then c * lo else c * hi) * Δ ≤ c * X ∧
      c * X ≤ (if 0 ≤ c then c * hi else c * lo) * Δ := by
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]
    constructor
    · calc c * lo * Δ = c * (lo * Δ) := by ring
        _ ≤ c * X := mul_le_mul_of_nonneg_left h1 hc
    · calc c * X ≤ c * (hi * Δ) := mul_le_mul_of_nonneg_left h2 hc
        _ = c * hi * Δ := by ring
  · simp only [hc, ↓reduceIte]
    have hc' : c ≤ 0 := le_of_lt (not_le.1 hc)
    constructor
    · calc c * hi * Δ = c * (hi * Δ) := by ring
        _ ≤ c * X := mul_le_mul_of_nonpos_left h2 hc'
    · calc c * X ≤ c * (lo * Δ) := mul_le_mul_of_nonpos_left h1 hc'
        _ = c * lo * Δ := by ring

/-- Per-terminal intervals of one device: drain, gate, source. -/
structure TS where
  d : ℝ × ℝ
  g : ℝ × ℝ
  s : ℝ × ℝ

/-- What the checker establishes per MOS on the box `H`: the hull intervals `Sl e`. -/
def DevOK2 (N : Netlist n r nx) (p : Params nx) (Hlo Hhi : Fin n → ℝ) (Sl : Elem n r nx → TS) :
    Elem n r nx → Prop
  | .mos nm md pol d g s b wl l =>
      TermSlope2 (fun vd vg vs => mosDrainCur (devParams N p pol wl l) pol p.T vd vg vs
          (volt N p Hlo b))
        (volt N p Hlo d) (volt N p Hhi d) (volt N p Hlo g) (volt N p Hhi g)
        (volt N p Hlo s) (volt N p Hhi s) (Sl (.mos nm md pol d g s b wl l)).d
        (Sl (.mos nm md pol d g s b wl l)).g (Sl (.mos nm md pol d g s b wl l)).s
  | _ => True

/-- `DevOK2` under a device model `Md`: each MOS's model drain current has the hull intervals
`Sl e` on its terminal box. -/
def DevOK2M (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (Hlo Hhi : Fin n → ℝ)
    (Sl : Elem n r nx → TS) : Elem n r nx → Prop
  | .mos nm md pol d g s b wl l =>
      TermSlope2 (fun vd vg vs => mosDrainCurM Md (devP Md N p pol wl l) pol p.T vd vg vs
          (volt N p Hlo b))
        (volt N p Hlo d) (volt N p Hhi d) (volt N p Hlo g) (volt N p Hhi g)
        (volt N p Hlo s) (volt N p Hhi s) (Sl (.mos nm md pol d g s b wl l)).d
        (Sl (.mos nm md pol d g s b wl l)).g (Sl (.mos nm md pol d g s b wl l)).s
  | _ => True

theorem devOK2M_level1t (N : Netlist n r nx) (p : Params nx) (Hlo Hhi : Fin n → ℝ)
    (Sl : Elem n r nx → TS) (e : Elem n r nx) :
    DevOK2M level1tModel N p Hlo Hhi Sl e ↔ DevOK2 N p Hlo Hhi Sl e := by
  cases e <;> exact Iff.rfl

/-- Terminal interval of a device for column `j` (sum over its terminals on node `j`). -/
noncomputable def colLo (j : Fin n) (d g s : Node n r) (S : TS) : ℝ :=
  onN j d * S.d.1 + onN j g * S.g.1 + onN j s * S.s.1

noncomputable def colHi (j : Fin n) (d g s : Node n r) (S : TS) : ℝ :=
  onN j d * S.d.2 + onN j g * S.g.2 + onN j s * S.s.2

/-- Lower slope of element `e` in row `i`, column `j` (spec §14.8.4 with the hull). -/
noncomputable def eLo2 (Sl : Elem n r nx → TS) (i j : Fin n) : Elem n r nx → ℝ
  | .mos nm md pol d g s b wl l =>
      if 0 ≤ onN i d - onN i s then
        (onN i d - onN i s) * colLo j d g s (Sl (.mos nm md pol d g s b wl l))
      else (onN i d - onN i s) * colHi j d g s (Sl (.mos nm md pol d g s b wl l))
  | .res _ a b g => (g : ℝ) * (onN i a * (onN j a - onN j b) + onN i b * (onN j b - onN j a))
  | _ => 0

noncomputable def eHi2 (Sl : Elem n r nx → TS) (i j : Fin n) : Elem n r nx → ℝ
  | .mos nm md pol d g s b wl l =>
      if 0 ≤ onN i d - onN i s then
        (onN i d - onN i s) * colHi j d g s (Sl (.mos nm md pol d g s b wl l))
      else (onN i d - onN i s) * colLo j d g s (Sl (.mos nm md pol d g s b wl l))
  | .res _ a b g => (g : ℝ) * (onN i a * (onN j a - onN j b) + onN i b * (onN j b - onN j a))
  | _ => 0

/-- `elem_step2` under a device model `Md`. -/
theorem elem_step2M (Md : DevModel) (N : Netlist n r nx) (p : Params nx) {Hlo Hhi v : Fin n → ℝ}
    (Sl : Elem n r nx → TS) (i j : Fin n) {α β : ℝ} (hv : Excl.InR Hlo Hhi v)
    (hα : Hlo j ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Hhi j) (e : Elem n r nx) (hb : BulkFixed e)
    (hd : DevOK2M Md N p Hlo Hhi Sl e) :
    eLo2 Sl i j e * (β - α) ≤
        elemOutM Md N p (volt N p (Function.update v j β)) i e -
          elemOutM Md N p (volt N p (Function.update v j α)) i e ∧
      elemOutM Md N p (volt N p (Function.update v j β)) i e -
          elemOutM Md N p (volt N p (Function.update v j α)) i e ≤ eHi2 Sl i j e * (β - α) := by
  have hΔ : 0 ≤ β - α := by linarith
  have h1 : Excl.InR Hlo Hhi (Function.update v j α) := inR_update hv j hα (hαβ.trans hβ)
  have h2 : Excl.InR Hlo Hhi (Function.update v j β) := inR_update hv j (hα.trans hαβ) hβ
  cases e with
  | mos nm md pol d g s b wl l =>
    set f : ℝ → ℝ → ℝ → ℝ := fun vd vg vs =>
      mosDrainCurM Md (devP Md N p pol wl l) pol p.T vd vg vs (volt N p Hlo b) with hfdef
    have hb' : ∀ k, b ≠ .free k := hb
    have hout : ∀ w : Fin n → ℝ, elemOutM Md N p (volt N p w) i (.mos nm md pol d g s b wl l) =
        (onN i d - onN i s) * f (volt N p w d) (volt N p w g) (volt N p w s) := by
      intro w
      simp only [elemOutM, hfdef, volt_bulk N p hb' w Hlo, onN]
      split_ifs <;> ring
    have hd' : TermSlope2 f (volt N p Hlo d) (volt N p Hhi d) (volt N p Hlo g) (volt N p Hhi g)
        (volt N p Hlo s) (volt N p Hhi s) (Sl (.mos nm md pol d g s b wl l)).d
        (Sl (.mos nm md pol d g s b wl l)).g (Sl (.mos nm md pol d g s b wl l)).s := hd
    rw [hout, hout, ← mul_sub, volt_update N p v j α β d, volt_update N p v j α β g,
      volt_update N p v j α β s]
    have m1 := volt_mem N p h1
    have m2 := volt_mem N p h2
    have hd2 := m2 d
    have hg2 := m2 g
    have hs2 := m2 s
    rw [volt_update N p v j α β d] at hd2
    rw [volt_update N p v j α β g] at hg2
    rw [volt_update N p v j α β s] at hs2
    have hst := step3_2 hd' hΔ (onN_cases j d) (onN_cases j g) (onN_cases j s) (m1 d) hd2
      (m1 g) hg2 (m1 s) hs2
    exact scale_bound2 hΔ hst.1 hst.2
  | res nm a b g =>
    have hE : elemOutM Md N p (volt N p (Function.update v j β)) i (.res nm a b g) -
        elemOutM Md N p (volt N p (Function.update v j α)) i (.res nm a b g) =
        eLo2 Sl i j (.res nm a b g) * (β - α) := by
      simp only [elemOutM, eLo2, volt_update N p v j α β a, volt_update N p v j α β b, onN]
      split_ifs <;> ring
    have hE' : eHi2 Sl i j (.res nm a b g) = eLo2 Sl i j (.res nm a b g) := rfl
    rw [hE', hE]
    exact ⟨le_rfl, le_rfl⟩
  | isrc nm a b val =>
    simp [elemOutM, eLo2, eHi2]
  | cap nm a b c =>
    simp [elemOutM, eLo2, eHi2]

theorem elem_step2 (N : Netlist n r nx) (p : Params nx) {Hlo Hhi v : Fin n → ℝ}
    (Sl : Elem n r nx → TS) (i j : Fin n) {α β : ℝ} (hv : Excl.InR Hlo Hhi v)
    (hα : Hlo j ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Hhi j) (e : Elem n r nx) (hb : BulkFixed e)
    (hd : DevOK2 N p Hlo Hhi Sl e) :
    eLo2 Sl i j e * (β - α) ≤
        elemOut N p (volt N p (Function.update v j β)) i e -
          elemOut N p (volt N p (Function.update v j α)) i e ∧
      elemOut N p (volt N p (Function.update v j β)) i e -
          elemOut N p (volt N p (Function.update v j α)) i e ≤ eHi2 Sl i j e * (β - α) :=
  elem_step2M level1tModel N p Sl i j hv hα hαβ hβ e hb ((devOK2M_level1t N p Hlo Hhi Sl e).2 hd)

/-- `row_step2` under a device model `Md`. -/
theorem row_step2M (Md : DevModel) (N : Netlist n r nx) (p : Params nx) {Hlo Hhi v : Fin n → ℝ}
    (Sl : Elem n r nx → TS) (i j : Fin n) {α β : ℝ} (hv : Excl.InR Hlo Hhi v)
    (hα : Hlo j ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Hhi j)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK2M Md N p Hlo Hhi Sl e) :
    (N.elems.map (eLo2 Sl i j)).sum * (β - α) ≤
        residualM Md N p (Function.update v j β) i - residualM Md N p (Function.update v j α) i ∧
      residualM Md N p (Function.update v j β) i - residualM Md N p (Function.update v j α) i ≤
        (N.elems.map (eHi2 Sl i j)).sum * (β - α) :=
  sum_step N.elems (eLo2 Sl i j) (eHi2 Sl i j)
    (fun e => elemOutM Md N p (volt N p (Function.update v j β)) i e)
    (fun e => elemOutM Md N p (volt N p (Function.update v j α)) i e) (β - α)
    fun e he => elem_step2M Md N p Sl i j hv hα hαβ hβ e (hbulk e he) (hdev e he)

theorem row_step2 (N : Netlist n r nx) (p : Params nx) {Hlo Hhi v : Fin n → ℝ}
    (Sl : Elem n r nx → TS) (i j : Fin n) {α β : ℝ} (hv : Excl.InR Hlo Hhi v)
    (hα : Hlo j ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Hhi j)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK2 N p Hlo Hhi Sl e) :
    (N.elems.map (eLo2 Sl i j)).sum * (β - α) ≤
        residual N p (Function.update v j β) i - residual N p (Function.update v j α) i ∧
      residual N p (Function.update v j β) i - residual N p (Function.update v j α) i ≤
        (N.elems.map (eHi2 Sl i j)).sum * (β - α) :=
  row_step2M level1tModel N p Sl i j hv hα hαβ hβ hbulk
    fun e he => (devOK2M_level1t N p Hlo Hhi Sl e).2 (hdev e he)

noncomputable def sLo2 (N : Netlist n r nx) (Sl : Elem n r nx → TS) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (N.elems.map (eLo2 Sl i j)).sum

noncomputable def sHi2 (N : Netlist n r nx) (Sl : Elem n r nx → TS) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (N.elems.map (eHi2 Sl i j)).sum

/-- `hrow2` under a device model `Md`. -/
theorem hrow2M (Md : DevModel) (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (Sl : Elem n r nx → TS) (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK2M Md N p Hlo Hhi Sl e) :
    ∀ i j (z : Fin n → ℝ) (a b : ℝ), z ∈ tube w → |a| ≤ w j → |b| ≤ w j → a ≤ b →
      sLo2 N Sl i j * (b - a) ≤
          residualM Md N p (c + Function.update z j b) i - residualM Md N p (c + Function.update z j a) i ∧
        residualM Md N p (c + Function.update z j b) i - residualM Md N p (c + Function.update z j a) i ≤
          sHi2 N Sl i j * (b - a) := by
  intro i j z a b hz ha hb hab
  have hv : Excl.InR Hlo Hhi (c + z) := fun k => by
    have hzk := hz k
    rw [abs_le] at hzk
    obtain ⟨h1, h2⟩ := hH k
    simp only [Pi.add_apply]
    constructor <;> linarith [hzk.1, hzk.2]
  have hu : ∀ t, c + Function.update z j t = Function.update (c + z) j (c j + t) := by
    intro t
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  rw [abs_le] at ha hb
  have hr := row_step2M Md N p Sl i j hv (α := c j + a) (β := c j + b) (by linarith [(hH j).1])
    (by linarith) (by linarith [(hH j).2]) hbulk hdev
  have e : c j + b - (c j + a) = b - a := by ring
  rw [e] at hr
  simp only [sLo2, sHi2, Matrix.of_apply, hu]
  exact hr

theorem hrow2 (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (Sl : Elem n r nx → TS) (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK2 N p Hlo Hhi Sl e) :
    ∀ i j (z : Fin n → ℝ) (a b : ℝ), z ∈ tube w → |a| ≤ w j → |b| ≤ w j → a ≤ b →
      sLo2 N Sl i j * (b - a) ≤
          residual N p (c + Function.update z j b) i - residual N p (c + Function.update z j a) i ∧
        residual N p (c + Function.update z j b) i - residual N p (c + Function.update z j a) i ≤
          sHi2 N Sl i j * (b - a) :=
  hrow2M level1tModel N p Sl hH hbulk fun e he => (devOK2M_level1t N p Hlo Hhi Sl e).2 (hdev e he)

/-- `unique_of_netlist2` under a device model `Md`. As `SlopeNet.unique_of_netlist_wide`, with the
per-terminal intervals `Sl` (`DevOK2`, from `termSlope2_mos_n`/`_p`) and any slope intervals
`Slo ≤ sLo2`, `sHi2 ≤ Shi` (the checker's outward rounding). -/
theorem unique_of_netlist2M (Md : DevModel) (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (Sl : Elem n r nx → TS) (C Bm Slo Shi : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ) (hq : q < 1) (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK2M Md N p Hlo Hhi Sl e)
    (hlo : ∀ i j, Slo i j ≤ sLo2 N Sl i j) (hhi : ∀ i j, sHi2 N Sl i j ≤ Shi i j)
    (hB : ∀ i k, |(1 - C * Matrix.of (fun j k => (Slo j k + Shi j k) / 2)) i k| +
      ∑ j, |C i j| * ((Shi j k - Slo j k) / 2) ≤ Bm i k)
    (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) :
    ∀ y ∈ tube w, ∀ y' ∈ tube w, residualM Md N p (c + y) = 0 → residualM Md N p (c + y') = 0 →
      y' = y := by
  refine Slope.unique_of_slope_box (fun y => residualM Md N p (c + y)) C Bm Slo Shi w hw q hq
    (fun i j z a b hz ha hb hab => ?_)
    (fun i j => ?_) hB hBq
  · obtain ⟨l, u⟩ := hrow2M Md N p Sl hH hbulk hdev i j z a b hz ha hb hab
    have hba : 0 ≤ b - a := sub_nonneg.2 hab
    exact ⟨(mul_le_mul_of_nonneg_right (hlo i j) hba).trans l,
      u.trans (mul_le_mul_of_nonneg_right (hhi i j) hba)⟩
  · -- `Slo ≤ Shi`: one step across the tube in coordinate `j` (`w j > 0`)
    have hz : (0 : Fin n → ℝ) ∈ tube w := fun k => by simp [(hw k).le]
    have hwj := hw j
    obtain ⟨l, u⟩ := hrow2M Md N p Sl hH hbulk hdev i j 0 (-w j) (w j) hz
      (by rw [abs_neg, abs_of_pos hwj]) (by rw [abs_of_pos hwj]) (by linarith)
    have h2 : 0 < w j - -w j := by linarith
    have := (mul_le_mul_of_nonneg_right (hlo i j) h2.le).trans (l.trans u)
    have := this.trans (mul_le_mul_of_nonneg_right (hhi i j) h2.le)
    exact le_of_mul_le_mul_right this h2

/-- **Route B for a netlist, hull slopes.** As `SlopeNet.unique_of_netlist_wide`, with the
per-terminal intervals `Sl` (`DevOK2`, from `termSlope2_mos_n`/`_p`) and any slope intervals
`Slo ≤ sLo2`, `sHi2 ≤ Shi` (the checker's outward rounding). -/
theorem unique_of_netlist2 (N : Netlist n r nx) (p : Params nx) {Hlo Hhi c w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (Sl : Elem n r nx → TS) (C Bm Slo Shi : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ) (hq : q < 1) (hH : ∀ k, Hlo k ≤ c k - w k ∧ c k + w k ≤ Hhi k)
    (hbulk : ∀ e ∈ N.elems, BulkFixed e) (hdev : ∀ e ∈ N.elems, DevOK2 N p Hlo Hhi Sl e)
    (hlo : ∀ i j, Slo i j ≤ sLo2 N Sl i j) (hhi : ∀ i j, sHi2 N Sl i j ≤ Shi i j)
    (hB : ∀ i k, |(1 - C * Matrix.of (fun j k => (Slo j k + Shi j k) / 2)) i k| +
      ∑ j, |C i j| * ((Shi j k - Slo j k) / 2) ≤ Bm i k)
    (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) :
    ∀ y ∈ tube w, ∀ y' ∈ tube w, residual N p (c + y) = 0 → residual N p (c + y') = 0 →
      y' = y :=
  unique_of_netlist2M level1tModel N p hw Sl C Bm Slo Shi q hq hH hbulk
    (fun e he => (devOK2M_level1t N p Hlo Hhi Sl e).2 (hdev e he)) hlo hhi hB hBq

end Net.SlopeHull
