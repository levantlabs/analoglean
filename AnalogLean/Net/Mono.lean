import Mathlib
import AnalogLean.Net.Semantics

/-!
# Monotonicity of the channel current and the corner enclosure

`Level1T.device` is `core kT d vds lam` with overdrive `d = vgs − vt` (`device_id_eq_core`).
`core` is non-negative and non-decreasing in `vds`, `d`, `kT` and `lam` for `vds ≥ 0` (with
`kT, lam ≥ 0`). For `chanCur`, the symmetric channel, this gives:

* non-decreasing in `vd` and non-increasing in `vs`, for every `vg`, `vb`, across the swap
  (`chanCur_mono_vd`, `chanCur_anti_vs`; needs `eta ≥ 0`);
* in `vg`, `vb`, `kT`, `lam`, `vt0`: monotone only at a fixed orientation. If `vs ≤ vd` the current
  is `≥ 0` and grows with the overdrive; if `vd < vs` it is `≤ 0` and its magnitude grows, so it
  *decreases* with `vg`. ("Non-decreasing in `vg`" holds in the labelled
  orientation only.)

Hence `chanCur_le_corner` / `chanCur_ge_corner`: over a node box × parameter box, the current is
bounded by its value at one node corner (`vd` high, `vs` low; resp. `vd` low, `vs` high), where
the orientation is fixed, with `kT`, `lam` and the overdrive at the end of their intervals that
the orientation selects. The overdrive interval is a hypothesis (`hdH`, `hdL`): the checker
bounds `vg − vs − vt0 + kappa·(T − T0) − eta·(vs − vb)` by interval arithmetic, taking `θ(T)` and
`kappa·(T − T0)` as independent (the current is not monotone in `T`).
-/

namespace Net.Mono

open Net

/-- The `Level1T` current as a function of `kT`, overdrive `d`, `vds = x` and `lam`. -/
noncomputable def core (k d x lam : ℝ) : ℝ :=
  if d ≤ 0 then 0
  else if x < d then k * (d * x - x * x / 2) * (1 + lam * x)
  else k / 2 * (d * d) * (1 + lam * x)

theorem device_id_eq_core (P : Level1T.Params) (T : ℝ) (b : Env.Bias) :
    (Level1T.device P T).id b =
      core (Level1T.kT P T) (b.vgs - Level1T.vt P T b.vsb) b.vds P.lam := rfl

/-- Overdrive of the orientation whose source is `vs`: `vg − vs − vt(vs − vb)`. -/
noncomputable def ov (P : Level1T.Params) (T vg vs vb : ℝ) : ℝ :=
  vg - vs - Level1T.vt P T (vs - vb)

theorem chanCur_eq (P : Level1T.Params) (T vd vg vs vb : ℝ) :
    chanCur P T vd vg vs vb =
      if vs ≤ vd then core (Level1T.kT P T) (ov P T vg vs vb) (vd - vs) P.lam
      else -core (Level1T.kT P T) (ov P T vg vd vb) (vs - vd) P.lam := rfl

/-- The overdrive falls with its source voltage at slope `1 + eta`. -/
theorem ov_anti {P : Level1T.Params} {T vg vb a b : ℝ} (he : 0 ≤ P.eta) (hab : a ≤ b) :
    ov P T vg b vb ≤ ov P T vg a vb := by
  have := mul_nonneg he (sub_nonneg.2 hab)
  simp only [ov, Level1T.vt]
  linarith

/-! ## `core` -/

section core

variable {k d x lam : ℝ}

theorem lam_fac_nonneg (hl : 0 ≤ lam) (hx : 0 ≤ x) : 0 ≤ 1 + lam * x := by
  nlinarith [mul_nonneg hl hx]

theorem tri_nonneg (hx : 0 ≤ x) (hxd : x < d) : 0 ≤ d * x - x * x / 2 := by
  nlinarith [mul_nonneg hx (sub_nonneg.2 hxd.le), mul_self_nonneg x]

theorem core_nonneg (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : 0 ≤ x) : 0 ≤ core k d x lam := by
  have h1 := lam_fac_nonneg hl hx
  unfold core
  split_ifs with hd hxd
  · exact le_refl 0
  · exact mul_nonneg (mul_nonneg hk (tri_nonneg hx hxd)) h1
  · exact mul_nonneg (mul_nonneg (by linarith) (mul_self_nonneg d)) h1

theorem core_eq_mul (k d x lam : ℝ) : core k d x lam = k * core 1 d x lam := by
  unfold core
  split_ifs <;> ring

theorem core_mono_k {k1 k2 : ℝ} (hl : 0 ≤ lam) (hx : 0 ≤ x) (h : k1 ≤ k2) :
    core k1 d x lam ≤ core k2 d x lam := by
  rw [core_eq_mul k1, core_eq_mul k2]
  exact mul_le_mul_of_nonneg_right h (core_nonneg zero_le_one hl hx)

/-- Triode difference in `vds`, factored. -/
theorem tri_diff (d lam x1 x2 : ℝ) :
    (d * x2 - x2 * x2 / 2) * (1 + lam * x2) - (d * x1 - x1 * x1 / 2) * (1 + lam * x1) =
      (x2 - x1) * ((d - (x1 + x2) / 2) * (1 + lam * x2) + lam * (d * x1 - x1 * x1 / 2)) := by
  ring

theorem tri_mono {x1 x2 : ℝ} (hl : 0 ≤ lam) (hx1 : 0 ≤ x1) (h12 : x1 ≤ x2) (h1 : x1 < d)
    (h2 : x2 ≤ d) :
    0 ≤ (x2 - x1) * ((d - (x1 + x2) / 2) * (1 + lam * x2) + lam * (d * x1 - x1 * x1 / 2)) := by
  apply mul_nonneg (by linarith)
  exact add_nonneg (mul_nonneg (by linarith) (lam_fac_nonneg hl (hx1.trans h12)))
    (mul_nonneg hl (tri_nonneg hx1 h1))

theorem core_mono_x {x1 x2 : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx1 : 0 ≤ x1) (h12 : x1 ≤ x2) :
    core k d x1 lam ≤ core k d x2 lam := by
  unfold core
  by_cases hd : d ≤ 0
  · simp only [hd, ↓reduceIte, le_refl]
  simp only [hd, ↓reduceIte]
  rw [not_le] at hd
  by_cases h1 : x1 < d <;> by_cases h2 : x2 < d
  · simp only [h1, h2, ↓reduceIte]
    have hA := mul_nonneg hk (tri_mono hl hx1 h12 h1 h2.le)
    have hI := tri_diff d lam x1 x2
    nlinarith [hA, hI]
  · simp only [h1, h2, ↓reduceIte]
    rw [not_lt] at h2
    have hA := mul_nonneg hk (tri_mono hl hx1 h1.le h1 le_rfl)
    have hI := tri_diff d lam x1 d
    have hS := mul_nonneg (mul_nonneg (mul_nonneg hk (mul_self_nonneg d)) hl) (sub_nonneg.2 h2)
    nlinarith [hA, hI, hS]
  · exfalso
    rw [not_lt] at h1
    linarith
  · simp only [h1, h2, ↓reduceIte]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk (mul_self_nonneg d)) hl) (sub_nonneg.2 h12)]

theorem core_mono_d {d1 d2 : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ lam) (hx : 0 ≤ x) (h12 : d1 ≤ d2) :
    core k d1 x lam ≤ core k d2 x lam := by
  by_cases hd1 : d1 ≤ 0
  · have h0 : core k d1 x lam = 0 := by simp only [core, hd1, ↓reduceIte]
    rw [h0]
    exact core_nonneg hk hl hx
  rw [not_le] at hd1
  have hd2 : ¬ d2 ≤ 0 := by intro h; linarith
  have hlx := lam_fac_nonneg hl hx
  unfold core
  simp only [not_le.2 hd1, hd2, ↓reduceIte]
  by_cases h1 : x < d1 <;> by_cases h2 : x < d2
  · simp only [h1, h2, ↓reduceIte]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk hx) (sub_nonneg.2 h12)) hlx]
  · exfalso
    rw [not_lt] at h2
    linarith
  · simp only [h1, h2, ↓reduceIte]
    rw [not_lt] at h1
    have e : 0 ≤ (d2 - x) * x + (x - d1) * (x + d1) / 2 :=
      add_nonneg (mul_nonneg (by linarith) hx)
        (div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le)
    nlinarith [mul_nonneg (mul_nonneg hk hlx) e]
  · simp only [h1, h2, ↓reduceIte]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk hlx) (sub_nonneg.2 h12))
      (by linarith : 0 ≤ d2 + d1)]

theorem core_mono_lam {l1 l2 : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (h12 : l1 ≤ l2) :
    core k d x l1 ≤ core k d x l2 := by
  unfold core
  split_ifs with hd hxd
  · exact le_refl 0
  · nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk (tri_nonneg hx hxd)) hx) (sub_nonneg.2 h12)]
  · nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk (mul_self_nonneg d)) hx) (sub_nonneg.2 h12)]

end core

/-! ## `chanCur`: monotone in `vd` and `vs` across the swap -/

section chan

variable {P : Level1T.Params} {T : ℝ}

theorem chanCur_mono_vd (hk : 0 ≤ Level1T.kT P T) (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta)
    {vg vs vb a b : ℝ} (hab : a ≤ b) : chanCur P T a vg vs vb ≤ chanCur P T b vg vs vb := by
  rw [chanCur_eq, chanCur_eq]
  by_cases ha : vs ≤ a <;> by_cases hb : vs ≤ b
  · simp only [ha, hb, ↓reduceIte]
    exact core_mono_x hk hl (by linarith) (by linarith)
  · exfalso; exact hb (ha.trans hab)
  · simp only [ha, hb, ↓reduceIte]
    rw [not_le] at ha
    exact (neg_nonpos.2 (core_nonneg hk hl (by linarith))).trans
      (core_nonneg hk hl (by linarith))
  · simp only [ha, hb, ↓reduceIte, neg_le_neg_iff]
    rw [not_le] at ha hb
    exact (core_mono_d hk hl (by linarith) (ov_anti he hab)).trans
      (core_mono_x hk hl (by linarith) (by linarith))

theorem chanCur_anti_vs (hk : 0 ≤ Level1T.kT P T) (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta)
    {vd vg vb a b : ℝ} (hab : a ≤ b) : chanCur P T vd vg b vb ≤ chanCur P T vd vg a vb := by
  rw [chanCur_eq, chanCur_eq]
  by_cases ha : a ≤ vd <;> by_cases hb : b ≤ vd
  · simp only [ha, hb, ↓reduceIte]
    exact (core_mono_d hk hl (by linarith) (ov_anti he hab)).trans
      (core_mono_x hk hl (by linarith) (by linarith))
  · simp only [ha, hb, ↓reduceIte]
    rw [not_le] at hb
    exact (neg_nonpos.2 (core_nonneg hk hl (by linarith))).trans
      (core_nonneg hk hl (by linarith))
  · exfalso; exact ha (hab.trans hb)
  · simp only [ha, hb, ↓reduceIte, neg_le_neg_iff]
    rw [not_le] at ha hb
    exact core_mono_x hk hl (by linarith) (by linarith)

/-! ## Corner enclosure of one device over a node box × parameter box -/

/-- Upper corner value: orientation fixed by `(vdH, vsL)`; `kT`, `lam`, overdrive at the ends
that orientation selects (`dH` bounds the overdrive with source `vsL` from above, `dL` the one
with source `vdH` from below). -/
noncomputable def cornerHi (kL kH lL lH dL dH vdH vsL : ℝ) : ℝ :=
  if vsL ≤ vdH then core kH dH (vdH - vsL) lH else -core kL dL (vsL - vdH) lL

/-- Lower corner value, at `(vdL, vsH)`. -/
noncomputable def cornerLo (kL kH lL lH dL dH vdL vsH : ℝ) : ℝ :=
  if vsH ≤ vdL then core kL dL (vdL - vsH) lL else -core kH dH (vsH - vdL) lH

theorem chanCur_le_corner {vd vg vs vb vdH vsL kL kH lL lH dL dH : ℝ}
    (hk : 0 ≤ Level1T.kT P T) (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta)
    (hvd : vd ≤ vdH) (hvs : vsL ≤ vs)
    (hkL0 : 0 ≤ kL)
    (hkL : kL ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hlL : lL ≤ P.lam) (hlH : P.lam ≤ lH)
    (hdL : dL ≤ ov P T vg vdH vb) (hdH : ov P T vg vsL vb ≤ dH) :
    chanCur P T vd vg vs vb ≤ cornerHi kL kH lL lH dL dH vdH vsL := by
  have h1 := chanCur_mono_vd hk hl he (vg := vg) (vs := vs) (vb := vb) hvd
  have h2 := chanCur_anti_vs hk hl he (vd := vdH) (vg := vg) (vb := vb) hvs
  refine h1.trans (h2.trans ?_)
  rw [chanCur_eq]
  unfold cornerHi
  have hkH0 : 0 ≤ kH := hk.trans hkH
  by_cases ho : vsL ≤ vdH
  · simp only [ho, ↓reduceIte]
    have hx : 0 ≤ vdH - vsL := by linarith
    exact (core_mono_k hl hx hkH).trans
      ((core_mono_d hkH0 hl hx hdH).trans (core_mono_lam hkH0 hx hlH))
  · simp only [ho, ↓reduceIte, neg_le_neg_iff]
    rw [not_le] at ho
    have hx : 0 ≤ vsL - vdH := by linarith
    exact (core_mono_lam hkL0 hx hlL).trans
      ((core_mono_d hkL0 hl hx hdL).trans (core_mono_k hl hx hkL))

theorem chanCur_ge_corner {vd vg vs vb vdL vsH kL kH lL lH dL dH : ℝ}
    (hk : 0 ≤ Level1T.kT P T) (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta)
    (hvd : vdL ≤ vd) (hvs : vs ≤ vsH)
    (hkL0 : 0 ≤ kL)
    (hkL : kL ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hlL : lL ≤ P.lam) (hlH : P.lam ≤ lH)
    (hdL : dL ≤ ov P T vg vsH vb) (hdH : ov P T vg vdL vb ≤ dH) :
    cornerLo kL kH lL lH dL dH vdL vsH ≤ chanCur P T vd vg vs vb := by
  have h1 := chanCur_mono_vd hk hl he (vg := vg) (vs := vs) (vb := vb) hvd
  have h2 := chanCur_anti_vs hk hl he (vd := vdL) (vg := vg) (vb := vb) hvs
  refine le_trans ?_ (h2.trans h1)
  rw [chanCur_eq]
  unfold cornerLo
  have hkH0 : 0 ≤ kH := hk.trans hkH
  by_cases ho : vsH ≤ vdL
  · simp only [ho, ↓reduceIte]
    have hx : 0 ≤ vdL - vsH := by linarith
    exact (core_mono_lam hkL0 hx hlL).trans
      ((core_mono_d hkL0 hl hx hdL).trans (core_mono_k hl hx hkL))
  · simp only [ho, ↓reduceIte, neg_le_neg_iff]
    rw [not_le] at ho
    have hx : 0 ≤ vsH - vdL := by linarith
    exact (core_mono_k hl hx hkH).trans
      ((core_mono_d hkH0 hl hx hdH).trans (core_mono_lam hkH0 hx hlH))

end chan

/-! ## Polarity: `mosDrainCur` has the same monotonicity in `vd` and `vs` -/

theorem mosDrainCur_mono_vd {P : Level1T.Params} {T : ℝ} (hk : 0 ≤ Level1T.kT P T)
    (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta) (pol : NetCheck.Pol) {vg vs vb a b : ℝ} (hab : a ≤ b) :
    mosDrainCur P pol T a vg vs vb ≤ mosDrainCur P pol T b vg vs vb := by
  cases pol
  · simp only [mosDrainCur, sgn, one_mul]
    exact chanCur_mono_vd hk hl he hab
  · simp only [mosDrainCur, sgn, neg_one_mul, neg_le_neg_iff]
    exact chanCur_mono_vd hk hl he (neg_le_neg hab)

theorem mosDrainCur_anti_vs {P : Level1T.Params} {T : ℝ} (hk : 0 ≤ Level1T.kT P T)
    (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta) (pol : NetCheck.Pol) {vd vg vb a b : ℝ} (hab : a ≤ b) :
    mosDrainCur P pol T vd vg b vb ≤ mosDrainCur P pol T vd vg a vb := by
  cases pol
  · simp only [mosDrainCur, sgn, one_mul]
    exact chanCur_anti_vs hk hl he hab
  · simp only [mosDrainCur, sgn, neg_one_mul, neg_le_neg_iff]
    exact chanCur_anti_vs hk hl he (neg_le_neg hab)

/-! ## Corner enclosure per polarity (what the checker evaluates)

NMOS: `cornerHi`/`cornerLo` at the box as given. PMOS: `mosDrainCur = −chanCur` at negated
voltages, so its upper bound is `−cornerLo` and its lower bound `−cornerHi` on the NEGATED box
(`vdL ↦ −vdH`, `vsH ↦ −vsL`, …), with the overdrive bounds taken at negated gate and bulk. -/

section pol

variable {P : Level1T.Params} {T : ℝ}

theorem mosDrainCur_n_le_corner {vd vg vs vb vdH vsL kL kH lL lH dL dH : ℝ}
    (hk : 0 ≤ Level1T.kT P T) (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta)
    (hvd : vd ≤ vdH) (hvs : vsL ≤ vs) (hkL0 : 0 ≤ kL)
    (hkL : kL ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hlL : lL ≤ P.lam) (hlH : P.lam ≤ lH)
    (hdL : dL ≤ ov P T vg vdH vb) (hdH : ov P T vg vsL vb ≤ dH) :
    mosDrainCur P .n T vd vg vs vb ≤ cornerHi kL kH lL lH dL dH vdH vsL := by
  simp only [mosDrainCur, sgn, one_mul]
  exact chanCur_le_corner hk hl he hvd hvs hkL0 hkL hkH hlL hlH hdL hdH

theorem mosDrainCur_n_ge_corner {vd vg vs vb vdL vsH kL kH lL lH dL dH : ℝ}
    (hk : 0 ≤ Level1T.kT P T) (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta)
    (hvd : vdL ≤ vd) (hvs : vs ≤ vsH) (hkL0 : 0 ≤ kL)
    (hkL : kL ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hlL : lL ≤ P.lam) (hlH : P.lam ≤ lH)
    (hdL : dL ≤ ov P T vg vsH vb) (hdH : ov P T vg vdL vb ≤ dH) :
    cornerLo kL kH lL lH dL dH vdL vsH ≤ mosDrainCur P .n T vd vg vs vb := by
  simp only [mosDrainCur, sgn, one_mul]
  exact chanCur_ge_corner hk hl he hvd hvs hkL0 hkL hkH hlL hlH hdL hdH

/-- PMOS upper bound: `−cornerLo` on the negated box. -/
theorem mosDrainCur_p_le_corner {vd vg vs vb vdH vsL kL kH lL lH dL dH : ℝ}
    (hk : 0 ≤ Level1T.kT P T) (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta)
    (hvd : vd ≤ vdH) (hvs : vsL ≤ vs) (hkL0 : 0 ≤ kL)
    (hkL : kL ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hlL : lL ≤ P.lam) (hlH : P.lam ≤ lH)
    (hdL : dL ≤ ov P T (-vg) (-vsL) (-vb)) (hdH : ov P T (-vg) (-vdH) (-vb) ≤ dH) :
    mosDrainCur P .p T vd vg vs vb ≤ -cornerLo kL kH lL lH dL dH (-vdH) (-vsL) := by
  have h := chanCur_ge_corner (vd := -vd) (vg := -vg) (vs := -vs) (vb := -vb)
    hk hl he (neg_le_neg hvd) (neg_le_neg hvs) hkL0 hkL hkH hlL hlH hdL hdH
  simp only [mosDrainCur, sgn, neg_one_mul]
  linarith

/-- PMOS lower bound: `−cornerHi` on the negated box. -/
theorem mosDrainCur_p_ge_corner {vd vg vs vb vdL vsH kL kH lL lH dL dH : ℝ}
    (hk : 0 ≤ Level1T.kT P T) (hl : 0 ≤ P.lam) (he : 0 ≤ P.eta)
    (hvd : vdL ≤ vd) (hvs : vs ≤ vsH) (hkL0 : 0 ≤ kL)
    (hkL : kL ≤ Level1T.kT P T) (hkH : Level1T.kT P T ≤ kH)
    (hlL : lL ≤ P.lam) (hlH : P.lam ≤ lH)
    (hdL : dL ≤ ov P T (-vg) (-vdL) (-vb)) (hdH : ov P T (-vg) (-vsH) (-vb) ≤ dH) :
    -cornerHi kL kH lL lH dL dH (-vdL) (-vsH) ≤ mosDrainCur P .p T vd vg vs vb := by
  have h := chanCur_le_corner (vd := -vd) (vg := -vg) (vs := -vs) (vb := -vb)
    hk hl he (neg_le_neg hvd) (neg_le_neg hvs) hkL0 hkL hkH hlL hlH hdL hdH
  simp only [mosDrainCur, sgn, neg_one_mul]
  linarith

end pol

end Net.Mono
