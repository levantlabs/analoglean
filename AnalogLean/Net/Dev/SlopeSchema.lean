import Mathlib
import AnalogLean.Net.SlopeHull

/-!
# Terminal slopes of a piecewise square-law channel, generic over the law (states v2)

`SlopeHull.termSlope2_chan` proves the per-terminal slope intervals of `Level1T`'s channel, whose
oriented current `k/2·(1 + λ·x)·(pos a² − pos (a − x)²)` is differentiable everywhere. This file
proves the same kind of statement once for any oriented law `φ a x` (overdrive `a`, `x = vds ≥ 0`)
that is

* a triode piece `ΦT` on `x ≤ a` and a saturation piece `ΦS` on `a ≤ x`, equal on `x = a`
  (continuous, not necessarily differentiable there), with `φ a 0 = 0`;
* each piece differentiable along any differentiable path `(a(t), x(t))`, with the partials
  `gaT, gxT` and `gaS, gxS` (`Law.dT`, `Law.dS`);

inside the symmetric channel with overdrive `A vg v = vg − (1 + η)·v + C` (`η ≥ 0`; `C` holds the
threshold's constant part and the bulk term). Given intervals for the partials on each
orientation's `(a, x, a − x)` ranges (`GradOK`) and for `(1 + η)·gm` (`EtaOK`), the channel has the
hull intervals `ivD`, `ivG`, `ivS` (`termSlope2_schema`).

The proof splits each one-terminal step at the orientation swap (`split_at`) and, inside an
orientation, at the piece boundary `x = a`, which is affine in the terminal voltage
(`split_mono`, `split_anti`, by the intermediate value theorem); on each piece the mean value
theorem applies (`slope_of_deriv`).

A model of this family (vdsat = overdrive, `Level1T`'s threshold) needs only its two pieces,
their partials and the partials' ranges; `Level1Lin` is the first instance
(`AnalogLean/Net/Dev/Level1LinStates.lean`).
-/

namespace Net.SlopeSchema

open Net.SlopeHull

/-! ## Slope bounds of one-variable functions -/

/-- `f` rises from `u` to `v` by between `lo·(v − u)` and `hi·(v − u)`. -/
def SlopeB (f : ℝ → ℝ) (lo hi u v : ℝ) : Prop :=
  lo * (v - u) ≤ f v - f u ∧ f v - f u ≤ hi * (v - u)

theorem slopeB_trans {f : ℝ → ℝ} {lo hi u m v : ℝ} (h1 : SlopeB f lo hi u m)
    (h2 : SlopeB f lo hi m v) : SlopeB f lo hi u v := by
  unfold SlopeB at *
  have e1 : lo * (v - u) = lo * (m - u) + lo * (v - m) := by ring
  have e2 : hi * (v - u) = hi * (m - u) + hi * (v - m) := by ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem slopeB_congr {f g : ℝ → ℝ} {lo hi u v : ℝ} (hu : f u = g u) (hv : f v = g v)
    (h : SlopeB g lo hi u v) : SlopeB f lo hi u v := by
  unfold SlopeB at *
  rw [hu, hv]
  exact h

/-- Split at a point `m`: `f = F` right of `m`, `f = R` left of it. -/
theorem split_at {f F R : ℝ → ℝ} {a b m lo hi : ℝ} (hab : a ≤ b)
    (hF : ∀ t, m ≤ t → f t = F t) (hR : ∀ t, t ≤ m → f t = R t)
    (sF : ∀ u v, a ≤ u → u ≤ v → v ≤ b → m ≤ u → SlopeB F lo hi u v)
    (sR : ∀ u v, a ≤ u → u ≤ v → v ≤ b → v ≤ m → SlopeB R lo hi u v) :
    SlopeB f lo hi a b := by
  rcases le_total b m with hbm | hmb
  · exact slopeB_congr (hR a (hab.trans hbm)) (hR b hbm) (sR a b le_rfl hab le_rfl hbm)
  rcases le_total m a with hma | ham
  · exact slopeB_congr (hF a hma) (hF b (hma.trans hab)) (sF a b le_rfl hab le_rfl hma)
  exact slopeB_trans
    (slopeB_congr (hR a ham) (hR m le_rfl) (sR a m le_rfl ham hmb le_rfl))
    (slopeB_congr (hF m le_rfl) (hF b hmb) (sF m b ham hmb le_rfl le_rfl))

/-- Split where a continuous monotone `ℓ` changes sign: `f = F` where `ℓ ≥ 0`, `f = R` where
`ℓ ≤ 0`. -/
theorem split_mono {f F R ℓ : ℝ → ℝ} {a b lo hi : ℝ} (hab : a ≤ b) (hc : Continuous ℓ)
    (hm : Monotone ℓ) (hF : ∀ t, 0 ≤ ℓ t → f t = F t) (hR : ∀ t, ℓ t ≤ 0 → f t = R t)
    (sF : ∀ u v, a ≤ u → u ≤ v → v ≤ b → 0 ≤ ℓ u → SlopeB F lo hi u v)
    (sR : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ℓ v ≤ 0 → SlopeB R lo hi u v) :
    SlopeB f lo hi a b := by
  by_cases h0 : 0 ≤ ℓ a
  · exact slopeB_congr (hF a h0) (hF b (h0.trans (hm hab))) (sF a b le_rfl hab le_rfl h0)
  by_cases h1 : ℓ b ≤ 0
  · exact slopeB_congr (hR a ((hm hab).trans h1)) (hR b h1) (sR a b le_rfl hab le_rfl h1)
  push_neg at h0 h1
  obtain ⟨m, ⟨ham, hmb⟩, hlm⟩ :=
    intermediate_value_Icc hab hc.continuousOn ⟨h0.le, h1.le⟩
  exact slopeB_trans
    (slopeB_congr (hR a h0.le) (hR m hlm.le) (sR a m le_rfl ham hmb hlm.le))
    (slopeB_congr (hF m hlm.ge) (hF b h1.le) (sF m b ham hmb le_rfl hlm.ge))

/-- Split where a continuous antitone `ℓ` changes sign (`F` on the left now). -/
theorem split_anti {f F R ℓ : ℝ → ℝ} {a b lo hi : ℝ} (hab : a ≤ b) (hc : Continuous ℓ)
    (hm : Antitone ℓ) (hF : ∀ t, 0 ≤ ℓ t → f t = F t) (hR : ∀ t, ℓ t ≤ 0 → f t = R t)
    (sF : ∀ u v, a ≤ u → u ≤ v → v ≤ b → 0 ≤ ℓ v → SlopeB F lo hi u v)
    (sR : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ℓ u ≤ 0 → SlopeB R lo hi u v) :
    SlopeB f lo hi a b :=
  split_mono (ℓ := fun t => -ℓ t) (F := R) (R := F) hab hc.neg (fun _ _ h => neg_le_neg (hm h))
    (fun t h => hR t (by linarith)) (fun t h => hF t (by linarith))
    (fun u v h1 h2 h3 h4 => sR u v h1 h2 h3 (by linarith))
    (fun u v h1 h2 h3 h4 => sF u v h1 h2 h3 (by linarith))

/-! ## The law -/

/-- An oriented square-law-family current with a triode and a saturation piece (module
docstring). -/
structure Law where
  ΦT : ℝ → ℝ → ℝ
  ΦS : ℝ → ℝ → ℝ
  gaT : ℝ → ℝ → ℝ
  gxT : ℝ → ℝ → ℝ
  gaS : ℝ → ℝ → ℝ
  gxS : ℝ → ℝ → ℝ
  dT : ∀ (u x : ℝ → ℝ) (u1 x1 t : ℝ), HasDerivAt u u1 t → HasDerivAt x x1 t →
    HasDerivAt (fun s => ΦT (u s) (x s)) (gaT (u t) (x t) * u1 + gxT (u t) (x t) * x1) t
  dS : ∀ (u x : ℝ → ℝ) (u1 x1 t : ℝ), HasDerivAt u u1 t → HasDerivAt x x1 t →
    HasDerivAt (fun s => ΦS (u s) (x s)) (gaS (u t) (x t) * u1 + gxS (u t) (x t) * x1) t
  agree : ∀ a, ΦT a a = ΦS a a
  zeroT : ∀ a, 0 ≤ a → ΦT a 0 = 0
  zeroS : ∀ a, a ≤ 0 → ΦS a 0 = 0

namespace Law

variable (L : Law)

/-- The oriented current: triode piece where `x ≤ a`, saturation piece otherwise. -/
noncomputable def φ (a x : ℝ) : ℝ := if x ≤ a then L.ΦT a x else L.ΦS a x

theorem φ_T {a x : ℝ} (h : x ≤ a) : L.φ a x = L.ΦT a x := if_pos h

theorem φ_S {a x : ℝ} (h : a ≤ x) : L.φ a x = L.ΦS a x := by
  unfold φ
  by_cases hx : x ≤ a
  · rw [if_pos hx, le_antisymm hx h, L.agree]
  · rw [if_neg hx]

theorem φ_zero (a : ℝ) : L.φ a 0 = 0 := by
  rcases le_total 0 a with h | h
  · rw [L.φ_T h, L.zeroT a h]
  · rw [L.φ_S h, L.zeroS a h]

/-- The partials `(ga, gx)` of the piece that holds at `(a, x)` (both on `x = a`). -/
def IsGrad (a x ga gx : ℝ) : Prop :=
  (x ≤ a ∧ ga = L.gaT a x ∧ gx = L.gxT a x) ∨ (a ≤ x ∧ ga = L.gaS a x ∧ gx = L.gxS a x)

/-- The symmetric channel with overdrive `vg − (1 + η)·v + C` of the source `v`. -/
noncomputable def chan (η C vd vg vs : ℝ) : ℝ :=
  if vs ≤ vd then L.φ (vg - (1 + η) * vs + C) (vd - vs)
  else -L.φ (vg - (1 + η) * vd + C) (vs - vd)

end Law

/-! ## One orientation along a line -/

/-- The law along an affine path `(u t, x t)`, times a sign `σ`: its slope lies in `[lo, hi]` when
`σ·(ga·αu + gx·αx)` does at the partials of the piece that holds. -/
theorem law_slope (L : Law) (σ : ℝ) {u x : ℝ → ℝ} {u0 αu x0 αx : ℝ}
    (hu : ∀ t, u t = u0 + αu * t) (hx : ∀ t, x t = x0 + αx * t) {a b lo hi : ℝ} (hab : a ≤ b)
    (hG : ∀ t, a ≤ t → t ≤ b → ∀ ga gx, L.IsGrad (u t) (x t) ga gx →
      lo ≤ σ * (ga * αu + gx * αx) ∧ σ * (ga * αu + gx * αx) ≤ hi) :
    SlopeB (fun t => σ * L.φ (u t) (x t)) lo hi a b := by
  have hdu : ∀ t, HasDerivAt u αu t := fun t => by
    have e : u = fun s => u0 + αu * s := funext hu
    rw [e]
    exact ((hasDerivAt_id' t).const_mul αu).const_add u0 |>.congr_deriv (mul_one _)
  have hdx : ∀ t, HasDerivAt x αx t := fun t => by
    have e : x = fun s => x0 + αx * s := funext hx
    rw [e]
    exact ((hasDerivAt_id' t).const_mul αx).const_add x0 |>.congr_deriv (mul_one _)
  set ℓ : ℝ → ℝ := fun t => x t - u t with hℓ
  have hℓe : ∀ t, ℓ t = (x0 - u0) + (αx - αu) * t := fun t => by
    simp only [hℓ, hu, hx]; ring
  have hcont : Continuous ℓ := by
    have e : ℓ = fun t => (x0 - u0) + (αx - αu) * t := funext hℓe
    rw [e]; fun_prop
  -- the pieces and their slopes
  set F : ℝ → ℝ := fun t => σ * L.ΦS (u t) (x t) with hFdef
  set R : ℝ → ℝ := fun t => σ * L.ΦT (u t) (x t) with hRdef
  have hF : ∀ t, 0 ≤ ℓ t → σ * L.φ (u t) (x t) = F t := fun t h => by
    simp only [hFdef]; rw [L.φ_S (by simp only [hℓ] at h; linarith)]
  have hR : ∀ t, ℓ t ≤ 0 → σ * L.φ (u t) (x t) = R t := fun t h => by
    simp only [hRdef]; rw [L.φ_T (by simp only [hℓ] at h; linarith)]
  have dF : ∀ t, HasDerivAt F (σ * (L.gaS (u t) (x t) * αu + L.gxS (u t) (x t) * αx)) t :=
    fun t => (L.dS u x αu αx t (hdu t) (hdx t)).const_mul σ
  have dR : ∀ t, HasDerivAt R (σ * (L.gaT (u t) (x t) * αu + L.gxT (u t) (x t) * αx)) t :=
    fun t => (L.dT u x αu αx t (hdu t) (hdx t)).const_mul σ
  -- a piece's slope on a sub-interval where its region holds throughout
  have pF : ∀ p q, a ≤ p → p ≤ q → q ≤ b → (∀ t, p ≤ t → t ≤ q → 0 ≤ ℓ t) →
      SlopeB F lo hi p q := fun p q h1 h2 h3 hreg =>
    slope_of_deriv h2 dF fun t t1 t2 =>
      hG t (h1.trans t1) (t2.trans h3) _ _
        (Or.inr ⟨by have := hreg t t1 t2; simp only [hℓ] at this; linarith, rfl, rfl⟩)
  have pR : ∀ p q, a ≤ p → p ≤ q → q ≤ b → (∀ t, p ≤ t → t ≤ q → ℓ t ≤ 0) →
      SlopeB R lo hi p q := fun p q h1 h2 h3 hreg =>
    slope_of_deriv h2 dR fun t t1 t2 =>
      hG t (h1.trans t1) (t2.trans h3) _ _
        (Or.inl ⟨by have := hreg t t1 t2; simp only [hℓ] at this; linarith, rfl, rfl⟩)
  rcases le_total 0 (αx - αu) with hα | hα
  · have hmono : Monotone ℓ := fun s t hst => by
      rw [hℓe, hℓe]; nlinarith
    exact split_mono hab hcont hmono hF hR
      (fun p q h1 h2 h3 h4 => pF p q h1 h2 h3 fun t t1 _ => h4.trans (hmono t1))
      (fun p q h1 h2 h3 h4 => pR p q h1 h2 h3 fun t _ t2 => (hmono t2).trans h4)
  · have hanti : Antitone ℓ := fun s t hst => by
      rw [hℓe, hℓe]; nlinarith
    exact split_anti hab hcont hanti hF hR
      (fun p q h1 h2 h3 h4 => pF p q h1 h2 h3 fun t _ t2 => h4.trans (hanti t2))
      (fun p q h1 h2 h3 h4 => pR p q h1 h2 h3 fun t t1 _ => (hanti t1).trans h4)

/-! ## The box and the partials' ranges -/

/-- `(a, x)` in an orientation's ranges: `a`, `c = a − x`, `x`. -/
def InR (aL aH cL cH xL xH a x : ℝ) : Prop :=
  aL ≤ a ∧ a ≤ aH ∧ cL ≤ a - x ∧ a - x ≤ cH ∧ xL ≤ x ∧ x ≤ xH

/-- The partials of the piece that holds lie in `GM × GD` on the ranges. -/
def GradOK (L : Law) (aL aH cL cH xL xH : ℝ) (GM GD : ℝ × ℝ) : Prop :=
  ∀ a x, InR aL aH cL cH xL xH a x → 0 ≤ x → ∀ ga gx, L.IsGrad a x ga gx →
    (GM.1 ≤ ga ∧ ga ≤ GM.2) ∧ (GD.1 ≤ gx ∧ gx ≤ GD.2)

/-- `(1 + η)·gm` lies in `EG` for every `gm ∈ GM`. -/
def EtaOK (η : ℝ) (GM EG : ℝ × ℝ) : Prop :=
  ∀ g, GM.1 ≤ g → g ≤ GM.2 → EG.1 ≤ (1 + η) * g ∧ (1 + η) * g ≤ EG.2

/-- The ranges of both orientations bound the box's overdrives (`A vg v = vg − (1 + η)·v + C`;
forward source `s`, reverse source `d`). -/
structure BoxOK (η C dL dH gL gH sL sH aL aH cL cH aL' aH' cL' cH' : ℝ) : Prop where
  eta0 : 0 ≤ η
  aH : gH - (1 + η) * sL + C ≤ aH
  aL : aL ≤ gL - (1 + η) * sH + C
  cH : gH - (1 + η) * sL + C - (dL - sL) ≤ cH
  cL : cL ≤ gL - (1 + η) * sH + C - (dH - sH)
  aH' : gH - (1 + η) * dL + C ≤ aH'
  aL' : aL' ≤ gL - (1 + η) * dH + C
  cH' : gH - (1 + η) * dL + C - (sL - dL) ≤ cH'
  cL' : cL' ≤ gL - (1 + η) * dH + C - (sH - dH)

/-- A forward point of the box lies in the forward ranges. -/
theorem inR_fwd {η C dL dH gL gH sL sH aL aH cL cH aL' aH' cL' cH' : ℝ}
    (hB : BoxOK η C dL dH gL gH sL sH aL aH cL cH aL' aH' cL' cH') {vd vg vs : ℝ}
    (hd : dL ≤ vd ∧ vd ≤ dH) (hg : gL ≤ vg ∧ vg ≤ gH) (hs : sL ≤ vs ∧ vs ≤ sH) (h : vs ≤ vd) :
    InR aL aH cL cH (max 0 (dL - sH)) (dH - sL) (vg - (1 + η) * vs + C) (vd - vs) := by
  have he := hB.eta0
  have m1 : (1 + η) * sL ≤ (1 + η) * vs := mul_le_mul_of_nonneg_left hs.1 (by linarith)
  have m2 : (1 + η) * vs ≤ (1 + η) * sH := mul_le_mul_of_nonneg_left hs.2 (by linarith)
  have m3 : η * sL ≤ η * vs := mul_le_mul_of_nonneg_left hs.1 he
  have m4 : η * vs ≤ η * sH := mul_le_mul_of_nonneg_left hs.2 he
  refine ⟨by linarith [hB.aL], by linarith [hB.aH], ?_, ?_, max_le (by linarith) (by linarith),
    by linarith⟩
  · have := hB.cL; nlinarith
  · have := hB.cH; nlinarith

/-- A reverse point of the box lies in the reverse ranges (overdrive with source `vd`). -/
theorem inR_rev {η C dL dH gL gH sL sH aL aH cL cH aL' aH' cL' cH' : ℝ}
    (hB : BoxOK η C dL dH gL gH sL sH aL aH cL cH aL' aH' cL' cH') {vd vg vs : ℝ}
    (hd : dL ≤ vd ∧ vd ≤ dH) (hg : gL ≤ vg ∧ vg ≤ gH) (hs : sL ≤ vs ∧ vs ≤ sH) (h : vd ≤ vs) :
    InR aL' aH' cL' cH' (max 0 (sL - dH)) (sH - dL) (vg - (1 + η) * vd + C) (vs - vd) := by
  have he := hB.eta0
  have m1 : (1 + η) * dL ≤ (1 + η) * vd := mul_le_mul_of_nonneg_left hd.1 (by linarith)
  have m2 : (1 + η) * vd ≤ (1 + η) * dH := mul_le_mul_of_nonneg_left hd.2 (by linarith)
  have m3 : η * dL ≤ η * vd := mul_le_mul_of_nonneg_left hd.1 he
  have m4 : η * vd ≤ η * dH := mul_le_mul_of_nonneg_left hd.2 he
  refine ⟨by linarith [hB.aL'], by linarith [hB.aH'], ?_, ?_, max_le (by linarith) (by linarith),
    by linarith⟩
  · have := hB.cL'; nlinarith
  · have := hB.cH'; nlinarith

section Ivs

variable (dL dH sL sH : ℝ) (GMf GDf EGf GMr GDr EGr : ℝ × ℝ)

/-- Drain interval: hull of forward `gds` and reverse `gds' + (1 + η)·gm'`. -/
noncomputable def ivD : ℝ × ℝ :=
  hull (sL ≤ dH) (dL ≤ sH) GDf (GDr.1 + EGr.1, GDr.2 + EGr.2)

/-- Gate interval: hull of forward `gm` and reverse `−gm'`. -/
noncomputable def ivG : ℝ × ℝ :=
  hull (sL ≤ dH) (dL ≤ sH) GMf (-GMr.2, -GMr.1)

/-- Source interval: hull of forward `−gds − (1 + η)·gm` and reverse `−gds'`. -/
noncomputable def ivS : ℝ × ℝ :=
  hull (sL ≤ dH) (dL ≤ sH) (-GDf.2 - EGf.2, -GDf.1 - EGf.1) (-GDr.2, -GDr.1)

end Ivs

/-! ## The channel's terminal slopes -/

/-- **The schema.** Under `BoxOK`, the partials' ranges of both orientations (`GradOK`) and the
`(1 + η)·gm` ranges (`EtaOK`), the channel of the law has the hull slope intervals on the box. -/
theorem termSlope2_schema (L : Law) {η C dL dH gL gH sL sH aL aH cL cH aL' aH' cL' cH' : ℝ}
    {GMf GDf EGf GMr GDr EGr : ℝ × ℝ}
    (hB : BoxOK η C dL dH gL gH sL sH aL aH cL cH aL' aH' cL' cH')
    (hGf : GradOK L aL aH cL cH (max 0 (dL - sH)) (dH - sL) GMf GDf)
    (hGr : GradOK L aL' aH' cL' cH' (max 0 (sL - dH)) (sH - dL) GMr GDr)
    (hEf : EtaOK η GMf EGf) (hEr : EtaOK η GMr EGr) :
    TermSlope2 (fun vd vg vs => L.chan η C vd vg vs) dL dH gL gH sL sH
      (ivD dL dH sL sH GDf GDr EGr) (ivG dL dH sL sH GMf GMr)
      (ivS dL dH sL sH GDf EGf GDr) := by
  -- the partials at a forward / reverse point of the box
  have gF : ∀ vd vg vs, dL ≤ vd → vd ≤ dH → gL ≤ vg → vg ≤ gH → sL ≤ vs → vs ≤ sH → vs ≤ vd →
      ∀ ga gx, L.IsGrad (vg - (1 + η) * vs + C) (vd - vs) ga gx →
        (GMf.1 ≤ ga ∧ ga ≤ GMf.2) ∧ (GDf.1 ≤ gx ∧ gx ≤ GDf.2) :=
    fun vd vg vs h1 h2 h3 h4 h5 h6 h ga gx hg =>
      hGf _ _ (inR_fwd hB ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ h) (by linarith) ga gx hg
  have gR : ∀ vd vg vs, dL ≤ vd → vd ≤ dH → gL ≤ vg → vg ≤ gH → sL ≤ vs → vs ≤ sH → vd ≤ vs →
      ∀ ga gx, L.IsGrad (vg - (1 + η) * vd + C) (vs - vd) ga gx →
        (GMr.1 ≤ ga ∧ ga ≤ GMr.2) ∧ (GDr.1 ≤ gx ∧ gx ≤ GDr.2) :=
    fun vd vg vs h1 h2 h3 h4 h5 h6 h ga gx hg =>
      hGr _ _ (inR_rev hB ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ h) (by linarith) ga gx hg
  refine ⟨fun vg vs a b hg1 hg2 hs1 hs2 ha hab hb => ?_,
    fun vd vs a b hd1 hd2 hs1 hs2 ha hab hb => ?_,
    fun vd vg a b hd1 hd2 hg1 hg2 ha hab hb => ?_⟩
  · -- drain: forward right of `vs`, reverse left of it
    refine split_at (f := fun t => L.chan η C t vg vs) (m := vs)
      (F := fun t => 1 * L.φ ((fun _ => vg - (1 + η) * vs + C) t) ((fun t => t - vs) t))
      (R := fun t => -1 * L.φ ((fun t => vg - (1 + η) * t + C) t) ((fun t => vs - t) t))
      hab (fun t ht => ?_) (fun t ht => ?_) (fun p q h1 h2 h3 h4 => ?_)
      (fun p q h1 h2 h3 h4 => ?_)
    · simp only [Law.chan, if_pos ht, one_mul]
    · rcases ht.lt_or_eq with ht | ht
      · simp only [Law.chan, if_neg (not_le.2 ht), neg_one_mul]
      · subst ht; simp [Law.chan, Law.φ_zero]
    · refine law_slope L 1 (u := fun _ => vg - (1 + η) * vs + C) (x := fun t => t - vs) (u0 := vg - (1 + η) * vs + C) (αu := 0) (x0 := -vs) (αx := 1)
        (fun t => by ring) (fun t => by ring) h2 fun t t1 t2 ga gx hg => ?_
      obtain ⟨-, hgx⟩ := gF t vg vs (ha.trans (h1.trans t1)) ((t2.trans h3).trans hb) hg1 hg2
        hs1 hs2 (h4.trans t1) ga gx hg
      have := hull_F (pf := sL ≤ dH) (pr := dL ≤ sH) (F := GDf)
        (R := (GDr.1 + EGr.1, GDr.2 + EGr.2)) (v := gx) (by linarith) hgx
      simp only [ivD]
      constructor <;> linarith [this.1, this.2]
    · refine law_slope L (-1) (u := fun t => vg - (1 + η) * t + C) (x := fun t => vs - t) (u0 := vg + C) (αu := -(1 + η)) (x0 := vs) (αx := -1)
        (fun t => by ring) (fun t => by ring) h2 fun t t1 t2 ga gx hg => ?_
      obtain ⟨hga, hgx⟩ := gR t vg vs (ha.trans (h1.trans t1)) ((t2.trans h3).trans hb) hg1 hg2
        hs1 hs2 (t2.trans h4) ga gx hg
      have he := hEr ga hga.1 hga.2
      have := hull_R (pf := sL ≤ dH) (pr := dL ≤ sH) (F := GDf)
        (R := (GDr.1 + EGr.1, GDr.2 + EGr.2)) (v := gx + (1 + η) * ga) (by linarith)
        ⟨by simp only; linarith [hgx.1, he.1], by simp only; linarith [hgx.2, he.2]⟩
      simp only [ivD]
      constructor <;> nlinarith [this.1, this.2]
  · -- gate: one orientation for the whole step
    rcases le_total vs vd with hsd | hds
    · have e : ∀ t, L.chan η C vd t vs = 1 * L.φ (t - (1 + η) * vs + C) (vd - vs) :=
        fun t => by simp only [Law.chan, if_pos hsd, one_mul]
      show SlopeB (fun t => L.chan η C vd t vs) _ _ a b
      refine slopeB_congr (e a) (e b) (law_slope L 1 (u := fun t => t - (1 + η) * vs + C)
        (x := fun _ => vd - vs) (u0 := -(1 + η) * vs + C) (αu := 1)
        (x0 := vd - vs) (αx := 0) (fun t => by ring)
        (fun t => by ring) hab fun t t1 t2 ga gx hg => ?_)
      obtain ⟨hga, -⟩ := gF vd t vs hd1 hd2 (ha.trans t1) (t2.trans hb)
        hs1 hs2 hsd ga gx hg
      have := hull_F (pf := sL ≤ dH) (pr := dL ≤ sH) (F := GMf) (R := (-GMr.2, -GMr.1))
        (v := ga) (by linarith) hga
      simp only [ivG]
      constructor <;> linarith [this.1, this.2]
    · have e : ∀ t, L.chan η C vd t vs = -1 * L.φ (t - (1 + η) * vd + C) (vs - vd) := by
        intro t
        rcases hds.lt_or_eq with h | h
        · simp only [Law.chan, if_neg (not_le.2 h), neg_one_mul]
        · subst h; simp [Law.chan, Law.φ_zero]
      show SlopeB (fun t => L.chan η C vd t vs) _ _ a b
      refine slopeB_congr (e a) (e b) (law_slope L (-1) (u := fun t => t - (1 + η) * vd + C)
        (x := fun _ => vs - vd) (u0 := -(1 + η) * vd + C) (αu := 1)
        (x0 := vs - vd) (αx := 0) (fun t => by ring)
        (fun t => by ring) hab fun t t1 t2 ga gx hg => ?_)
      obtain ⟨hga, -⟩ := gR vd t vs hd1 hd2 (ha.trans t1) (t2.trans hb)
        hs1 hs2 hds ga gx hg
      have := hull_R (pf := sL ≤ dH) (pr := dL ≤ sH) (F := GMf) (R := (-GMr.2, -GMr.1))
        (v := -ga) (by linarith) ⟨by simp only; linarith [hga.2], by simp only; linarith [hga.1]⟩
      simp only [ivG]
      constructor <;> linarith [this.1, this.2]
  · -- source: forward left of `vd`, reverse right of it
    refine split_at (f := fun t => L.chan η C vd vg t) (m := vd)
      (F := fun t => -1 * L.φ ((fun _ => vg - (1 + η) * vd + C) t) ((fun t => t - vd) t))
      (R := fun t => 1 * L.φ ((fun t => vg - (1 + η) * t + C) t) ((fun t => vd - t) t))
      hab (fun t ht => ?_) (fun t ht => ?_) (fun p q h1 h2 h3 h4 => ?_)
      (fun p q h1 h2 h3 h4 => ?_)
    · rcases ht.lt_or_eq with ht | ht
      · simp only [Law.chan, if_neg (not_le.2 ht), neg_one_mul]
      · subst ht; simp [Law.chan, Law.φ_zero]
    · simp only [Law.chan, if_pos ht, one_mul]
    · refine law_slope L (-1) (u := fun _ => vg - (1 + η) * vd + C) (x := fun t => t - vd) (u0 := vg - (1 + η) * vd + C) (αu := 0) (x0 := -vd) (αx := 1)
        (fun t => by ring) (fun t => by ring) h2 fun t t1 t2 ga gx hg => ?_
      obtain ⟨-, hgx⟩ := gR vd vg t hd1 hd2 hg1 hg2 (ha.trans (h1.trans t1))
        ((t2.trans h3).trans hb) (h4.trans t1) ga gx hg
      have := hull_R (pf := sL ≤ dH) (pr := dL ≤ sH) (F := (-GDf.2 - EGf.2, -GDf.1 - EGf.1))
        (R := (-GDr.2, -GDr.1)) (v := -gx) (by linarith)
        ⟨by simp only; linarith [hgx.2], by simp only; linarith [hgx.1]⟩
      simp only [ivS]
      constructor <;> linarith [this.1, this.2]
    · refine law_slope L 1 (u := fun t => vg - (1 + η) * t + C) (x := fun t => vd - t) (u0 := vg + C) (αu := -(1 + η)) (x0 := vd) (αx := -1)
        (fun t => by ring) (fun t => by ring) h2 fun t t1 t2 ga gx hg => ?_
      obtain ⟨hga, hgx⟩ := gF vd vg t hd1 hd2 hg1 hg2 (ha.trans (h1.trans t1))
        ((t2.trans h3).trans hb) (t2.trans h4) ga gx hg
      have he := hEf ga hga.1 hga.2
      have := hull_F (pf := sL ≤ dH) (pr := dL ≤ sH) (F := (-GDf.2 - EGf.2, -GDf.1 - EGf.1))
        (R := (-GDr.2, -GDr.1)) (v := -gx - (1 + η) * ga) (by linarith)
        ⟨by simp only; linarith [hgx.2, he.2], by simp only; linarith [hgx.1, he.1]⟩
      simp only [ivS]
      constructor <;> nlinarith [this.1, this.2]

end Net.SlopeSchema
