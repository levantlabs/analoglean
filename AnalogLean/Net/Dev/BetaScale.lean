import AnalogLean.Net.Dev.SemanticsX
import AnalogLean.Net.Dev.Models.Level1Lin
import AnalogLean.Net.Dev.Models.Level1BD
import NetCheck.Circuit

/-!
# What a gain-factor offset means (spec §16.3)

`Net.Params.muScale` multiplies a polarity's process slot 0 (µCox) by `1 + β`. That is a gain
factor offset `δβ/β = β` only for a device model whose current scales with slot 0 and whose
`vdsat` does not read it: `Net.DevModel.Slot0Gain`. Proven here for `Net.level1tModel`,
`Net.Dev.Level1Lin.model` and `Net.Dev.Level1BD.model`; a model without this lemma has no
gain-factor reading of `betaOff`, and the generator and the audit refuse `betaOff` for it.

`betaOffVal_bound`: a netlist passing `betaOffOk N R` has `|β| ≤ 1/2` for every entry at every
point of the ranges (so `1 + β ≥ 1/2 > 0`), and with `Slot0Gain` the device's current at its
point is `(1 + β)` times its current at the vt0-shifted point (`cur_muScale`).
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- The gain-factor duty of a device model: scaling process slot 0 by `c > 0` scales the current
by `c` and leaves `vdsat` unchanged. -/
def DevModel.Slot0Gain (Md : DevModel) : Prop :=
  ∀ (s : ℕ → ℝ) (tc : List ℝ) (wl l : ℚ) (T0 c : ℝ), 0 < c →
    (∀ T vd vg vs vb, Md.cur (Md.bind (Function.update s 0 (c * s 0)) tc wl l T0) T vd vg vs vb =
      c * Md.cur (Md.bind s tc wl l T0) T vd vg vs vb) ∧
    ∀ T b, Md.vdsat (Md.bind (Function.update s 0 (c * s 0)) tc wl l T0) T b =
      Md.vdsat (Md.bind s tc wl l T0) T b

theorem level1t_bind_update (s : ℕ → ℝ) (tc : List ℝ) (wl l : ℚ) (T0 c : ℝ) :
    level1tModel.bind (Function.update s 0 (c * s 0)) tc wl l T0 =
      { level1tModel.bind s tc wl l T0 with k0 := c * (level1tModel.bind s tc wl l T0).k0 } := by
  simp only [level1tModel, Function.update_self]
  rw [Function.update_of_ne (by norm_num : (1 : ℕ) ≠ 0),
    Function.update_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  congr 1; ring

theorem chanCur_k0 (P : Level1T.Params) (c T vd vg vs vb : ℝ) :
    chanCur { P with k0 := c * P.k0 } T vd vg vs vb = c * chanCur P T vd vg vs vb := by
  have hvt : ∀ T x, Level1T.vt { P with k0 := c * P.k0 } T x = Level1T.vt P T x := fun _ _ => rfl
  have hk : ∀ T, Level1T.kT { P with k0 := c * P.k0 } T = c * Level1T.kT P T := fun T => by
    simp only [Level1T.kT]; ring
  have hl : ({ P with k0 := c * P.k0 } : Level1T.Params).lam = P.lam := rfl
  simp only [chanCur, Level1T.device, Level1T.satId, hvt, hk, hl]
  split_ifs <;> ring
theorem level1lin_cur_k0 (P : Dev.Level1Lin.Params) (c T vd vg vs vb : ℝ) :
    Dev.Level1Lin.cur ⟨{ P.base with k0 := c * P.base.k0 }, P.slope⟩ T vd vg vs vb = c * Dev.Level1Lin.cur P T vd vg vs vb := by
  have hvt : ∀ T x, Level1T.vt { P.base with k0 := c * P.base.k0 } T x = Level1T.vt P.base T x := fun _ _ => rfl
  have hk : ∀ T, Dev.Level1Lin.kT ⟨{ P.base with k0 := c * P.base.k0 }, P.slope⟩ T = c * Dev.Level1Lin.kT P T := fun T => by
    simp only [Dev.Level1Lin.kT]; ring
  have hl : ({ P.base with k0 := c * P.base.k0 } : Level1T.Params).lam = P.base.lam := rfl
  simp only [Dev.Level1Lin.cur, Dev.Level1Lin.id, hvt, hk, hl]
  split_ifs <;> ring
theorem level1bd_cur_k0 (P : Dev.Level1BD.Params) (c T vd vg vs vb : ℝ) :
    Dev.Level1BD.cur ⟨{ P.base with k0 := c * P.base.k0 }, P.m, P.sigma⟩ T vd vg vs vb = c * Dev.Level1BD.cur P T vd vg vs vb := by
  have hov : ∀ T b, Dev.Level1BD.ov ⟨{ P.base with k0 := c * P.base.k0 }, P.m, P.sigma⟩ T b = Dev.Level1BD.ov P T b := fun _ _ => rfl
  have hvd : ∀ T b, Dev.Level1BD.vdsat ⟨{ P.base with k0 := c * P.base.k0 }, P.m, P.sigma⟩ T b = Dev.Level1BD.vdsat P T b := fun _ _ => rfl
  have hr : Dev.Level1BD.recipM ⟨{ P.base with k0 := c * P.base.k0 }, P.m, P.sigma⟩ = Dev.Level1BD.recipM P := rfl
  have hk : ∀ T, Level1T.kT { P.base with k0 := c * P.base.k0 } T = c * Level1T.kT P.base T := fun T => by
    simp only [Level1T.kT]; ring
  have hl : ({ P.base with k0 := c * P.base.k0 } : Level1T.Params).lam = P.base.lam := rfl
  simp only [Dev.Level1BD.cur, Dev.Level1BD.id, Dev.Level1BD.triId, Dev.Level1BD.satId, hov, hvd, hr, hk, hl]
  split_ifs <;> ring

theorem level1tModel_slot0Gain : level1tModel.Slot0Gain := by
  intro s tc wl l T0 c _
  refine ⟨fun T vd vg vs vb => ?_, fun T b => ?_⟩
  · rw [level1t_bind_update]; exact chanCur_k0 _ c T vd vg vs vb
  · rw [level1t_bind_update]; rfl

theorem level1lin_slot0Gain : Dev.Level1Lin.model.Slot0Gain := by
  intro s tc wl l T0 c _
  have hb : Dev.Level1Lin.model.bind (Function.update s 0 (c * s 0)) tc wl l T0 =
      ⟨{ level1tModel.bind s tc wl l T0 with k0 := c * (level1tModel.bind s tc wl l T0).k0 },
        tc.getD 2 0⟩ := by
    show (⟨level1tModel.bind _ tc wl l T0, tc.getD 2 0⟩ : Dev.Level1Lin.Params) = _
    rw [level1t_bind_update]
  refine ⟨fun T vd vg vs vb => ?_, fun T b => ?_⟩
  · rw [hb]
    exact level1lin_cur_k0 ⟨level1tModel.bind s tc wl l T0, tc.getD 2 0⟩ c T vd vg vs vb
  · rw [hb]; rfl

theorem level1bd_slot0Gain : Dev.Level1BD.model.Slot0Gain := by
  intro s tc wl l T0 c _
  have hb : Dev.Level1BD.model.bind (Function.update s 0 (c * s 0)) tc wl l T0 =
      ⟨{ level1tModel.bind s tc wl l T0 with k0 := c * (level1tModel.bind s tc wl l T0).k0 },
        tc.getD 2 0, tc.getD 3 0⟩ := by
    show (⟨level1tModel.bind _ tc wl l T0, tc.getD 2 0, tc.getD 3 0⟩ : Dev.Level1BD.Params) = _
    rw [level1t_bind_update]
  refine ⟨fun T vd vg vs vb => ?_, fun T b => ?_⟩
  · rw [hb]
    exact level1bd_cur_k0 ⟨level1tModel.bind s tc wl l T0, tc.getD 2 0, tc.getD 3 0⟩ c T vd vg
      vs vb
  · rw [hb]; rfl

/-! ## The scaled device at a point -/

theorem procSlots_muScale (p : Params nx) (pol : Pol) (δ : ℝ) :
    procSlots (p.muScale pol δ) pol =
      Function.update (procSlots p pol) 0 ((1 + δ) * procSlots p pol 0) := by
  funext k
  rcases k with _ | _ | _ | k <;> cases pol <;>
    simp [procSlots, Params.muScale, Params.proc, Function.update, mul_comm]

theorem srcVal_muScale' (p : Params nx) (pol : Pol) (δ : ℝ) (s : SrcVal nx) :
    srcVal (p.muScale pol δ) s = srcVal p s := by
  cases s <;> cases pol <;> rfl

theorem techVals_muScale (nq : ℕ) (N : Netlist n r nx) (p : Params nx) (pol : Pol) (δ : ℝ) :
    techVals nq N (p.muScale pol δ) pol = techVals nq N p pol := by
  have h : srcVal (p.muScale pol δ) = srcVal p := funext (srcVal_muScale' p pol δ)
  simp [techVals, h]

/-- Under `Slot0Gain`, a device at `p.muScale pol β` with `1 + β > 0` carries `1 + β` times the
current of the device at `p`, and has the same `vdsat`. -/
theorem cur_muScale {Md : DevModel} (h : Md.Slot0Gain) (N : Netlist n r nx) (p : Params nx)
    (pol : Pol) (wl l : ℚ) {β : ℝ} (hβ : 0 < 1 + β) :
    (∀ T vd vg vs vb, Md.cur (devP Md N (p.muScale pol β) pol wl l) T vd vg vs vb =
      (1 + β) * Md.cur (devP Md N p pol wl l) T vd vg vs vb) ∧
    ∀ T b, Md.vdsat (devP Md N (p.muScale pol β) pol wl l) T b =
      Md.vdsat (devP Md N p pol wl l) T b := by
  simp only [devP, procSlots_muScale, techVals_muScale]
  exact h _ _ _ _ _ _ hβ

/-! ## The checker's bound on the gain-factor offsets -/

theorem mul_mem_corners {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  -- `x·y` lies between `a·y` and `b·y`, each between its two corners
  have hxy : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 h),
        (mul_le_mul_of_nonneg_right hx.2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 h),
        (mul_le_mul_of_nonpos_right hx.1 h).trans (le_max_left _ _)⟩
  have hc : ∀ u : ℝ, min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
    intro u
    rcases le_total 0 u with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans (le_max_left _ _)⟩
  obtain ⟨ha1, ha2⟩ := hc a
  obtain ⟨hb1, hb2⟩ := hc b
  constructor
  · refine le_trans ?_ hxy.1
    exact le_min ((min_le_left _ _).trans ha1) ((min_le_right _ _).trans hb1)
  · refine hxy.2.trans ?_
    exact max_le (ha2.trans (le_max_left _ _)) (hb2.trans (le_max_right _ _))

/-- The checker's interval of a parameter expression encloses its value at every point of the
ranges. -/
theorem pexprIv_sound {R : Ranges nx} {p : Params nx} (hp : p.In R) :
    ∀ o : PExpr nx, (((pexprIv R o).1 : ℚ) : ℝ) ≤ o.eval p ∧ o.eval p ≤ (((pexprIv R o).2 : ℚ) : ℝ)
  | .const c => by simp [pexprIv, PExpr.eval]
  | .ext k => by
    have h := hp.2.2.2.2.2.2.2 k
    have e : extRange R k = R.ext.getD k.val ⟨0, 0⟩ := by
      simp [extRange, List.getD_eq_getElem?_getD]
      split <;> simp_all
    simp only [pexprIv, PExpr.eval]
    rw [← e]; exact h
  | .add a b => by
    obtain ⟨a1, a2⟩ := pexprIv_sound hp a
    obtain ⟨b1, b2⟩ := pexprIv_sound hp b
    simp only [pexprIv, PExpr.eval, Rat.cast_add]
    constructor <;> linarith
  | .sub a b => by
    obtain ⟨a1, a2⟩ := pexprIv_sound hp a
    obtain ⟨b1, b2⟩ := pexprIv_sound hp b
    simp only [pexprIv, PExpr.eval, Rat.cast_sub]
    constructor <;> linarith
  | .mul a b => by
    have h := mul_mem_corners (pexprIv_sound hp a) (pexprIv_sound hp b)
    simp only [pexprIv, PExpr.eval]
    push_cast
    exact h

/-- **The checker's bound**: a netlist passing `betaOffOk N R` has `|β| ≤ 1/2` for every
element's gain-factor offset at every point of the ranges. -/
theorem betaOffVal_bound {N : Netlist n r nx} {R : Ranges nx} (h : betaOffOk N R = true)
    {p : Params nx} (hp : p.In R) (j : ℕ) : |betaOffVal N p j| ≤ 1 / 2 := by
  simp only [betaOffOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  unfold betaOffVal
  by_cases hj : j < N.betaOff.length
  · rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨h1, h2⟩ := h.2 _ (List.getElem_mem hj)
    obtain ⟨e1, e2⟩ := pexprIv_sound hp N.betaOff[j]
    have c1 : ((-(1 / 2 : ℚ) : ℚ) : ℝ) ≤ (((pexprIv R N.betaOff[j]).1 : ℚ) : ℝ) := by
      exact_mod_cast h1
    have c2 : (((pexprIv R N.betaOff[j]).2 : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at c1 c2
    rw [abs_le]; constructor <;> linarith
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    simp [PExpr.eval]

end Net
