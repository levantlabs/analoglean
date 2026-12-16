import AnalogLean.Net.Dev.LocalFit
import AnalogLean.Net.Sound.Device
import AnalogLean.Net.Sound.Unary
import NetCheck.Dev.Fit

/-!
# The fit check's device forms are sound (spec §18.3)

Per MOS, over any pass arithmetic with an enclosure predicate `G` (`ArOK`) and a sound `widen`
(`WidenOK`): the window coordinates `coords` enclose the card's centred NMOS-normalised bias
(`coords_ok`); where the device function is within `epsI` of the fitted polynomial, `curF`
encloses it (`curF_ok`); where its partials are within their bands of the polynomial's, `derF`
encloses `(gm, gds, gsb)` with `gsb = −∂/∂vbs` (`derF_ok`). The polynomial's partials in closed
form: `poly_fderiv`.
-/

namespace NetSound.Fit

open NetCheck Net NetCheck.Dev.Fit

variable {n r nx : ℕ}

/-! ## Fixed-point values of the fit table -/

theorem fx_cast {q : ℚ} (h : exactD q = true) : ofFx (fx q) = (q : ℝ) := by
  simp only [exactD, beq_iff_eq] at h
  have hd : ((q.den : ℤ)) ∣ q.num * NetCheck.D := Int.dvd_of_emod_eq_zero h
  obtain ⟨k, hk⟩ := hd
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hfx : fx q = k := by
    simp only [fx, hk]
    exact Int.mul_ediv_cancel_left k (by exact_mod_cast q.den_pos.ne')
  rw [hfx, ofFx, Rat.cast_def]
  have hk' : ((q.num : ℤ) : ℝ) * 10 ^ 12 = (q.den : ℝ) * k := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hk
    push_cast [D_cast] at this
    simpa using this
  field_simp
  linarith [hk']

/-- The twenty values of an admissible window are exact; its bands are nonnegative. -/
theorem winOk_spec {w : FitData} (h : winOk w = true) :
    (∀ q ∈ fitVals w, exactD q = true) ∧ 0 ≤ w.epsI ∧ 0 ≤ w.epsGm ∧ 0 ≤ w.epsGds ∧
      0 ≤ w.epsGmb := by
  simp only [winOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem winOk_fx {w : FitData} (h : winOk w = true) :
    ofFx (fx w.g0) = w.g0 ∧ ofFx (fx w.d0) = w.d0 ∧ ofFx (fx w.b0) = w.b0 ∧
    ofFx (fx w.hg) = w.hg ∧ ofFx (fx w.hd) = w.hd ∧ ofFx (fx w.hb) = w.hb ∧
    ofFx (fx w.epsI) = w.epsI ∧ ofFx (fx w.epsGm) = w.epsGm ∧
    ofFx (fx w.epsGds) = w.epsGds ∧ ofFx (fx w.epsGmb) = w.epsGmb := by
  have e := (winOk_spec h).1
  have m : ∀ q, q ∈ fitVals w → ofFx (fx q) = (q : ℝ) := fun q hq => fx_cast (e q hq)
  refine ⟨m _ ?_, m _ ?_, m _ ?_, m _ ?_, m _ ?_, m _ ?_, m _ ?_, m _ ?_, m _ ?_, m _ ?_⟩ <;>
    simp [fitVals]

/-! ## Widening -/

/-- `wid` widens soundly for the predicate `G`. -/
def WidenOK {α : Type} (G : α → ℝ → Prop) (wid : α → ℤ → α) : Prop :=
  ∀ {A : α} {x y : ℝ} {k : ℤ}, G A x → |y - x| ≤ ofFx k → G (wid A k) y

theorem tube_widenOK (σ : ℕ → ℝ) (L0 : ℕ) : WidenOK (TubeG σ L0) NetCheck.Form.widen :=
  fun hA hy => ⟨NetSound.Unary.Form.widen_encl hA.1 hy, by simpa [Form.WF, NetCheck.Form.widen] using hA.2⟩

theorem res_widenOK (σ : ℕ → ℝ) (K : ℕ) : WidenOK (ResG σ K) NetCheck.QForm.widen :=
  fun hA hy => ⟨NetSound.Unary.QForm.widen_encl hA.1 hy, by simpa [QForm.WF, NetCheck.QForm.widen] using hA.2⟩

section Forms

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}

theorem sc_ok (hok : ArOK ar σ Lb G) {A : α} {x : ℝ} (hA : G A x) (q : ℚ) :
    G (sc ar A q) (x * q) := by
  refine G_congr (hok.scale q.num (by exact_mod_cast q.den_pos) hA) ?_
  rw [Rat.cast_def]; push_cast; ring

/-- The fitted polynomial at centred coordinates `a, b, c`. -/
def polyAt (w : FitData) (a b c : ℝ) : ℝ :=
  (w.c0 : ℝ) + (w.cg : ℝ) * a + (w.cd : ℝ) * b + (w.cb : ℝ) * c +
    (w.cgg : ℝ) * a * a + (w.cgd : ℝ) * a * b + (w.cdd : ℝ) * b * b +
    (w.cgb : ℝ) * a * c + (w.cdb : ℝ) * b * c + (w.cbb : ℝ) * c * c

theorem poly_eq (w : FitData) (u : ℝ × ℝ × ℝ) :
    w.poly u = polyAt w (u.1 - w.g0) (u.2.1 - w.d0) (u.2.2 - w.b0) := rfl

/-- The current form encloses any value within `epsI` of the polynomial. -/
theorem curF_ok (hok : ArOK ar σ Lb G) {wid : α → ℤ → α} (hwid : WidenOK G wid)
    {w : FitData} (hw : winOk w = true) {U : α × α × α} {a b c I : ℝ}
    (ha : G U.1 a) (hb : G U.2.1 b) (hc : G U.2.2 c)
    (hI : |I - polyAt w a b c| ≤ w.epsI) : G (curF ar wid U w) I := by
  have hs := hok.add (hok.add (hok.add (hok.add (hok.add (hok.add (hok.add (hok.add (hok.add
    (hok.constQ w.c0) (sc_ok hok ha w.cg)) (sc_ok hok hb w.cd)) (sc_ok hok hc w.cb))
    (sc_ok hok (hok.mul ha ha) w.cgg)) (sc_ok hok (hok.mul ha hb) w.cgd))
    (sc_ok hok (hok.mul hb hb) w.cdd)) (sc_ok hok (hok.mul ha hc) w.cgb))
    (sc_ok hok (hok.mul hb hc) w.cdb)) (sc_ok hok (hok.mul hc hc) w.cbb)
  refine hwid hs ?_
  rw [(winOk_fx hw).2.2.2.2.2.2.1]
  convert hI using 2
  simp only [polyAt]; ring

theorem lin_ok (hok : ArOK ar σ Lb G) {U : α × α × α} {a b c : ℝ}
    (ha : G U.1 a) (hb : G U.2.1 b) (hc : G U.2.2 c) (c0 x y z : ℚ) :
    G (NetCheck.Dev.Fit.lin ar U c0 x y z) ((c0 : ℝ) + x * a + y * b + z * c) := by
  refine G_congr (hok.add (hok.add (hok.add (hok.constQ c0) (sc_ok hok ha x)) (sc_ok hok hb y))
    (sc_ok hok hc z)) ?_
  ring

/-- The derivative forms enclose any partials within their bands of the polynomial's
(`gsb` is minus the `vbs` partial). -/
theorem derF_ok (hok : ArOK ar σ Lb G) {wid : α → ℤ → α} (hwid : WidenOK G wid)
    {w : FitData} (hw : winOk w = true) {U : α × α × α} {a b c gm gds gb : ℝ}
    (ha : G U.1 a) (hb : G U.2.1 b) (hc : G U.2.2 c)
    (hgm : |gm - ((w.cg : ℝ) + 2 * w.cgg * a + w.cgd * b + w.cgb * c)| ≤ w.epsGm)
    (hgds : |gds - ((w.cd : ℝ) + w.cgd * a + 2 * w.cdd * b + w.cdb * c)| ≤ w.epsGds)
    (hgb : |gb - ((w.cb : ℝ) + w.cgb * a + w.cdb * b + 2 * w.cbb * c)| ≤ w.epsGmb) :
    G (derF ar wid U w).1 gm ∧ G (derF ar wid U w).2.1 gds ∧ G (derF ar wid U w).2.2 (-gb) := by
  have f := winOk_fx hw
  refine ⟨hwid (lin_ok hok ha hb hc _ _ _ _) ?_, hwid (lin_ok hok ha hb hc _ _ _ _) ?_,
    hwid (hok.neg (lin_ok hok ha hb hc _ _ _ _)) ?_⟩
  · rw [f.2.2.2.2.2.2.2.1]; convert hgm using 2; push_cast; ring
  · rw [f.2.2.2.2.2.2.2.2.1]; convert hgds using 2; push_cast; ring
  · rw [f.2.2.2.2.2.2.2.2.2]
    rw [show -gb - -((w.cb : ℚ) + ((w.cgb : ℚ) : ℝ) * a + ((w.cdb : ℚ) : ℝ) * b +
        (((2 * w.cbb : ℚ)) : ℝ) * c) = -(gb - ((w.cb : ℝ) + w.cgb * a + w.cdb * b + 2 * w.cbb * c))
      by push_cast; ring, abs_neg]
    exact hgb

/-- The window coordinates enclose the centred NMOS-normalised bias. -/
theorem coords_ok (hok : ArOK ar σ Lb G) {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ}
    {I : Inputs α} (hI : InputsOK ar G I N p v) (M : Mos n r) {w : FitData}
    (hw : winOk w = true) :
    let u := fitBias M.pol (volt N p v M.d) (volt N p v M.g) (volt N p v M.s) (volt N p v M.b)
    G (coords ar N I M w).1 (u.1 - w.g0) ∧ G (coords ar N I M w).2.1 (u.2.1 - w.d0) ∧
      G (coords ar N I M w).2.2 (u.2.2 - w.b0) := by
  intro u
  have f := winOk_fx hw
  obtain ⟨b1, b2, b3⟩ := biasForms_ok hok M.pol (nodeForm_ok hok hI M.d) (nodeForm_ok hok hI M.g)
    (nodeForm_ok hok hI M.s) (nodeForm_ok hok hI M.b)
  refine ⟨G_congr (hok.addConst _ b1) ?_, G_congr (hok.addConst _ b2) ?_,
    G_congr (hok.addConst _ (hok.neg b3)) ?_⟩
  · rw [show (-fx w.g0) = -(fx w.g0) from rfl, ofFx_neg, f.1]
    simp only [u, fitBias, orientedBias, Env.Bias.vgs]; ring
  · rw [ofFx_neg, f.2.1]
    simp only [u, fitBias, orientedBias, Env.Bias.vds]; ring
  · rw [ofFx_neg, f.2.2.1]
    simp only [u, fitBias, orientedBias, Env.Bias.vsb]; ring

end Forms

/-! ## The polynomial's partials -/

/-- The polynomial along a line. -/
theorem poly_line (w : FitData) (u e : ℝ × ℝ × ℝ) (t : ℝ) :
    w.poly (u + t • e) = w.poly u +
      t * (((w.cg : ℝ) + 2 * w.cgg * (u.1 - w.g0) + w.cgd * (u.2.1 - w.d0) +
              w.cgb * (u.2.2 - w.b0)) * e.1 +
            ((w.cd : ℝ) + w.cgd * (u.1 - w.g0) + 2 * w.cdd * (u.2.1 - w.d0) +
              w.cdb * (u.2.2 - w.b0)) * e.2.1 +
            ((w.cb : ℝ) + w.cgb * (u.1 - w.g0) + w.cdb * (u.2.1 - w.d0) +
              2 * w.cbb * (u.2.2 - w.b0)) * e.2.2) +
      t ^ 2 * ((w.cgg : ℝ) * e.1 * e.1 + w.cgd * e.1 * e.2.1 + w.cdd * e.2.1 * e.2.1 +
        w.cgb * e.1 * e.2.2 + w.cdb * e.2.1 * e.2.2 + w.cbb * e.2.2 * e.2.2) := by
  simp only [NetCheck.FitData.poly, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- `fderiv` of the polynomial in direction `e`. -/
theorem poly_fderiv (w : FitData) (u e : ℝ × ℝ × ℝ) :
    fderiv ℝ w.poly u e =
      ((w.cg : ℝ) + 2 * w.cgg * (u.1 - w.g0) + w.cgd * (u.2.1 - w.d0) +
          w.cgb * (u.2.2 - w.b0)) * e.1 +
        ((w.cd : ℝ) + w.cgd * (u.1 - w.g0) + 2 * w.cdd * (u.2.1 - w.d0) +
          w.cdb * (u.2.2 - w.b0)) * e.2.1 +
        ((w.cb : ℝ) + w.cgb * (u.1 - w.g0) + w.cdb * (u.2.1 - w.d0) +
          2 * w.cbb * (u.2.2 - w.b0)) * e.2.2 := by
  set L := ((w.cg : ℝ) + 2 * w.cgg * (u.1 - w.g0) + w.cgd * (u.2.1 - w.d0) +
          w.cgb * (u.2.2 - w.b0)) * e.1 +
        ((w.cd : ℝ) + w.cgd * (u.1 - w.g0) + 2 * w.cdd * (u.2.1 - w.d0) +
          w.cdb * (u.2.2 - w.b0)) * e.2.1 +
        ((w.cb : ℝ) + w.cgb * (u.1 - w.g0) + w.cdb * (u.2.1 - w.d0) +
          2 * w.cbb * (u.2.2 - w.b0)) * e.2.2
  set Q := (w.cgg : ℝ) * e.1 * e.1 + w.cgd * e.1 * e.2.1 + w.cdd * e.2.1 * e.2.1 +
        w.cgb * e.1 * e.2.2 + w.cdb * e.2.1 * e.2.2 + w.cbb * e.2.2 * e.2.2
  have hl : HasDerivAt (fun t : ℝ => u + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
  have h1 : HasDerivAt (fun t : ℝ => w.poly (u + t • e)) (fderiv ℝ w.poly u e) 0 := by
    have := ((poly_differentiable w) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    exact this
  have h2 : HasDerivAt (fun t : ℝ => w.poly (u + t • e)) L 0 := by
    have hq : HasDerivAt (fun t : ℝ => w.poly u + t * L + t ^ 2 * Q) L 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const L).add
        (((hasDerivAt_pow 2 (0 : ℝ)).mul_const Q))).const_add (w.poly u)
      convert this using 1
      · funext t; simp only [Pi.add_apply, id]; ring
      · simp
    exact hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => poly_line w u e t)
  exact h1.unique h2

end NetSound.Fit
