import AnalogLean.Net.Sound.Theta

/-!
# Soundness of the circuit forms, layer 2: devices (spec §5.4)

For one MOS, the checker's forms (`devDV`, `kForm`, `sForm`, `devI`, `devG`, and the body
derivative `neg(mul(η, gm))` of `mosJ`) enclose the region polynomial of `Net.regionId` and its
exact partial derivatives. The proofs are written once over a pass's arithmetic (`ArOK`) and
hold for both passes; one lemma per formula of spec §5.4, mirroring the checker's functions.

* Semantic side: `mosP` (the `Level1T` parameters of a device), `mosBias` (its
  sign-normalised bias), `regionGm`, `regionGds`, `regionGsb` (partials of `regionId` with
  respect to `vgs`, `vds`, `vsb`), `regionDeriv` and `regionId_hasFDerivAt` (the explicit
  derivative of each region polynomial).
* `guards_sound`: positive guard lower bounds (`guardLos`, spec §6.3) give the strict region
  guard `Net.regionGuard`.
* `device_encl`: the tube-pass statement (guards, `gm`, `gds`, `gsb`, derivative);
  `deviceCur_encl`: the residual-pass current.
-/

namespace NetSound

open NetCheck Net

variable {n r nx : ℕ}

/-! ## The semantic device -/

/-- `Level1T` parameters of a MOS of the netlist at parameters `p`. -/
noncomputable def mosP (N : Netlist n r nx) (p : Params nx) (M : Mos n r) : Level1T.Params :=
  devParams N p M.pol M.wl M.l

/-- Sign-normalised bias `(vgs, vds, vsb)` of a MOS in its labelled orientation. -/
def mosBias (M : Mos n r) (V : Node n r → ℝ) : Env.Bias :=
  orientedBias M.pol (V M.d) (V M.g) (V M.s) (V M.b)

/-- `∂ regionId / ∂ vgs`. -/
noncomputable def regionGm (P : Level1T.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode => Level1T.kT P T * b.vds * (1 + P.lam * b.vds)
  | .sat => Level1T.kT P T * (b.vgs - Level1T.vt P T b.vsb) * (1 + P.lam * b.vds)

/-- `∂ regionId / ∂ vds`. -/
noncomputable def regionGds (P : Level1T.Params) (T : ℝ) (b : Env.Bias) : Region → ℝ
  | .cutoff => 0
  | .triode => Level1T.kT P T *
      ((b.vgs - Level1T.vt P T b.vsb - b.vds) * (1 + P.lam * b.vds) +
        ((b.vgs - Level1T.vt P T b.vsb) * b.vds - b.vds * b.vds / 2) * P.lam)
  | .sat => Level1T.kT P T * ((b.vgs - Level1T.vt P T b.vsb) * (b.vgs - Level1T.vt P T b.vsb)) *
      P.lam / 2

/-- `∂ regionId / ∂ vsb = −η · ∂ regionId / ∂ vgs` (the threshold is `… + η·vsb`). -/
noncomputable def regionGsb (P : Level1T.Params) (T : ℝ) (b : Env.Bias) (tag : Region) : ℝ :=
  -(P.eta * regionGm P T b tag)

/-- The derivative of a region polynomial at `b`: `u ↦ gm·u_gs + gds·u_ds + gsb·u_sb`. -/
noncomputable def regionDeriv (P : Level1T.Params) (T : ℝ) (b : Env.Bias) (tag : Region) :
    Env.Bias →L[ℝ] ℝ :=
  regionGm P T b tag • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    regionGds P T b tag • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    regionGsb P T b tag • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem regionDeriv_apply (P : Level1T.Params) (T : ℝ) (b u : Env.Bias) (tag : Region) :
    regionDeriv P T b tag u =
      regionGm P T b tag * u.1 + regionGds P T b tag * u.2.1 + regionGsb P T b tag * u.2.2 := by
  simp [regionDeriv]

/-- Each region polynomial has the explicit derivative `regionDeriv`. -/
theorem regionId_hasFDerivAt (P : Level1T.Params) (T : ℝ) (b : Env.Bias) (tag : Region) :
    HasFDerivAt (fun x => regionId P T x tag) (regionDeriv P T b tag) b := by
  have h2 : HasFDerivAt (fun x : Env.Bias => x.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) b :=
    hasFDerivAt_snd
  have hd : HasFDerivAt (fun x : Env.Bias =>
      x.1 - (P.vt0 - P.kappa * (T - P.T0) + P.eta * x.2.2)) _ b :=
    hasFDerivAt_fst.sub ((h2.snd.const_mul P.eta).const_add _)
  have hv : HasFDerivAt (fun x : Env.Bias => x.2.1) _ b := h2.fst
  have hs : HasFDerivAt (fun x : Env.Bias => 1 + P.lam * x.2.1) _ b :=
    (h2.fst.const_mul P.lam).const_add 1
  cases tag with
  | cutoff =>
    refine (hasFDerivAt_const (0 : ℝ) b).congr_fderiv ?_
    ext <;> simp [regionGm, regionGds, regionGsb]
  | triode =>
    have h := ((((hd.mul hv).sub ((hv.mul hv).mul_const (1 / 2 : ℝ))).const_mul (Level1T.kT P T)).mul hs)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp only [regionId, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt, Pi.mul_apply,
        Pi.sub_apply]; ring
    · ext <;> simp [regionGm, regionGds, regionGsb, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb,
        Level1T.vt] <;> ring
  | sat =>
    have h := ((hd.mul hd).const_mul (Level1T.kT P T / 2)).mul hs
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [regionId, Level1T.satId, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb, Level1T.vt]
    · ext <;> simp [regionGm, regionGds, regionGsb, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb,
        Level1T.vt] <;> ring

/-! ## Parameters of a polarity -/

theorem pvec_castAdd (p : Params nx) (k : Fin 7) :
    pvec p k.val = ![p.nmos.mucox, p.nmos.vt0, p.nmos.eta, p.pmos.mucox, p.pmos.vt0,
      p.pmos.eta, p.T] k := by
  simp only [pvec, show k.val < 7 + nx by omega, ↓reduceDIte]
  show p.toVec (Fin.castAdd nx k) = _
  simp [Params.toVec]

theorem pvec_mu (p : Params nx) (pol : Pol) : pvec p (polBase pol) = (p.proc pol).mucox := by
  cases pol
  · exact pvec_castAdd p 0
  · exact pvec_castAdd p 3

theorem pvec_vt0 (p : Params nx) (pol : Pol) : pvec p (polBase pol + 1) = (p.proc pol).vt0 := by
  cases pol
  · exact pvec_castAdd p 1
  · exact pvec_castAdd p 4

theorem pvec_eta (p : Params nx) (pol : Pol) : pvec p (polBase pol + 2) = (p.proc pol).eta := by
  cases pol
  · exact pvec_castAdd p 2
  · exact pvec_castAdd p 5

/-- `mosOk` (structure stage): `l > 0`, `W/L > 0`, bulk on a fixed node. -/
theorem mosOk_spec {M : Mos n r} (h : mosOk M = true) :
    0 < M.l.num ∧ 0 < M.wl.num ∧ M.b.idx = none := by
  simp only [mosOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem pvec_ext (p : Params nx) (k : Fin nx) : pvec p (7 + k.val) = p.ext k := by
  have h1 : 7 + k.val < 7 + nx := by omega
  simp only [pvec, h1, ↓reduceDIte]
  show p.toVec (Fin.natAdd 7 k) = _
  simp [Params.toVec]

/-! ## The checker's device functions, over any pass -/

section Generic

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}

theorem biasForms_ok (hok : ArOK ar σ Lb G) (pol : Pol) {xd xg xs xb : α} {vd vg vs vb : ℝ}
    (hd : G xd vd) (hg : G xg vg) (hs : G xs vs) (hb : G xb vb) :
    G (biasForms ar pol xd xg xs xb).1 (orientedBias pol vd vg vs vb).vgs ∧
      G (biasForms ar pol xd xg xs xb).2.1 (orientedBias pol vd vg vs vb).vds ∧
      G (biasForms ar pol xd xg xs xb).2.2 (orientedBias pol vd vg vs vb).vsb := by
  cases pol
  · refine ⟨G_congr (hok.sub hg hs) ?_, G_congr (hok.sub hd hs) ?_, G_congr (hok.sub hs hb) ?_⟩ <;>
      simp [orientedBias, sgn, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb]
  · refine ⟨G_congr (hok.sub hs hg) ?_, G_congr (hok.sub hs hd) ?_, G_congr (hok.sub hb hs) ?_⟩ <;>
      simp [orientedBias, sgn, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb] <;> ring

theorem vtForm_ok (hok : ArOK ar σ Lb G) {vt0 Tm eta vsb : α} {a t e v : ℝ} (κ : ℚ)
    (h0 : G vt0 a) (hT : G Tm t) (he : G eta e) (hv : G vsb v) :
    G (vtForm ar vt0 Tm eta vsb κ) (a - (κ : ℝ) * t + e * v) := by
  refine G_congr (hok.add (hok.add h0 (hok.scale _ (by exact_mod_cast κ.den_pos) hT))
    (hok.mul he hv)) ?_
  rw [Rat.cast_def]; push_cast; ring

variable {N : Netlist n r nx} {p : Params nx} {I : Inputs α} {v : Fin n → ℝ}

/-- `(d, vds)` of a MOS (spec §5.4 steps 1–2) enclose `vgs − vt` and `vds` of its
sign-normalised bias. -/
theorem devDV_ok (hok : ArOK ar σ Lb G) (hI : InputsOK ar G I N p v) (M : Mos n r) :
    G (devDV ar N I M).1 ((mosBias M (volt N p v)).vgs -
        Level1T.vt (mosP N p M) p.T (mosBias M (volt N p v)).vsb) ∧
      G (devDV ar N I M).2 (mosBias M (volt N p v)).vds := by
  have hx := nodeForm_ok hok hI
  obtain ⟨b1, b2, b3⟩ := biasForms_ok hok M.pol (hx M.d) (hx M.g) (hx M.s) (hx M.b)
  refine ⟨?_, b2⟩
  have hvt := vtForm_ok hok (N.tech M.pol).kappa (hI.P (polBase M.pol + 1)) hI.Tm
    (hI.P (polBase M.pol + 2)) b3
  refine G_congr (hok.sub b1 hvt) ?_
  rw [pvec_vt0, pvec_eta]
  simp [mosP, devParams, Level1T.vt, mosBias]

/-- `k = scale(mul(µ, θ), wn, wd)` encloses `kT = µCox·(W/L)·theta`. -/
theorem kForm_ok (hok : ArOK ar σ Lb G) (hI : InputsOK ar G I N p v) (M : Mos n r) :
    G (kForm ar (I.P.getD (polBase M.pol) ar.zero) I.TH M.wl) (Level1T.kT (mosP N p M) p.T) := by
  refine G_congr (hok.scale _ (by exact_mod_cast M.wl.den_pos)
    (hok.mul (hI.P (polBase M.pol)) hI.TH)) ?_
  rw [pvec_mu]
  simp only [Level1T.kT, mosP, devParams, thetaOf]
  rw [Rat.cast_def M.wl]; push_cast; ring

/-- What a λ action means: a constant `(num, den)` with `den > 0` and `num / den = λ`, or a
form enclosing `λ`. -/
def LamOK (_ar : Ar α) (G : α → ℝ → Prop) : LamA α → ℝ → Prop
  | .const num den, x => 0 < den ∧ (num : ℝ) / den = x
  | .form L, x => G L x

/-- `lam(A)` encloses `a·λ`. -/
theorem lamAct_ok (hok : ArOK ar σ Lb G) {lam : LamA α} {x : ℝ} (hl : LamOK ar G lam x)
    {A : α} {a : ℝ} (hA : G A a) : G (lamAct ar lam A) (a * x) := by
  cases lam with
  | const num den =>
    obtain ⟨hd, hx⟩ := hl
    refine G_congr (hok.scale num hd hA) ?_
    rw [← hx]; ring
  | form L => exact hok.mul hA hl

/-- Saturation `gds` from `e2` encloses `e2·λ/2`. -/
theorem satGds_ok (hok : ArOK ar σ Lb G) {lam : LamA α} {x : ℝ} (hl : LamOK ar G lam x)
    {A : α} {a : ℝ} (hA : G A a) : G (satGds ar A lam) (a * x / 2) := by
  cases lam with
  | const num den =>
    obtain ⟨hd, hx⟩ := hl
    refine G_congr (hok.scale num (by omega) hA) ?_
    rw [← hx]; push_cast; field_simp
  | form L =>
    exact G_congr (hok.scale 1 (by norm_num) (hok.mul hA hl)) (by push_cast; ring)

/-- The λ action of a MOS encloses `λ = λ0 / l` of its device parameters: the exact ratio for a
constant `λ0`, the form `scale(P_{7+k}, l.den, l.num)` of `p.ext k / l` for a ranged one. -/
theorem lamOf_ok (hok : ArOK ar σ Lb G) (hI : InputsOK ar G I N p v) {M : Mos n r}
    (hM : mosOk M = true) : LamOK ar G (lamOf ar N I M) (mosP N p M).lam := by
  have hl : (0 : ℝ) < M.l.num := by exact_mod_cast (mosOk_spec hM).1
  have hld : (0 : ℝ) < M.l.den := by exact_mod_cast M.l.den_pos
  simp only [mosP, devParams]
  cases hlam : (N.tech M.pol).lambda0 with
  | const q =>
    simp only [lamOf, hlam, LamOK, srcVal]
    refine ⟨mul_pos (by exact_mod_cast q.den_pos) (mosOk_spec hM).1, ?_⟩
    have h0d : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def q, Rat.cast_def M.l]
    push_cast
    field_simp
  | ext k =>
    simp only [lamOf, hlam, LamOK, srcVal]
    refine G_congr (hok.scale _ (by exact_mod_cast (mosOk_spec hM).1) (hI.P (7 + k.val))) ?_
    rw [pvec_ext, Rat.cast_def M.l]
    push_cast
    field_simp

/-- `s = add_const(lam(vds), D)` encloses `1 + λ·vds`. -/
theorem sForm_ok (hok : ArOK ar σ Lb G) {lam : LamA α} {lv : ℝ} (hl : LamOK ar G lam lv)
    {x : α} {vds : ℝ} (hx : G x vds) :
    G (sForm ar x lam) (1 + lv * vds) := by
  refine G_congr (hok.addConst _ (lamAct_ok hok hl hx)) ?_
  rw [ofFx_D]; ring

/-- Triode `q = sub(mul(d, vds), scale(sqr(vds), 1, 2))` encloses `d·vds − vds²/2`. -/
theorem triQ_ok (hok : ArOK ar σ Lb G) {d x : α} {dv vds : ℝ} (hd : G d dv) (hx : G x vds) :
    G (triQ ar d x) (dv * vds - vds * vds / 2) :=
  G_congr (hok.sub (hok.mul hd hx) (hok.scale 1 (by norm_num) (hok.sqr hx))) (by push_cast; ring)

/-- The residual-pass current of a conducting device (spec §5.4 steps 5–6) encloses the region
polynomial. -/
theorem devI_ok (hok : ArOK ar σ Lb G) (P : Level1T.Params) (T : ℝ) (b : Env.Bias)
    {tag : Region} (htag : tag ≠ .cutoff) {k d x s : α}
    (hk : G k (Level1T.kT P T)) (hd : G d (b.vgs - Level1T.vt P T b.vsb)) (hx : G x b.vds)
    (hs : G s (1 + P.lam * b.vds)) :
    G (devI ar tag k d x s) (regionId P T b tag) := by
  cases tag with
  | cutoff => exact absurd rfl htag
  | sat =>
    refine G_congr (hok.scale 1 (by norm_num) (hok.mul (hok.mul hk (hok.sqr hd)) hs)) ?_
    simp only [regionId, Level1T.satId]; push_cast; ring
  | triode =>
    exact G_congr (hok.mul (hok.mul hk (triQ_ok hok hd hx)) hs) (by simp only [regionId])

/-- The tube-pass derivatives of a conducting device (spec §5.4 steps 5–6) enclose the partial
derivatives of the region polynomial with respect to `vgs` and `vds`. -/
theorem devG_ok (hok : ArOK ar σ Lb G) (P : Level1T.Params) (T : ℝ) (b : Env.Bias)
    {tag : Region} (htag : tag ≠ .cutoff) {lam : LamA α} (hl : LamOK ar G lam P.lam)
    {k d x s : α}
    (hk : G k (Level1T.kT P T)) (hd : G d (b.vgs - Level1T.vt P T b.vsb)) (hx : G x b.vds)
    (hs : G s (1 + P.lam * b.vds)) :
    G (devG ar tag k d x s lam).1 (regionGm P T b tag) ∧
      G (devG ar tag k d x s lam).2 (regionGds P T b tag) := by
  cases tag with
  | cutoff => exact absurd rfl htag
  | sat =>
    refine ⟨G_congr (hok.mul (hok.mul hk hd) hs) (by simp only [regionGm]),
      G_congr (satGds_ok hok hl (hok.mul hk (hok.sqr hd))) ?_⟩
    simp only [regionGds]
  | triode =>
    refine ⟨G_congr (hok.mul (hok.mul hk hx) hs) (by simp only [regionGm]),
      G_congr (hok.mul hk (hok.add (hok.mul (hok.sub hd hx) hs)
        (lamAct_ok hok hl (triQ_ok hok hd hx)))) ?_⟩
    simp only [regionGds]

/-- The body derivative `gsb = neg(mul(η, gm))` (spec §5.4 step 7). -/
theorem gsb_ok (hok : ArOK ar σ Lb G) (P : Level1T.Params) (T : ℝ) (b : Env.Bias) (tag : Region)
    {e g : α} (he : G e P.eta) (hg : G g (regionGm P T b tag)) :
    G (ar.neg (ar.mul e g)) (regionGsb P T b tag) :=
  hok.neg (hok.mul he hg)

end Generic


/-! ## One device, both passes -/

section OneDevice

variable {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop}
  {N : Netlist n r nx} {p : Params nx} {I : Inputs α} {v : Fin n → ℝ}

/-- Everything the checker evaluates for one conducting MOS, in either pass: `k`, `s`, the
current (`devI`), `gm`, `gds` (`devG`) and `gsb`, as `mosJ` / `mosF` build them. -/
theorem device_ok (hok : ArOK ar σ Lb G) (hI : InputsOK ar G I N p v) {M : Mos n r}
    (hM : mosOk M = true) {tag : Region} (htag : tag ≠ .cutoff) :
    let P := mosP N p M
    let β := mosBias M (volt N p v)
    let dv := devDV ar N I M
    let k := kForm ar (I.P.getD (polBase M.pol) ar.zero) I.TH M.wl
    let s := sForm ar dv.2 (lamOf ar N I M)
    let g := devG ar tag k dv.1 dv.2 s (lamOf ar N I M)
    G (devI ar tag k dv.1 dv.2 s) (regionId P p.T β tag) ∧
      G g.1 (regionGm P p.T β tag) ∧ G g.2 (regionGds P p.T β tag) ∧
      G (ar.neg (ar.mul (I.P.getD (polBase M.pol + 2) ar.zero) g.1)) (regionGsb P p.T β tag) := by
  intro P β dv k s g
  obtain ⟨hd, hv⟩ := devDV_ok hok hI M
  have hk := kForm_ok hok hI M
  have hl := lamOf_ok hok hI hM
  have hs : G s (1 + P.lam * β.vds) := sForm_ok hok hl hv
  obtain ⟨hgm, hgds⟩ := devG_ok hok P p.T β htag hl hk hd hv hs
  refine ⟨devI_ok hok P p.T β htag hk hd hv hs, hgm, hgds, gsb_ok hok P p.T β tag ?_ hgm⟩
  exact G_congr (hI.P _) (by rw [pvec_eta]; rfl)

end OneDevice

/-! ## Region guards (spec §6.3) -/

theorem pos_of_lo {σ : ℕ → ℝ} (hσ : Val σ) {A : NetCheck.Form} {x : ℝ} (h : Form.Encl A σ x)
    (hlo : 0 < A.lo) : 0 < x :=
  lt_of_lt_of_le (by simp only [ofFx]; positivity) (Form.lo_le hσ h)

/-- Positive guard lower bounds (`guardLos`, spec §6.3) of a device's tube-pass `(d, vds)`
give its strict region guard. -/
theorem guards_sound {σ : ℕ → ℝ} (hσ : Val σ) {L0 : ℕ} {dv : NetCheck.Form × NetCheck.Form}
    {P : Level1T.Params} {T : ℝ} {b : Env.Bias} {tag : Region}
    (hd : TubeG σ L0 dv.1 (b.vgs - Level1T.vt P T b.vsb)) (hv : TubeG σ L0 dv.2 b.vds)
    (hg : ∀ x ∈ guardLos tag dv, 0 < x) : regionGuard P T b tag := by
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

/-! ## The statements for the two passes -/

section Passes

variable {N : Netlist n r nx} {B : NetCheck.Box} {L : LeafData} {p : Params nx}

/-- The tube pass's inputs of a leaf (as `circuitForms` builds them, any full length `Lt`). -/
def tubeInputs (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) (Lt : ℕ) :
    Inputs NetCheck.Form :=
  mkInputs (tubeAr (tubeL0 n nx) Lt) N (tubeL0 n nx) (7 + nx) (leafSyms N B) L
    (fun i => unitNums n i (L.w.getD i 0 * NetCheck.D))

/-- The residual pass's inputs of a leaf (as `residualForms` builds them). -/
def resInputs (N : Netlist n r nx) (B : NetCheck.Box) (L : LeafData) (Lt : ℕ) :
    Inputs NetCheck.QForm :=
  mkInputs (resAr (resK nx) Lt) N (resK nx) (7 + nx) (leafSyms N B) L (fun _ => [])

/-- **Devices, tube pass** (spec §5.4, §6.3). For a MOS of the netlist, every parameter point
`p` of the leaf box and every `y` in the tube, at the tube valuation:
* the forms `(d, vds)` enclose `vgs − vt` and `vds` of the device's sign-normalised bias at
  `c(p) + y`;
* if the checker's guard lower bounds for the device's tag are positive, the strict region
  guard of `Net.regionGuard` holds;
* for a conducting tag, the forms `gm`, `gds`, `gsb` that `mosJ` lifts enclose the partial
  derivatives of the region polynomial;
* the region polynomial has the explicit derivative `regionDeriv` built from those partials. -/
theorem device_encl (hL : LeafOK N B L) (hp : InBox B p) {y : Fin n → ℝ}
    (hy : y ∈ tube (leafCert N B L).w) (Lt : ℕ) {M : Mos n r} (hM : M ∈ N.mosList)
    (tag : Region) :
    let σ := tubeVal N B L p y
    let L0 := tubeL0 n nx
    let ar := tubeAr L0 Lt
    let I := tubeInputs N B L Lt
    let P := mosP N p M
    let β := mosBias M (volt N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p + y))
    let dv := devDV ar N I M
    let k := kForm ar (I.P.getD (polBase M.pol) ar.zero) I.TH M.wl
    let s := sForm ar dv.2 (lamOf ar N I M)
    let g := devG ar tag k dv.1 dv.2 s (lamOf ar N I M)
    TubeG σ L0 dv.1 (β.vgs - Level1T.vt P p.T β.vsb) ∧ TubeG σ L0 dv.2 β.vds ∧
      ((∀ x ∈ guardLos tag dv, 0 < x) → regionGuard P p.T β tag) ∧
      (tag ≠ .cutoff →
        TubeG σ L0 g.1 (regionGm P p.T β tag) ∧ TubeG σ L0 g.2 (regionGds P p.T β tag) ∧
        TubeG σ L0 (ar.neg (ar.mul (I.P.getD (polBase M.pol + 2) ar.zero) g.1))
          (regionGsb P p.T β tag)) ∧
      HasFDerivAt (fun x => regionId P p.T x tag) (regionDeriv P p.T β tag) β := by
  intro σ L0 ar I P β dv k s g
  have hok := tubeAr_ok (tubeVal_val hL hp hy) L0 Lt
  have hI := tubeInputs_ok hL hp hy Lt
  obtain ⟨hd, hv⟩ := devDV_ok hok hI M
  refine ⟨hd, hv, guards_sound (tubeVal_val hL hp hy) hd hv, fun htag => ?_,
    regionId_hasFDerivAt P p.T β tag⟩
  obtain ⟨-, h1, h2, h3⟩ := device_ok hok hI (hL.mosOk hM) htag
  exact ⟨h1, h2, h3⟩

/-- **Device current, residual pass** (spec §5.4, §6.5): for a conducting tag the current form
`devI` that `mosF` lifts encloses the region polynomial at the centre `c(p)`. -/
theorem deviceCur_encl (hL : LeafOK N B L) (hp : InBox B p) (Lt : ℕ) {M : Mos n r}
    (hM : M ∈ N.mosList) {tag : Region} (htag : tag ≠ .cutoff) :
    let K := resK nx
    let ar := resAr K Lt
    let I := resInputs N B L Lt
    let dv := devDV ar N I M
    let k := kForm ar (I.P.getD (polBase M.pol) ar.zero) I.TH M.wl
    let s := sForm ar dv.2 (lamOf ar N I M)
    ResG (resVal N B p) K (devI ar tag k dv.1 dv.2 s)
      (regionId (mosP N p M) p.T
        (mosBias M (volt N p ((leafCert N B L).centre ((N.T0 : ℚ) : ℝ) p))) tag) := by
  intro K ar I dv k s
  exact (device_ok (resAr_ok (resVal_val hL hp) K Lt) (resInputs_ok hL hp Lt) (hL.mosOk hM)
    htag).1

end Passes


end NetSound
