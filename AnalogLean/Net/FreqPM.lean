import AnalogLean.Net.FreqLemmas

/-!
# Phase margin, stage S1 (constant capacitances): lemmas independent of the checker's code

* `arctan_lt_abs_arg_neg`, `sector_of_encl`: the sector rule. With `t ≥ 0`,
  `Re T·t + Im T > 0` or `Re T·t − Im T > 0` ⇒ `T ≠ 0` and `|arg(−T)| > arctan t`; on interval
  enclosures `Re T ≥ lr`, `Im T ∈ [li, hi]`: `lr·t + li > 0 ∨ lr·t − hi > 0`.
* `magHi`, `norm_lt_one_of_encl`: the `|T|²` upper bound
  (`max(lr², hr²) + max(li², hi²) < 1` ⇒ `‖T‖ < 1`).
* `PMVerdict`, `pm_of_verdict`: a slice passes when `|T|²_hi < 1` or the sector rule holds;
  either way `1 ≤ ‖T‖ → arctan t ≤ |arg(−T)|` (trivial for `t < 0`).
* `acM_mu`, `acM_mu_iff`: for `μ·ω = 1` the system `(M + jωC)x = −b` is the system
  `(C − jμM)x = jμ·b` (same `x`): `acM C (−M) μ = (−jμ)·acM M C ω`.
* `inv_mem_tail`: `ω > ω_e > 0` and `μ_e·ω_e ≥ 1` ⇒ `μ = 1/ω ∈ (0, μ_e]` (the `μ` slices cover
  the tail `ω > ω_e`).
* `SliceKind`, `PMSliceSem` (what a passing `ω` or `μ` slice means), `loopGainAt_of_slice`,
  `pm_slice_of_leaf`, `meetsPM_of_slices`, `pm_of_leaf`: `ω` slices chaining from `0` to `ω_e`
  and `μ` slices chaining from `0` to `μ_e` give `MeetsPM`.

The `μ` system's right-hand side `(0, μ·b)` depends on the slice coordinate (affine in `μ`);
its matrix `[[C, μM], [−μM, C]]` (`blkM C (−M) μ`) likewise.
-/

namespace Net

open NetCheck Matrix Complex

variable {n r nx : ℕ}

/-! ## The sector rule -/

/-- **Sector ⇒ phase.** If `Re T·t + Im T > 0` or `Re T·t − Im T > 0` then `T ≠ 0` and
`|arg(−T)| > arctan t`. (No sign condition on `t` is needed here.) -/
theorem arctan_lt_abs_arg_neg {T : ℂ} {t : ℝ} (h : 0 < T.re * t + T.im ∨ 0 < T.re * t - T.im) :
    T ≠ 0 ∧ Real.arctan t < |arg (-T)| := by
  have hT : T ≠ 0 := by
    rintro rfl
    simp at h
  refine ⟨hT, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hw : -T ≠ 0 := neg_ne_zero.mpr hT
  have hlt : |arg (-T)| < Real.pi / 2 := hle.trans_lt (Real.arctan_lt_pi_div_two t)
  have ha : 0 < (-T).re := (abs_arg_lt_pi_div_two_iff.mp hlt).resolve_right hw
  have hlt' := abs_lt.mp hlt
  have hat : Real.arctan ((-T).im / (-T).re) = arg (-T) :=
    Real.arctan_eq_of_tan_eq (tan_arg (-T)) ⟨hlt'.1, hlt'.2⟩
  have h1 := abs_le.mp hle
  rw [← hat, ← Real.arctan_neg] at h1
  have hup : (-T).im / (-T).re ≤ t := Real.arctan_le_arctan_iff.mp h1.2
  have hdn : -t ≤ (-T).im / (-T).re := Real.arctan_le_arctan_iff.mp h1.1
  rw [div_le_iff₀ ha] at hup
  rw [le_div_iff₀ ha] at hdn
  simp only [Complex.neg_re, Complex.neg_im] at hup hdn ha
  rcases h with h | h <;> nlinarith

/-- Interval form, with `t ≥ 0`: `Re T ≥ lr`, `Im T ∈ [li, hi]` and
`lr·t + li > 0 ∨ lr·t − hi > 0`. -/
theorem sector_of_encl {T : ℂ} {t lr li hi : ℝ} (ht : 0 ≤ t) (hre : lr ≤ T.re)
    (him : li ≤ T.im ∧ T.im ≤ hi) (h : 0 < lr * t + li ∨ 0 < lr * t - hi) :
    T ≠ 0 ∧ Real.arctan t < |arg (-T)| := by
  have hm := mul_le_mul_of_nonneg_right hre ht
  refine arctan_lt_abs_arg_neg ?_
  rcases h with h | h
  · left; linarith [him.1]
  · right; linarith [him.2]

/-! ## The `|T|²` upper bound -/

/-- Upper bound of `a²` over `a ∈ [lo, hi]`. -/
noncomputable def magHi (lo hi : ℝ) : ℝ := max (lo ^ 2) (hi ^ 2)

theorem sq_le_magHi {a lo hi : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi) : a ^ 2 ≤ magHi lo hi := by
  unfold magHi
  rcases le_total 0 a with ha | ha
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

theorem norm_lt_one_of_encl {T : ℂ} {lr hr li hi : ℝ} (hre : lr ≤ T.re ∧ T.re ≤ hr)
    (him : li ≤ T.im ∧ T.im ≤ hi) (h : magHi lr hr + magHi li hi < 1) : ‖T‖ < 1 := by
  have h2 : ‖T‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_le_magHi hre.1 hre.2, sq_le_magHi him.1 him.2]
  nlinarith [norm_nonneg T]

/-! ## The verdict of a slice -/

/-- A phase-margin slice passes on the enclosure `Re T ∈ [lr, hr]`, `Im T ∈ [li, hi]` when
`|T|²_hi < 1` (no crossing in the slice) or the sector rule holds. -/
def PMVerdict (t : ℚ) (lr hr li hi : ℝ) : Prop :=
  magHi lr hr + magHi li hi < 1 ∨ 0 < lr * (t : ℝ) + li ∨ 0 < lr * (t : ℝ) - hi

theorem pm_of_verdict {T : ℂ} {t : ℚ} {lr hr li hi : ℝ} (hre : lr ≤ T.re ∧ T.re ≤ hr)
    (him : li ≤ T.im ∧ T.im ≤ hi) (hv : PMVerdict t lr hr li hi) :
    1 ≤ ‖T‖ → Real.arctan (t : ℝ) ≤ |arg (-T)| := by
  intro h1
  rcases lt_or_ge (t : ℝ) 0 with ht | ht
  · exact (Real.arctan_lt_zero.mpr ht).le.trans (abs_nonneg _)
  rcases hv with hm | hs
  · exact absurd h1 (not_le.mpr (norm_lt_one_of_encl hre him hm))
  · exact (sector_of_encl ht hre.1 him hs).2.le

/-! ## The `μ = 1/ω` system -/

/-- `C − jμM = (−jμ)·(M + jωC)` when `μ·ω = 1`. -/
theorem acM_mu (M C : Matrix (Fin n) (Fin n) ℝ) {ω μ : ℝ} (hμ : μ * ω = 1) :
    acM C (-M) μ = (-((μ : ℂ) * I)) • acM M C ω := by
  ext i k
  have hc : (μ : ℂ) * ω = 1 := by exact_mod_cast hμ
  simp only [acM, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
  push_cast
  linear_combination (-(C i k : ℂ)) * hc + ((μ : ℂ) * ω * C i k) * Complex.I_sq

/-- **The `μ` system.** For `μ·ω = 1`: `M + jωC` is invertible iff `C − jμM` is, and
`(M + jωC)x = −b` iff `(C − jμM)x = jμ·b` (the same `x`). -/
theorem acM_mu_iff (M C : Matrix (Fin n) (Fin n) ℝ) {ω μ : ℝ} (hμ : μ * ω = 1)
    (b : Fin n → ℝ) (x : Fin n → ℂ) :
    (IsUnit (acM M C ω) ↔ IsUnit (acM C (-M) μ)) ∧
      ((acM M C ω *ᵥ x = fun i => -(b i : ℂ)) ↔
        acM C (-M) μ *ᵥ x = fun i => ((μ * b i : ℝ) : ℂ) * I) := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  have hc : (-((μ : ℂ) * I)) ≠ 0 := by
    simp [hμ0, Complex.I_ne_zero]
  rw [acM_mu M C hμ]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
      isUnit_iff_ne_zero, isUnit_iff_ne_zero]
    exact ⟨fun h => mul_ne_zero (pow_ne_zero _ hc) h, fun h => right_ne_zero_of_mul h⟩
  · rw [Matrix.smul_mulVec]
    have hrhs : (fun i => ((μ * b i : ℝ) : ℂ) * I) =
        (-((μ : ℂ) * I)) • (fun i => -(b i : ℂ)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination
    rw [hrhs]
    exact ⟨fun h => by rw [h], fun h => smul_right_injective _ hc h⟩

/-- **Tail.** Above `ω_e > 0`, `μ = 1/ω` lies in `(0, μ_e]` when `μ_e·ω_e ≥ 1`. -/
theorem inv_mem_tail {ωe μe ω : ℝ} (hωe : 0 < ωe) (hμe : 1 ≤ μe * ωe) (hω : ωe < ω) :
    0 < ω⁻¹ ∧ ω⁻¹ ≤ μe := by
  have hpos : 0 < ω := hωe.trans hω
  have hμpos : 0 < μe := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  refine ⟨inv_pos.mpr hpos, ?_⟩
  have : 1 / ω ≤ μe := by
    rw [div_le_iff₀ hpos]
    nlinarith
  simpa [one_div] using this

/-! ## General right-hand side of the real `2n` system -/

/-- Solving the `Fin (n + n)` system with right-hand side `reIm y` solves `acM·x = y`. -/
theorem acM_of_blkF_gen (M C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (y : Fin n → ℂ)
    (z : Fin (n + n) → ℝ) (hU : IsUnit (blkF M C ω)) (hz : blkF M C ω *ᵥ z = reIm y ∘ blkE.symm) :
    ∃ x : Fin n → ℂ, IsUnit (acM M C ω) ∧ acM M C ω *ᵥ x = y ∧
      ∀ i, (x i).re = z (reIx i) ∧ (x i).im = z (imIx i) := by
  obtain ⟨x, hx⟩ := reIm_surjective (z ∘ blkE)
  have hiff := acM_iff_blk M C ω x y
  have hUb : IsUnit (blkM M C ω) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hU ⊢
    simpa [blkF] using hU
  have hsys : blkM M C ω *ᵥ reIm x = reIm y := by
    have h1 := Matrix.submatrix_mulVec_equiv (blkM M C ω) z blkE.symm blkE.symm
    rw [Equiv.symm_symm] at h1
    have h2 : blkM M C ω *ᵥ (z ∘ blkE) = (blkF M C ω *ᵥ z) ∘ blkE := by
      unfold blkF; rw [h1]; funext j; simp
    rw [hx, h2, hz]
    funext j
    simp
  refine ⟨x, hiff.1.mpr hUb, hiff.2.mpr hsys, fun i => ⟨?_, ?_⟩⟩
  · have := congrFun hx (Sum.inl i)
    simpa [reIm] using this
  · have := congrFun hx (Sum.inr i)
    simpa [reIm] using this

/-- The `μ` system's right-hand side in the checker's form `K·z = −r`: `r = (0, −μ·b)`. -/
def blkRmu (b : Fin n → ℝ) (μ : ℝ) : Fin (n + n) → ℝ :=
  Sum.elim 0 (fun i => -(μ * b i)) ∘ blkE.symm

theorem neg_blkRmu (b : Fin n → ℝ) (μ : ℝ) :
    -blkRmu b μ = reIm (fun i => ((μ * b i : ℝ) : ℂ) * I) ∘ blkE.symm := by
  funext j
  simp only [blkRmu, Function.comp_apply, Pi.neg_apply]
  generalize blkE.symm j = s
  cases s <;> simp [reIm]

/-- The Krawczyk/Neumann enclosure in the checker's form `K·z = −r`, `|C·(K·x̃ + r)| ≤ R`. -/
theorem encl_solve {m : ℕ} (K C Bm : Matrix (Fin m) (Fin m) ℝ) (r xt w R : Fin m → ℝ) (q : ℝ)
    (hw : ∀ i, 0 < w i) (hq : q < 1) (hB : ∀ i k, |(1 - C * K) i k| ≤ Bm i k)
    (hR : ∀ i, |(C *ᵥ (K *ᵥ xt + r)) i| ≤ R i)
    (hBq : ∀ i, (Bm *ᵥ w) i ≤ q * w i) (hself : ∀ i, R i + (Bm *ᵥ w) i ≤ w i) :
    ∃ z, IsUnit K ∧ K *ᵥ z = -r ∧ ∀ i, |z i - xt i| ≤ w i := by
  obtain ⟨hU, hbd⟩ := linsolve_enclosure K C Bm (-r) xt w R q hw hq hB
    (by simpa [sub_neg_eq_add] using hR) hBq hself
  refine ⟨K⁻¹ *ᵥ -r, hU, ?_, hbd⟩
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det K).mp hU), Matrix.one_mulVec]

/-- The complex system of the broken netlist at `x` (strict guards) gives `LoopGainAt`. -/
theorem loopGainAt_of_acM (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : Guards N p regs x)
    (ω : ℝ) (xc : Fin n → ℂ)
    (hU : IsUnit (acM (jacM (N.breakAt dev) (p.snocExt (x g)) regs x) (capM N) ω))
    (hsys : acM (jacM (N.breakAt dev) (p.snocExt (x g)) regs x) (capM N) ω *ᵥ xc =
      fun i => -((extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) i : ℝ) : ℂ)) :
    LoopGainAt N p x dev ω (-xc g) := by
  obtain ⟨b, hbdef⟩ : ∃ b, b = extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) :=
    ⟨_, rfl⟩
  rw [← hbdef] at hsys
  have hG' := guards_breakAt hg p regs x hG
  have hF : HasFDerivAt (residualBrk N p dev (x g))
      (fderiv ℝ (residualTag (N.breakAt dev) (p.snocExt (x g)) regs) x) x :=
    residual_hasFDerivAt (N.breakAt dev) (p.snocExt (x g)) regs x hG'
  have hD : HasDerivAt (fun vt => residualBrk N p dev vt x) b (x g) := by
    have h0 : HasDerivAt (fun u => residual (N.breakAt dev)
        ((p.snocExt (x g)).setExt (Fin.last nx) u) x) b
        ((p.snocExt (x g)).ext (Fin.last nx)) := by
      rw [hbdef]
      exact residual_ext_hasDerivAt (N.breakAt dev) (p.snocExt (x g)) regs (Fin.last nx) x hG'
    have hfun : (fun u => residual (N.breakAt dev)
        ((p.snocExt (x g)).setExt (Fin.last nx) u) x) = fun vt => residualBrk N p dev vt x := by
      funext u; simp [residualBrk, Params.snocExt_setExt_last]
    rw [hfun, Params.snocExt_last] at h0
    exact h0
  exact ⟨g, hg, _, b, xc, hF, hD, hU, hsys, rfl⟩

/-! ## Slices: `ω` and `μ = 1/ω` -/

/-- A slice's coordinate: `ω` (rad/s) or `μ = 1/ω` (s/rad). -/
inductive SliceKind
  | omega
  | mu
  deriving DecidableEq

/-- The real `2n` matrix of a slice at coordinate `s`: `[[M, −sC], [sC, M]]` for an `ω` slice,
`[[C, sM], [−sM, C]]` (`blkM C (−M) s`) for a `μ` slice. -/
def pmK : SliceKind → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ →
    Matrix (Fin (n + n)) (Fin (n + n)) ℝ
  | .omega, M, C, s => blkF M C s
  | .mu, M, C, s => blkF C (-M) s

/-- The right-hand side `r` of a slice (`K·z = −r`): `(b, 0)` for `ω`, `(0, −s·b)` for `μ`. -/
def pmR : SliceKind → (Fin n → ℝ) → ℝ → Fin (n + n) → ℝ
  | .omega, b, _ => blkR b
  | .mu, b, s => blkRmu b s

/-- The angular frequency of coordinate `s`. -/
noncomputable def pmOmega : SliceKind → ℝ → ℝ
  | .omega, s => s
  | .mu, s => s⁻¹

/-- The two enclosure bounds for `K·z = −r`: `|I − C·K| ≤ Bm` and `|C·(K·x̃ + r)| ≤ R`. -/
def EnclBounds {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) (Cp : Matrix (Fin m) (Fin m) ℝ)
    (xt : Fin m → ℝ) (Bm : Matrix (Fin m) (Fin m) ℝ) (R : Fin m → ℝ) : Prop :=
  (∀ i k, |(1 - Cp * K) i k| ≤ Bm i k) ∧ ∀ i, |(Cp *ᵥ (K *ᵥ xt + r)) i| ≤ R i

/-- **Point version for a slice.** Strict guards at `x`, the enclosure bounds of the slice's
system at coordinate `s` (and `s > 0` for a `μ` slice) ⇒ the loop gain at `ω = pmOmega kind s`
exists and its real and imaginary parts lie within `w` of `−x̃`. -/
theorem loopGainAt_of_slice (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : Guards N p regs x)
    (kind : SliceKind) (s : ℝ) (hs : kind = .mu → 0 < s) (Fc : FreqCert n)
    (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ) (hw : ∀ i, 0 < Fc.w i)
    (hq : Fc.q < 1) (hBq : ∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i)
    (hself : ∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i)
    (hb : EnclBounds (pmK kind (jacM (N.breakAt dev) (p.snocExt (x g)) regs x) (capM N) s)
      (pmR kind (extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)) s)
      Fc.C Fc.xt Bm R) :
    ∃ T, LoopGainAt N p x dev (pmOmega kind s) T ∧ |T.re - -Fc.xt (reIx g)| ≤ Fc.w (reIx g) ∧
      |T.im - -Fc.xt (imIx g)| ≤ Fc.w (imIx g) := by
  set M := jacM (N.breakAt dev) (p.snocExt (x g)) regs x
  set b := extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)
  obtain ⟨hB, hR⟩ := hb
  obtain ⟨z, hU, hz, hbd⟩ := encl_solve _ Fc.C Bm _ Fc.xt Fc.w R Fc.q hw hq hB hR hBq hself
  have key : ∃ xc : Fin n → ℂ, IsUnit (acM M (capM N) (pmOmega kind s)) ∧
      acM M (capM N) (pmOmega kind s) *ᵥ xc = (fun i => -(b i : ℂ)) ∧
      ∀ i, (xc i).re = z (reIx i) ∧ (xc i).im = z (imIx i) := by
    cases kind with
    | omega => exact acM_of_blkF M (capM N) s b z hU hz
    | mu =>
      have hs' := hs rfl
      have hz' : blkF (capM N) (-M) s *ᵥ z = reIm (fun i => ((s * b i : ℝ) : ℂ) * I) ∘
          blkE.symm := by
        rw [← neg_blkRmu]; exact hz
      obtain ⟨xc, hUc, hsc, hp⟩ := acM_of_blkF_gen (capM N) (-M) s _ z hU hz'
      have hiff := acM_mu_iff M (capM N) (mul_inv_cancel₀ hs'.ne') b xc
      exact ⟨xc, hiff.1.mpr hUc, hiff.2.mpr hsc, hp⟩
  obtain ⟨xc, hUa, hsys, hparts⟩ := key
  refine ⟨-xc g, loopGainAt_of_acM N p dev hg regs x hG _ xc hUa hsys, ?_, ?_⟩
  · rw [Complex.neg_re, (hparts g).1, show -z (reIx g) - -Fc.xt (reIx g) =
      -(z (reIx g) - Fc.xt (reIx g)) by ring, abs_neg]
    exact hbd _
  · rw [Complex.neg_im, (hparts g).2, show -z (imIx g) - -Fc.xt (imIx g) =
      -(z (imIx g) - Fc.xt (imIx g)) by ring, abs_neg]
    exact hbd _

/-- **What a passing phase-margin slice means** (loop broken at `dev`, margin `arctan t`), for
the DC leaf certificate `L` on the parameter box `B`; `Fc.lo`, `Fc.hi` bound the slice
coordinate (`ω` or `μ`, by `kind`). `Bm`, `R` are constant over the slice. With
`x = c(p) + y`, `p ∈ B`, `y` in the DC tube, `s ∈ [lo, hi]`: `M'`, `b` as in `FreqLeafSem`
(broken netlist at `p.snocExt (x g)`), `Cc = capM N`, and `EnclBounds` hold for
`pmK kind M' Cc s`, `pmR kind b s`. Verdict: `PMVerdict t` on the enclosure of `T = −x_g`
(`Re T ∈ [−x̃_r − w_r, −x̃_r + w_r]`, `r = reIx g`; `Im T` likewise at `imIx g`). -/
def PMSliceSem (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (t : ℚ) (kind : SliceKind) (Fc : FreqCert n) : Prop :=
  (∀ i, 0 < Fc.w i) ∧ Fc.q < 1 ∧
  ∃ (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ),
    (∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) ∧ (∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i) ∧
    ∃ g, N.brkGate dev = some g ∧
      PMVerdict t (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g))
        (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ∧
      ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, ∀ s, Fc.lo ≤ s → s ≤ Fc.hi →
        EnclBounds
          (pmK kind (jacM (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y)) (capM N) s)
          (pmR kind (extDer (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y) (Fin.last nx)) s) Fc.C Fc.xt Bm R

/-- A passing slice at a point of the DC tube where the guards hold: at every coordinate `s` of
the slice (`s > 0` for `μ`) the loop gain exists and meets the phase condition. -/
theorem pm_slice_of_leaf (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (t : ℚ) (kind : SliceKind) (Fc : FreqCert n)
    (h : PMSliceSem N dev B L t kind Fc) (p : Params nx) (hp : B.Mem p.toVec) (y : Fin n → ℝ)
    (hy : y ∈ tube L.w) (hG : Guards N p L.regs (L.centre N.T0 p + y)) (s : ℝ)
    (hlo : Fc.lo ≤ s) (hhi : s ≤ Fc.hi) (hs : kind = .mu → 0 < s) :
    ∃ T, LoopGainAt N p (L.centre N.T0 p + y) dev (pmOmega kind s) T ∧
      (1 ≤ ‖T‖ → Real.arctan (t : ℝ) ≤ |arg (-T)|) := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, g, hg, hv, hall⟩ := h
  obtain ⟨T, hT, hre, him⟩ := loopGainAt_of_slice N p dev hg L.regs _ hG kind s hs Fc Bm R hw hq
    hBq hself (hall p hp y hy s hlo hhi)
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  exact ⟨T, hT, pm_of_verdict ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hv⟩

/-- **Slices to `MeetsPM`.** Passing `ω` slices chaining from `0` to `ω_e > 0` and passing `μ`
slices chaining from `0` to `μ_e` with `μ_e·ω_e ≥ 1` (same DC leaf, `dev` and `t`), at a point
of the DC tube where the guards hold. -/
theorem meetsPM_of_slices (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (t : ℚ) (Sω Sμ : List (FreqCert n))
    (hSω : ∀ Fc ∈ Sω, PMSliceSem N dev B L t .omega Fc)
    (hSμ : ∀ Fc ∈ Sμ, PMSliceSem N dev B L t .mu Fc) (ωe μe : ℝ) (hωe : 0 < ωe)
    (hμe : 1 ≤ μe * ωe) (hcω : SliceChain 0 (Sω.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hcμ : SliceChain 0 (Sμ.map fun Fc => (Fc.lo, Fc.hi)) μe) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : Guards N p L.regs (L.centre N.T0 p + y)) (ht : 0 < t) :
    MeetsPM N p (L.centre N.T0 p + y) dev t := by
  refine ⟨ht, fun ω hω => ?_⟩
  by_cases hle : ω ≤ ωe
  · obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 ωe hcω ω hω hle
    obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
    exact pm_slice_of_leaf N dev B L t .omega Fc (hSω Fc hFc) p hp y hy hG ω hlo hhi
      (fun h => nomatch h)
  · obtain ⟨hpos, hinv⟩ := inv_mem_tail hωe hμe (not_le.mp hle)
    obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 μe hcμ ω⁻¹ hpos.le hinv
    obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
    have := pm_slice_of_leaf N dev B L t .mu Fc (hSμ Fc hFc) p hp y hy hG ω⁻¹ hlo hhi
      (fun _ => hpos)
    simpa only [pmOmega, inv_inv] using this

/-- **Leaf theorem with the phase margin.** DC contract `LeafSem` and passing slices as in
`meetsPM_of_slices` ⇒ for every `p` in the box, the leaf's DC solution (in the tube, meeting the
specs, isolated within `Sp.rad`) meets `MeetsPM … t`. -/
theorem pm_of_leaf (N : Netlist n r nx) (Sp : Spec n) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : LeafSem N Sp B L) (t : ℚ) (Sω Sμ : List (FreqCert n))
    (hSω : ∀ Fc ∈ Sω, PMSliceSem N dev B L t .omega Fc)
    (hSμ : ∀ Fc ∈ Sμ, PMSliceSem N dev B L t .mu Fc) (ωe μe : ℝ) (hωe : 0 < ωe)
    (hμe : 1 ≤ μe * ωe) (hcω : SliceChain 0 (Sω.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hcμ : SliceChain 0 (Sμ.map fun Fc => (Fc.lo, Fc.hi)) μe) (p : Params nx)
    (hp : B.Mem p.toVec) (ht : 0 < t) :
    ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsPM N p v dev t := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tube N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  have hty := (hall p hp).2 y hy
  refine ⟨L.centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsPM_of_slices N dev B L t Sω Sμ hSω hSμ ωe μe hωe hμe hcω hcμ p hp y hy hty.1 ht⟩
  have hy' : v' - L.centre N.T0 p ∈ tube L.w := by
    refine mem_tube_of_near L.w y (v' - L.centre N.T0 p) L.η hin fun i => ?_
    have := hnear i
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply]
    calc |v' i - L.centre N.T0 p i - y i| = |v' i - (L.centre N.T0 p i + y i)| := by ring_nf
      _ ≤ ((Sp.rad i : ℚ) : ℝ) := this
      _ ≤ L.η * L.w i := hrad i
  have := huniq _ hy' (by simpa using hv')
  rw [← this]; simp

end Net
