import AnalogLean.Net.FreqPM
import AnalogLean.Net.FreqS2Lemmas

/-!
# Phase margin with gate capacitances and a rotated right-hand side (stage S3, spec §13.11)

Checker-independent lemmas for the phase-margin (S3) checker (`NetCheck/FreqPM.lean`), over the
intrinsic gate capacitances of stage S2 (`AnalogLean/Net/FreqS2.lean`):

* `rotR a b v`: the real `2n` vector of `(a − jb)·z` for the complex `z` with real parts
  `v (reIx i)` and imaginary parts `v (imIx i)`; `rotR 1 0 v = v`.
* `loopGainAtC_of_slice_rot`: enclosure bounds of a slice's system (`ω` or `μ`, capacitance `C`
  given) with the right-hand side rotated by `(a − jb)` ⇒ the loop gain `T` exists and
  `(a − jb)·T` lies in the box `−x̃ ± w` at the gate node.
* `PMVerdictRot`, `pm_of_verdict_rot`: `|(a − jb)T|²_hi < a² + b²`, or one sector condition at
  the four corners of the box mapped by `(a + jb)` ⇒ `1 ≤ ‖T‖ → arctan t ≤ |arg(−T)|`.
* `PMSliceSem2` (a passing slice: the axis verdict or the rotated one, for every `C` in the box
  `Cc ± Cr`), `pm2_slice_of_leaf`, `meetsPM2_of_slices`.
-/

namespace Net

open NetCheck Matrix Complex

variable {n r nx : ℕ}

/-! ## The rotation -/

/-- The complex vector of a real `2n` vector (real parts first). -/
def cpx (v : Fin (n + n) → ℝ) : Fin n → ℂ := fun i => ⟨v (reIx i), v (imIx i)⟩

/-- `(a − jb)·z` as a real `2n` vector. -/
noncomputable def rotR (a b : ℝ) (v : Fin (n + n) → ℝ) : Fin (n + n) → ℝ :=
  reIm (fun i => ((a : ℂ) - (b : ℂ) * I) * cpx v i) ∘ blkE.symm

theorem blkE_symm_re (i : Fin n) : (blkE (n := n)).symm (reIx i) = Sum.inl i :=
  finSumFinEquiv_symm_apply_castAdd i

theorem blkE_symm_im (i : Fin n) : (blkE (n := n)).symm (imIx i) = Sum.inr i :=
  finSumFinEquiv_symm_apply_natAdd i

theorem rotR_re (a b : ℝ) (v : Fin (n + n) → ℝ) (i : Fin n) :
    rotR a b v (reIx i) = a * v (reIx i) + b * v (imIx i) := by
  simp only [rotR, Function.comp_apply, blkE_symm_re, reIm, Sum.elim_inl, cpx]
  simp [Complex.mul_re]

theorem rotR_im (a b : ℝ) (v : Fin (n + n) → ℝ) (i : Fin n) :
    rotR a b v (imIx i) = a * v (imIx i) - b * v (reIx i) := by
  simp only [rotR, Function.comp_apply, blkE_symm_im, reIm, Sum.elim_inr, cpx]
  simp [Complex.mul_im]
  ring

/-- Every index of `Fin (n + n)` is a real or an imaginary index. -/
theorem fin_add_cases (j : Fin (n + n)) : (∃ i, j = reIx i) ∨ ∃ i, j = imIx i := by
  refine Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) j

theorem rotR_one_zero (v : Fin (n + n) → ℝ) : rotR 1 0 v = v := by
  funext j
  rcases fin_add_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [rotR_re]; ring
  · rw [rotR_im]; ring

theorem rotR_neg (a b : ℝ) (v : Fin (n + n) → ℝ) : rotR a b (-v) = -rotR a b v := by
  funext j
  rcases fin_add_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [rotR_re, Pi.neg_apply]; ring
  · simp only [rotR_im, Pi.neg_apply]; ring

theorem cpx_reIm (y : Fin n → ℂ) : cpx (reIm y ∘ blkE.symm) = y := by
  funext i
  apply Complex.ext
  · show reIm y (blkE.symm (reIx i)) = _
    rw [blkE_symm_re]; rfl
  · show reIm y (blkE.symm (imIx i)) = _
    rw [blkE_symm_im]; rfl

theorem rotR_reIm (a b : ℝ) (y : Fin n → ℂ) :
    rotR a b (reIm y ∘ blkE.symm) = reIm (fun i => ((a : ℂ) - (b : ℂ) * I) * y i) ∘ blkE.symm := by
  simp only [rotR, cpx_reIm]

theorem neg_blkR (b : Fin n → ℝ) : -blkR b = reIm (fun i => -(b i : ℂ)) ∘ blkE.symm := by
  funext j
  simp only [blkR, Function.comp_apply, Pi.neg_apply]
  generalize blkE.symm j = s
  cases s <;> simp [reIm]

/-! ## The loop gain from a rotated slice system -/

/-- `LoopGainAt` with a given `C` from the complex system (as `loopGainAt_of_acM`). -/
theorem loopGainAtC_of_acM (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : Guards N p regs x)
    (C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (xc : Fin n → ℂ)
    (hU : IsUnit (acM (jacM (N.breakAt dev) (p.snocExt (x g)) regs x) C ω))
    (hsys : acM (jacM (N.breakAt dev) (p.snocExt (x g)) regs x) C ω *ᵥ xc =
      fun i => -((extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) i : ℝ) : ℂ)) :
    LoopGainAtC N p x dev C ω (-xc g) := by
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

/-- The complex system of a slice (`ω`, or `μ` with `s > 0`) from the real one with a rotated
right-hand side: `K·z = −rotR a b r` ⇒ `(M + jωC)·x = (a − jb)·(−b)` with `x` read off `z`. -/
theorem acM_of_slice_rot (M C : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (kind : SliceKind)
    (s : ℝ) (hs : kind = .mu → 0 < s) (a bb : ℝ) (z : Fin (n + n) → ℝ)
    (hU : IsUnit (pmK kind M C s)) (hz : pmK kind M C s *ᵥ z = -rotR a bb (pmR kind b s)) :
    ∃ xc : Fin n → ℂ, IsUnit (acM M C (pmOmega kind s)) ∧
      acM M C (pmOmega kind s) *ᵥ xc = (fun i => ((a : ℂ) - (bb : ℂ) * I) * -(b i : ℂ)) ∧
      ∀ i, (xc i).re = z (reIx i) ∧ (xc i).im = z (imIx i) := by
  rw [← rotR_neg] at hz
  cases kind with
  | omega =>
    simp only [pmK, pmR, pmOmega] at hU hz ⊢
    rw [neg_blkR, rotR_reIm] at hz
    exact acM_of_blkF_gen M C s _ z hU hz
  | mu =>
    have hs' := hs rfl
    simp only [pmK, pmR, pmOmega] at hU hz ⊢
    rw [neg_blkRmu, rotR_reIm] at hz
    obtain ⟨xc, hUc, hsc, hp⟩ := acM_of_blkF_gen C (-M) s _ z hU hz
    have hμ : s * s⁻¹ = 1 := mul_inv_cancel₀ hs'.ne'
    have hk := acM_mu M C hμ
    have hc : (-((s : ℂ) * I)) ≠ 0 := by
      simp [hs'.ne', Complex.I_ne_zero]
    refine ⟨xc, ?_, ?_, hp⟩
    · rw [hk, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul] at hUc
      rw [Matrix.isUnit_iff_isUnit_det]
      rw [isUnit_iff_ne_zero] at hUc ⊢
      exact right_ne_zero_of_mul hUc
    · rw [hk, Matrix.smul_mulVec] at hsc
      apply smul_right_injective _ hc
      dsimp only
      rw [hsc]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination

/-- **Point version for a rotated slice.** Strict guards at `x`, capacitance `C`, the enclosure
bounds of the slice's system with right-hand side `rotR a b r` (`a² + b² > 0`) ⇒ the loop gain
`T` at `ω = pmOmega kind s` exists and `(a − jb)·T` lies within `w` of `−x̃` at the gate. -/
theorem loopGainAtC_of_slice_rot (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : Guards N p regs x)
    (C : Matrix (Fin n) (Fin n) ℝ) (kind : SliceKind) (s : ℝ) (hs : kind = .mu → 0 < s)
    (a bb : ℝ) (hab : 0 < a ^ 2 + bb ^ 2) (Fc : FreqCert n)
    (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ) (hw : ∀ i, 0 < Fc.w i)
    (hq : Fc.q < 1) (hBq : ∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i)
    (hself : ∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i)
    (hb : EnclBounds (pmK kind (jacM (N.breakAt dev) (p.snocExt (x g)) regs x) C s)
      (rotR a bb (pmR kind (extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)) s))
      Fc.C Fc.xt Bm R) :
    ∃ T, LoopGainAtC N p x dev C (pmOmega kind s) T ∧
      |(((a : ℂ) - (bb : ℂ) * I) * T).re - -Fc.xt (reIx g)| ≤ Fc.w (reIx g) ∧
      |(((a : ℂ) - (bb : ℂ) * I) * T).im - -Fc.xt (imIx g)| ≤ Fc.w (imIx g) := by
  set M := jacM (N.breakAt dev) (p.snocExt (x g)) regs x
  set b := extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)
  obtain ⟨hB, hR⟩ := hb
  obtain ⟨z, hU, hz, hbd⟩ := encl_solve _ Fc.C Bm _ Fc.xt Fc.w R Fc.q hw hq hB hR hBq hself
  obtain ⟨xc, hUa, hsys, hparts⟩ := acM_of_slice_rot M C b kind s hs a bb z hU hz
  set c : ℂ := (a : ℂ) - (bb : ℂ) * I with hcdef
  have hc : c ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [hcdef] at h1 h2
    rw [h1, h2] at hab
    norm_num at hab
  have hsys0 : acM M C (pmOmega kind s) *ᵥ (c⁻¹ • xc) = fun i => -(b i : ℂ) := by
    rw [Matrix.mulVec_smul, hsys]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨-(c⁻¹ • xc) g, loopGainAtC_of_acM N p dev hg regs x hG C _ _ hUa hsys0, ?_, ?_⟩
  · have e : c * -(c⁻¹ • xc) g = -xc g := by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e, Complex.neg_re, (hparts g).1, show -z (reIx g) - -Fc.xt (reIx g) =
      -(z (reIx g) - Fc.xt (reIx g)) by ring, abs_neg]
    exact hbd _
  · have e : c * -(c⁻¹ • xc) g = -xc g := by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e, Complex.neg_im, (hparts g).2, show -z (imIx g) - -Fc.xt (imIx g) =
      -(z (imIx g) - Fc.xt (imIx g)) by ring, abs_neg]
    exact hbd _

/-! ## The rotated verdict -/

/-- A linear function positive at the four corners of a box is positive on it. -/
theorem lin_pos_of_corners {α β lr hr li hi X Y : ℝ} (hX : lr ≤ X ∧ X ≤ hr) (hY : li ≤ Y ∧ Y ≤ hi)
    (h1 : 0 < α * lr + β * li) (h2 : 0 < α * lr + β * hi) (h3 : 0 < α * hr + β * li)
    (h4 : 0 < α * hr + β * hi) : 0 < α * X + β * Y := by
  rcases le_total 0 α with ha | ha <;> rcases le_total 0 β with hb | hb
  · nlinarith [mul_le_mul_of_nonneg_left hX.1 ha, mul_le_mul_of_nonneg_left hY.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hX.1 ha, mul_le_mul_of_nonpos_left hY.2 hb]
  · nlinarith [mul_le_mul_of_nonpos_left hX.2 ha, mul_le_mul_of_nonneg_left hY.1 hb]
  · nlinarith [mul_le_mul_of_nonpos_left hX.2 ha, mul_le_mul_of_nonpos_left hY.2 hb]

/-- The rotated verdict on the box `[lr, hr] × [li, hi]` of `(a − jb)·T`: `|(a − jb)T|²_hi <
a² + b²` (`‖T‖ < 1`), or at the four corners `(X, Y)` the point `(aX − bY, aY + bX)` (a positive
multiple of `T`) satisfies one sector condition. -/
def PMVerdictRot (t : ℚ) (a b lr hr li hi : ℝ) : Prop :=
  magHi lr hr + magHi li hi < a ^ 2 + b ^ 2 ∨
    (0 < (a * lr - b * li) * t + (a * li + b * lr) ∧ 0 < (a * lr - b * hi) * t + (a * hi + b * lr) ∧
      0 < (a * hr - b * li) * t + (a * li + b * hr) ∧ 0 < (a * hr - b * hi) * t + (a * hi + b * hr)) ∨
    (0 < (a * lr - b * li) * t - (a * li + b * lr) ∧ 0 < (a * lr - b * hi) * t - (a * hi + b * lr) ∧
      0 < (a * hr - b * li) * t - (a * li + b * hr) ∧ 0 < (a * hr - b * hi) * t - (a * hi + b * hr))

theorem pm_of_verdict_rot {T : ℂ} {t : ℚ} {a b lr hr li hi : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (hre : lr ≤ (((a : ℂ) - (b : ℂ) * I) * T).re ∧ (((a : ℂ) - (b : ℂ) * I) * T).re ≤ hr)
    (him : li ≤ (((a : ℂ) - (b : ℂ) * I) * T).im ∧ (((a : ℂ) - (b : ℂ) * I) * T).im ≤ hi)
    (hv : PMVerdictRot t a b lr hr li hi) :
    1 ≤ ‖T‖ → Real.arctan (t : ℝ) ≤ |arg (-T)| := by
  intro h1
  rcases lt_or_ge (t : ℝ) 0 with ht | ht
  · exact (Real.arctan_lt_zero.mpr ht).le.trans (abs_nonneg _)
  set X := (((a : ℂ) - (b : ℂ) * I) * T).re with hX
  set Y := (((a : ℂ) - (b : ℂ) * I) * T).im with hY
  have eX : X = a * T.re + b * T.im := by simp [hX, Complex.mul_re]
  have eY : Y = a * T.im - b * T.re := by simp [hY, Complex.mul_im]; ring
  rcases hv with hm | hs | hs
  · -- `‖T‖ < 1`
    exfalso
    have hX2 := sq_le_magHi hre.1 hre.2
    have hY2 := sq_le_magHi him.1 him.2
    have hn : ‖T‖ ^ 2 = T.re ^ 2 + T.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hXY : X ^ 2 + Y ^ 2 = (a ^ 2 + b ^ 2) * (T.re ^ 2 + T.im ^ 2) := by rw [eX, eY]; ring
    have h1' : 1 ≤ ‖T‖ ^ 2 := by nlinarith [norm_nonneg T]
    nlinarith
  · obtain ⟨c1, c2, c3, c4⟩ := hs
    have hpos := lin_pos_of_corners (α := a * (t : ℝ) + b) (β := a - b * t) hre him
      (by linarith) (by linarith) (by linarith) (by linarith)
    have key : (a * (t : ℝ) + b) * X + (a - b * t) * Y =
        (a ^ 2 + b ^ 2) * (T.re * t + T.im) := by rw [eX, eY]; ring
    have hT : 0 < T.re * t + T.im := by
      rw [key] at hpos; exact pos_of_mul_pos_right hpos hab.le
    exact (arctan_lt_abs_arg_neg (Or.inl hT)).2.le
  · obtain ⟨c1, c2, c3, c4⟩ := hs
    have hpos := lin_pos_of_corners (α := a * (t : ℝ) - b) (β := -(a + b * t)) hre him
      (by linarith) (by linarith) (by linarith) (by linarith)
    have key : (a * (t : ℝ) - b) * X + -(a + b * t) * Y =
        (a ^ 2 + b ^ 2) * (T.re * t - T.im) := by rw [eX, eY]; ring
    have hT : 0 < T.re * t - T.im := by
      rw [key] at hpos; exact pos_of_mul_pos_right hpos hab.le
    exact (arctan_lt_abs_arg_neg (Or.inr hT)).2.le

/-! ## What a passing slice means, S2 -/

/-- **What a passing phase-margin slice means, S2**: as `PMSliceSem`, for every capacitance
matrix `C` in the box `Cc ± Cr`, and with the verdict either the axis one (`PMVerdict` on the box
of `T`) or the rotated one: integers `a, b` (`a² + b² > 0`), a second enclosure `Fr` (same `Bm`)
of the system with right-hand side `rotR a b r`, and `PMVerdictRot` on the box of `(a − jb)·T`. -/
def PMSliceSem2 (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (t : ℚ) (kind : SliceKind) (Fc : FreqCert n) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 < Fc.w i) ∧ Fc.q < 1 ∧
  ∃ (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ),
    (∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) ∧ (∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i) ∧
    ∃ g, N.brkGate dev = some g ∧
      (∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, ∀ s, Fc.lo ≤ s → s ≤ Fc.hi →
        ∀ C, InCapBox Cc Cr C →
        EnclBounds
          (pmK kind (jacM (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y)) C s)
          (pmR kind (extDer (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y) (Fin.last nx)) s) Fc.C Fc.xt Bm R) ∧
      (PMVerdict t (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g))
          (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ∨
        ∃ (a b : ℝ) (Fr : FreqCert n) (Rr : Fin (n + n) → ℝ), 0 < a ^ 2 + b ^ 2 ∧
          (∀ i, 0 < Fr.w i) ∧ Fr.q < 1 ∧ (∀ i, (Bm *ᵥ Fr.w) i ≤ Fr.q * Fr.w i) ∧
          (∀ i, Rr i + (Bm *ᵥ Fr.w) i ≤ Fr.w i) ∧
          PMVerdictRot t a b (-Fr.xt (reIx g) - Fr.w (reIx g)) (-Fr.xt (reIx g) + Fr.w (reIx g))
            (-Fr.xt (imIx g) - Fr.w (imIx g)) (-Fr.xt (imIx g) + Fr.w (imIx g)) ∧
          ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, ∀ s, Fc.lo ≤ s → s ≤ Fc.hi →
            ∀ C, InCapBox Cc Cr C →
            EnclBounds
              (pmK kind (jacM (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
                (L.centre N.T0 p + y)) C s)
              (rotR a b (pmR kind (extDer (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g))
                L.regs (L.centre N.T0 p + y) (Fin.last nx)) s)) Fr.C Fr.xt Bm Rr)

/-- A passing S2 slice at a point of the DC tube where the guards hold, for `C` in the box. -/
theorem pm2_slice_of_leaf (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (t : ℚ) (kind : SliceKind) (Fc : FreqCert n)
    (Cc Cr : Matrix (Fin n) (Fin n) ℝ) (h : PMSliceSem2 N dev B L t kind Fc Cc Cr)
    (p : Params nx) (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : Guards N p L.regs (L.centre N.T0 p + y)) (s : ℝ) (hlo : Fc.lo ≤ s) (hhi : s ≤ Fc.hi)
    (hs : kind = .mu → 0 < s) (C : Matrix (Fin n) (Fin n) ℝ) (hC : InCapBox Cc Cr C) :
    ∃ T, LoopGainAtC N p (L.centre N.T0 p + y) dev C (pmOmega kind s) T ∧
      (1 ≤ ‖T‖ → Real.arctan (t : ℝ) ≤ |arg (-T)|) := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, g, hg, hall, hv⟩ := h
  rcases hv with hv | ⟨a, b, Fr, Rr, hab, hwr, hqr, hBqr, hselfr, hvr, hallr⟩
  · have hb := hall p hp y hy s hlo hhi C hC
    rw [← rotR_one_zero (pmR kind _ s)] at hb
    obtain ⟨T, hT, hre, him⟩ := loopGainAtC_of_slice_rot N p dev hg L.regs _ hG C kind s hs 1 0
      (by norm_num) Fc Bm R hw hq hBq hself hb
    have e : ((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I = 1 := by simp
    rw [e, one_mul] at hre him
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    exact ⟨T, hT, pm_of_verdict ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hv⟩
  · obtain ⟨T, hT, hre, him⟩ := loopGainAtC_of_slice_rot N p dev hg L.regs _ hG C kind s hs a b
      hab Fr Bm Rr hwr hqr hBqr hselfr (hallr p hp y hy s hlo hhi C hC)
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    exact ⟨T, hT, pm_of_verdict_rot hab ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hvr⟩

/-- **Slices to `MeetsPM2`.** As `meetsPM_of_slices`, with S2 slices (same box `Cc ± Cr`), every
admissible capacitance in the box (`hbox`) and the admissible set non-empty (`hne`). -/
theorem meetsPM2_of_slices (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (t : ℚ) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) (Sω Sμ : List (FreqCert n))
    (hSω : ∀ Fc ∈ Sω, PMSliceSem2 N dev B L t .omega Fc Cc Cr)
    (hSμ : ∀ Fc ∈ Sμ, PMSliceSem2 N dev B L t .mu Fc Cc Cr) (ωe μe : ℝ) (hωe : 0 < ωe)
    (hμe : 1 ≤ μe * ωe) (hcω : SliceChain 0 (Sω.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hcμ : SliceChain 0 (Sμ.map fun Fc => (Fc.lo, Fc.hi)) μe) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : Guards N p L.regs (L.centre N.T0 p + y))
    (hbox : ∀ C, CapAdm N p (L.centre N.T0 p + y) C → InCapBox Cc Cr C)
    (hne : ∃ C, CapAdm N p (L.centre N.T0 p + y) C) (ht : 0 < t) :
    MeetsPM2 N p (L.centre N.T0 p + y) dev t := by
  refine ⟨ht, hne, fun C hC ω hω => ?_⟩
  by_cases hle : ω ≤ ωe
  · obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 ωe hcω ω hω hle
    obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
    exact pm2_slice_of_leaf N dev B L t .omega Fc Cc Cr (hSω Fc hFc) p hp y hy hG ω hlo hhi
      (fun h => nomatch h) C (hbox C hC)
  · obtain ⟨hpos, hinv⟩ := inv_mem_tail hωe hμe (not_le.mp hle)
    obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 μe hcμ ω⁻¹ hpos.le hinv
    obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
    have := pm2_slice_of_leaf N dev B L t .mu Fc Cc Cr (hSμ Fc hFc) p hp y hy hG ω⁻¹ hlo hhi
      (fun _ => hpos) C (hbox C hC)
    simpa only [pmOmega, inv_inv] using this

end Net
