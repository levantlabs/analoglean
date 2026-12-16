import AnalogLean.Net.Freq

/-!
# Frequency response, stage S1 (constant capacitances): lemmas independent of the checker's code

* `SliceChain`, `sliceChain_cover`: a list of `ω` slices that chains from `a` to `b` covers
  `[a, b]`.
* `two_pi_mul_le`: a rational `ω_end ≥ 2·3.1416·f` bounds `2πf` (Mathlib's `Real.pi_lt_d4`).
* `magLo`, `one_le_norm_of_encl`: the `|T|²` lower bound from the enclosures of `Re T` and
  `Im T` (`dr = 0` when the interval contains `0`, else the smaller endpoint modulus).
* `FreqCert`, `FreqBounds`, `FreqLeafSem`: what a passing `ω` slice means, in the style of
  `GainLeafSem`: the real `2n` system `[[M', −ωC], [ωC, M']]` (`blkM`, reindexed to
  `Fin (n + n)` with the real parts first, `blkF`) passes the Krawczyk/Neumann enclosure
  (`linsolve_enclosure`) at every parameter point of the box, every point of the DC tube and
  every `ω` of the slice (`ω` is one more box coordinate for the checker), and the enclosure of
  `T = −x_g` has `|T|²_lo ≥ 1`.
* `loopGainAt_of_bounds` (point version), `ugf_slice_of_leaf`, `meetsUGF_of_slices` and
  `ugf_of_leaf`: a DC leaf plus slices that chain from `0` to `ω_end ≥ 2·3.1416·f` give
  `MeetsUGF` at the leaf's DC solution.

The checker (spec §13) establishes `FreqLeafSem` per slice and `SliceChain` per leaf with
exact rational comparisons (`AnalogLean/Net/Sound/Freq.lean`); nothing here depends on how it
does so.
-/

namespace Net

open NetCheck Matrix Complex

variable {n r nx : ℕ}

/-! ## (a) Slices that chain cover the interval -/

/-- The slices `(lo, hi)` chain from `a` to `b`: the first starts at or below `a`, and either
it ends at or above `b` or the rest chains from its end to `b`. The checker's rule (first
`lo = a`, adjacent `hi = lo'`, last `hi ≥ b`) implies it. The empty list chains nothing. -/
def SliceChain : ℝ → List (ℝ × ℝ) → ℝ → Prop
  | _, [], _ => False
  | a, s :: rest, b => s.1 ≤ a ∧ (b ≤ s.2 ∨ SliceChain s.2 rest b)

/-- **Cover.** Every `ω ∈ [a, b]` lies in some slice of a chain from `a` to `b`. -/
theorem sliceChain_cover : ∀ (S : List (ℝ × ℝ)) (a b : ℝ), SliceChain a S b →
    ∀ ω, a ≤ ω → ω ≤ b → ∃ s ∈ S, s.1 ≤ ω ∧ ω ≤ s.2
  | [], _, _, h, _, _, _ => h.elim
  | s :: rest, a, b, ⟨h1, h2⟩, ω, ha, hb => by
    by_cases hs : ω ≤ s.2
    · exact ⟨s, List.mem_cons_self .., h1.trans ha, hs⟩
    · rcases h2 with h2 | h2
      · exact absurd (hb.trans h2) hs
      · obtain ⟨s', hs', h⟩ := sliceChain_cover rest s.2 b h2 ω (not_le.mp hs).le hb
        exact ⟨s', List.mem_cons_of_mem _ hs', h⟩

/-! ## (b) The end frequency bounds `2πf` -/

/-- `π < 3.1416` (Mathlib's `Real.pi_lt_d4`): a rational `ω_end ≥ 2·3.1416·f` bounds `2πf`. -/
theorem two_pi_mul_le {f ωe : ℝ} (hf : 0 ≤ f) (h : 2 * (3.1416 : ℝ) * f ≤ ωe) :
    2 * Real.pi * f ≤ ωe := by
  have := Real.pi_lt_d4
  nlinarith

/-! ## (c) `1 ≤ |T|` from the enclosures of its real and imaginary parts -/

/-- Lower bound of `|a|` over `a ∈ [lo, hi]`: `lo` if `0 < lo`, `−hi` if `hi < 0`, else `0`
(the interval contains `0`). So `|T|²_lo = magLo(Re)² + magLo(Im)²`. -/
noncomputable def magLo (lo hi : ℝ) : ℝ := if 0 < lo then lo else if hi < 0 then -hi else 0

theorem magLo_nonneg (lo hi : ℝ) : 0 ≤ magLo lo hi := by
  unfold magLo; split_ifs <;> linarith

theorem magLo_sq_le {a lo hi : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi) : magLo lo hi ^ 2 ≤ a ^ 2 := by
  unfold magLo
  split_ifs with h1 h2
  · nlinarith
  · nlinarith
  · simpa using sq_nonneg a

/-- **`1 ≤ |T|`.** If `Re T ∈ [lr, hr]`, `Im T ∈ [li, hi]` and
`magLo(lr, hr)² + magLo(li, hi)² ≥ 1`, then `‖T‖ ≥ 1`. -/
theorem one_le_norm_of_encl {T : ℂ} {lr hr li hi : ℝ} (hre : lr ≤ T.re ∧ T.re ≤ hr)
    (him : li ≤ T.im ∧ T.im ≤ hi) (h : 1 ≤ magLo lr hr ^ 2 + magLo li hi ^ 2) : 1 ≤ ‖T‖ := by
  have h2 : 1 ≤ ‖T‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [magLo_sq_le hre.1 hre.2, magLo_sq_le him.1 him.2]
  nlinarith [norm_nonneg T]

/-- Centre/half-width form: `|Re T − tr| ≤ wr`, `|Im T − ti| ≤ wi`. -/
theorem one_le_norm_of_near {T : ℂ} {tr ti wr wi : ℝ} (hre : |T.re - tr| ≤ wr)
    (him : |T.im - ti| ≤ wi) (h : 1 ≤ magLo (tr - wr) (tr + wr) ^ 2 + magLo (ti - wi) (ti + wi) ^ 2) :
    1 ≤ ‖T‖ := by
  have hr := abs_le.mp hre
  have hi := abs_le.mp him
  exact one_le_norm_of_encl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h

/-! ## (d) The real `2n` system on `Fin (n + n)` and the per-slice contract -/

/-- The block index order of the checker: `Re x_i` at `i`, `Im x_i` at `n + i`. -/
abbrev blkE : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv

/-- `[[M, −ωC], [ωC, M]]` on `Fin (n + n)` (real parts first). -/
def blkF (M C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (blkM M C ω).submatrix blkE.symm blkE.symm

/-- A real right-hand side `b` placed in the real rows (imaginary rows `0`). -/
def blkR (b : Fin n → ℝ) : Fin (n + n) → ℝ := Sum.elim b 0 ∘ blkE.symm

/-- Index of `Re x_i` and `Im x_i` in `Fin (n + n)`. -/
abbrev reIx (i : Fin n) : Fin (n + n) := Fin.castAdd n i
abbrev imIx (i : Fin n) : Fin (n + n) := Fin.natAdd n i

/-- Solving the `Fin (n + n)` system solves the complex one: if `blkF M C ω` is invertible and
`blkF·z = −blkR b`, then `acM M C ω` is invertible and the complex `x` with real parts
`z (reIx i)` and imaginary parts `z (imIx i)` solves `acM·x = −b`. -/
theorem acM_of_blkF (M C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (b : Fin n → ℝ)
    (z : Fin (n + n) → ℝ) (hU : IsUnit (blkF M C ω)) (hz : blkF M C ω *ᵥ z = -blkR b) :
    ∃ x : Fin n → ℂ, IsUnit (acM M C ω) ∧ acM M C ω *ᵥ x = (fun i => -(b i : ℂ)) ∧
      ∀ i, (x i).re = z (reIx i) ∧ (x i).im = z (imIx i) := by
  obtain ⟨x, hx⟩ := reIm_surjective (z ∘ blkE)
  have hiff := acM_iff_blk M C ω x (fun i => -(b i : ℂ))
  have hUb : IsUnit (blkM M C ω) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hU ⊢
    simpa [blkF] using hU
  have hsys : blkM M C ω *ᵥ reIm x = reIm (fun i => -(b i : ℂ)) := by
    have h1 := Matrix.submatrix_mulVec_equiv (blkM M C ω) z blkE.symm blkE.symm
    rw [Equiv.symm_symm] at h1
    have h2 : blkM M C ω *ᵥ (z ∘ blkE) = (blkF M C ω *ᵥ z) ∘ blkE := by
      unfold blkF; rw [h1]; funext j; simp
    rw [hx, h2, hz]
    funext j
    cases j <;> simp [blkR, reIm, -finSumFinEquiv_apply_right, -finSumFinEquiv_apply_left]
  refine ⟨x, hiff.1.mpr hUb, hiff.2.mpr hsys, fun i => ⟨?_, ?_⟩⟩
  · have := congrFun hx (Sum.inl i)
    simpa [reIm] using this
  · have := congrFun hx (Sum.inr i)
    simpa [reIm] using this

/-- Certificate data of one `ω` slice in real numbers: preconditioner `C` (approximate inverse
of the `2n` block matrix), approximate solution `xt`, weights `w`, contraction constant `q`
(all on `Fin (n + n)`, real parts first), and the slice `[lo, hi]` of `ω` (rad/s). Untrusted. -/
structure FreqCert (n : ℕ) where
  C : Matrix (Fin (n + n)) (Fin (n + n)) ℝ
  xt : Fin (n + n) → ℝ
  w : Fin (n + n) → ℝ
  q : ℝ
  lo : ℝ
  hi : ℝ

/-- The two enclosure bounds at one point and one `ω`: `|I − C·K| ≤ Bm` and
`|C·(K·x̃ + blkR b)| ≤ R` with `K = blkF M Cc ω`. -/
def FreqBounds (M Cc : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (ω : ℝ) (Fc : FreqCert n)
    (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ) : Prop :=
  (∀ i k, |(1 - Fc.C * blkF M Cc ω) i k| ≤ Bm i k) ∧
    ∀ i, |(Fc.C *ᵥ (blkF M Cc ω *ᵥ Fc.xt + blkR b)) i| ≤ R i

/-- **What a passing `ω` slice means** (UGF, loop broken at `dev`), for the DC leaf
certificate `L` (same centre, tube, region tags) on the parameter box `B`. `Bm` and `R` are
constant over the slice. With `x = c(p) + y`, `p ∈ B`, `y` in the DC tube, `ω ∈ [lo, hi]`:
`M'`, `b` = tagged Jacobian of `N.breakAt dev` at `p.snocExt (x g)` and its derivative in the
test voltage (those of `GainLeafSem`'s loop case), `Cc = capM N` (the original netlist).
Conditions: `w > 0`, `q < 1`, `Bm·w ≤ q·w`, `R + Bm·w ≤ w`, the `FreqBounds`, and
`magLo(Re T)² + magLo(Im T)² ≥ 1` for `T = −x_g`, whose real part lies in
`[−x̃_r − w_r, −x̃_r + w_r]` (`r = reIx g`) and imaginary part likewise (`imIx g`). -/
def FreqLeafSem (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (Fc : FreqCert n) : Prop :=
  (∀ i, 0 < Fc.w i) ∧ Fc.q < 1 ∧
  ∃ (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ),
    (∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) ∧ (∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i) ∧
    ∃ g, N.brkGate dev = some g ∧
      1 ≤ magLo (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g)) ^ 2 +
        magLo (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ^ 2 ∧
      ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, ∀ ω, Fc.lo ≤ ω → ω ≤ Fc.hi →
        FreqBounds (jacM (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y)) (capM N)
          (extDer (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y) (Fin.last nx)) ω Fc Bm R

/-- **Point version.** Where the guards hold strictly and the enclosure bounds hold for the
broken netlist's tagged Jacobian and test-voltage derivative at `x`, the loop gain at `ω`
exists and its real and imaginary parts lie within `w` of `−x̃`. -/
theorem loopGainAt_of_bounds (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : Guards N p regs x)
    (ω : ℝ) (Fc : FreqCert n) (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)
    (R : Fin (n + n) → ℝ) (hw : ∀ i, 0 < Fc.w i) (hq : Fc.q < 1)
    (hBq : ∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) (hself : ∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i)
    (hb : FreqBounds (jacM (N.breakAt dev) (p.snocExt (x g)) regs x) (capM N)
      (extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)) ω Fc Bm R) :
    ∃ T, LoopGainAt N p x dev ω T ∧ |T.re - -Fc.xt (reIx g)| ≤ Fc.w (reIx g) ∧
      |T.im - -Fc.xt (imIx g)| ≤ Fc.w (imIx g) := by
  set M := jacM (N.breakAt dev) (p.snocExt (x g)) regs x with hMdef
  obtain ⟨b, hbdef⟩ : ∃ b, b = extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) :=
    ⟨_, rfl⟩
  rw [← hbdef] at hb
  obtain ⟨hB, hR⟩ := hb
  set K := blkF M (capM N) ω
  obtain ⟨hU, hbd⟩ := linsolve_enclosure K Fc.C Bm (-blkR b) Fc.xt Fc.w R Fc.q hw hq hB
    (by simpa [sub_neg_eq_add] using hR) hBq hself
  have hz : K *ᵥ (K⁻¹ *ᵥ -blkR b) = -blkR b := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det K).mp hU), Matrix.one_mulVec]
  obtain ⟨xc, hUa, hsys, hparts⟩ := acM_of_blkF M (capM N) ω b _ hU hz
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
  refine ⟨-xc g, ⟨g, hg, _, b, xc, hF, hD, hUa, hsys, rfl⟩, ?_, ?_⟩
  · rw [Complex.neg_re, (hparts g).1, show -(K⁻¹ *ᵥ -blkR b) (reIx g) - -Fc.xt (reIx g) =
      -((K⁻¹ *ᵥ -blkR b) (reIx g) - Fc.xt (reIx g)) by ring, abs_neg]
    exact hbd _
  · rw [Complex.neg_im, (hparts g).2, show -(K⁻¹ *ᵥ -blkR b) (imIx g) - -Fc.xt (imIx g) =
      -((K⁻¹ *ᵥ -blkR b) (imIx g) - Fc.xt (imIx g)) by ring, abs_neg]
    exact hbd _

/-- A passing slice, at a point of the DC tube where the guards hold: for every `ω` of the slice
the loop gain exists and has modulus at least `1`. -/
theorem ugf_slice_of_leaf (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (Fc : FreqCert n) (h : FreqLeafSem N dev B L Fc) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : Guards N p L.regs (L.centre N.T0 p + y)) (ω : ℝ) (hlo : Fc.lo ≤ ω) (hhi : ω ≤ Fc.hi) :
    ∃ T, LoopGainAt N p (L.centre N.T0 p + y) dev ω T ∧ 1 ≤ ‖T‖ := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, g, hg, hmag, hall⟩ := h
  obtain ⟨T, hT, hre, him⟩ := loopGainAt_of_bounds N p dev hg L.regs _ hG ω Fc Bm R hw hq hBq
    hself (hall p hp y hy ω hlo hhi)
  exact ⟨T, hT, one_le_norm_of_near hre him hmag⟩

/-- **Slices to `MeetsUGF`.** Passing slices (same DC leaf, same `dev`) whose `ω` intervals chain
from `0` to `ω_end ≥ 2·3.1416·f`, at a point of the DC tube where the guards hold. -/
theorem meetsUGF_of_slices (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (S : List (FreqCert n)) (hS : ∀ Fc ∈ S, FreqLeafSem N dev B L Fc)
    (ωe f : ℝ) (hf : 0 < f) (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (p : Params nx) (hp : B.Mem p.toVec) (y : Fin n → ℝ)
    (hy : y ∈ tube L.w) (hG : Guards N p L.regs (L.centre N.T0 p + y)) :
    MeetsUGF N p (L.centre N.T0 p + y) dev f := by
  refine ⟨hf, fun ω h0 hω => ?_⟩
  obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 ωe hchain ω h0
    (hω.trans (two_pi_mul_le hf.le hend))
  obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
  exact ugf_slice_of_leaf N dev B L Fc (hS Fc hFc) p hp y hy hG ω hlo hhi

/-- **Leaf theorem with the UGF.** DC contract `LeafSem` and passing slices as in
`meetsUGF_of_slices` ⇒ for every `p` in the box, the leaf's DC solution (in the tube, meeting the
specs, isolated within `Sp.rad`) has loop gain of modulus at least `1` up to `f`. -/
theorem ugf_of_leaf (N : Netlist n r nx) (Sp : Spec n) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : LeafSem N Sp B L) (S : List (FreqCert n))
    (hS : ∀ Fc ∈ S, FreqLeafSem N dev B L Fc) (ωe f : ℝ) (hf : 0 < f)
    (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolution N p v ∧ MeetsSpec N Sp p v ∧
      (∀ v', IsDCSolution N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsUGF N p v dev f := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tube N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  have hty := (hall p hp).2 y hy
  refine ⟨L.centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsUGF_of_slices N dev B L S hS ωe f hf hchain hend p hp y hy hty.1⟩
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
