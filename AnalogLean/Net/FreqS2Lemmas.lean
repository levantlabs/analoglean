import AnalogLean.Net.FreqLemmas
import AnalogLean.Net.FreqS2

/-!
# Frequency response, stage S2: the leaf contract with an interval capacitance

The S1 contract `FreqLeafSem` encloses the slice system for the one matrix `capM N`. In S2 the
capacitance is any matrix of the admissible set (`CapAdm`), which the checker encloses by an
entrywise box `Cc ± Cr` built from the leaf's region tags (spec §13.10). This file:

* `InCapBox Cc Cr C`: `|C − Cc| ≤ Cr` entrywise;
* `FreqLeafSem2`: `FreqLeafSem` with `FreqBounds` required for EVERY `C` in the box (`Bm`, `R`
  constant over the slice, the tube, the parameter box and the box of `C`);
* `loopGainAtC_of_bounds`, `ugf2_slice_of_leaf`, `meetsUGF2_of_slices`: the S1 chain with `C`
  given, ending in `MeetsUGF2` from two facts at the point: every admissible `C` lies in the box
  (`hbox`), and the admissible set is non-empty (`capAdm_nonempty`);
* `mosRegion_of_guard`: where the strict guard of tag `ρ` holds, `ρ` is the device's region
  (`mosRegion`), so the tags select the Meyer boxes; `capAdm_box`: under `Guards`, every
  admissible `C` lies in `capCc ± capCr` (the real centre and radius matrices of the tags),
  which discharges `hbox`.

How `sliceOk_sound` changes (S1 → S2): `CapOK N C` (the checker's matrix equals `capM N`)
becomes `CapOK2 N regs Cc Cr` (the checker's centre and radius lists equal the real `capCc`,
`capCr` of the tags); `capW_encl` gets the remainder term `ceil(ω_hi·Cr·D)` (for
`0 ≤ ω ≤ ω_hi` and `|C − Cc| ≤ Cr`, `|ω·C − ω·Cc| ≤ ω_hi·Cr`); `sliceA_jok` then gives
`JOK … (blkF M C ω)` for every `C` in the box; everything after it (`B2`, `R3`, the `|T|` test)
consumes `JOK` generically and is unchanged. Its conclusion becomes `FreqLeafSem2 … Cc Cr`.
`checkULeaf_sound` adds `capAdm_box` (from the DC leaf's `Guards` at every tube point) and
`capAdm_nonempty` (from the structure check `cox ≥ 0`, `wl ≥ 0`).
-/

namespace Net

open NetCheck Matrix Complex

variable {n r nx : ℕ}

/-- `C` lies in the entrywise box `Cc ± Cr`. -/
def InCapBox (Cc Cr C : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i k, |C i k - Cc i k| ≤ Cr i k

/-- **What a passing `ω` slice means in S2**: as `FreqLeafSem`, with the enclosure bounds for
every capacitance matrix `C` in the box `Cc ± Cr`. -/
def FreqLeafSem2 (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (Fc : FreqCert n) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 < Fc.w i) ∧ Fc.q < 1 ∧
  ∃ (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ),
    (∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) ∧ (∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i) ∧
    ∃ g, N.brkGate dev = some g ∧
      1 ≤ magLo (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g)) ^ 2 +
        magLo (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ^ 2 ∧
      ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, ∀ ω, Fc.lo ≤ ω → ω ≤ Fc.hi →
        ∀ C, InCapBox Cc Cr C →
          FreqBounds (jacM (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
              (L.centre N.T0 p + y)) C
            (extDer (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
              (L.centre N.T0 p + y) (Fin.last nx)) ω Fc Bm R

/-- **Point version, `C` given** (the proof of `loopGainAt_of_bounds` with `capM N` replaced by
`C`). -/
theorem loopGainAtC_of_bounds (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : Guards N p regs x)
    (C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (Fc : FreqCert n)
    (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)
    (R : Fin (n + n) → ℝ) (hw : ∀ i, 0 < Fc.w i) (hq : Fc.q < 1)
    (hBq : ∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) (hself : ∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i)
    (hb : FreqBounds (jacM (N.breakAt dev) (p.snocExt (x g)) regs x) C
      (extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)) ω Fc Bm R) :
    ∃ T, LoopGainAtC N p x dev C ω T ∧ |T.re - -Fc.xt (reIx g)| ≤ Fc.w (reIx g) ∧
      |T.im - -Fc.xt (imIx g)| ≤ Fc.w (imIx g) := by
  set M := jacM (N.breakAt dev) (p.snocExt (x g)) regs x with hMdef
  obtain ⟨b, hbdef⟩ : ∃ b, b = extDer (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) :=
    ⟨_, rfl⟩
  rw [← hbdef] at hb
  obtain ⟨hB, hR⟩ := hb
  set K := blkF M C ω
  obtain ⟨hU, hbd⟩ := linsolve_enclosure K Fc.C Bm (-blkR b) Fc.xt Fc.w R Fc.q hw hq hB
    (by simpa [sub_neg_eq_add] using hR) hBq hself
  have hz : K *ᵥ (K⁻¹ *ᵥ -blkR b) = -blkR b := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det K).mp hU), Matrix.one_mulVec]
  obtain ⟨xc, hUa, hsys, hparts⟩ := acM_of_blkF M C ω b _ hU hz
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

theorem ugf2_slice_of_leaf (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (Fc : FreqCert n) (Cc Cr : Matrix (Fin n) (Fin n) ℝ)
    (h : FreqLeafSem2 N dev B L Fc Cc Cr) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : Guards N p L.regs (L.centre N.T0 p + y)) (ω : ℝ) (hlo : Fc.lo ≤ ω) (hhi : ω ≤ Fc.hi)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : InCapBox Cc Cr C) :
    ∃ T, LoopGainAtC N p (L.centre N.T0 p + y) dev C ω T ∧ 1 ≤ ‖T‖ := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, g, hg, hmag, hall⟩ := h
  obtain ⟨T, hT, hre, him⟩ := loopGainAtC_of_bounds N p dev hg L.regs _ hG C ω Fc Bm R hw hq
    hBq hself (hall p hp y hy ω hlo hhi C hC)
  exact ⟨T, hT, one_le_norm_of_near hre him hmag⟩

/-- **Slices to `MeetsUGF2`.** As `meetsUGF_of_slices`, plus: every admissible capacitance at
the point lies in the box (`hbox`) and the admissible set is non-empty (`hne`). -/
theorem meetsUGF2_of_slices (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) (S : List (FreqCert n))
    (hS : ∀ Fc ∈ S, FreqLeafSem2 N dev B L Fc Cc Cr)
    (ωe f : ℝ) (hf : 0 < f) (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (p : Params nx) (hp : B.Mem p.toVec) (y : Fin n → ℝ)
    (hy : y ∈ tube L.w) (hG : Guards N p L.regs (L.centre N.T0 p + y))
    (hbox : ∀ C, CapAdm N p (L.centre N.T0 p + y) C → InCapBox Cc Cr C)
    (hne : ∃ C, CapAdm N p (L.centre N.T0 p + y) C) :
    MeetsUGF2 N p (L.centre N.T0 p + y) dev f := by
  refine ⟨hf, hne, fun C hC ω h0 hω => ?_⟩
  obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 ωe hchain ω h0
    (hω.trans (two_pi_mul_le hf.le hend))
  obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
  exact ugf2_slice_of_leaf N dev B L Fc Cc Cr (hS Fc hFc) p hp y hy hG ω hlo hhi C (hbox C hC)

/-- **The tags select the Meyer boxes**: where the strict guard of `ρ` holds at the device's
oriented bias, `ρ` is its region (guards force `vds > 0`, so the labelled orientation). -/
theorem mosRegion_of_guard (P : Level1T.Params) (pol : Pol) (T vd vg vs vb : ℝ) (ρ : Region)
    (h : regionGuard P T (orientedBias pol vd vg vs vb) ρ) :
    mosRegion P pol T vd vg vs vb = ρ := by
  have hvds := h.vds_pos
  simp only [orientedBias, Env.Bias.vds] at hvds
  have hfwd : sgn pol * vs ≤ sgn pol * vd := by linarith
  simp only [mosRegion, hfwd, ↓reduceIte, regionOf]
  cases ρ with
  | cutoff =>
    obtain ⟨h1, -⟩ := h
    simp only [orientedBias, Env.Bias.vgs, Env.Bias.vsb] at h1
    simp [h1.le]
  | triode =>
    obtain ⟨h1, h2⟩ := h
    simp only [orientedBias, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb] at h1 h2
    have h3 : ¬ (sgn pol * vg - sgn pol * vs - Level1T.vt P T (sgn pol * vs - sgn pol * vb) ≤ 0) := by
      intro h'
      linarith
    simp [h3, h2]
  | sat =>
    obtain ⟨h1, h2⟩ := h
    simp only [orientedBias, Env.Bias.vgs, Env.Bias.vds, Env.Bias.vsb] at h1 h2
    have h3 : ¬ (sgn pol * vg - sgn pol * vs - Level1T.vt P T (sgn pol * vs - sgn pol * vb) ≤ 0) := by
      intro h'
      linarith
    have h4 : ¬ (sgn pol * vd - sgn pol * vs <
        sgn pol * vg - sgn pol * vs - Level1T.vt P T (sgn pol * vs - sgn pol * vb)) := by
      intro h'
      linarith
    simp [h3, h4]


/-! ## Admissible capacitances lie in the checker's box -/

/-- Centre of a region's Meyer box, `(cgs, cgd, cgb)` (spec §13.10 table). -/
noncomputable def meyerCtr : Region → ℝ → ℝ × ℝ × ℝ
  | .sat, X => (2 / 3 * X, 0, 0)
  | .triode, X => (7 / 12 * X, 1 / 4 * X, 0)
  | .cutoff, X => (1 / 3 * X, 0, 1 / 2 * X)

/-- Radius of a region's Meyer box. -/
noncomputable def meyerRad : Region → ℝ → ℝ × ℝ × ℝ
  | .sat, _ => (0, 0, 0)
  | .triode, X => (1 / 12 * X, 1 / 4 * X, 0)
  | .cutoff, X => (1 / 3 * X, 0, 1 / 2 * X)

theorem meyerAdm_in {ρ : Region} {X a b c : ℝ} (h : MeyerAdm ρ X a b c) :
    |a - (meyerCtr ρ X).1| ≤ (meyerRad ρ X).1 ∧ |b - (meyerCtr ρ X).2.1| ≤ (meyerRad ρ X).2.1 ∧
      |c - (meyerCtr ρ X).2.2| ≤ (meyerRad ρ X).2.2 := by
  cases ρ with
  | sat =>
    obtain ⟨h1, h2, h3⟩ := h
    simp [meyerCtr, meyerRad, h1, h2, h3]
  | triode =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [meyerCtr, meyerRad, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | cutoff =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [meyerCtr, meyerRad, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The radius stamp of one capacitor (spec §13.10: `r` on the diagonal of each free terminal
and off the diagonal when both are free). -/
noncomputable def rstampM (a b : Node n r) (rr : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i k =>
  10 ^ 6 * rr * |nodeW a i - nodeW b i| * |nodeW a k - nodeW b k|

theorem stamp_diff (a b : Node n r) {c c0 rr : ℝ} (h : |c - c0| ≤ rr) (i k : Fin n) :
    |stampM a b c i k - stampM a b c0 i k| ≤ rstampM a b rr i k := by
  have e : stampM a b c i k - stampM a b c0 i k =
      10 ^ 6 * (c - c0) * (nodeW a i - nodeW b i) * (nodeW a k - nodeW b k) := by
    simp only [stampM]; ring
  rw [e, abs_mul, abs_mul, abs_mul]
  simp only [rstampM, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 6)]
  have hw := mul_nonneg (abs_nonneg (nodeW a i - nodeW b i)) (abs_nonneg (nodeW a k - nodeW b k))
  nlinarith [mul_le_mul_of_nonneg_right h hw]

/-- Centre stamps of element `e` under tag `ρ` (labelled orientation). -/
noncomputable def ctrM (N : Netlist n r nx) : Elem n r nx → Region → Matrix (Fin n) (Fin n) ℝ
  | .mos _ _ pol d g s b wl l, ρ =>
      stampM g s (meyerCtr ρ (meyerX N pol wl l)).1 + stampM g d (meyerCtr ρ (meyerX N pol wl l)).2.1 +
        stampM g b (meyerCtr ρ (meyerX N pol wl l)).2.2
  | _, _ => 0

/-- Radius stamps of element `e` under tag `ρ`. -/
noncomputable def radM (N : Netlist n r nx) : Elem n r nx → Region → Matrix (Fin n) (Fin n) ℝ
  | .mos _ _ pol d g s b wl l, ρ =>
      rstampM g s (meyerRad ρ (meyerX N pol wl l)).1 +
        rstampM g d (meyerRad ρ (meyerX N pol wl l)).2.1 +
        rstampM g b (meyerRad ρ (meyerX N pol wl l)).2.2
  | _, _ => 0

/-- The checker's centre matrix, in real numbers. -/
noncomputable def capCc (N : Netlist n r nx) (regs : List Region) : Matrix (Fin n) (Fin n) ℝ :=
  capM N + ((N.elems.zip (expandTags N.elems regs)).map fun et => ctrM N et.1 et.2).sum

/-- The checker's radius matrix, in real numbers. -/
noncomputable def capCr (N : Netlist n r nx) (regs : List Region) : Matrix (Fin n) (Fin n) ℝ :=
  ((N.elems.zip (expandTags N.elems regs)).map fun et => radM N et.1 et.2).sum

/-- One element: an admissible choice under the guard of its tag lies within the radius stamps of
the centre stamps. -/
theorem elem_box (N : Netlist n r nx) (p : Params nx) (x : Fin n → ℝ) (e : Elem n r nx)
    (c : ℝ × ℝ × ℝ) (ρ : Region) (hc : ElemAdm N p x e c)
    (hg : elemGuard N p (volt N p x) ρ e) (i k : Fin n) :
    |meyerM N p x e c i k - ctrM N e ρ i k| ≤ radM N e ρ i k := by
  cases e with
  | mos nm md pol d g s b wl l =>
    have hreg := mosRegion_of_guard _ pol p.T _ _ _ _ ρ hg
    have hvds := hg.vds_pos
    simp only [orientedBias, Env.Bias.vds] at hvds
    have hfwd : sgn pol * volt N p x s ≤ sgn pol * volt N p x d := by linarith
    simp only [ElemAdm, hreg] at hc
    obtain ⟨h1, h2, h3⟩ := meyerAdm_in hc
    simp only [meyerM, hfwd, ↓reduceIte, ctrM, radM, Matrix.add_apply]
    have t1 := stamp_diff g s h1 i k
    have t2 := stamp_diff g d h2 i k
    have t3 := stamp_diff g b h3 i k
    calc |stampM g s c.1 i k + stampM g d c.2.1 i k + stampM g b c.2.2 i k -
          (stampM g s (meyerCtr ρ (meyerX N pol wl l)).1 i k +
            stampM g d (meyerCtr ρ (meyerX N pol wl l)).2.1 i k +
            stampM g b (meyerCtr ρ (meyerX N pol wl l)).2.2 i k)|
        = |(stampM g s c.1 i k - stampM g s (meyerCtr ρ (meyerX N pol wl l)).1 i k) +
            (stampM g d c.2.1 i k - stampM g d (meyerCtr ρ (meyerX N pol wl l)).2.1 i k) +
            (stampM g b c.2.2 i k - stampM g b (meyerCtr ρ (meyerX N pol wl l)).2.2 i k)| := by
          ring_nf
      _ ≤ _ := (abs_add_three _ _ _).trans (add_le_add (add_le_add t1 t2) t3)
  | res => simp [meyerM, ctrM, radM]
  | isrc => simp [meyerM, ctrM, radM]
  | cap => simp [meyerM, ctrM, radM]

/-- Sum over aligned lists of the element bounds. -/
theorem sum_box {E γ τ : Type*} {R : E → γ → Prop} {Q : E → τ → Prop}
    (f : E → γ → Matrix (Fin n) (Fin n) ℝ) (g h : E → τ → Matrix (Fin n) (Fin n) ℝ)
    (i k : Fin n) (hb : ∀ e c t, R e c → Q e t → |f e c i k - g e t i k| ≤ h e t i k) :
    ∀ {l : List E} {cs : List γ}, List.Forall₂ R l cs → ∀ ts : List τ, ts.length = l.length →
      (∀ et ∈ l.zip ts, Q et.1 et.2) →
      |((l.zip cs).map fun ec => f ec.1 ec.2).sum i k -
          ((l.zip ts).map fun et => g et.1 et.2).sum i k| ≤
        ((l.zip ts).map fun et => h et.1 et.2).sum i k
  | [], [], .nil, ts, hl, _ => by
      have : ts = [] := List.eq_nil_of_length_eq_zero hl
      subst this
      simp
  | _ :: _, _ :: _, .cons _ _, [], hl, _ => by simp at hl
  | e :: l, c :: cs, .cons hr hrest, t :: ts, hl, hq => by
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Matrix.add_apply]
      have h1 := hb e c t hr (hq (e, t) (by simp))
      have h2 := sum_box f g h i k hb hrest ts (by simpa using hl)
        (fun et het => hq et (by simp [het]))
      calc |f e c i k + ((l.zip cs).map fun ec => f ec.1 ec.2).sum i k -
            (g e t i k + ((l.zip ts).map fun et => g et.1 et.2).sum i k)|
          = |(f e c i k - g e t i k) + (((l.zip cs).map fun ec => f ec.1 ec.2).sum i k -
              ((l.zip ts).map fun et => g et.1 et.2).sum i k)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Admissible capacitances lie in the checker's box**: where the strict guards of the tags
hold (every tube point of a DC leaf), every admissible `C` satisfies `|C − Cc| ≤ Cr`. -/
theorem capAdm_box (N : Netlist n r nx) (p : Params nx) (regs : List Region) (x : Fin n → ℝ)
    (hG : Guards N p regs x) (C : Matrix (Fin n) (Fin n) ℝ) (hC : CapAdm N p x C) :
    InCapBox (capCc N regs) (capCr N regs) C := by
  obtain ⟨cs, hF, rfl⟩ := hC
  intro i k
  have e : (capM N + meyerSum N p x cs) i k - capCc N regs i k =
      ((N.elems.zip cs).map fun ec => meyerM N p x ec.1 ec.2).sum i k -
        ((N.elems.zip (expandTags N.elems regs)).map fun et => ctrM N et.1 et.2).sum i k := by
    simp only [capCc, meyerSum, Matrix.add_apply]
    ring
  rw [e]
  exact sum_box (R := ElemAdm N p x) (Q := fun e t => elemGuard N p (volt N p x) t e)
    (meyerM N p x) (ctrM N) (radM N) i k
    (fun e c t hc hq => elem_box N p x e c t hc hq i k) hF _ (length_expandTags _ _)
    (fun et het => hG et het)

end Net
