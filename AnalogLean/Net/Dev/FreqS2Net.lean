import AnalogLean.Net.Dev.ContractC
import AnalogLean.Net.Dev.FreqNet
import AnalogLean.Net.FreqPM2

/-!
# S2 and S3 leaf contracts over a device contract and a capacitance model

`FreqS2Lemmas.lean`'s and `FreqPM2.lean`'s leaf contracts and their consequences with the
contract's tagged Jacobian (`jacMM`) and test-voltage derivative (`extDerM`) of the broken
netlist, the loop gain `LoopGainAtCM` and the admissible set `CapAdmM` of `(Md, Mc)`. The block
systems, the rotation, the verdicts and the slice chains are the model-free lemmas of those
files, used unchanged.
-/

namespace NetSound

open NetCheck Net Matrix Complex NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck} (Kt : Contract Md Cd) (Mc : CapModel Md)

/-- **What a passing `ω` slice means in S2**: as `FreqLeafSem`, with the enclosure bounds for
every capacitance matrix `C` in the box `Cc ± Cr`. -/
def FreqLeafSem2M (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (Fc : FreqCert n) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 < Fc.w i) ∧ Fc.q < 1 ∧
  ∃ (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ),
    (∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) ∧ (∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i) ∧
    ∃ g, N.brkGate dev = some g ∧
      1 ≤ magLo (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g)) ^ 2 +
        magLo (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ^ 2 ∧
      ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, ∀ ω, Fc.lo ≤ ω → ω ≤ Fc.hi →
        ∀ C, InCapBox Cc Cr C →
          FreqBounds (jacMM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
              (L.centre N.T0 p + y)) C
            (extDerM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
              (L.centre N.T0 p + y) (Fin.last nx)) ω Fc Bm R

/-- **Point version, `C` given** (the proof of `loopGainAt_of_bounds` with `capM N` replaced by
`C`). -/
theorem loopGainAtCM_of_bounds (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : GuardsM Kt N p regs x)
    (C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (Fc : FreqCert n)
    (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)
    (R : Fin (n + n) → ℝ) (hw : ∀ i, 0 < Fc.w i) (hq : Fc.q < 1)
    (hBq : ∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) (hself : ∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i)
    (hb : FreqBounds (jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x) C
      (extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)) ω Fc Bm R) :
    ∃ T, LoopGainAtCM Md N p x dev C ω T ∧ |T.re - -Fc.xt (reIx g)| ≤ Fc.w (reIx g) ∧
      |T.im - -Fc.xt (imIx g)| ≤ Fc.w (imIx g) := by
  set M := jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x with hMdef
  obtain ⟨b, hbdef⟩ : ∃ b, b = extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) :=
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
  have hG' := guardsM_breakAt Kt hg p regs x hG
  have hF : HasFDerivAt (residualBrkM Md N p dev (x g))
      (fderiv ℝ (residualTagM Kt (N.breakAt dev) (p.snocExt (x g)) regs) x) x :=
    residualM_hasFDerivAt Kt (N.breakAt dev) (p.snocExt (x g)) regs x hG'
  have hD : HasDerivAt (fun vt => residualBrkM Md N p dev vt x) b (x g) := by
    have h0 : HasDerivAt (fun u => residualM Md (N.breakAt dev)
        ((p.snocExt (x g)).setExt (Fin.last nx) u) x) b
        ((p.snocExt (x g)).ext (Fin.last nx)) := by
      rw [hbdef]
      exact residualM_ext_hasDerivAt Kt (N.breakAt dev) (p.snocExt (x g)) regs (Fin.last nx)
        (extFree_breakAt_last N dev) x hG'
    have hfun : (fun u => residualM Md (N.breakAt dev)
        ((p.snocExt (x g)).setExt (Fin.last nx) u) x) = fun vt => residualBrkM Md N p dev vt x := by
      funext u; simp [residualBrkM, Params.snocExt_setExt_last]
    rw [hfun, Params.snocExt_last] at h0
    exact h0
  refine ⟨-xc g, ⟨g, hg, _, b, xc, hF, hD, hUa, hsys, rfl⟩, ?_, ?_⟩
  · rw [Complex.neg_re, (hparts g).1, show -(K⁻¹ *ᵥ -blkR b) (reIx g) - -Fc.xt (reIx g) =
      -((K⁻¹ *ᵥ -blkR b) (reIx g) - Fc.xt (reIx g)) by ring, abs_neg]
    exact hbd _
  · rw [Complex.neg_im, (hparts g).2, show -(K⁻¹ *ᵥ -blkR b) (imIx g) - -Fc.xt (imIx g) =
      -((K⁻¹ *ᵥ -blkR b) (imIx g) - Fc.xt (imIx g)) by ring, abs_neg]
    exact hbd _

theorem ugf2_slice_of_leafM (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (Fc : FreqCert n) (Cc Cr : Matrix (Fin n) (Fin n) ℝ)
    (h : FreqLeafSem2M Kt N dev B L Fc Cc Cr) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : GuardsM Kt N p L.regs (L.centre N.T0 p + y)) (ω : ℝ) (hlo : Fc.lo ≤ ω) (hhi : ω ≤ Fc.hi)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : InCapBox Cc Cr C) :
    ∃ T, LoopGainAtCM Md N p (L.centre N.T0 p + y) dev C ω T ∧ 1 ≤ ‖T‖ := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, g, hg, hmag, hall⟩ := h
  obtain ⟨T, hT, hre, him⟩ := loopGainAtCM_of_bounds Kt N p dev hg L.regs _ hG C ω Fc Bm R hw hq
    hBq hself (hall p hp y hy ω hlo hhi C hC)
  exact ⟨T, hT, one_le_norm_of_near hre him hmag⟩

/-- **Slices to `MeetsUGF2`.** As `meetsUGF_of_slices`, plus: every admissible capacitance at
the point lies in the box (`hbox`) and the admissible set is non-empty (`hne`). -/
theorem meetsUGF2M_of_slices (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) (S : List (FreqCert n))
    (hS : ∀ Fc ∈ S, FreqLeafSem2M Kt N dev B L Fc Cc Cr)
    (ωe f : ℝ) (hf : 0 < f) (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (p : Params nx) (hp : B.Mem p.toVec) (y : Fin n → ℝ)
    (hy : y ∈ tube L.w) (hG : GuardsM Kt N p L.regs (L.centre N.T0 p + y))
    (hbox : ∀ C, CapAdmM Md Mc N p (L.centre N.T0 p + y) C → InCapBox Cc Cr C)
    (hne : ∃ C, CapAdmM Md Mc N p (L.centre N.T0 p + y) C) :
    MeetsUGF2M Md Mc N p (L.centre N.T0 p + y) dev f := by
  refine ⟨hf, hne, fun C hC ω h0 hω => ?_⟩
  obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 ωe hchain ω h0
    (hω.trans (two_pi_mul_le hf.le hend))
  obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
  exact ugf2_slice_of_leafM Kt N dev B L Fc Cc Cr (hS Fc hFc) p hp y hy hG ω hlo hhi C (hbox C hC)

/-- `LoopGainAt` with a given `C` from the complex system (as `loopGainAt_of_acM`). -/
theorem loopGainAtCM_of_acM (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : GuardsM Kt N p regs x)
    (C : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (xc : Fin n → ℂ)
    (hU : IsUnit (acM (jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x) C ω))
    (hsys : acM (jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x) C ω *ᵥ xc =
      fun i => -((extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) i : ℝ) : ℂ)) :
    LoopGainAtCM Md N p x dev C ω (-xc g) := by
  obtain ⟨b, hbdef⟩ : ∃ b, b = extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) :=
    ⟨_, rfl⟩
  rw [← hbdef] at hsys
  have hG' := guardsM_breakAt Kt hg p regs x hG
  have hF : HasFDerivAt (residualBrkM Md N p dev (x g))
      (fderiv ℝ (residualTagM Kt (N.breakAt dev) (p.snocExt (x g)) regs) x) x :=
    residualM_hasFDerivAt Kt (N.breakAt dev) (p.snocExt (x g)) regs x hG'
  have hD : HasDerivAt (fun vt => residualBrkM Md N p dev vt x) b (x g) := by
    have h0 : HasDerivAt (fun u => residualM Md (N.breakAt dev)
        ((p.snocExt (x g)).setExt (Fin.last nx) u) x) b
        ((p.snocExt (x g)).ext (Fin.last nx)) := by
      rw [hbdef]
      exact residualM_ext_hasDerivAt Kt (N.breakAt dev) (p.snocExt (x g)) regs (Fin.last nx)
        (extFree_breakAt_last N dev) x hG'
    have hfun : (fun u => residualM Md (N.breakAt dev)
        ((p.snocExt (x g)).setExt (Fin.last nx) u) x) = fun vt => residualBrkM Md N p dev vt x := by
      funext u; simp [residualBrkM, Params.snocExt_setExt_last]
    rw [hfun, Params.snocExt_last] at h0
    exact h0
  exact ⟨g, hg, _, b, xc, hF, hD, hU, hsys, rfl⟩

/-- **Point version for a rotated slice.** Strict guards at `x`, capacitance `C`, the enclosure
bounds of the slice's system with right-hand side `rotR a b r` (`a² + b² > 0`) ⇒ the loop gain
`T` at `ω = pmOmega kind s` exists and `(a − jb)·T` lies within `w` of `−x̃` at the gate. -/
theorem loopGainAtCM_of_slice_rot (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ) (hG : GuardsM Kt N p regs x)
    (C : Matrix (Fin n) (Fin n) ℝ) (kind : SliceKind) (s : ℝ) (hs : kind = .mu → 0 < s)
    (a bb : ℝ) (hab : 0 < a ^ 2 + bb ^ 2) (Fc : FreqCert n)
    (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ) (hw : ∀ i, 0 < Fc.w i)
    (hq : Fc.q < 1) (hBq : ∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i)
    (hself : ∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i)
    (hb : EnclBounds (pmK kind (jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x) C s)
      (rotR a bb (pmR kind (extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)) s))
      Fc.C Fc.xt Bm R) :
    ∃ T, LoopGainAtCM Md N p x dev C (pmOmega kind s) T ∧
      |(((a : ℂ) - (bb : ℂ) * I) * T).re - -Fc.xt (reIx g)| ≤ Fc.w (reIx g) ∧
      |(((a : ℂ) - (bb : ℂ) * I) * T).im - -Fc.xt (imIx g)| ≤ Fc.w (imIx g) := by
  set M := jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x
  set b := extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)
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
  refine ⟨-(c⁻¹ • xc) g, loopGainAtCM_of_acM Kt N p dev hg regs x hG C _ _ hUa hsys0, ?_, ?_⟩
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

/-! ## What a passing slice means, S2 -/

/-- **What a passing phase-margin slice means, S2**: as `PMSliceSem`, for every capacitance
matrix `C` in the box `Cc ± Cr`, and with the verdict either the axis one (`PMVerdict` on the box
of `T`) or the rotated one: integers `a, b` (`a² + b² > 0`), a second enclosure `Fr` (same `Bm`)
of the system with right-hand side `rotR a b r`, and `PMVerdictRot` on the box of `(a − jb)·T`. -/
def PMSliceSem2M (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (t : ℚ) (kind : SliceKind) (Fc : FreqCert n) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 < Fc.w i) ∧ Fc.q < 1 ∧
  ∃ (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ),
    (∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) ∧ (∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i) ∧
    ∃ g, N.brkGate dev = some g ∧
      (∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, ∀ s, Fc.lo ≤ s → s ≤ Fc.hi →
        ∀ C, InCapBox Cc Cr C →
        EnclBounds
          (pmK kind (jacMM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y)) C s)
          (pmR kind (extDerM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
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
              (pmK kind (jacMM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
                (L.centre N.T0 p + y)) C s)
              (rotR a b (pmR kind (extDerM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g))
                L.regs (L.centre N.T0 p + y) (Fin.last nx)) s)) Fr.C Fr.xt Bm Rr)

/-- A passing S2 slice at a point of the DC tube where the guards hold, for `C` in the box. -/
theorem pm2_slice_of_leafM (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (t : ℚ) (kind : SliceKind) (Fc : FreqCert n)
    (Cc Cr : Matrix (Fin n) (Fin n) ℝ) (h : PMSliceSem2M Kt N dev B L t kind Fc Cc Cr)
    (p : Params nx) (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : GuardsM Kt N p L.regs (L.centre N.T0 p + y)) (s : ℝ) (hlo : Fc.lo ≤ s) (hhi : s ≤ Fc.hi)
    (hs : kind = .mu → 0 < s) (C : Matrix (Fin n) (Fin n) ℝ) (hC : InCapBox Cc Cr C) :
    ∃ T, LoopGainAtCM Md N p (L.centre N.T0 p + y) dev C (pmOmega kind s) T ∧
      (1 ≤ ‖T‖ → Real.arctan (t : ℝ) ≤ |arg (-T)|) := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, g, hg, hall, hv⟩ := h
  rcases hv with hv | ⟨a, b, Fr, Rr, hab, hwr, hqr, hBqr, hselfr, hvr, hallr⟩
  · have hb := hall p hp y hy s hlo hhi C hC
    rw [← rotR_one_zero (pmR kind _ s)] at hb
    obtain ⟨T, hT, hre, him⟩ := loopGainAtCM_of_slice_rot Kt N p dev hg L.regs _ hG C kind s hs 1 0
      (by norm_num) Fc Bm R hw hq hBq hself hb
    have e : ((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I = 1 := by simp
    rw [e, one_mul] at hre him
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    exact ⟨T, hT, pm_of_verdict ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hv⟩
  · obtain ⟨T, hT, hre, him⟩ := loopGainAtCM_of_slice_rot Kt N p dev hg L.regs _ hG C kind s hs a b
      hab Fr Bm Rr hwr hqr hBqr hselfr (hallr p hp y hy s hlo hhi C hC)
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    exact ⟨T, hT, pm_of_verdict_rot hab ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hvr⟩

/-- **Slices to `MeetsPM2`.** As `meetsPM_of_slices`, with S2 slices (same box `Cc ± Cr`), every
admissible capacitance in the box (`hbox`) and the admissible set non-empty (`hne`). -/
theorem meetsPM2M_of_slices (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (t : ℚ) (Cc Cr : Matrix (Fin n) (Fin n) ℝ) (Sω Sμ : List (FreqCert n))
    (hSω : ∀ Fc ∈ Sω, PMSliceSem2M Kt N dev B L t .omega Fc Cc Cr)
    (hSμ : ∀ Fc ∈ Sμ, PMSliceSem2M Kt N dev B L t .mu Fc Cc Cr) (ωe μe : ℝ) (hωe : 0 < ωe)
    (hμe : 1 ≤ μe * ωe) (hcω : SliceChain 0 (Sω.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hcμ : SliceChain 0 (Sμ.map fun Fc => (Fc.lo, Fc.hi)) μe) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : GuardsM Kt N p L.regs (L.centre N.T0 p + y))
    (hbox : ∀ C, CapAdmM Md Mc N p (L.centre N.T0 p + y) C → InCapBox Cc Cr C)
    (hne : ∃ C, CapAdmM Md Mc N p (L.centre N.T0 p + y) C) (ht : 0 < t) :
    MeetsPM2M Md Mc N p (L.centre N.T0 p + y) dev t := by
  refine ⟨ht, hne, fun C hC ω hω => ?_⟩
  by_cases hle : ω ≤ ωe
  · obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 ωe hcω ω hω hle
    obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
    exact pm2_slice_of_leafM Kt N dev B L t .omega Fc Cc Cr (hSω Fc hFc) p hp y hy hG ω hlo hhi
      (fun h => nomatch h) C (hbox C hC)
  · obtain ⟨hpos, hinv⟩ := inv_mem_tail hωe hμe (not_le.mp hle)
    obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 μe hcμ ω⁻¹ hpos.le hinv
    obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
    have := pm2_slice_of_leafM Kt N dev B L t .mu Fc Cc Cr (hSμ Fc hFc) p hp y hy hG ω⁻¹ hlo hhi
      (fun _ => hpos) C (hbox C hC)
    simpa only [pmOmega, inv_inv] using this


end NetSound
