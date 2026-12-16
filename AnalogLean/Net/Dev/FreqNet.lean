import AnalogLean.Net.Dev.FreqSem
import AnalogLean.Net.Dev.GainNet
import AnalogLean.Net.FreqLemmas

/-!
# UGF leaf contract over a device contract (stage S1)

`FreqLemmas.lean`'s leaf contract and its consequences with the contract's tagged Jacobian
(`jacMM`) and test-voltage derivative (`extDerM`) of the broken netlist. The block system,
the slice chain and the magnitude bound are the model-free lemmas of `FreqLemmas.lean`.
-/

namespace NetSound

open NetCheck Net Matrix Complex NetCheck.Dev

variable {n r nx : ℕ} {Md : DevModel} {Cd : DevCheck} (Kt : Contract Md Cd)

/-- What a passing `ω` slice means under the contract (`FreqLeafSem`). -/
def FreqLeafSemM (N : Netlist n r nx) (dev : String) (B : Box (7 + nx)) (L : LeafCert n nx)
    (Fc : FreqCert n) : Prop :=
  (∀ i, 0 < Fc.w i) ∧ Fc.q < 1 ∧
  ∃ (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (R : Fin (n + n) → ℝ),
    (∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) ∧ (∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i) ∧
    ∃ g, N.brkGate dev = some g ∧
      1 ≤ magLo (-Fc.xt (reIx g) - Fc.w (reIx g)) (-Fc.xt (reIx g) + Fc.w (reIx g)) ^ 2 +
        magLo (-Fc.xt (imIx g) - Fc.w (imIx g)) (-Fc.xt (imIx g) + Fc.w (imIx g)) ^ 2 ∧
      ∀ p : Params nx, B.Mem p.toVec → ∀ y ∈ tube L.w, ∀ ω, Fc.lo ≤ ω → ω ≤ Fc.hi →
        FreqBounds (jacMM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y)) (capM N)
          (extDerM Kt (N.breakAt dev) (p.snocExt ((L.centre N.T0 p + y) g)) L.regs
            (L.centre N.T0 p + y) (Fin.last nx)) ω Fc Bm R

theorem loopGainAtM_of_bounds (N : Netlist n r nx) (p : Params nx) (dev : String) {g : Fin n}
    (hg : N.brkGate dev = some g) (regs : List Region) (x : Fin n → ℝ)
    (hG : GuardsM Kt N p regs x)
    (ω : ℝ) (Fc : FreqCert n) (Bm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)
    (R : Fin (n + n) → ℝ) (hw : ∀ i, 0 < Fc.w i) (hq : Fc.q < 1)
    (hBq : ∀ i, (Bm *ᵥ Fc.w) i ≤ Fc.q * Fc.w i) (hself : ∀ i, R i + (Bm *ᵥ Fc.w) i ≤ Fc.w i)
    (hb : FreqBounds (jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x) (capM N)
      (extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx)) ω Fc Bm R) :
    ∃ T, LoopGainAtM Md N p x dev ω T ∧ |T.re - -Fc.xt (reIx g)| ≤ Fc.w (reIx g) ∧
      |T.im - -Fc.xt (imIx g)| ≤ Fc.w (imIx g) := by
  set M := jacMM Kt (N.breakAt dev) (p.snocExt (x g)) regs x with hMdef
  obtain ⟨b, hbdef⟩ : ∃ b, b = extDerM Kt (N.breakAt dev) (p.snocExt (x g)) regs x (Fin.last nx) :=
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

theorem ugf_slice_of_leafM (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (Fc : FreqCert n) (h : FreqLeafSemM Kt N dev B L Fc) (p : Params nx)
    (hp : B.Mem p.toVec) (y : Fin n → ℝ) (hy : y ∈ tube L.w)
    (hG : GuardsM Kt N p L.regs (L.centre N.T0 p + y)) (ω : ℝ) (hlo : Fc.lo ≤ ω)
    (hhi : ω ≤ Fc.hi) :
    ∃ T, LoopGainAtM Md N p (L.centre N.T0 p + y) dev ω T ∧ 1 ≤ ‖T‖ := by
  obtain ⟨hw, hq, Bm, R, hBq, hself, g, hg, hmag, hall⟩ := h
  obtain ⟨T, hT, hre, him⟩ := loopGainAtM_of_bounds Kt N p dev hg L.regs _ hG ω Fc Bm R hw hq
    hBq hself (hall p hp y hy ω hlo hhi)
  exact ⟨T, hT, one_le_norm_of_near hre him hmag⟩

theorem meetsUGFM_of_slices (N : Netlist n r nx) (dev : String) (B : Box (7 + nx))
    (L : LeafCert n nx) (S : List (FreqCert n)) (hS : ∀ Fc ∈ S, FreqLeafSemM Kt N dev B L Fc)
    (ωe f : ℝ) (hf : 0 < f) (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (p : Params nx) (hp : B.Mem p.toVec) (y : Fin n → ℝ)
    (hy : y ∈ tube L.w) (hG : GuardsM Kt N p L.regs (L.centre N.T0 p + y)) :
    MeetsUGFM Md N p (L.centre N.T0 p + y) dev f := by
  refine ⟨hf, fun ω h0 hω => ?_⟩
  obtain ⟨s, hs, hlo, hhi⟩ := sliceChain_cover _ 0 ωe hchain ω h0
    (hω.trans (two_pi_mul_le hf.le hend))
  obtain ⟨Fc, hFc, rfl⟩ := List.mem_map.mp hs
  exact ugf_slice_of_leafM Kt N dev B L Fc (hS Fc hFc) p hp y hy hG ω hlo hhi

/-- One leaf: the DC solution of `gain_of_leafM` also meets the UGF spec. -/
theorem gain_ugf_of_leafM (N : Netlist n r nx) (Sp : Spec n) (G : GainSpec n) (dev : String)
    (B : Box (7 + nx)) (L : LeafCert n nx) (Gc : GainCert n) (h : LeafSemM Kt N Sp B L)
    (hg : GainLeafSemM Kt N G B L Gc) (S : List (FreqCert n))
    (hS : ∀ Fc ∈ S, FreqLeafSemM Kt N dev B L Fc)
    (ωe f : ℝ) (hf : 0 < f) (hchain : SliceChain 0 (S.map fun Fc => (Fc.lo, Fc.hi)) ωe)
    (hend : 2 * (3.1416 : ℝ) * f ≤ ωe) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      (∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v) ∧
      MeetsGainM Md N G p v ∧ MeetsUGFM Md N p v dev f := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tubeM Kt N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  have hty := (hall p hp).2 y hy
  refine ⟨L.centre N.T0 p + y, hsol, hty.2.1, fun v' hv' hnear => ?_,
    meetsGainM_of_leaf Kt N G B L Gc hg p hp y hy hty.1,
    meetsUGFM_of_slices Kt N dev B L S hS ωe f hf hchain hend p hp y hy hty.1⟩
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

end NetSound
