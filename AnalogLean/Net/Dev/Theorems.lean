import AnalogLean.Net.Dev.Region
import AnalogLean.Net.Theorems

/-!
# Leaf and cover theorems over a device contract

`Theorems.lean` with `residualM`, `GuardsM`, `MeetsSpecM` and `residualTagM`: `LeafSemM` (what a
passing leaf means under the contract), `leaf_soundM`, and `dc_solution_isolated_of_checkM`
(the conclusion over `IsDCSolutionM` and `MeetsSpecM`). The Newton core (`leaf_core`) and the
cover (`Tree.cover`) are the original ones.
-/

namespace NetSound

open NetCheck Net Matrix

variable {n r nx : ℕ} {Md : DevModel} {Cd : NetCheck.Dev.DevCheck}

/-- What a passing leaf means under the contract (`LeafSem` with the model's residual). -/
def LeafSemM (Kt : Contract Md Cd) (N : Netlist n r nx) (Sp : Spec n) (B : Box (7 + nx))
    (L : LeafCert n nx) : Prop :=
  (∀ i, 0 < L.w i) ∧ L.q < 1 ∧ 0 ≤ L.η ∧
  (∀ i, 0 ≤ ((Sp.rad i : ℚ) : ℝ)) ∧ (∀ i, ((Sp.rad i : ℚ) : ℝ) ≤ L.η * L.w i) ∧
  ∃ (Bm : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ),
    (∀ i, (Bm *ᵥ L.w) i ≤ L.q * L.w i) ∧
    (∀ i, ρ i + (Bm *ᵥ L.w) i ≤ (1 - L.η) * L.w i) ∧
    ∀ p : Params nx, B.Mem p.toVec →
      (∀ i, |(L.C *ᵥ residualM Md N p (L.centre N.T0 p)) i| ≤ ρ i) ∧
      ∀ y ∈ tube L.w,
        GuardsM Kt N p L.regs (L.centre N.T0 p + y) ∧
        MeetsSpecM Md N Sp p (L.centre N.T0 p + y) ∧
        ∀ i k, |(if i = k then 1 else 0) -
          (L.C *ᵥ fderiv ℝ (residualTagM Kt N p L.regs) (L.centre N.T0 p + y)
            (Pi.single k 1)) i| ≤ Bm i k

theorem leaf_unique_in_tubeM (Kt : Contract Md Cd) (N : Netlist n r nx) (Sp : Spec n)
    (B : Box (7 + nx)) (L : LeafCert n nx) (h : LeafSemM Kt N Sp B L) (p : Params nx)
    (hp : B.Mem p.toVec) :
    ∃ y ∈ tube L.w, IsDCSolutionM Md N p (L.centre N.T0 p + y) ∧
      (∀ i, |y i| ≤ (1 - L.η) * L.w i) ∧
      ∀ y' ∈ tube L.w, IsDCSolutionM Md N p (L.centre N.T0 p + y') → y' = y := by
  obtain ⟨hw, hq, hη, -, -, Bm, ρ, hBq, hself, hall⟩ := h
  obtain ⟨hres, htube⟩ := hall p hp
  set c := L.centre N.T0 p
  have hJ : ∀ y ∈ tube L.w, HasFDerivAt (fun y => residualM Md N p (c + y))
      (fderiv ℝ (residualTagM Kt N p L.regs) (c + y)) y := by
    intro y hy
    have h1 := residualM_hasFDerivAt Kt N p L.regs (c + y) (htube y hy).1
    have h2 := h1.comp y ((hasFDerivAt_id y).const_add c)
    simpa using h2
  obtain ⟨y, hy, hG, hin, huniq⟩ := leaf_core (fun y => residualM Md N p (c + y)) L.C Bm L.w ρ
    hw L.q L.η hq hη _ hJ (fun y hy => (htube y hy).2.2) (by simpa using hres) hBq hself
  exact ⟨y, hy, (isDCSolutionM_iff _ _ _ _).mpr hG, hin,
    fun y' hy' hs => huniq y' hy' ((isDCSolutionM_iff _ _ _ _).mp hs)⟩

theorem leaf_soundM (Kt : Contract Md Cd) (N : Netlist n r nx) (Sp : Spec n) (B : Box (7 + nx))
    (L : LeafCert n nx) (h : LeafSemM Kt N Sp B L) (p : Params nx) (hp : B.Mem p.toVec) :
    ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      ∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ ((Sp.rad i : ℚ) : ℝ)) → v' = v := by
  obtain ⟨y, hy, hsol, hin, huniq⟩ := leaf_unique_in_tubeM Kt N Sp B L h p hp
  obtain ⟨-, -, -, -, hrad, Bm, ρ, -, -, hall⟩ := h
  refine ⟨L.centre N.T0 p + y, hsol, ((hall p hp).2 y hy).2.1, fun v' hv' hnear => ?_⟩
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

/-- The cover theorem under the contract, from a leaf check whose `true` gives `LeafSemM`. -/
theorem dc_solution_isolated_of_checkM (Kt : Contract Md Cd) (N : Netlist n r nx)
    (R : Ranges nx) (Sp : Spec n)
    (check : Netlist n r nx → IBox (7 + nx) → LeafData → Spec n → Bool)
    (mk : IBox (7 + nx) → LeafData → LeafCert n nx)
    (check_sound : ∀ B d, check N B d Sp = true → LeafSemM Kt N Sp B.toBox (mk B d))
    (B0 : IBox (7 + nx)) (hroot : ∀ p : Params nx, p.In R → B0.toBox.Mem p.toVec) (cov : Tree)
    (hcov : Tree.AllLeaves (fun B d => check N B d Sp = true) cov B0) :
    ∀ p : Params nx, p.In R → ∃ v, IsDCSolutionM Md N p v ∧ MeetsSpecM Md N Sp p v ∧
      ∀ v', IsDCSolutionM Md N p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v := by
  intro p hp
  obtain ⟨B, d, hL, hmem⟩ := Tree.cover _ cov B0 hcov p.toVec (hroot p hp)
  exact leaf_soundM Kt N Sp B.toBox (mk B d) (check_sound B d hL) p hmem

end NetSound
