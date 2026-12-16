import AnalogLean.Net.FreqS2

/-!
# Crossover bracket and phase margin in degrees (trusted definition, spec §13.13)

Two statements about the gate-break loop gain `T` of `LoopGainAtC` (S2: for every admissible
capacitance matrix, `CapAdm`), meant to be stated next to `MeetsGain`, `MeetsUGF2 f` and in place of
`MeetsPM2 t`:

* `MeetsXover2 N p v dev flo fhi`: `‖T(jω)‖ < 1` for every `ω ≥ 2π·fhi`, and some
  `ω_c ∈ [2π·flo, 2π·fhi]` has `‖T(jω_c)‖ = 1`. With `MeetsUGF2 flo` (`‖T‖ ≥ 1` on
  `[0, 2π·flo]`): for `ω ≥ 0`, every frequency with `‖T‖ < 1` is above `flo` and every frequency
  with `‖T‖ ≥ 1` is below `fhi`; so the first drop of `‖T‖` below 1 lies in `[flo, fhi)`, and at
  least one crossing `‖T‖ = 1` lies in `[flo, fhi]`.
* `MeetsPMDeg2 N p v dev θ`: wherever `‖T‖ ≥ 1` (so at every crossing), `|arg(−T)| ≥ θ·π/180`,
  `θ` a rational number of degrees.

Not claimed (also in the generated module's docstring): closed-loop stability (no encirclement
count; the poles of the broken loop, zeros of `det(J' + sC)` in the right half-plane, are not
checked); the gain margin; uniqueness of the crossing (`‖T‖` is not shown monotone on the
bracket); `ω = ∞` itself; other loops and other break points (`T` is the return ratio of the
gate-voltage-controlled current of `dev`, not Bode's return ratio of a parameter); `|arg(−T)|`
is unsigned (a lag beyond 180° counts as a positive angle); the bracket's width depends on the
chosen `fhi`; capacitances are the Meyer box and overlaps only (no junction capacitance;
relative to a full device model the effect of the omitted capacitances is unknown in sign); the
DC model's limits carry over.

Proof side (not trusted): `exists_crossover`, the intermediate value theorem for `ω ↦ ‖T(jω)‖`,
continuous wherever `J' + jωC` is invertible (`tOf_continuousAt`).
-/

open NetCheck Matrix Complex

namespace Net

variable {n r nx : ℕ}

/-- **Crossover bracket, S2.** `0 < flo ≤ fhi` (Hz), the admissible capacitance set at `(p, v)` is
non-empty, and for EVERY admissible `C`: at every `ω ≥ 2π·fhi` the loop gain broken at `dev`
exists and has modulus below 1, and some `ω ∈ [2π·flo, 2π·fhi]` has a loop gain of modulus
exactly 1. Uniqueness of that crossing is not claimed. -/
def MeetsXover2 (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (flo fhi : ℝ) : Prop :=
  0 < flo ∧ flo ≤ fhi ∧ (∃ C, CapAdm N p v C) ∧
    ∀ C, CapAdm N p v C →
      (∀ ω : ℝ, 2 * Real.pi * fhi ≤ ω → ∃ T, LoopGainAtC N p v dev C ω T ∧ ‖T‖ < 1) ∧
      ∃ ω : ℝ, 2 * Real.pi * flo ≤ ω ∧ ω ≤ 2 * Real.pi * fhi ∧
        ∃ T, LoopGainAtC N p v dev C ω T ∧ ‖T‖ = 1

/-- **Phase margin in degrees, S2.** `0 < θ` (degrees, rational), the admissible set is
non-empty, and for every admissible `C` and every `ω ≥ 0` the loop gain broken at `dev` exists
and, wherever its modulus is at least 1, the angle between `T` and the negative real axis,
`|arg(−T)|` (radians, in `[0, π]`), is at least `θ·π/180`. At a crossing (`‖T‖ = 1`) this is the
usual phase margin in degrees. As `MeetsPM2` otherwise (vacuous where `‖T‖ < 1`; margins of `90°`
or more are not reachable by a passing check: `θ·π/180 < arctan t < π/2`). -/
def MeetsPMDeg2 (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String) (θ : ℚ) :
    Prop :=
  0 < θ ∧ (∃ C, CapAdm N p v C) ∧
    ∀ C, CapAdm N p v C → ∀ ω : ℝ, 0 ≤ ω → ∃ T, LoopGainAtC N p v dev C ω T ∧
      (1 ≤ ‖T‖ → (θ : ℝ) * Real.pi / 180 ≤ |Complex.arg (-T)|)

/-! ## Continuity of the loop gain in `ω` -/

/-- `ω ↦ M + jωC` is continuous. -/
theorem continuous_acM (M C : Matrix (Fin n) (Fin n) ℝ) : Continuous (acM M C) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  simp only [acM]
  fun_prop

/-- The loop gain as a function: `T(ω) = −((M + jωC)⁻¹·(−b))_g`. -/
noncomputable def tOf (M C : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (g : Fin n) (ω : ℝ) : ℂ :=
  -(((acM M C ω)⁻¹ *ᵥ fun i => -(b i : ℂ)) g)

theorem tOf_continuousAt (M C : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (g : Fin n) {ω : ℝ}
    (hU : IsUnit (acM M C ω)) : ContinuousAt (tOf M C b g) ω := by
  have hdet : (acM M C ω).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  have hinv : ContinuousAt (fun ω => (acM M C ω)⁻¹) ω := by
    refine ContinuousAt.comp (g := Inv.inv) ?_ (continuous_acM M C).continuousAt
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hF : Continuous fun A : Matrix (Fin n) (Fin n) ℂ => -((A *ᵥ fun i => -(b i : ℂ)) g) :=
    ((continuous_apply g).comp (continuous_id.matrix_mulVec continuous_const)).neg
  exact hF.continuousAt.comp hinv

/-- At an `ω` where the loop gain exists, it is `tOf` of its own `J'`, `b`, `g`. -/
theorem loopGainAtC_tOf {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {dev : String}
    {C : Matrix (Fin n) (Fin n) ℝ} {ω : ℝ} {T : ℂ} {g : Fin n}
    {J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {b : Fin n → ℝ} (hg : N.brkGate dev = some g)
    (hJ : HasFDerivAt (residualBrk N p dev (v g)) J v)
    (hb : HasDerivAt (fun vt => residualBrk N p dev vt v) b (v g))
    (h : LoopGainAtC N p v dev C ω T) :
    IsUnit (acM (clmMat J) C ω) ∧ T = tOf (clmMat J) C b g ω := by
  obtain ⟨g', hg', J', b', x, hJ', hb', hU, hx, rfl⟩ := h
  rw [hg, Option.some.injEq] at hg'
  subst hg'
  have hJJ : J = J' := hJ.unique hJ'
  have hbb : b = b' := hb.unique hb'
  subst hJJ hbb
  refine ⟨hU, ?_⟩
  have hd : IsUnit (acM (clmMat J) C ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have : x = (acM (clmMat J) C ω)⁻¹ *ᵥ fun i => -(b i : ℂ) := by
    rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  simp only [tOf, this]

/-- **A crossing exists** (intermediate value theorem). If the loop gain exists at every
`ω ∈ [a, b]`, has modulus at least 1 at `a` and below 1 at `b`, then some `ω ∈ [a, b]` has a loop
gain of modulus exactly 1. -/
theorem exists_crossover {N : Netlist n r nx} {p : Params nx} {v : Fin n → ℝ} {dev : String}
    {C : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hex : ∀ ω, a ≤ ω → ω ≤ b → ∃ T, LoopGainAtC N p v dev C ω T)
    (ha : ∃ T, LoopGainAtC N p v dev C a T ∧ 1 ≤ ‖T‖)
    (hb : ∃ T, LoopGainAtC N p v dev C b T ∧ ‖T‖ < 1) :
    ∃ ω, a ≤ ω ∧ ω ≤ b ∧ ∃ T, LoopGainAtC N p v dev C ω T ∧ ‖T‖ = 1 := by
  obtain ⟨Ta, hTa, hTa1⟩ := ha
  obtain ⟨Tb, hTb, hTb1⟩ := hb
  obtain ⟨g, hg, J, bb, x, hJ, hbb, -, -, -⟩ := id hTa
  have hfun : ∀ ω, a ≤ ω → ω ≤ b → ∃ T, LoopGainAtC N p v dev C ω T ∧
      IsUnit (acM (clmMat J) C ω) ∧ T = tOf (clmMat J) C bb g ω := fun ω h1 h2 => by
    obtain ⟨T, hT⟩ := hex ω h1 h2
    exact ⟨T, hT, loopGainAtC_tOf hg hJ hbb hT⟩
  have hcont : ContinuousOn (fun ω => ‖tOf (clmMat J) C bb g ω‖) (Set.Icc a b) := by
    intro ω hω
    obtain ⟨-, -, hU, -⟩ := hfun ω hω.1 hω.2
    exact (tOf_continuousAt _ C bb g hU).norm.continuousWithinAt
  have eTa : Ta = tOf (clmMat J) C bb g a := (loopGainAtC_tOf hg hJ hbb hTa).2
  have eTb : Tb = tOf (clmMat J) C bb g b := (loopGainAtC_tOf hg hJ hbb hTb).2
  have h1 : (1 : ℝ) ∈ Set.Icc ‖tOf (clmMat J) C bb g b‖ ‖tOf (clmMat J) C bb g a‖ :=
    ⟨by rw [← eTb]; exact hTb1.le, by rw [← eTa]; exact hTa1⟩
  obtain ⟨ω, hω, hω1⟩ := intermediate_value_Icc' hab hcont h1
  obtain ⟨T, hT, -, eT⟩ := hfun ω hω.1 hω.2
  exact ⟨ω, hω.1, hω.2, T, hT, by rw [eT]; exact hω1⟩

end Net
