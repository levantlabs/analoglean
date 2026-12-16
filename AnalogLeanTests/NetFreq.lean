import AnalogLean.Net.Freq

/-!
Test of the trusted frequency definitions (`AnalogLean/Net/Freq.lean`) on a textbook circuit: the RC
low-pass. One free node `OUT`, one rail `in` driven by external parameter 0, `R1 = 1 kΩ`
(conductance `1000 µS`) from `in` to `OUT`, `C1 = 1 nF` from `OUT` to ground. The theorem's
transfer function from `in` to `OUT` is `H(jω) = 1/(1 + jωRC)` with `RC = 1 kΩ · 1 nF = 1 µs`
in SI units and `ω` in rad/s (no `2π`): internally the capacitance matrix is `10⁶·10⁻⁹ =
1/1000 µF` against `1000 µS`. This pins the sign of `C`, its `10⁶` scale and the `j` convention
(a wrong sign gives `1/(1 − jωRC)`, a wrong scale `1/(1 + jω·10⁻¹²)`), which the `ω = 0` pins
cannot see.
-/

namespace NetFreqTest

open NetCheck Net Matrix Complex

/-- The RC low-pass. -/
def rcnet : Netlist 1 1 1 where
  nodeNames := ["OUT"]
  rails := [⟨"in", "V1", .ext 0⟩]
  techN := ⟨.const 0, 0⟩
  techP := ⟨.const 0, 0⟩
  T0 := 300
  elems :=
    [ .res "R1" (.rail 0) (.free 0) 1000,
      .cap "C1" (.free 0) .gnd (1 / 1000000000) ]

/-- `z ↦ (φ'·z₀)` on `ℝ¹`. -/
noncomputable def oneJ (φ' : ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ =>
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) φ').comp (ContinuousLinearMap.proj 0)

theorem rc_residual (p : Params 1) (v : Fin 1 → ℝ) :
    Net.residual rcnet p v = fun _ => 1000 * (v 0 - p.ext 0) := by
  funext i; fin_cases i
  simp [Net.residual, rcnet, elemOut, volt, srcVal, Netlist.railVal]

theorem rc_capM : capM rcnet = fun _ _ => 1 / 1000 := by
  funext i k; fin_cases i; fin_cases k
  simp [capM, capList, rcnet, elemCaps, nodeW]
  norm_num

theorem rc_capU : capU rcnet 0 = fun _ => 0 := by
  funext i; fin_cases i
  simp [capU, capList, rcnet, elemCaps, nodeW, railW]

theorem rc_hasFDerivAt (p : Params 1) (v : Fin 1 → ℝ) :
    HasFDerivAt (Net.residual rcnet p) (oneJ 1000) v := by
  have hf : Net.residual rcnet p = fun v' : Fin 1 → ℝ => fun _ : Fin 1 => 1000 * (v' 0 - p.ext 0) :=
    funext fun v' => rc_residual p v'
  rw [hf, oneJ, hasFDerivAt_pi]
  intro _
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) v).sub_const (p.ext 0)).const_mul (1000 : ℝ)
  convert h using 1
  apply ContinuousLinearMap.ext; intro z; simp [mul_comm]

theorem rc_hasDerivAt (p : Params 1) (v : Fin 1 → ℝ) :
    HasDerivAt (fun u => Net.residual rcnet (p.setExt 0 u) v) (fun _ => -1000) (p.ext 0) := by
  have hf : (fun u => Net.residual rcnet (p.setExt 0 u) v) =
      fun u => fun _ : Fin 1 => 1000 * (v 0 - u) := by
    funext u; rw [rc_residual]; simp [Params.setExt]
  rw [hf, hasDerivAt_pi]
  intro _
  exact (((hasDerivAt_id (p.ext 0)).const_sub (v 0)).const_mul (1000 : ℝ)).congr_deriv (by ring)

/-- The complex matrix of the system: `1000 + jω/1000` (µS). -/
theorem rc_acM (ω : ℝ) :
    acM (clmMat (oneJ 1000)) (capM rcnet) ω =
      Matrix.of fun _ _ => (1000 : ℂ) + ((ω * (1 / 1000) : ℝ) : ℂ) * I := by
  funext i k; fin_cases i; fin_cases k
  simp [acM, clmMat, oneJ, rc_capM]

theorem rc_den_ne (ω : ℝ) : (1000 : ℂ) + ((ω * (1 / 1000) : ℝ) : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- **RC low-pass pin**: `H(jω) = 1/(1 + jω·R·C)` with `R = 1000 Ω`, `C = 10⁻⁹ F`. -/
theorem rc_transferAt (p : Params 1) (v : Fin 1 → ℝ) (ω : ℝ) (z : ℂ) :
    TransferAt rcnet p v 0 0 ω z ↔
      z = 1 / (1 + ((ω * (1000 * (1 / 1000000000)) : ℝ) : ℂ) * I) := by
  have hne : (1 : ℂ) + ((ω * (1000 * (1 / 1000000000)) : ℝ) : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  constructor
  · rintro ⟨J, b, x, hJ, hb, -, hx, rfl⟩
    have e1 := hJ.unique (rc_hasFDerivAt p v)
    have e2 := hb.unique (rc_hasDerivAt p v)
    subst e1 e2
    have h0 := congrFun hx 0
    simp [Matrix.mulVec, dotProduct, rc_acM, rc_capU] at h0
    rw [eq_div_iff hne]
    push_cast at h0 ⊢
    linear_combination (1 / 1000 : ℂ) * h0
  · intro hz
    refine ⟨oneJ 1000, fun _ => -1000, fun _ => z, rc_hasFDerivAt p v, rc_hasDerivAt p v, ?_, ?_,
      rfl⟩
    · rw [rc_acM, Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, isUnit_iff_ne_zero]
      exact rc_den_ne ω
    · have hA : (1000 : ℂ) + ((ω * (1 / 1000) : ℝ) : ℂ) * I =
          1000 * (1 + ((ω * (1000 * (1 / 1000000000)) : ℝ) : ℂ) * I) := by
        push_cast; ring
      funext i; fin_cases i
      simp only [Matrix.mulVec, dotProduct, rc_acM, rc_capU, Matrix.of_apply, Fin.sum_univ_one]
      rw [hA, hz, mul_assoc, mul_one_div_cancel hne]
      push_cast; ring

end NetFreqTest
