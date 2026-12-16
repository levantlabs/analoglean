import AnalogLean.Env.Basic

open Env

/-- Toy linear device: id = 3 vgs + 2 vds - vsb. -/
noncomputable def toy : Device where
  id b := 3 * b.vgs + 2 * b.vds - b.vsb
  vdsat _ := 1 / 10

private lemma toy_hasFDerivAt (b : Bias) :
    HasFDerivAt toy.id
      ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
        + (2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        - (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) b := by
  have h := (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := b)).const_smul (3 : ℝ)).add
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      (x := b)).const_smul (2 : ℝ)) |>.sub
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      (x := b))
  exact h

example (b : Bias) : toy.gm b = 3 := by
  simp [Device.gm, (toy_hasFDerivAt b).fderiv]

example (b : Bias) : toy.gds b = 2 := by
  simp [Device.gds, (toy_hasFDerivAt b).fderiv]

example (b : Bias) : toy.gmb b = 1 := by
  simp [Device.gmb, (toy_hasFDerivAt b).fderiv]

example : toy.Sat
    { iLo := 1, iHi := 9, vdsHi := 100, vsbLo := 0, vsbHi := 10, margin := 0,
      vtLo := -100, vtHi := 100, vtSlopeLo := -10, vtSlopeHi := 10, kLo := 0, kHi := 1000,
      a := 1, b := 9, rLo := 2 / 9, rHi := 2, eLo := 1 / 3, eHi := 1 / 3 } := by
  apply Device.sat_of_hasFDerivAt
  intro b hb
  have h1 : (1 : ℝ) < 3 * b.vgs + 2 * b.vds - b.vsb := hb.i_lo
  have h2 : 3 * b.vgs + 2 * b.vds - b.vsb < (9 : ℝ) := hb.i_hi
  refine ⟨_, toy_hasFDerivAt b, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [toy] <;> nlinarith
