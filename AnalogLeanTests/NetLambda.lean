import AnalogLean.Net.Sound

/-!
Tests of the ranged channel-length coefficient (`Tech.lambda0 : SrcVal nx`): a common-source
stage whose NMOS `lambda0` is external parameter 2 (`lambda0_n`, after the sources `vdd`, `in`).

* semantics: the device's `lam` reads the external parameter (`lambda0 / L`), and the drain
  current in saturation carries `1 + p.ext 2 · vds`;
* checker: the λ action of the MOS is the form `scale(P_9, l.den, l.num)` (parameter `7 + 2`);
  a gain or solve spec naming the λ index is rejected, one naming a source is not;
* soundness: the λ action encloses `p.ext 2 / L` in any pass whose inputs enclose `p`.
-/

namespace NetLambdaTest

open NetCheck Net

/-- One free node `OUT`; rails `vdd` (external parameter 0) and `in` (external parameter 1);
the NMOS `lambda0` is external parameter 2. `M1`: drain `OUT`, gate `in`, source and bulk at
ground, `W/L = 10`, `L = 2`. `R1` (10 µS) from `vdd` to `OUT`. -/
def lnet : Netlist 1 2 3 where
  nodeNames := ["OUT"]
  rails := [⟨"vdd", "V1", .ext 0⟩, ⟨"in", "V2", .ext 1⟩]
  techN := ⟨.ext 2, 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.rail 1) .gnd .gnd 10 2,
      .res "R1" (.rail 0) (.free 0) 10 ]

/-- **Pin: `lam` reads the external parameter.** `lam = lambda0 / L = p.ext 2 / 2`. -/
example (p : Params 3) : (devParams lnet p .n 10 2).lam = p.ext 2 / 2 := by
  simp [devParams, Netlist.tech, lnet, srcVal]

/-- The PMOS `lambda0` stays the constant `1/10`. -/
example (p : Params 3) : (devParams lnet p .p 10 2).lam = (1 / 10 : ℚ) / 2 := by
  simp [devParams, Netlist.tech, lnet, srcVal]

/-- In saturation the drain current of `M1` carries the factor `1 + (p.ext 2 / 2)·vds`. -/
example (p : Params 3) (b : Env.Bias) :
    Level1T.satId (devParams lnet p .n 10 2) p.T b =
      Level1T.kT (devParams lnet p .n 10 2) p.T / 2 *
        ((b.vgs - Level1T.vt (devParams lnet p .n 10 2) p.T b.vsb) *
          (b.vgs - Level1T.vt (devParams lnet p .n 10 2) p.T b.vsb)) *
        (1 + p.ext 2 / 2 * b.vds) := by
  simp [Level1T.satId, devParams, Netlist.tech, lnet, srcVal]

/-- The MOS of `lnet`. -/
def M1 : Mos 1 2 := ⟨"M1", .n, .free 0, .rail 1, .gnd, .gnd, 10, 2⟩

/-- The checker's λ action of `M1` is the form `scale(P_{7+2}, l.den, l.num) = scale(P_9, 1, 2)`. -/
example {α : Type} (ar : Ar α) (I : Inputs α) :
    lamOf ar lnet I M1 = .form (ar.scale (I.P.getD 9 ar.zero) 1 2) := rfl

/-- A constant `lambda0` keeps the exact ratio (`λ0.num·l.den`, `λ0.den·l.num`). -/
example {α : Type} (ar : Ar α) (I : Inputs α) :
    lamOf ar lnet I ⟨"M2", .p, .free 0, .rail 0, .rail 0, .rail 0, 10, 2⟩ = .const 1 20 := by
  simp only [lamOf, lnet, Netlist.tech]
  norm_num

/-- The λ index is a ranged `λ0`; the source indices are not. -/
example : lamExt lnet 2 = true ∧ lamExt lnet 0 = false ∧ lamExt lnet 1 = false := by decide

/-- A transfer gain from the λ index is rejected; from the input source it passes. -/
example : gainSpecOk lnet ⟨.transfer 2 0, false, 1⟩ = false := by decide
example : gainSpecOk lnet ⟨.transfer 1 0, true, 1⟩ = true := by decide

/-- A forced solve with the λ index as free input or as reference is rejected; with the input
source as free and `vdd` as reference it passes. -/
example : forcedSpecOk lnet ⟨.transfer 2 0, false, 1⟩ ⟨2, 0, 0, 1, 2, 1⟩ = false := by decide
example : forcedSpecOk lnet ⟨.transfer 1 0, false, 1⟩ ⟨1, 2, 0, 1, 2, 1⟩ = false := by decide
example : forcedSpecOk lnet ⟨.transfer 1 0, false, 1⟩ ⟨1, 0, 0, 1, 2, 1⟩ = true := by decide

/-- **Soundness of the λ action**: in any pass whose inputs enclose `p` (and `mosOk M1`), the
λ action of `M1` encloses `λ = p.ext 2 / 2`. -/
example {α : Type} {ar : Ar α} {σ : ℕ → ℝ} {Lb : ℕ} {G : α → ℝ → Prop} {I : Inputs α}
    {p : Params 3} {v : Fin 1 → ℝ} (hok : NetSound.ArOK ar σ Lb G)
    (hI : NetSound.InputsOK ar G I lnet p v) :
    G (ar.scale (I.P.getD 9 ar.zero) 1 2) (p.ext 2 / 2) := by
  have h := NetSound.lamOf_ok (M := M1) hok hI (by decide)
  simpa [NetSound.LamOK, lamOf, lnet, M1, Netlist.tech, NetSound.mosP, devParams, srcVal] using h

end NetLambdaTest
