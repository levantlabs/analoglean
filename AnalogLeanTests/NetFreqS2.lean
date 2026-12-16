import AnalogLean.Net.FreqS2

/-!
Test of the trusted gate-capacitance (stage S2) definitions of `AnalogLean/Net/FreqS2.lean` on a
MOS capacitor:
one free node `OUT`
fed by `R1` from rail `in`; NMOS `M1` with its gate on `OUT` and drain, source and bulk on
ground, `W/L = 10`, `L = 1 µm`, `cox = 10⁻¹⁴ F/µm²`, so `X = cox·W·L = 10⁻¹³ F`. With drain and
source both at 0 V the device is never saturated; in triode the gate sees
`cgs + cgd ∈ [1/2, 7/6]·X`, in cutoff `cgs + cgb ∈ [0, 5/3]·X`. So every admissible capacitance
(µF, `10⁶·`) lies in `[0, 5/3·10⁻⁷]`, and with `cox = 0` it is `capM` (here `0`). This pins the
stamping of the intrinsic capacitors on the gate node, their `10⁶` scale and `X = cox·wl·l·l`.
-/

namespace NetFreqS2Test

open NetCheck Net Matrix

/-- The MOS capacitor. -/
def mcnet : Netlist 1 1 1 where
  nodeNames := ["OUT"]
  rails := [⟨"in", "V1", .ext 0⟩]
  techN := ⟨.const 0, 0⟩
  techP := ⟨.const 0, 0⟩
  T0 := 300
  elems :=
    [ .res "R1" (.rail 0) (.free 0) 1000,
      .mos "M1" .level1t .n .gnd (.free 0) .gnd .gnd 10 1 ]
  coxN := 1 / 100000000000000

theorem mc_elems : mcnet.elems =
    [ .res "R1" (.rail 0) (.free 0) 1000, .mos "M1" .level1t .n .gnd (.free 0) .gnd .gnd 10 1 ] :=
  rfl

theorem mc_capM : capM mcnet = 0 := by
  funext i k
  fin_cases i
  fin_cases k
  simp [capM, capList, mcnet, elemCaps, ovCaps, Netlist.ov, nodeW]

theorem mc_X : meyerX mcnet .n 10 1 = 1 / 10000000000000 := by
  simp [meyerX, Netlist.cox, mcnet]
  norm_num

/-- **MOS-capacitor pin**: every admissible capacitance of the gate node lies in
`[0, 10⁶·5/3·X] = [0, 1/6000000]` µF. -/
theorem mc_capAdm (p : Params 1) (v : Fin 1 → ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ)
    (h : CapAdm mcnet p v C) : 0 ≤ C 0 0 ∧ C 0 0 ≤ 1 / 6000000 := by
  obtain ⟨cs, hF, rfl⟩ := h
  rw [mc_elems] at hF
  obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, cs = [c1, c2] := by
    cases hF with
    | cons _ hF2 =>
      cases hF2 with
      | cons _ hF3 =>
        cases hF3 with
        | nil => exact ⟨_, _, rfl⟩
  rw [List.forall₂_cons, List.forall₂_cons] at hF
  obtain ⟨-, h2, -⟩ := hF
  simp only [ElemAdm, mc_X] at h2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, MeyerAdm ρ (1 / 10000000000000) c2.1 c2.2.1 c2.2.2 := ⟨_, h2⟩
  have hC : (capM mcnet + meyerSum mcnet p v [c1, c2]) 0 0 =
      10 ^ 6 * c2.1 + 10 ^ 6 * c2.2.1 + 10 ^ 6 * c2.2.2 := by
    simp [mc_capM, meyerSum, mc_elems, meyerM, stampM, nodeW, volt, sgn]
  rw [hC]
  cases ρ with
  | cutoff =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := hρ
    constructor <;> nlinarith
  | triode =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := hρ
    constructor <;> nlinarith
  | sat =>
    obtain ⟨a1, a2, a3⟩ := hρ
    constructor <;> nlinarith

/-- With `cox = 0` the only admissible capacitance is `capM`. -/
theorem mc0_capAdm (p : Params 1) (v : Fin 1 → ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ) :
    CapAdm { mcnet with coxN := 0 } p v C ↔ C = capM { mcnet with coxN := 0 } :=
  capAdm_cox_zero rfl rfl p v C

end NetFreqS2Test
