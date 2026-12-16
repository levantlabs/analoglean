import AnalogLean.Net.Theorems

/-!
Tests of the netlist semantics (`AnalogLean/Net/`): a two-element netlist (a resistor from a
rail to the one free node, and a diode-connected NMOS from that node to ground). The first
`example` unfolds `Net.IsDCSolution` to the single KCL equation of the node; the second
instantiates `Net.dc_solution_isolated` from an assumed cover.
-/

namespace NetSemanticsTest

open NetCheck

/-- One free node `X`, one rail `vdd` (external parameter 0), no current source. `M1` is listed
first: drain and gate at `X`, source and bulk at ground, `W/L = 10`, `L = 1`. `R1` (10 µS) runs
from `vdd` to `X`. -/
def tnet : Netlist 1 1 1 where
  nodeNames := ["X"]
  rails := [⟨"vdd", "V1", .ext 0⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M1" .level1t .n (.free 0) (.free 0) .gnd .gnd 10 1,
      .res "R1" (.rail 0) (.free 0) 10 ]

/-- KCL at `X`: the drain current of `M1` (into its drain, out of `X`) plus the resistor
current `10·(vX − vdd)` (out of `X`) is zero. -/
example (p : Net.Params 1) (v : Fin 1 → ℝ) :
    Net.IsDCSolution tnet p v ↔
      Net.mosDrainCur (Net.devParams tnet p .n 10 1) .n p.T (v 0) (v 0) 0 0 +
        10 * (v 0 - p.ext 0) = 0 := by
  simp [Net.IsDCSolution, tnet, Net.elemOut, Net.volt, Net.srcVal, NetCheck.Netlist.railVal,
    Fin.forall_fin_one]

/-- The rail voltage is the external parameter. -/
example (p : Net.Params 1) (v : Fin 1 → ℝ) : Net.volt tnet p v (.rail 0) = p.ext 0 := by
  simp [Net.volt, Net.srcVal, NetCheck.Netlist.railVal, tnet]

/-- `Net.dc_solution_isolated` applied to an assumed cover (any root box containing the
ranges, any certificate builder, every leaf satisfying `Net.LeafSem`). -/
example (R : Ranges 1) (Sp : Spec 1) (mk : Net.IBox (7 + 1) → LeafData → Net.LeafCert 1 1)
    (B0 : Net.IBox (7 + 1)) (hroot : ∀ p : Net.Params 1, p.In R → B0.toBox.Mem p.toVec)
    (cov : Tree) (hcov : Net.Tree.AllLeaves (fun B d => Net.LeafSem tnet Sp B.toBox (mk B d)) cov B0) :
    ∀ p : Net.Params 1, p.In R → ∃ v, Net.IsDCSolution tnet p v ∧ Net.MeetsSpec tnet Sp p v ∧
      ∀ v', Net.IsDCSolution tnet p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  Net.dc_solution_isolated tnet R Sp mk B0 hroot cov hcov

/-- The form the checker's soundness proof uses: certificates built by `Net.LeafCert.ofData`
(θ reference value supplied per box) and a leaf check whose `true` implies `Net.LeafSem`. -/
example (R : Ranges 1) (Sp : Spec 1) (θm : Net.IBox (7 + 1) → Int)
    (check : Netlist 1 1 1 → Net.IBox (7 + 1) → LeafData → Spec 1 → Bool)
    (check_sound : ∀ B d, check tnet B d Sp = true →
      Net.LeafSem tnet Sp B.toBox (Net.LeafCert.ofData d B (θm B)))
    (B0 : Net.IBox (7 + 1)) (hroot : ∀ p : Net.Params 1, p.In R → B0.toBox.Mem p.toVec)
    (cov : Tree) (hcov : Net.Tree.AllLeaves (fun B d => check tnet B d Sp = true) cov B0) :
    ∀ p : Net.Params 1, p.In R → ∃ v, Net.IsDCSolution tnet p v ∧ Net.MeetsSpec tnet Sp p v ∧
      ∀ v', Net.IsDCSolution tnet p v' → (∀ i, |v' i - v i| ≤ (Sp.rad i : ℝ)) → v' = v :=
  Net.dc_solution_isolated_of_check tnet R Sp check (fun B d => Net.LeafCert.ofData d B (θm B))
    check_sound B0 hroot cov hcov

/-- `ofData` reads the fixed-point data at `D = 10^12`: `w = [2·10^9]` is 2 mV, `η = 1/10`. -/
example (B : Net.IBox (7 + 1)) :
    (Net.LeafCert.ofData (n := 1) ⟨[0], [], [], [2000000000], []⟩ B 0).w 0 = 2 / 1000 ∧
      (Net.LeafCert.ofData (n := 1) ⟨[0], [], [], [2000000000], []⟩ B 0).η = 1 / 10 := by
  simp [Net.LeafCert.ofData, Net.ofFx]
  norm_num

/-- Through `mosDrainCur`: for `0 ≤ vX` the diode-connected NMOS (no swap, `vsb = 0`) draws
`(Level1T.device P T).id (vX, vX, 0)` out of `X`. -/
example (p : Net.Params 1) (v : Fin 1 → ℝ) (h : 0 ≤ v 0) :
    Net.IsDCSolution tnet p v ↔
      (Level1T.device (Net.devParams tnet p .n 10 1) p.T).id (v 0, v 0, 0) +
        10 * (v 0 - p.ext 0) = 0 := by
  simp [Net.IsDCSolution, tnet, Net.elemOut, Net.volt, Net.srcVal, NetCheck.Netlist.railVal,
    Fin.forall_fin_one, Net.mosDrainCur, Net.chanCur, Net.sgn, h]

/-- PMOS: `M2` with source and bulk at the rail `vdd` (external parameter 0), gate and drain at
`X`; `R2` (10 µS) from `X` to ground. -/
def pnet : Netlist 1 1 1 where
  nodeNames := ["X"]
  rails := [⟨"vdd", "V1", .ext 0⟩]
  techN := ⟨.const (8 / 100), 1 / 1000⟩
  techP := ⟨.const (1 / 10), 1 / 1000⟩
  T0 := 30015 / 100
  elems :=
    [ .mos "M2" .level1t .p (.free 0) (.free 0) (.rail 0) (.rail 0) 20 1,
      .res "R2" (.free 0) .gnd 10 ]

/-- Sign normalisation: for `vX ≤ vdd` the PMOS is evaluated at
`(vsg, vsd, vbs) = (vdd − vX, vdd − vX, 0)` and its current flows into `X` (it enters the node,
so it appears with a minus sign among the currents leaving `X`); the resistor takes `10·vX`
out of `X`. -/
example (p : Net.Params 1) (v : Fin 1 → ℝ) (h : v 0 ≤ p.ext 0) :
    Net.IsDCSolution pnet p v ↔
      -(Level1T.device (Net.devParams pnet p .p 20 1) p.T).id
          (p.ext 0 - v 0, p.ext 0 - v 0, 0) + 10 * v 0 = 0 := by
  have h' : -p.ext 0 ≤ -v 0 := neg_le_neg h
  simp [Net.IsDCSolution, pnet, Net.elemOut, Net.volt, Net.srcVal, NetCheck.Netlist.railVal,
    Fin.forall_fin_one, Net.mosDrainCur, Net.chanCur, Net.sgn, h']
  ring_nf

end NetSemanticsTest
