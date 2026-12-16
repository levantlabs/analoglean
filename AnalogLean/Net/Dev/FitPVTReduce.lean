import AnalogLean.Net.Dev.FitPVTNonvac
import NetCheck.Dev.FitPVTGain

/-!
# The PVT-box semantics at one point is the fitted kind's (proof side; not trusted)

At a fixed parameter point `p`, a `DevFamP` is a `DevFam` (`Dp N D p`: each card name's
function at the process values of its polarity at `p`). When every MOS element's polarity is
its name's (`PolCons`), the DC residual, DC solutions and the gain definitions of the PVT-box kind
at `p` are the fitted kind's at `p` with `Dp N D p` (`residualFP_eq_Dp`, `isDCSolutionFP_iff_Dp`,
`meetsGainFP_iff_Dp`; for a transfer gain the source occurs in no model list, so the process
values do not move with it; the loop break keeps the process values, `procVals_breakAt`). The
single-corner fitted kind's net-level lemmas (`FitNet.lean`, `FitGainNet.lean`) then apply.
-/

namespace Net

open NetCheck NetCheck.Dev.FitPVT

variable {n r nx : ℕ}

/-- The family at the point `p`: each name's function at its polarity's process values. -/
def Dp (N : Netlist n r nx) (D : DevFamP) (p : Params nx) : DevFam :=
  fun nm T u => D nm T (procVals N (polOf N nm) p) u

theorem residualFP_eq_Dp (N : Netlist n r nx) (hP : PolCons N) (D : DevFamP) (p : Params nx) :
    residualFP N D p = residualF N (Dp N D p) p := by
  funext v i
  simp only [residualFP, residualF]
  congr 1
  apply List.map_congr_left
  intro e he
  have h := hP e he
  cases e with
  | mos nm m pol d g s b wl l =>
      simp only at h
      simp [elemOutFP, elemOutF, Dp, h]
  | res => rfl
  | isrc => rfl
  | cap => rfl

theorem isDCSolutionFP_iff_Dp (N : Netlist n r nx) (hP : PolCons N) (D : DevFamP) (p : Params nx)
    (v : Fin n → ℝ) : IsDCSolutionFP N D p v ↔ IsDCSolutionF N (Dp N D p) p v := by
  unfold IsDCSolutionFP IsDCSolutionF
  rw [residualFP_eq_Dp N hP]
  rfl

theorem procVals_setExt (N : Netlist n r nx) (k : Fin nx)
    (hk : (N.modelN ++ N.modelP).all (fun v => !v.isExt k.val) = true) (pol : Pol)
    (p : Params nx) (u : ℝ) : procVals N pol (p.setExt k u) = procVals N pol p := by
  simp only [List.all_eq_true, List.mem_append, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  have h : ∀ s ∈ N.model pol, srcVal (p.setExt k u) s = srcVal p s := by
    intro s hs
    have hs' := hk s (by cases pol <;> simp_all [Netlist.model])
    cases s with
    | const c => rfl
    | ext j =>
        have hj : j ≠ k := by
          intro hjk; subst hjk; simp [SrcVal.isExt] at hs'
        simp [srcVal, Params.setExt, Function.update, hj]
  simp only [procVals]
  exact List.map_congr_left h

theorem Dp_setExt (N : Netlist n r nx) (D : DevFamP) (k : Fin nx)
    (hk : (N.modelN ++ N.modelP).all (fun v => !v.isExt k.val) = true) (p : Params nx) (u : ℝ) :
    Dp N D (p.setExt k u) = Dp N D p := by
  funext nm T x
  simp only [Dp, procVals_setExt N k hk]

theorem polOf_breakAt (N : Netlist n r nx) (dev nm : String) :
    polOf (N.breakAt dev) nm = polOf N nm := by
  simp only [polOf, Netlist.breakAt, List.find?_map]
  have hc : (Elem.isMosNamed (n := n) (r := r + 1) (nx := nx + 1) nm ∘
      Elem.breakGate (n := n) (r := r) (nx := nx) dev) = Elem.isMosNamed nm := by
    funext e; cases e <;> rfl
  rw [hc]
  cases N.elems.find? (Elem.isMosNamed nm) with
  | none => rfl
  | some e => cases e <;> rfl

theorem polCons_breakAt (N : Netlist n r nx) (hP : PolCons N) (dev : String) :
    PolCons (N.breakAt dev) := by
  intro e he
  simp only [Netlist.breakAt, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  have h := hP e0 he0
  cases e0 with
  | mos nm m pol d g s b wl l =>
      simp only [Elem.breakGate, polOf_breakAt]
      exact h
  | res => trivial
  | isrc => trivial
  | cap => trivial

theorem Dp_breakAt (N : Netlist n r nx) (D : DevFamP) (dev : String) (p : Params nx) (vt : ℝ) :
    Dp (N.breakAt dev) D (p.snocExt vt) = Dp N D p := by
  funext nm T x
  simp only [Dp, polOf_breakAt, procVals_breakAt]

theorem meetsGainFP_iff_Dp (N : Netlist n r nx) (hP : PolCons N) (G : GainSpec n)
    (hG : gainModelOkC N G = true) (D : DevFamP) (p : Params nx) (v : Fin n → ℝ) :
    MeetsGainFP N G D p v ↔ MeetsGainF N G (Dp N D p) p v := by
  unfold MeetsGainFP MeetsGainF
  unfold gainModelOkC at hG
  split
  · rename_i src o hk
    rw [hk] at hG
    simp only at hG
    refine exists_congr fun hsrc => exists_congr fun a => and_congr ?_ Iff.rfl
    unfold TransferGainFP TransferGainF
    have hfun : (fun u => residualFP N D (p.setExt ⟨src, hsrc⟩ u) v) =
        fun u => residualF N (Dp N D p) (p.setExt ⟨src, hsrc⟩ u) v := by
      funext u
      rw [residualFP_eq_Dp N hP, Dp_setExt N D ⟨src, hsrc⟩ hG]
    rw [hfun, residualFP_eq_Dp N hP]
  · rename_i dev hk
    refine exists_congr fun T => and_congr ?_ Iff.rfl
    unfold LoopGainFP LoopGainF residualBrkFP residualBrkF
    have hb : ∀ vt, residualFP (N.breakAt dev) D (p.snocExt vt) =
        residualF (N.breakAt dev) (Dp N D p) (p.snocExt vt) := fun vt => by
      rw [residualFP_eq_Dp _ (polCons_breakAt N hP dev), Dp_breakAt]
    simp only [hb]

end Net
