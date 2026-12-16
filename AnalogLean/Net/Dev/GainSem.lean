import AnalogLean.Net.Dev.Semantics
import AnalogLean.Net.Gain

/-!
# Gain semantics over a device model (trusted definition, generic)

`TransferGainM`, `residualBrkM`, `LoopGainM`, `MeetsGainM` are `TransferGain`, `residualBrk`,
`LoopGain`, `MeetsGain` (whose docstrings state what they mean) with the residual
`residualM Md` of the device model `Md` in place of `residual`. At the reference model they
are the original definitions (`*_level1t`, by `Iff.rfl`). Model-specific claims in the
originals' docstrings (the Level1T formulas, the residual C¹ near the point under the strict
region guards; the correspondence with SPICE `.tf`, which states the intended meaning and is
not a theorem) hold for `Md` only as far as its own docstring and contract give them.
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- `TransferGain` under the model `Md`. -/
def TransferGainM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (k : Fin nx) (o : Fin n) (a : ℝ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
    HasFDerivAt (residualM Md N p) J v ∧
    HasDerivAt (fun u => residualM Md N (p.setExt k u) v) b (p.ext k) ∧
    Function.Bijective J ∧ J x = -b ∧ a = x o

/-- `residualBrk` under the model `Md`. -/
noncomputable def residualBrkM (Md : DevModel) (N : Netlist n r nx) (p : Params nx)
    (dev : String) (vt : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  residualM Md (N.breakAt dev) (p.snocExt vt) v

/-- `LoopGain` under the model `Md`. -/
def LoopGainM (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (dev : String) (T : ℝ) : Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
      HasFDerivAt (residualBrkM Md N p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrkM Md N p dev vt v) b (v g) ∧
      Function.Bijective J' ∧ J' x = -b ∧ T = -x g

/-- `MeetsGain` under the model `Md`. -/
def MeetsGainM (Md : DevModel) (N : Netlist n r nx) (G : GainSpec n) (p : Params nx)
    (v : Fin n → ℝ) : Prop :=
  match G.kind with
  | .transfer src o =>
      ∃ h : src < nx, ∃ a, TransferGainM Md N p v ⟨src, h⟩ o a ∧
        ((G.min : ℚ) : ℝ) ≤ gainSign G * a
  | .loop dev => ∃ T, LoopGainM Md N p v dev T ∧ ((G.min : ℚ) : ℝ) ≤ gainSign G * T

theorem transferGainM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (k : Fin nx)
    (o : Fin n) (a : ℝ) : TransferGainM level1tModel N p v k o a ↔ TransferGain N p v k o a :=
  Iff.rfl

theorem loopGainM_level1t (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ) (dev : String)
    (T : ℝ) : LoopGainM level1tModel N p v dev T ↔ LoopGain N p v dev T := Iff.rfl

theorem meetsGainM_level1t (N : Netlist n r nx) (G : GainSpec n) (p : Params nx)
    (v : Fin n → ℝ) : MeetsGainM level1tModel N G p v ↔ MeetsGain N G p v := Iff.rfl

/-- The loop gain is minus the transfer gain from the test voltage to the gate node. -/
theorem loopGainM_iff (Md : DevModel) (N : Netlist n r nx) (p : Params nx) (v : Fin n → ℝ)
    (dev : String) (T : ℝ) : LoopGainM Md N p v dev T ↔ ∃ g, N.brkGate dev = some g ∧
      TransferGainM Md (N.breakAt dev) (p.snocExt (v g)) v (Fin.last nx) g (-T) := by
  have hfun : ∀ g : Fin n, (fun u => residualM Md (N.breakAt dev)
      ((p.snocExt (v g)).setExt (Fin.last nx) u) v) = fun vt => residualBrkM Md N p dev vt v := by
    intro g; funext u; simp [residualBrkM, Params.snocExt_setExt_last]
  constructor
  · rintro ⟨g, hg, J, b, x, hJ, hb, hbij, hx, hT⟩
    refine ⟨g, hg, J, b, x, hJ, ?_, hbij, hx, by rw [hT, neg_neg]⟩
    rw [hfun g, Params.snocExt_last]; exact hb
  · rintro ⟨g, hg, J, b, x, hJ, hb, hbij, hx, hT⟩
    refine ⟨g, hg, J, b, x, hJ, ?_, hbij, hx, by rw [← hT, neg_neg]⟩
    rw [hfun g, Params.snocExt_last] at hb; exact hb

end Net
