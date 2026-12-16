import AnalogLean.Net.Dev.SemanticsX
import AnalogLean.Net.Dev.GainSem

/-!
# Gain semantics with per-device offsets (trusted definition)

`TransferGainX`, `residualBrkX`, `LoopGainX`, `MeetsGainX` are `TransferGainM`, `residualBrkM`,
`LoopGainM`, `MeetsGainM` (the originals `Net.TransferGain` … `Net.MeetsGain` state what they
mean) with the residual `residualX Md Dd` in place of `residualM Md`: every MOS evaluated at its
own point `pAt` (its vt0 and gain-factor offsets, `SemanticsX`), the ranged resistors and diodes
as branches. On a netlist without offsets, ranged resistors or diodes (`plainVals`) each is
equivalent to its `M` definition (`NetSound.meetsGainX_iff_plain`).

**Offsets under the loop break.** `Netlist.breakAt` keeps every element in place and lifts the
offset expressions, so each device keeps its offsets in the broken netlist; the test voltage is
a new last external parameter that no lifted expression reads (`NetSound.pAt_breakAt`).

**The source derivative.** A transfer gain's derivative in `p.ext k` is the true derivative of
`residualX`: if external parameter `k` occurs in a `vtOff` or `betaOff` expression, moving it
also moves those devices' offsets, and the gain includes that term. When `k` occurs in no offset
expression, the gain equals the gain with every offset frozen at its value at `p`
(`NetSound.transferGainX_iff_frozen`). Whether `k` occurs is for the reader to check on the
`netlist` literal; a generated module states it as a lemma proved by `decide`.

**Sizing scope** (a `betaOff` entry used as a width variable, `W = (1 + β)·W_nom`): with `β`
within `[−1/2, 1/2]` a width spans at most 0.5–1.5× its nominal value. `L` is fixed. Only the DC
quantities (DC solution, specs, gain) see the width; capacitances stay at the nominal `W`, so a
sizing statement says nothing about frequency. `β` is a gain factor only for a model with
`DevModel.Slot0Gain`. Each device has one `betaOff` entry: sizing combined with mismatch is one
expression per device (for example `s + δ`), and a fixed `±kσ` mismatch range across a sizing
range is valid only with `σ` taken at the smallest `W` of that range.
-/

namespace Net

open NetCheck

variable {n r nx : ℕ}

/-- `TransferGainM` over `residualX`. -/
def TransferGainX (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (k : Fin nx) (o : Fin n) (a : ℝ) : Prop :=
  ∃ (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
    HasFDerivAt (residualX Md Dd N p) J v ∧
    HasDerivAt (fun u => residualX Md Dd N (p.setExt k u) v) b (p.ext k) ∧
    Function.Bijective J ∧ J x = -b ∧ a = x o

/-- `residualBrkM` over `residualX`. -/
noncomputable def residualBrkX (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx)
    (p : Params nx) (dev : String) (vt : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  residualX Md Dd (N.breakAt dev) (p.snocExt vt) v

/-- `LoopGainM` over `residualX`. -/
def LoopGainX (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx) (p : Params nx)
    (v : Fin n → ℝ) (dev : String) (T : ℝ) : Prop :=
  ∃ g, N.brkGate dev = some g ∧
    ∃ (J' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ),
      HasFDerivAt (residualBrkX Md Dd N p dev (v g)) J' v ∧
      HasDerivAt (fun vt => residualBrkX Md Dd N p dev vt v) b (v g) ∧
      Function.Bijective J' ∧ J' x = -b ∧ T = -x g

/-- `MeetsGainM` over `residualX`. -/
def MeetsGainX (Md : DevModel) (Dd : DiodeModel) (N : Netlist n r nx) (G : GainSpec n)
    (p : Params nx) (v : Fin n → ℝ) : Prop :=
  match G.kind with
  | .transfer src o =>
      ∃ h : src < nx, ∃ a, TransferGainX Md Dd N p v ⟨src, h⟩ o a ∧
        ((G.min : ℚ) : ℝ) ≤ gainSign G * a
  | .loop dev => ∃ T, LoopGainX Md Dd N p v dev T ∧ ((G.min : ℚ) : ℝ) ≤ gainSign G * T

end Net
