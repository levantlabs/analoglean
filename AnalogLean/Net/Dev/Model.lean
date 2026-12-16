import AnalogLean.Net.Semantics

/-!
# Device-model interface, trusted side (`Net.DevModel`)

What the netlist semantics needs from a MOS model: a per-device parameter record built from the
device's process slots, its tech constants, its geometry and the reference temperature
(`bind`), the channel current of the sign-normalised (NMOS) device from drain to source at
temperature `T` and terminal voltages `(vd, vg, vs, vb)` (`cur`; the model owns its symmetry
under a source/drain swap), and the saturation voltage that the headroom spec compares with
(`vdsat`, on the bias in the labelled orientation).

The polarity sign normalisation (`sgn`) and everything above the device (KCL, sources,
resistors, specs) are model-independent. `level1tModel` is the reference instance:
`bind` is `devParams`, `cur` is `chanCur`, `vdsat` is `Level1T.device`'s.

The semantics over a model: `Net.IsDCSolutionM` / `Net.MeetsSpecM` (`Dev/Semantics.lean`),
the gain definitions (`Dev/GainSem.lean`), the forced gain (`Dev/ForcedSem.lean`), the UGF
stage S1 (`Dev/FreqSem.lean`), stage S2 UGF, PM and crossover with a capacitance model
(`Dev/FreqS2Sem.lean`: `CapModel`, `MeetsUGF2M`, `MeetsPM2M`, `MeetsXover2M`, `MeetsPMDeg2M`),
the DC check with extra branches (`Dev/SemanticsX.lean`: `IsDCSolutionX`, `MeetsSpecX`), the
dead state (`Dev/DeadSem.lean`) and all DC states (`Dev/StatesSem.lean`); `mosDrainCurM level1tModel` equals `mosDrainCur` by definition, so at
the reference model they are the original definitions. Other instances:
`Net.Dev.Level1Lin.model` (`Dev/Models/Level1Lin.lean`), `Net.Dev.Level1BD.model`
(`Dev/Models/Level1BD.lean`).

**What a reader must check of a model before trusting a theorem over it** (nothing in the
interface enforces these, the model's docstring and lemmas must show them):
1. `cur` is in µA, from terminal voltages in V and the temperature in K, and positive from drain
   to source for the NMOS-normalised device (the semantics' KCL mixes it with resistor currents
   in µA from conductances in µS and with current sources in µA);
2. `bind` reads process slot `i` with the meaning and unit of `Process` field `i` (µCox in
   µA/V², vt0 in V, η dimensionless), or ignores it; the ranges file's labels name these
   fields, so a model reading a slot as something else would make the labels lie. Likewise the
   tech constants `κ` (V/K) and `λ0` (µm/V), and each model parameter as its docstring says;
3. `cur` handles a source/drain swap itself (the model owns its symmetry);
4. `vdsat` (V) is `cur`'s saturation boundary: the model proves that its current is the
   saturation-branch law wherever the overdrive is positive and `vdsat ≤ vds`
   (`level1tModel_cur_sat`, `Net.Dev.Level1Lin.cur_sat`, `Net.Dev.Level1BD.cur_sat`; audited).

Today's limits of the interface: a 4-terminal MOS whose record is bound from three per-polarity
process slots (`procSlots`: µCox, vt0, η, in that order; a model may ignore any of them) and the
tech constants `[κ, λ0]` followed by the model's own `nq` per-polarity parameters, read from the
netlist's `modelN`/`modelP` (`techVals`).
-/

namespace Net

open NetCheck

/-- A MOS model, trusted side. -/
structure DevModel where
  /-- model parameters per polarity: the first `nq` entries of the netlist's `modelN`/`modelP`
  (each a constant or a ranged external parameter), appended to the tech constants -/
  nq : ℕ
  /-- the per-device parameter record -/
  P : Type
  /-- the record of a device from its process slots (slot `i` is `Process` field `i`: µCox in
  µA/V², vt0 in V, η; `procSlots`), its tech constants (`[κ, λ0]` in V/K and µm/V, then its `nq`
  model parameters), `W/L`, `L` (µm) and the reference temperature `T0` (K). A tech constant or
  slot the netlist does not supply reads as `0` (`List.getD`, `procSlots`): an empty
  `modelN`/`modelP` gives every model parameter the value `0` here, and only the checker's
  `layoutOk` (exactly `nq` entries per polarity) rejects such a netlist. -/
  bind : (ℕ → ℝ) → List ℝ → ℚ → ℚ → ℝ → P
  /-- channel current in µA of the sign-normalised device (PMOS: all four voltages negated by the
  semantics, `mosDrainCurM`), flowing from drain to source: `cur P T vd vg vs vb`, at the
  absolute terminal voltages in V and the temperature `T` in K; the physical direction
  (positive from drain to source). The model
  owns its symmetry under a source/drain swap. Nothing here requires that the current depend on
  the voltages only through differences; the dead-state contract (`ContractD.off_cur`, which sees
  only the four oriented differences) can be met only by a model whose off current is fixed by
  them. -/
  cur : P → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- saturation voltage (V) on the sign-normalised bias in the labelled orientation. Trusted and
  free: it alone defines "saturation" in the headroom spec (`MeetsHeadroomM`: `vds − vdsat ≥
  margin`), and no field or contract (`NetSound.Contract`) ties it to `cur`. A wrong `vdsat`
  gives a true theorem about the wrong boundary. Each model therefore states and proves, next to
  its definition, that its current is the saturation-branch law wherever `vds ≥ vdsat` (with
  positive overdrive), so a reader can check the boundary against the law; a model without that
  lemma has a `vdsat` that nothing ties to its current. (`level1tModel_cur_sat`;
  `Level1Lin.cur_sat`, `Level1BD.cur_sat`.) -/
  vdsat : P → ℝ → Env.Bias → ℝ

/-- Current flowing from the drain node into the drain terminal under model `M`: a PMOS is
evaluated on negated voltages and its current negated. -/
noncomputable def mosDrainCurM (M : DevModel) (P : M.P) (pol : Pol) (T vd vg vs vb : ℝ) : ℝ :=
  sgn pol * M.cur P T (sgn pol * vd) (sgn pol * vg) (sgn pol * vs) (sgn pol * vb)

/-- The reference model: `Level1T` with the symmetric channel `chanCur`. Slots
`µCox, vt0, η`; tech constants `κ, λ0`. Not modelled: subthreshold conduction, velocity
saturation, mobility degradation with the field, junction, leakage and gate currents; the
cutoff current is exactly zero. -/
noncomputable def level1tModel : DevModel where
  nq := 0
  P := Level1T.Params
  bind s tc wl l T0 :=
    { k0 := s 0 * (wl : ℝ), vt0 := s 1, lam := tc.getD 1 0 / (l : ℝ), eta := s 2,
      kappa := tc.getD 0 0, T0 := T0 }
  cur := chanCur
  vdsat P T b := (Level1T.device P T).vdsat b

/-- The process slots of a polarity at a parameter point. -/
def procSlots {nx : ℕ} (p : Params nx) (pol : Pol) : ℕ → ℝ
  | 0 => (p.proc pol).mucox
  | 1 => (p.proc pol).vt0
  | 2 => (p.proc pol).eta
  | _ => 0

/-- The tech constants of a polarity at a parameter point for a model reading `nq` model
parameters: `[κ, λ0]` (`λ0` read like a source value), then the first `nq` entries of the
netlist's model parameters of the polarity (`Netlist.model`), each read like a source value. -/
noncomputable def techVals {n r nx : ℕ} (nq : ℕ) (N : Netlist n r nx) (p : Params nx)
    (pol : Pol) : List ℝ :=
  [((N.tech pol).kappa : ℝ), srcVal p (N.tech pol).lambda0] ++
    ((N.model pol).take nq).map (srcVal p)

theorem level1tModel_bind {n r nx : ℕ} (N : Netlist n r nx) (p : Params nx) (pol : Pol)
    (wl l : ℚ) :
    level1tModel.bind (procSlots p pol) (techVals 0 N p pol) wl l ((N.T0 : ℚ) : ℝ) =
      devParams N p pol wl l := rfl

theorem mosDrainCurM_level1t (P : Level1T.Params) (pol : Pol) (T vd vg vs vb : ℝ) :
    mosDrainCurM level1tModel P pol T vd vg vs vb = mosDrainCur P pol T vd vg vs vb := rfl

/-- `vdsat` is the current's saturation boundary: on the bias in the labelled
orientation `b = (vg − vs, vd − vs, vs − vb)`, with positive overdrive and `vdsat ≤ vds`, the
model's current is the saturation-branch law `kT/2·d²·(1 + λ·vds)`. -/
theorem level1tModel_cur_sat (P : Level1T.Params) (T vd vg vs vb : ℝ)
    (hd : 0 < (vg - vs) - Level1T.vt P T (vs - vb))
    (hv : level1tModel.vdsat P T (vg - vs, vd - vs, vs - vb) ≤ vd - vs) :
    level1tModel.cur P T vd vg vs vb = Level1T.satId P T (vg - vs, vd - vs, vs - vb) := by
  have hv' : (vg - vs) - Level1T.vt P T (vs - vb) ≤ vd - vs := hv
  have hvd : vs ≤ vd := by linarith
  show chanCur P T vd vg vs vb = _
  rw [chanCur, ite_eq_left hvd]
  show (Level1T.device P T).id (vg - vs, vd - vs, vs - vb) = _
  simp only [Level1T.device]
  split_ifs with h1 h2
  · exact absurd h1 (not_le.mpr hd)
  · exact absurd h2 (not_lt.mpr hv')
  · rfl

end Net
