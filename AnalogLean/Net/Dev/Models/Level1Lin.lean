import AnalogLean.Net.Dev.Model

/-!
# A demonstration device model: `Level1Lin` (trusted definition)

**A demonstration model for the device-model interface, not a claim about silicon.** It shows
that a second law goes through the generic DC check end to end. A square-law MOS model that
differs from the reference `Level1T` in its current law:

* **mobility linear in temperature**: `k(T) = µCox·W/L·(1 − s·(T − T0))` with the slope `s`
  (1/K) a model parameter of the polarity (the netlist's first `modelN`/`modelP` entry, a
  constant or a ranged external parameter; `1/200` is about the first-order expansion of
  `(T/T0)^(−3/2)` at `T0 = 300 K`; no `θ`), where `Level1T` uses `µCox·W/L·(T/T0)^(−3/2)`. `k` is
  negative where `s·(T − T0) > 1`; theorems over this model hold as stated there too (its
  contract `NetSound.level1linContract` does not need `k > 0`), but the model means nothing
  there. That `k > 0` is the generator's guarantee (untrusted Python: it rejects a ranges file
  with `s·(T − T0) ≥ 1` at a corner of the slope and temperature ranges), not the theorem's; a
  reader checks it from the statement's literals (the shipped theorem files: `s = 1/200`,
  T ∈ [233.15, 398.15] K, T0 = 300.15 K, so `s·(T − T0) ∈ [−0.335, 0.49]`);
* **channel-length modulation on the drain voltage beyond saturation**: saturation current
  `k/2·d²·(1 + λ·(vds − d))`, triode current `k·(d·vds − vds²/2)` with no `λ` term (the
  current is continuous at `vds = d`, not differentiable there unless `λ·d = 0`: the
  `vds`-derivative is `0` from below and `k·λ·d²/2` from above), where `Level1T` multiplies both by
  `1 + λ·vds`;
* the same threshold `vt = vt0 − κ·(T − T0) + η·vsb`, overdrive `d = vgs − vt`, cutoff at
  `d ≤ 0` with zero current, `vdsat = d`, `Level1T`'s parameter record (`Level1T.Params`, bound
  from the slots `µCox, vt0, η` and the tech constants `κ, λ0` exactly as `level1tModel`) plus
  the slope, and the same symmetric channel (drain and source swap roles when `vs > vd`).

Units as `Level1T`: currents in µA, voltages in V, temperatures in K, µCox in µA/V², `L` in µm.
Not modelled (as `Level1T`): subthreshold conduction, velocity saturation, mobility
degradation with the field, junction and leakage currents, gate current (the semantics stamps
drain and source only), mismatch (process values are shared per polarity), self-heating. The
body effect is linear in `vsb`, also for `vsb < 0`. `l > 0`, `wl > 0` and `T0 > 0` are assumed,
not checked here (`λ = λ0/l` through `level1tModel.bind`, where `x/0 = 0` would apply silently).
The `vdsat` boundary is proven against the current (`cur_sat`). The model exists to exercise
the device-model interface; it is not a calibrated model; no ngspice model matches it.
-/

namespace Net.Dev.Level1Lin

open Net

/-- The per-device record: `Level1T`'s and the mobility slope `s` (1/K). -/
structure Params where
  base : Level1T.Params
  slope : ℝ

/-- `k(T) = k0·(1 − s·(T − T0))`. -/
noncomputable def kT (P : Params) (T : ℝ) : ℝ := P.base.k0 * (1 - P.slope * (T - P.base.T0))

/-- Drain current of the sign-normalised device on a bias in the labelled orientation
(`vds ≥ 0` meant): cutoff, triode, saturation. -/
noncomputable def id (P : Params) (T : ℝ) (b : Env.Bias) : ℝ :=
  if b.vgs - Level1T.vt P.base T b.vsb ≤ 0 then 0
  else if b.vds < b.vgs - Level1T.vt P.base T b.vsb then
    kT P T * ((b.vgs - Level1T.vt P.base T b.vsb) * b.vds - b.vds * b.vds / 2)
  else kT P T / 2 * ((b.vgs - Level1T.vt P.base T b.vsb) * (b.vgs - Level1T.vt P.base T b.vsb)) *
    (1 + P.base.lam * (b.vds - (b.vgs - Level1T.vt P.base T b.vsb)))

/-- The symmetric channel: if `vs ≤ vd` the current is `id` at `(vg − vs, vd − vs, vs − vb)`,
otherwise drain and source swap roles and the current is negated. -/
noncomputable def cur (P : Params) (T vd vg vs vb : ℝ) : ℝ :=
  if vs ≤ vd then id P T (vg - vs, vd - vs, vs - vb)
  else -id P T (vg - vd, vs - vd, vd - vb)

/-- The model: one model parameter per polarity, the slope (tech constant `2`, after `κ, λ0`). -/
noncomputable def model : DevModel where
  nq := 1
  P := Params
  bind s tc wl l T0 := ⟨level1tModel.bind s tc wl l T0, tc.getD 2 0⟩
  cur := cur
  vdsat P T b := b.vgs - Level1T.vt P.base T b.vsb

/-- `vdsat` is the current's saturation boundary: on the bias in the labelled
orientation, with positive overdrive `d` and `vdsat ≤ vds`, the model's current is the
saturation-branch law `k(T)/2·d²·(1 + λ·(vds − d))`. -/
theorem cur_sat (P : Params) (T vd vg vs vb : ℝ)
    (hd : 0 < (vg - vs) - Level1T.vt P.base T (vs - vb))
    (hv : model.vdsat P T (vg - vs, vd - vs, vs - vb) ≤ vd - vs) :
    model.cur P T vd vg vs vb =
      kT P T / 2 * (((vg - vs) - Level1T.vt P.base T (vs - vb)) *
        ((vg - vs) - Level1T.vt P.base T (vs - vb))) *
        (1 + P.base.lam * ((vd - vs) - ((vg - vs) - Level1T.vt P.base T (vs - vb)))) := by
  have hv' : (vg - vs) - Level1T.vt P.base T (vs - vb) ≤ vd - vs := hv
  have hvd : vs ≤ vd := by linarith
  show cur P T vd vg vs vb = _
  rw [cur, ite_eq_left hvd, id]
  split_ifs with h1 h2
  · exact absurd h1 (not_le.mpr hd)
  · exact absurd h2 (not_lt.mpr hv')
  · rfl

end Net.Dev.Level1Lin
