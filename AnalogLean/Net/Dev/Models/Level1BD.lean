import AnalogLean.Net.Dev.Model
import AnalogLean.Net.Sound.Unary

/-!
# A demonstration device model: `Level1BD` (trusted definition)

**A demonstration model for the device-model interface, not a claim about silicon.** It tests
that the threshold, the saturation voltage, the region boundaries and the current law can all
be swapped. `Level1T` (square law, `(1 + λ·vds)` in both regions, `k = µCox·W/L·(T/T0)^(−3/2)`,
the same parameter record and symmetric channel) with two changes:

* **drain-induced barrier lowering**: the threshold falls with the drain voltage,
  `vt = vt0 − κ·(T − T0) + η·vsb − σ·vds` (`0 ≤ σ < m`, realistically `σ ≪ 1`, a model
  parameter of the polarity);
* **bulk charge**: with `d = vgs − vt`, the saturation voltage is `vdsat = d/m` (`m ≥ 1`, a model
  parameter of the polarity), the triode current `k·(d·vds − m·vds²/2)·(1 + λ·vds)` for
  `0 < vds < vdsat`, the saturation current `k·d²/(2m)·(1 + λ·vds)` for `vds ≥ vdsat`, and no
  current for `d ≤ 0`. The two laws agree at `vds = vdsat` (`tri_eq_sat_at_vdsat`, proven for
  `m ≥ 10⁻¹²`); their derivatives agree there too, by computation, not by a lemma (with
  `∂d/∂vds = σ`: `k·((σ·d/m)·(1 + λ·vds) + λ·d²/(2m))` in `vds`, `k·(d/m)·(1 + λ·vds)` in `vgs`).
  `id_sat`, `cur_sat`: with positive overdrive, at and above `vdsat` the current is the
  saturation law, so `vdsat` is the current's own boundary.

**Range.** Since `d` depends on `vds`, `vds ≥ vdsat` is `(m − σ)·vds ≥ d0` (`d0` is `d` at
`vds = 0`): for `0 ≤ σ < m` a half-line from `d0/(m − σ)`, and `vds − vdsat` is
`(m − σ)/m` times the distance to that boundary (a conservative margin). For `σ ≥ m` the order
inverts (`σ = m`: saturation exactly when `d0 ≤ 0`; `σ > m`: saturation only below a bound,
triode above) and a "saturated" device is no longer a current source (`gds → gm` as `σ → m`).
The definitions and `cur_sat` stay formally true there, but the model means something only for
`0 ≤ σ < m`; the ranges loader rejects `σ_hi ≥ m_lo`.

`1/m` is `UFun.eval (.recip 0) m` (`recipM`), the checker's reciprocal: `1/m` for every
`m ≥ 10⁻¹²` (`recipM_eq`), and the ranges loader requires `m ≥ 1`. Each model parameter is the
netlist's `modelN`/`modelP` entry (`m` first, then `σ`), a constant or a ranged external
parameter.

`σ ≥ 0`, `m ≥ 1` and `σ < m` are the generator's guarantees (untrusted Python, the ranges
loader), not the theorem's; a reader checks them from the statement's literals
(`modelN`/`modelP`, and the ranges of a ranged one). A missing entry of a short model list reads
as `0` (`Model.lean`): `m = 0` gives the clamped law (`1/m` read as `10¹²`, so
`vdsat = d·10¹²`), and only the checker's `layoutOk` rejects such a netlist.

Units as `Level1T`: currents in µA, voltages in V, temperatures in K, µCox in µA/V², `L` in µm;
`m` and `σ` dimensionless. Not modelled (as `Level1T`): subthreshold conduction, velocity
saturation, mobility degradation with the field, junction and leakage currents, gate current
(the semantics stamps drain and source only), mismatch (process values are shared per
polarity), self-heating; DIBL here is linear in `vds` and has no temperature or length
dependence; any physical limit on `vds`; `σ ≥ m` (above). Below `m = 10⁻¹²` the clamp makes the
law discontinuous at the boundary (`triId` uses `m`, `satId` and `vdsat` use `10¹²`);
unreachable under `m ≥ 1`. The body effect is linear in `vsb`, also for `vsb < 0`. `l > 0`,
`wl > 0` and `T0 > 0` are assumed, not checked here (`λ = λ0/l` through `level1tModel.bind`).
No ngspice model matches it.
-/

namespace Net.Dev.Level1BD

open Net NetCheck

/-- The per-device record: `Level1T`'s, the bulk-charge factor `m` and the DIBL coefficient `σ`. -/
structure Params where
  base : Level1T.Params
  m : ℝ
  sigma : ℝ

/-- The threshold with DIBL (bias in the labelled orientation). -/
def vt (P : Params) (T : ℝ) (b : Env.Bias) : ℝ := Level1T.vt P.base T b.vsb - P.sigma * b.vds

/-- The overdrive `d = vgs − vt`. -/
def ov (P : Params) (T : ℝ) (b : Env.Bias) : ℝ := b.vgs - vt P T b

/-- `1/m` (the checker's reciprocal, `1/max(m, 10⁻¹²)`). -/
noncomputable def recipM (P : Params) : ℝ := UFun.eval (.recip 0) P.m

/-- The saturation voltage `d/m`. -/
noncomputable def vdsat (P : Params) (T : ℝ) (b : Env.Bias) : ℝ := ov P T b * recipM P

/-- Triode current `k·(d·vds − m·vds²/2)·(1 + λ·vds)`. -/
noncomputable def triId (P : Params) (T : ℝ) (b : Env.Bias) : ℝ :=
  Level1T.kT P.base T * (ov P T b * b.vds - P.m * (b.vds * b.vds) / 2) * (1 + P.base.lam * b.vds)

/-- Saturation current `k·d²/(2m)·(1 + λ·vds)`. -/
noncomputable def satId (P : Params) (T : ℝ) (b : Env.Bias) : ℝ :=
  Level1T.kT P.base T / 2 * (ov P T b * ov P T b) * recipM P * (1 + P.base.lam * b.vds)

/-- Drain current of the sign-normalised device on a bias in the labelled orientation
(`vds ≥ 0` meant): cutoff, triode, saturation. -/
noncomputable def id (P : Params) (T : ℝ) (b : Env.Bias) : ℝ :=
  if ov P T b ≤ 0 then 0
  else if b.vds < vdsat P T b then triId P T b
  else satId P T b

/-- The symmetric channel: if `vs ≤ vd` the current is `id` at `(vg − vs, vd − vs, vs − vb)`,
otherwise drain and source swap roles and the current is negated. -/
noncomputable def cur (P : Params) (T vd vg vs vb : ℝ) : ℝ :=
  if vs ≤ vd then id P T (vg - vs, vd - vs, vs - vb)
  else -id P T (vg - vd, vs - vd, vd - vb)

/-- The model: two model parameters per polarity, `m` and `σ` (tech constants `2`, `3`). -/
noncomputable def model : DevModel where
  nq := 2
  P := Params
  bind s tc wl l T0 := ⟨level1tModel.bind s tc wl l T0, tc.getD 2 0, tc.getD 3 0⟩
  cur := cur
  vdsat := vdsat

theorem recipM_eq (P : Params) (h : ((0 : ℕ) + 1 : ℝ) / 10 ^ 12 ≤ P.m) : recipM P = 1 / P.m := by
  simp only [recipM, UFun.eval, one_div]
  rw [max_eq_left (by exact_mod_cast h)]

theorem recipM_pos (P : Params) : 0 < recipM P := by
  simp only [recipM, UFun.eval]
  exact inv_pos.mpr (lt_max_of_lt_right (by norm_num))

/-- At and above the saturation voltage, with positive overdrive, the current is the saturation
law (`vdsat` is tied to the region boundary of the current law). -/
theorem id_sat (P : Params) (T : ℝ) (b : Env.Bias) (hd : 0 < ov P T b)
    (hv : vdsat P T b ≤ b.vds) : id P T b = satId P T b := by
  simp only [id]
  rw [ite_eq_right (not_le.mpr hd), ite_eq_right (not_lt.mpr hv)]

/-- `vdsat` is the current's saturation boundary at the model's `cur`: on the
bias in the labelled orientation `b = (vg − vs, vd − vs, vs − vb)`, with positive overdrive and
`vdsat ≤ vds`, the current is the saturation law `satId`. -/
theorem cur_sat (P : Params) (T vd vg vs vb : ℝ) (hd : 0 < ov P T (vg - vs, vd - vs, vs - vb))
    (hv : model.vdsat P T (vg - vs, vd - vs, vs - vb) ≤ vd - vs) :
    model.cur P T vd vg vs vb = satId P T (vg - vs, vd - vs, vs - vb) := by
  have hvd : vs ≤ vd := by
    have : 0 < vdsat P T (vg - vs, vd - vs, vs - vb) := mul_pos hd (recipM_pos P)
    have h2 : vdsat P T (vg - vs, vd - vs, vs - vb) ≤ vd - vs := hv
    linarith
  show cur P T vd vg vs vb = _
  simp only [cur, ite_eq_left hvd]
  exact id_sat P T _ hd hv

/-- Below the saturation voltage, with positive `vds`, the current is the triode law. -/
theorem id_tri (P : Params) (T : ℝ) (b : Env.Bias) (hv0 : 0 < b.vds)
    (hv : b.vds < vdsat P T b) : id P T b = triId P T b := by
  have hd : 0 < ov P T b := by
    by_contra h
    have : vdsat P T b ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (recipM_pos P).le
    linarith
  simp only [id]
  rw [ite_eq_right (not_le.mpr hd), ite_eq_left hv]

/-- The two laws agree at the boundary `vds = vdsat` (for `m ≥ 10⁻¹²`). -/
theorem tri_eq_sat_at_vdsat (P : Params) (T : ℝ) (b : Env.Bias)
    (hm : ((0 : ℕ) + 1 : ℝ) / 10 ^ 12 ≤ P.m) (hv : b.vds = vdsat P T b) :
    triId P T b = satId P T b := by
  have hm0 : P.m ≠ 0 := by
    have : (0 : ℝ) < ((0 : ℕ) + 1 : ℝ) / 10 ^ 12 := by norm_num
    linarith
  have hv' : b.vds = ov P T b / P.m := by rw [hv, vdsat, recipM_eq P hm]; ring
  simp only [triId, satId, recipM_eq P hm]
  generalize ov P T b = D at hv' ⊢
  rw [hv']
  field_simp
  ring

end Net.Dev.Level1BD
