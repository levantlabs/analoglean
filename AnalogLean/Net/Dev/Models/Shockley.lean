import AnalogLean.Net.Dev.SemanticsX
import AnalogLean.Net.Sound.Unary

/-!
# The Shockley diode law (trusted definition; spec §17.2)

`Net.Dev.Shockley.model : Net.DiodeModel`. A diode's values (`NetCheck.Dio.vals`, bound by
position) are `[lnIs, xn, c, ceg, lnA]`. A missing value reads as `0` (`DiodeModel.bind` sees
`dioVals`, which reads past the end as `.const 0`); the checker rejects any list that is not
exactly five values with the last four constants (`NetCheck.Dev.shockleyDio.valsOk`):

* `lnIs`: the natural log of the saturation current per unit area at `T0`, `Is0` in µA (a stated
  rational, or a ranged external parameter);
* `xn = XTI / N` (the exponent of `T/T0` in the saturation current);
* `c = q / (N·k_B)` in K/V (so `c / T = 1 / (N·V_t)`);
* `ceg = c · EG / T0`, dimensionless (`EG` in eV, so `c · EG` is in K; the law multiplies it by
  `(T − T0) / T`);
* `lnA = ln(area)`.

At temperature `T` (K) and branch voltage `u = V a − V b` (V, anode minus cathode), with
`E = NetCheck.UFun.eval` (the checker's unary tags, clamps included):

    ψ = xn · E(ln 0, T/T0) + ceg · (T − T0) · E(recip 0, T) + lnIs + lnA
    φ = ψ + c · u · E(recip 0, T)
    I = E(exp, φ) − E(exp, ψ)                    (µA, from anode to cathode)

This definition, clamps included, is the law: a theorem over `model` is about it at every
point, not about SPICE's formula. Where `T/T0 ≥ 10⁻¹²`, `T ≥ 10⁻¹²`, `φ ≤ 128` and `ψ ≤ 128`
it is the equation of SPICE's `D` model without its `GMIN` shunt,
`A·Is(T)·(exp(u/(N·V_t)) − 1)` with `A = e^lnA`,
`Is(T) = e^lnIs·(T/T0)^(XTI/N)·exp(EG/(N·V_t)·(T/T0 − 1))`, `V_t = k_B·T/q`. This is stated for
orientation; no lemma relates it to a simulator.

Clamps (from `UFun.eval`): `exp` saturates at exponent 128; `ln` and `recip` read their
argument as at least `10⁻¹²`. Above the clamp the law is a constant current, not Shockley's:
with `N = 1`, area 1 and `Is0 = 10⁻¹⁵ A`, `φ = 128` is reached at a forward voltage of about
3.25 V at 233 K, 3.85 V at 300 K and 4.71 V at 398 K (lower for a larger `Is0` or area). The
checker's DC guards (§17.5) are `128 − φ > 0` and `T > 1 K`, so the `exp` clamp of `φ` and the
`ln`/`recip` clamps never act at a checked point. `ψ` is not guarded (`ψ > 128` means a
saturation current above `e¹²⁸` µA): with `u ≥ 0`, `ψ ≤ φ < 128` follows; under reverse bias
(`u < 0`) nothing excludes `ψ > 128` with `φ < 128`, so there the `exp` clamp of `ψ` can act at
a checked point (the law is then the clamped one, as stated above).

Not modelled: SPICE's `GMIN` conductance across the junction (ngspice adds it by default;
about `10⁻⁶` µA/V, `0` at `u = 0`), series resistance, reverse breakdown, junction and
diffusion capacitance, leakage
beyond the `Is` term (surface and generation currents), recombination and high injection,
self-heating; the temperature dependence of the band gap `EG(T)` (`EG` is one constant), of
`N`, and any `XTI` beyond the fitted constant; the base current (finite β) of a diode-connected
or substrate PNP used as a diode. A temperature-curvature result is a statement about the
fitted `XTI` and `EG`, not about silicon. `c` and `ceg` are exact
(`q/k_B = 16021766340/1380649` K/V, exact in SI);
`lnA` and a constant `lnIs` are the front end's roundings of `ln(area)` and `ln(Is0)` to the
nearest multiple of `10⁻¹²`, and so part of the model. A statement about silicon
needs a cross-check (sampling against SPICE's `D` card), not this definition.

Exactly zero at `u = 0`, clamps included (`cur_zero`).
-/

namespace Net.Dev.Shockley

open NetCheck

/-- The per-diode record: the five values and the reference temperature. -/
structure Params where
  lnIs : ℝ
  xn : ℝ
  c : ℝ
  ceg : ℝ
  lnA : ℝ
  T0 : ℚ

/-- `ψ`: the log of the diode's saturation current (µA) at `T`. -/
noncomputable def psi (P : Params) (T : ℝ) : ℝ :=
  P.xn * UFun.eval (.ln 0) (T / (P.T0 : ℝ)) + P.ceg * (T - (P.T0 : ℝ)) * UFun.eval (.recip 0) T +
    P.lnIs + P.lnA

/-- The current (µA) from anode to cathode at temperature `T` and branch voltage `u`. -/
noncomputable def cur (P : Params) (T u : ℝ) : ℝ :=
  UFun.eval .exp (psi P T + P.c * u * UFun.eval (.recip 0) T) - UFun.eval .exp (psi P T)

/-- The Shockley law as a diode model: values `[lnIs, xn, c, ceg, lnA]` by position. -/
noncomputable def model : DiodeModel where
  P := Params
  bind s T0 := { lnIs := s 0, xn := s 1, c := s 2, ceg := s 3, lnA := s 4, T0 := T0 }
  cur := cur

/-- No current at equal end voltages, clamps included. -/
theorem cur_zero (P : Params) (T : ℝ) : cur P T 0 = 0 := by
  simp [cur]

end Net.Dev.Shockley
