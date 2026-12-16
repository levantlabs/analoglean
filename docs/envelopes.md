# Device envelopes

This page describes a separate result of the project: a folded-cascode amplifier proven over
*device envelopes*. It does not use the netlist tool of the README. The circuit proof states
what it needs from a transistor as a box of numbers (an envelope), and each device model
proves, separately, that it stays inside that box. Two models are plugged in. All ranges
live in a TOML file, and one command turns the file into a Lean instance.

Contents:

- [The result](#the-result)
- [Figures](#figures)
- [What is proven and what is assumed](#what-is-proven-and-what-is-assumed)
- [Change a range](#change-a-range)
- [Add a device model](#add-a-device-model)

## The result

Theorem `FoldedCascodeRef.spec` (file `AnalogLean/Gen/FoldedCascodeRef.lean`, ranges from
`specs/folded_cascode.toml`, reference model `Level1T`).

It holds for:

- every temperature from −40 °C to 125 °C, with all devices at the same temperature;
- every value, within its range, of each device's gain factor (µCox·W/L), threshold at
  27 °C, channel-length modulation λ and body-effect slope;
- every supply in [1.75, 1.85] V, input common mode in [1.05, 1.15] V and output voltage in
  [0.635, 0.917] V;
- cascode gate biases in their ranges, each shifted by a configured slope times T − 27 °C;
- every bias current strictly inside its range;
- every set of node voltages such that each device's current and bias satisfy the model's
  saturation equation and no device is reverse-biased (vds ≥ 0).

It concludes:

- each of the six modelled devices (M1, M3, M5, M7, M9 of one half, and the tail M11) is in
  saturation with a 20 mV margin (vds > vdsat + 20 mV);
- the linearised half circuit, with each device's actual derivatives as gm, gds and gmb and
  any load conductance in [0, 0.1] µS, has −vout ≥ 600·vin for every vin > 0: an inverting
  gain of at least 600.

The other half of the circuit is covered by an assumption of matched halves. The threshold
temperature coefficient is fixed at 1 mV/K.

`FoldedCascodeRef.witness` proves that one operating point (at 27 °C, in exact rationals)
satisfies all of the hypotheses, so the theorem is not vacuous.

`FoldedCascodeMobDeg.spec` and `.witness` are the same statements for a second model with
mobility degradation (`specs/folded_cascode_mobdeg.toml`): gain ≥ 500, with its own ranges.

## Figures

The proven gains are theorems. The other figures are printed by the tools: the largest
provable gain and output window by `gen/instance.py` and `gen/envcheck.py`, and the sampled
gain by `gen/envcheck.py <config>` (seed 1; 5,000 samples over the full range, then 5,000
at 27 °C). Sampled figures are measurements of the float model, not proofs.

| | Reference model (`level1t`) | Second model (`mobdeg`) |
|---|---|---|
| Proven gain (`gain_min` in the configuration) | 600 | 500 |
| Largest provable gain, −40 °C to 125 °C | 643.59 | 525.97 |
| Largest provable gain, 27 °C alone | 981.17 | 836.50 |
| Lowest sampled gain, −40 °C to 125 °C | 987.86 | 862.37 |
| Lowest sampled gain, 27 °C | 1536.13 | 1235.21 |
| Provable output window | 0.6298 V to 0.9225 V (292.6 mV) | 0.6565 V to 0.8714 V (214.9 mV) |
| Output range in the theorem | [0.635, 0.917] V | [0.662, 0.866] V |

- **Temperature is expensive.** For the reference model the largest provable gain falls
  from 981.17 at 27 °C alone to 643.59 over −40 °C to 125 °C.
- **The envelope is pessimistic.** The largest provable gain over the full range (643.59)
  is about two thirds of the lowest sampled gain (987.86). Sampling cannot find a gain below
  the true minimum, so the true worst case is at most the sampled figure, and the real gap
  may be smaller.
- **Against the earlier results.** An earlier theorem in this repository
  (`FC.gain_from_sizes`) proves gain ≥ 900, but at one temperature and on textbook formulas
  that do not come from one device model. Its output range [0.55, 1.05] V
  (`FC.all_saturated`) is wider, with no saturation margin.

## What is proven and what is assumed

| Aspect | Status |
|---|---|
| Devices covered | The six modelled devices: M1, M3, M5, M7, M9 of one half and the tail M11. The other half is covered by the matched-halves assumption. |
| Process ranges | Proven over, per device, independently. |
| Supply range | Proven over, in headroom. |
| Temperature | Proven over, −40 °C to 125 °C, the same temperature for all devices. The cascode bias voltages are assumed to track temperature with a configured slope within a 20 mV band. |
| Input common mode, output voltage | Hypotheses, in ranges. The output range is an assumption of ideal common-mode feedback, not a result. |
| Bias currents | Hypotheses, in ranges (strict). The bias network and the mirrors are not modelled. |
| Current balance | Not assumed. Each branch current is an independent hypothesis in its own range, so the theorem covers a superset of the real operating points. The Lean witness is current-balanced. |
| Device equations | Hypothesis: each device's current and bias satisfy its model's saturation-branch equation. The theorem then proves each device is in saturation. Operating points with a device in triode or cutoff are not covered. |
| Device orientation | Hypothesis: no device is reverse-biased (vds ≥ 0). |
| Operating point | One witness exists, at 27 °C. Existence at other temperatures, existence in general and uniqueness are not proven. |
| Small-signal gain | Proven for the linearised half circuit at any in-region bias, with the devices' actual derivatives. Not shown to be the derivative of the large-signal transfer. |
| Mismatch | Not covered. Matched halves and an AC-ground tail are assumed. |
| Netlist | The hand-written equations match the full 11-transistor netlist numerically (`gen/fullcheck.py`), not by proof. |
| Silicon | Neither model is shown to match silicon. |

Envelope bounds are pessimistic compared with the exact model. Box guarantees are
worst-case statements, not yield numbers.

## Change a range

1. Edit `specs/folded_cascode.toml`.
2. Regenerate the instance (one command):

   ```sh
   .venv/bin/python gen/instance.py specs/folded_cascode.toml \
       -o AnalogLean/Gen/FoldedCascodeRef.lean
   ```
3. `lake build`

The generator prints `largest provable gain: … (at reference temperature: …)`. If a
condition fails it says which, for example `FAILED gain_min: …` or `FAILED head M5 T=Thi: …`
(a device short of headroom), writes nothing and exits with status 1. A misspelt key in the
configuration is rejected with a one-line error that names it.

To explore a configuration, run `.venv/bin/python gen/envcheck.py <config>`. It prints the
headroom slack of each device at both temperature ends, the provable output window and the
sampled gain. It exits with status 1 if a side condition fails, if no sample has every
device in region, if a sample that meets the theorem's hypotheses is out of region, or if
the sampled worst-case gain is below `gain_min`.

## Add a device model

Nothing under `AnalogLean/Env/` changes: the Lean envelope layer does not depend on the
model. The Python side is narrower. It assumes a model of the Level-1 family: a mobility
temperature factor with rational bounds, threshold bounds affine in temperature, and all
other envelope constants independent of temperature. A model in that family adds files and
at most one process key. A model outside it needs changes to `gen/fcenv.py` and
`gen/fcconfig.py`.

1. A Lean model file `AnalogLean/Models/<Name>.lean` with its device, envelope and numeric
   conditions `Fits`. It proves `sat` (the device satisfies the envelope), `stat_of_satEq`
   (the static bounds hold on the saturation equation) and `id_of_satEq_of_head` (with
   enough headroom the current is the hypothesised one).
2. A glue file `AnalogLean/FC/<Name>.lean`, a copy of `FC/Ref.lean` with the model replaced.
3. A Python model module `gen/models/<name>.py` with the generator interface (see
   `gen/models/mobdeg.py`), registered in `MODELS` in `gen/models/__init__.py`.
4. A configuration with `model = "<name>"`; then generate and build as above.

The interface a model provides is described in `gen/models/__init__.py` and in the
docstrings of the two existing model modules.
