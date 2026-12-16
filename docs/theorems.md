# The theorems

This page lists every theorem file under `AnalogLeanCerts/` and explains what each kind of
result says and does not say. Only the Lean theorems are proven. Figures from sampling or
from the ngspice simulator are cross-checks: they are labelled as such, and they prove
nothing. Terms are defined in the [glossary](glossary.md).

Contents:

- [How to read the table](#how-to-read-the-table)
- [Every theorem file at a glance](#every-theorem-file-at-a-glance)
- [Operating point](#operating-point)
- [Gain](#gain)
- [Gain without feedback](#gain-without-feedback)
- [Channel-length modulation as a range](#channel-length-modulation-as-a-range)
- [Unity-gain frequency](#unity-gain-frequency)
- [Phase margin and crossover](#phase-margin-and-crossover)
- [Closed-loop stability](#closed-loop-stability)
- [Closed-loop bandwidth](#closed-loop-bandwidth)
- [Mismatch](#mismatch)
- [Sizing](#sizing)
- [Counting DC solutions](#counting-dc-solutions)
- [The self-biased reference and its start-up](#the-self-biased-reference-and-its-start-up)
- [Diodes](#diodes)
- [Fitted devices, one corner](#fitted-devices-one-corner)
- [Fitted devices over a PVT box](#fitted-devices-over-a-pvt-box)
- [Demonstration device models](#demonstration-device-models)
- [What no theorem here says](#what-no-theorem-here-says)

Section numbers written "§" refer to the checker's specification,
[net-checker-spec.md](net-checker-spec.md). What is proven is the statement in the theorem
file, read with the Lean definitions it names.

## How to read the table

- **File.** `AnalogLeanCerts/<File>.lean`. `./analog check <File>` rebuilds it in Lean and
  prints its statement.
- **Circuit, model.** The circuit and the device model the statement is about. "Square law"
  is the reference model `level1t`, with ranges entered by hand. It is not fitted to a
  process design kit, and a theorem over it is not a statement about silicon.
- **Ranges.** "Full" means the ranges of the circuit's base ranges file: −40 to 125 °C, a
  supply range and process ranges per polarity. "Point" means ranges narrowed to a small
  neighbourhood of one parameter point; such a theorem says nothing about the rest of the
  full ranges.
- **Statement.** What Lean has proven, at every parameter point of the ranges.
- **Sampled worst value.** The worst value found by sampling the float model, where the
  ranges file of the theorem records one in its comments; "—" where it records none. It is
  not proven. Bounds were chosen with room below these values. The full acceptance run
  repeats the sampling and ngspice cross-checks of every file
  ([development.md](development.md#acceptance)).
- **Kernel-only.** Whether the theorem has also been proved without `native_decide`.
  [trust.md](trust.md#kernel-only-proofs) explains the wording of the cells.
- **ngspice.** Whether an ngspice cross-check exists. The demonstration models have no
  matching ngspice model, so they have none.
- **Definitions.** "Reviewed" means the definitions the statement uses were read by an
  independent reviewer. [trust.md](trust.md#what-reviewed-means) says what that covers and
  what it does not.

## Every theorem file at a glance

One row per file under `AnalogLeanCerts/`: 53 theorem files.

In the "Kernel-only" column 20 rows say yes and 30 say no.

The count above is generated from the table. The three dead-state rows are split: `dead` is
proven by the kernel alone by construction, and `two_states` is as trusted as the
operating-point file it rests on.

| File | Circuit, model | Ranges | Statement (at every parameter point) | Sampled worst value (float model, not proven) | Kernel-only | ngspice | Definitions |
|---|---|---|---|---|---|---|---|
| `Ota5Unity` | OTA buffer, square law | full | operating point in windows; every device saturated with 20 mV margin | — | yes (re-run in acceptance) | yes | reviewed |
| `Ota5UnityLam` | same, λ0 ranged | full | same | — | yes (stamped 2026-12-16) | yes | reviewed |
| `Ota5UnityGain` | OTA buffer | full | loop gain ≥ 65 | — | yes (stamped 2026-12-16) | yes | reviewed |
| `Ota5UnityGainLam` | same, λ0 ranged | full | loop gain ≥ 60 | 89.4 | yes (stamped 2026-12-16) | yes | reviewed |
| `Ota5UnityTf` | OTA buffer | full | closed-loop gain vcm → OUT ≥ 0.69 (a loose bound) | — | yes (stamped 2026-12-16) | yes | reviewed |
| `Ota5Open` | OTA, open loop, output held over its swing | full | gain ≥ 68; systematic offset ≤ 10 mV | — | yes (stamped 2026-12-16) | yes | reviewed |
| `Ota5OpenLam` | same, λ0 ranged | full | gain ≥ 60; systematic offset ≤ 10 mV | 88.8 | yes (stamped 2026-12-16) | yes | reviewed |
| `Ota5UnityUgf` | OTA buffer; explicit and overlap capacitances | full | loop gain ≥ 65 and \|T\| ≥ 1 up to 18 MHz | 26.4 MHz | no | yes | reviewed |
| `Ota5UnityUgfCox` | same, plus Meyer gate capacitance | full | loop gain ≥ 65 and \|T\| ≥ 1 up to 20 MHz | — | no | yes | reviewed |
| `Ota5UnityLin` | OTA buffer, `level1lin` | full | operating point in windows, saturation margin | — | yes (stamped 2026-12-15) | none | reviewed |
| `Ota5UnityGainLin` | same | full | loop gain ≥ 65 | — | yes (stamped 2026-12-16) | none | reviewed |
| `Ota5OpenLin` | same, open loop | full | gain ≥ 68 | — | yes (stamped 2026-12-16) | none | reviewed |
| `Ota5UnityUgfLin` | same | full | loop gain ≥ 65 and \|T\| ≥ 1 up to 18 MHz | 26.4 MHz | no | none | reviewed |
| `FcUnity` | folded-cascode buffer, square law | full | operating point in windows, saturation margin (one device triode by design) | — | no | yes | reviewed |
| `FcUnityLam` | same, λ0 ranged | full | same | — | no | yes | reviewed |
| `FcUnityGain` | folded-cascode buffer | full | loop gain ≥ 1000 | — | no | yes | reviewed |
| `FcOpen` | folded cascode, open loop | full | gain ≥ 1000; systematic offset ≤ 2 mV | — | no | yes | reviewed |
| `Miller2Unity` | two-stage Miller buffer, square law | full | operating point in windows, saturation margin | — | yes (stamped 2026-12-16) | yes | reviewed |
| `Miller2UnityGain` | same | full | loop gain ≥ 4000 | 5,769 | yes (stamped 2026-12-16) | yes | reviewed |
| `Miller2UnityUgf` | same; explicit and overlap capacitances | full | loop gain ≥ 4000 and \|T\| ≥ 1 up to 11.5 MHz | 16.8 MHz | no | yes | reviewed |
| `Miller2UnityUgfCox` | same, plus Meyer gate capacitance | full | loop gain ≥ 4000 and \|T\| ≥ 1 up to 13 MHz | 15.9 MHz | no | yes | reviewed |
| `Miller2UnityPmCox` | same | full | as above, and phase margin ≥ 30° wherever \|T\| ≥ 1 | 53.8° | no | yes | reviewed |
| `Miller2UnityXoverCox` | same | full | as above, and \|T\| crosses 1 in [13, 34.2] MHz and stays below 1 above 34.2 MHz | crossing at 15.9–27.9 MHz; 53.8° | no | yes | reviewed |
| `BetaMult` | self-biased reference without start-up circuit, square law | full | an operating point exists in windows (a dead state exists too: next row) | — | no | yes | reviewed |
| `BetaMultDead` | same | full | `dead`: a DC solution with every MOS off; `two_states`: two distinct DC solutions | — | `dead` is kernel-only by construction; `two_states` rests on `BetaMult` (not kernel-only) | n/a | reviewed |
| `BetaMultLin` | same, `level1lin` | full | an operating point exists in windows | — | no | none | reviewed |
| `BetaMultLinDead` | same | full | `dead` and `two_states` as above | — | `dead` kernel-only; `two_states` rests on `BetaMultLin` | n/a | reviewed |
| `BetaMultStartupNom` | reference with start-up circuit | **point**: 27 °C, vdd 1.8 V, nominal process, each a few µV or mK wide | exactly one DC solution in the search box | — | yes (re-run in acceptance) | yes | reviewed |
| `BetaMultStartupCold` | same | **point**: −40 °C, vdd 1.75 V, one process point, each a few µV or mK wide | exactly one DC solution in the search box | — | yes (stamped 2026-12-16) | yes | reviewed |
| `PtatDiode` | PTAT cell with three diodes and two resistors; square law and a diode law | full | an operating point exists in windows, saturation margin (a dead state exists too: next row) | — | yes (stamped 2026-12-16) | yes | reviewed |
| `PtatDiodeDead` | same | full | `dead`: a DC solution with every MOS carrying no current and every diode at zero bias; `two_states`: two distinct DC solutions | — | `dead` kernel-only; `two_states` rests on `PtatDiode` | n/a | reviewed |
| `Ota5UnityUgfCoxLin` | OTA buffer, `level1lin` with Meyer gate capacitance | full | loop gain ≥ 65 and \|T\| ≥ 1 up to 18 MHz | — | no | none | reviewed |
| `Miller2UnityPmCoxLin` | two-stage Miller buffer, `level1lin` | full | loop gain ≥ 4000, \|T\| ≥ 1 up to 13 MHz, phase margin ≥ 30° | — | no | none | reviewed |
| `Miller2UnityXoverCoxLin` | same | full | as above, and \|T\| crosses 1 in [13, 34.2] MHz and stays below 1 above 34.2 MHz | — | no | none | reviewed |
| `Ota5UnityBD` | OTA buffer, `level1bd` | full | operating point in windows; every device with vds ≥ vdsat + 20 mV | — | no | none | reviewed |
| `CmosLatchStatesLin` | CMOS latch, `level1lin` | full | exactly 3 DC solutions in the search box | — | no | none | reviewed |
| `CmosLatchStatesBD` | CMOS latch, `level1bd` | full | exactly 3 DC solutions in the search box | — | no | none | reviewed |
| `BetaMultStartupPd` | reference with a pull-down start-up circuit, square law | full | an operating point exists in windows (G 0.504–0.648 V); M1–M4 saturated with 20 mV margin. Does not exclude other DC solutions | — | no | yes | reviewed |
| `BetaMultStartupPdNom` | same | **point**: every parameter within 0.025 % of its range around nominal (PMOS η full) | exactly one DC solution in the box [−0.1, 1.95] V | — | no | yes | reviewed |
| `BetaMultStartupPdConfine` | same | full | **confinement only**: every DC solution in the box [−0.1, 1.95] V has G in [0.30, 0.75] V. Not claimed: that a solution exists there, or how many | — | no (no kernel-only path for confinement) | yes | reviewed |
| `BetaMultStartupPdConfineT8` | same | full, in 8 temperature slices | **confinement only, per slice**: every DC solution in the box has G between the slice's lower limit (0.444 V cold to 0.300 V hot) and 0.75 V | — | no (no kernel-only path for confinement) | yes | reviewed |
| `BetaMultStartupPdStates` | same | full | **exactly one DC solution** in the box [−0.1, 1.95] V, inside the window G 0.49–0.66, P 0.90–1.18, S 0.02–0.15, X −0.01–0.03 V | — | no (no kernel-only path for a sharded states file) | yes | reviewed |
| `LatchStates` | resistor-load latch, square law | full | exactly 3 DC solutions in the search box | — | no | yes | reviewed |
| `CmosLatchStates` | CMOS latch, square law | full | exactly 3 DC solutions in the search box | — | yes (stamped 2026-12-15) | yes | reviewed |
| `CmosLatchStatesLam` | same, λ0 ranged | full | exactly 3 DC solutions in the search box | — | yes (stamped 2026-12-16) | yes | reviewed |
| `Ota5UnityFitGainTt27` | OTA buffer, fitted devices (Sky130 BSIM4, corner tt, 27 °C) | **point** in process and temperature; vdd 1.79–1.81 V, vcm 0.89–0.91 V, iref 19.6–20.4 µA | for **every device family within the fit bands** (a hypothesis): an operating point in windows, every bias in its fit window, locally unique, and loop gain ≥ 120 | — | yes (stamped 2026-12-15) | yes (BSIM4, not the polynomials) | reviewed |
| `Ota5UnityW7Pvt` | OTA buffer with 7 µm devices, devices fitted over a PVT box (Sky130 BSIM4) | full, process continuous: 10 process coordinates in [−1, 1], −40 to 125 °C, vdd 1.71–1.89 V, vcm 0.9 V, iref 19–21 µA | for **every device family within the fit bands over the whole box** (a hypothesis): an operating point in windows, every MOS bias in its fit window, locally unique | — | no | yes (BSIM4, not the polynomials) | reviewed |
| `Ota5UnityW7PvtGain` | same circuit and devices | the same box | for **every device family within the fit bands over the whole box** (a hypothesis): an operating point in this file's own node windows (each inside those of `Ota5UnityW7Pvt`), every MOS bias in its fit window, locally unique within this file's own radii, and at it **loop gain ≥ 100** | — | no | yes (BSIM4, not the polynomials) | reviewed |
| `Ota5UnityStabCox` | OTA in unity-gain feedback, square law with overlap and Meyer gate capacitances | full | an operating point in windows, and every natural frequency of the linearised circuit has Re s < −10⁸ rad/s | — | yes (stamped 2026-12-16) | yes | reviewed |
| `Miller2UnityStabCox` | two-stage Miller buffer, same capacitances | full | as above with Re s < −10⁷ rad/s | — | yes (stamped 2026-12-16) | yes | reviewed |
| `Ota5UnityMm` | OTA buffer, square law with a threshold offset and a gain-factor offset on each MOS | full, and each offset within ±3σ (Pelgrom) | an operating point in windows, and the **follower output error** V(OUT) − V(vcm) within ±20 mV at every combination of the offsets | — | no (a kernel-only path exists; not run) | yes | reviewed |
| `Ota5UnityBw25Cox` | OTA in unity-gain feedback, capacitances as `Ota5UnityStabCox` | full | as `Ota5UnityStabCox`, and the closed-loop transfer vcm → OUT stays within −3 dB of its DC value up to 25 MHz and never exceeds it by more than 0.5 dB | — | no | yes | reviewed |
| `Ota5UnitySzg` | OTA buffer, square law, widths ranged | full, and a **sizing box**: W(M1, M2) 7.36–8.48 µm, W(M3, M4) 11.28–12.72 µm | for **every sizing in the box**: an operating point in windows and loop gain ≥ 88 | — | no (a kernel-only path exists; not run) | yes | reviewed |

## Operating point

Theorem `dc`. For every parameter point in the ranges there are node voltages that solve the
circuit's DC equations, lie inside the proven window of every node, and put every transistor
that is not exempt in saturation with the stated margin and overdrive. No other DC solution
lies within the isolation radius of that one. [usage.md](usage.md#input-files) shows the Lean
statement.

What it does not say: other DC solutions farther away than the isolation radius are not
excluded. A self-biased circuit can have a dead state, for example.

The two base circuits and their ranges:

| | `ota5_unity` | `fc_unity` |
|---|---|---|
| Circuit | five-transistor OTA in unity-gain feedback; tail mirrored from one diode fed by an ideal reference current | folded-cascode OTA in unity-gain feedback with its own bias network from one reference current |
| MOS devices / unknown nodes | 6 / 4 | 19 / 12 |
| NMOS µCox, vt0 (27 °C), body-effect slope η | [270, 330] µA/V², [0.40, 0.45] V, [0.15, 0.25] | same |
| PMOS µCox, vt0 (27 °C), η | [63, 77] µA/V², [0.50, 0.55] V, [0.15, 0.25] | same |
| Fixed per polarity | threshold temperature coefficient 1 mV/K; λ0 0.08 (n), 0.10 (p) µm/V | same |
| Temperature | −40 °C to 125 °C | same |
| Supply vdd | [1.75, 1.85] V | same |
| Input common mode vcm | [0.80, 1.00] V | [0.90, 1.00] V |
| Reference current iref | [19, 21] µA | same |
| Spec | margin 20 mV, minimum overdrive 20 mV, no exemption | margin 20 mV, minimum overdrive 20 mV, MB7a triode by design |

The process values are shared by every device of a polarity: there is no mismatch in these
theorems. MB7a is the lower device of the stack that sets a cascode bias.

Proven node windows and isolation radii (the `spec` of `Ota5Unity.lean` and `FcUnity.lean`):

| Circuit | Node | Proven window (V) | Isolation radius |
|---|---|---|---|
| ota5 | A | [0.9908, 1.2899] | 168 µV |
| ota5 | P | [0.1548, 0.5261] | 340 µV |
| ota5 | OUT | [0.7874, 1.0172] | 317 µV |
| ota5 | VBN | [0.3992, 0.5995] | 28 µV |
| fc | F1 | [1.3312, 1.6432] | 441 µV |
| fc | P | [0.2281, 0.5038] | 135 µV |
| fc | F2 | [1.3402, 1.6463] | 438 µV |
| fc | OUT | [0.8953, 1.0045] | 112 µV |
| fc | VBP | [0.9099, 1.1920] | 172 µV |
| fc | O1 | [0.5002, 0.6932] | 183 µV |
| fc | VB2 | [0.5105, 0.8637] | 397 µV |
| fc | VB3 | [0.7600, 0.9502] | 313 µV |
| fc | X1 | [0.1624, 0.3085] | 263 µV |
| fc | X2 | [0.1639, 0.3147] | 276 µV |
| fc | VBN | [0.5005, 0.6868] | 57 µV |
| fc | Y | [0.1616, 0.3067] | 195 µV |

The OTA's output window is 230 mV wide for an input common mode 200 mV wide. The folded
cascode's is 109 mV wide for 100 mV. Both outputs follow the input in unity-gain feedback.

The theorem states the spec's 20 mV of headroom for every device, not the actual headroom,
which is larger.

## Gain

A ranges file may add a gain spec (§9.2), in one of two forms:

```toml
[spec.gain]          # form 1: loop gain (return ratio) broken at a MOS gate
break = "M2.g"
min = 1000

[spec.gain]          # form 2: DC transfer gain from a ranged source to a node
from = "vcm"
to = "OUT"
min = 0.9
inverting = false    # optional; true bounds the negative: gain <= -min
```

- **Form 1** drives the gate of the named device by an independent test voltage, keeps every
  other connection, and takes T = −∂v_g/∂v_test. T is positive for negative feedback.
- **Form 2** is ∂v_o/∂u, in V/V for a voltage source and V/µA for a current source.

`prove` then writes a gain file. Its theorem:

```lean
theorem gain :
    (∃ p : Net.Params 3, p.In ranges) ∧
    ∀ p : Net.Params 3, p.In ranges → ∃ v : Fin 4 → ℝ,
      Net.IsDCSolution netlist p v ∧ Net.MeetsSpec netlist spec p v ∧
      (∀ v' : Fin 4 → ℝ, Net.IsDCSolution netlist p v' →
        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧
      Net.MeetsGain netlist gainSpec p v :=
  NetSound.checkGCert_sound_nonvacuous netlist ranges spec gainSpec gcert gchecked
```

In plain words: everything `dc` says, and at that same operating point the gain exists and
is at least `min` (`Net.MeetsGain`, `AnalogLean/Net/Gain.lean`). The gain is the derivative
of the DC model at the solution. The docstring of each `gain` theorem states which gain, the
sign convention, the bound and the devices that are triode by design.

Shipped gain files:

| File | Inputs in `specs/net/` | Proven |
|---|---|---|
| `Ota5UnityGain` | `ota5_unity.sp`, `ota5_unity_gain.toml` | loop gain at M2's gate ≥ 65 |
| `FcUnityGain` | `fc_unity.sp`, `fc_unity_gain.toml` | loop gain at M2's gate ≥ 1000 |
| `Miller2UnityGain` | `miller2_unity.sp`, `miller2_unity_gain.toml` | loop gain at M1's gate ≥ 4000 |
| `Ota5UnityTf` | `ota5_unity.sp`, `ota5_unity_tf.toml` | closed-loop gain vcm → OUT ≥ 0.69 |

A proven bound is a stated `min` that the certificate meets, not the tightest bound: a
stricter `min` needs more sub-boxes. The gap between a bound and the sampled value in the
table above, where one is recorded, is the room left for the checker's over-approximation.
`./analog prove --tighten` raises a bound to the highest value that still closes.

Limits:

- `inverting = true` is covered by the soundness theorem, but no shipped file uses it.
- The folded cascode's gain is proven at one λ0 value per polarity, not over a λ0 range.
- One gain spec per file.

The ngspice cross-check of a loop gain puts a probe in the gate wire of the break device on
the otherwise unchanged deck, so the operating point is the closed loop's. It runs two `.ac`
analyses at 1 Hz and combines them by the method of Tian et al. (2001). A transfer gain is
compared with `.tf`.

## Gain without feedback

A circuit without feedback, such as an OTA with its inputs on two separate sources, has an
operating point only where the input offset happens to balance it. At the gain such a stage
is used for, a few microvolts of input move the output from rail to rail. This form states
the gain there by holding the output and solving for the input. The ranges file adds:

```toml
[solve]
free = "vinp"        # the source whose value is solved for (its range must be non-empty)
ref = "vinn"         # the reference source the offset is measured from (same kind as free)
force = { node = "OUT", value = [0.59, 0.96] }   # the output node and the swing it is held over, V
offset_max = 0.002   # |vinp - vinn| <= 2 mV at the solution

[spec.gain]          # must be the transfer gain free -> node
from = "vinp"
to = "OUT"
min = 1000
```

These are the `[solve]` and `[spec.gain]` blocks of `specs/net/fc_open.toml`. The theorem is

```lean
theorem gain : Net.MeetsForced netlist ranges spec gainSpec solveSpec :=
  NetSound.checkFCert_sound netlist ranges spec gainSpec solveSpec fcert fchecked
```

`Net.MeetsForced` (`AnalogLean/Net/Forced.lean`) says: for every parameter point and every
output voltage Vo in the swing, there is a value u of the free source with
|u − ref| ≤ `offset_max` such that, with the free source set to u, the circuit has a DC
operating point with the output at exactly Vo that meets the spec; the transfer gain from
the free source to the node exists there and is at least `min`; and no other solution with
the output at Vo lies within the stated radius.

What it does not say:

- The gain is from the one solved input with every other source held, the reference
  included. It is the single-input gain, not the differential gain.
- The offset bound covers u − ref as solved: the systematic offset of the mismatch-free
  model, plus the input change that moves the output across the swing.
- The output is held by the statement. Nothing is claimed about whether the circuit, having
  no feedback, settles at that point.
- Uniqueness is local only, as for `dc`.

Shipped files:

| File | Swing | Proven |
|---|---|---|
| `Ota5Open` | [0.74, 1.43] V | gain vinp → OUT ≥ 68, \|offset\| ≤ 10 mV |
| `FcOpen` | [0.59, 0.96] V | gain vinp → OUT ≥ 1000, \|offset\| ≤ 2 mV |

A tighter offset bound needs more sub-boxes.

## Channel-length modulation as a range

By default λ0 is one fixed value per polarity (`lambda0 = 0.08` under `[process.n]`), and
every theorem holds at that one value only. A ranges file may instead give a range:

```toml
[process.n]
lambda0 = [0.072, 0.088]   # µm/V; λ = λ0/L per device
[process.p]
lambda0 = [0.09, 0.11]
```

The theorem statements keep their shape. They then hold for every λ0 in the range, the two
polarities independently, and λ0 is still shared by every device of a polarity. The
docstring of each theorem names the range.

Shipped files, with ±10 % on both polarities (n [0.072, 0.088], p [0.09, 0.11] µm/V):

| File | Ranges file | Proven |
|---|---|---|
| `Ota5UnityLam` | `ota5_unity_lam.toml` | operating point (`dc`) |
| `Ota5UnityGainLam` | `ota5_unity_gain_lam.toml` | loop gain at M2's gate ≥ 60 |
| `Ota5OpenLam` | `ota5_open_lam.toml` | gain vinp → OUT ≥ 60 over [0.74, 1.43] V, \|offset\| ≤ 10 mV |
| `FcUnityLam` | `fc_unity_lam.toml` | operating point (`dc`) |
| `CmosLatchStatesLam` | `cmos_latch_lam.toml` | exactly 3 DC solutions |

The gain bounds are lower than at a fixed λ0 (60 against 65 and 68). The gain of these
stages is about gm/gds, and gds grows with λ0, so the bound must hold at the top of the λ0
range.

The folded cascode's gain files (`FcUnityGain`, `FcOpen`) are at a fixed λ0. A ranged λ0
costs several times as many sub-boxes there, because the checker's interval arithmetic
loses precision on the product of λ0 with a device's other uncertain quantities.

## Unity-gain frequency

A ranges file with a loop-gain spec may add a unity-gain frequency spec (§13) and gate
overlap capacitances per polarity:

```toml
[process.n]
cgso = 0.25e-15        # F per µm of gate width, gate to source (optional, default 0)
cgdo = 0.25e-15        # F per µm of gate width, gate to drain

[spec.gain]
break = "M2.g"
min = 65

[spec.ugf]
break = "M2.g"         # the same break as [spec.gain]
min_hz = 18e6          # f in Hz
```

Capacitances come from `C` cards in the deck and from the overlaps, `cgso·W` from gate to
source and `cgdo·W` from gate to drain of every MOS. `[spec.ugf]` is refused when there is
no capacitance at all. The theorem `ugf` says everything the gain theorem says, and:

```lean
      Net.MeetsGain netlist gainSpec p v ∧
      Net.MeetsUGF netlist p v "M2" (ugfSpec.f : ℝ)
```

In plain words: at the operating point the loop gain T(jω) satisfies |T(jω)| ≥ 1 at every
angular frequency ω from 0 to 2π·f. The bound holds on the whole band, not only at f, so the
unity-gain frequency is at least f (`Net.MeetsUGF`, `AnalogLean/Net/Freq.lean`).

It is not a stability statement. It says nothing about phase, gain margin, poles or the
closed-loop response.

### Which loop gain is proven

T is the return ratio of the gate-voltage-controlled current gm·v_g of the break device. Its
gate is driven by an independent test voltage. The device keeps its dependence on its own
source, drain and bulk voltages. Every capacitor stays connected, the device's own gate
capacitances included, on the original gate node. Then
1 + T = det(J + jωC) / det(J′ + jωC), where J is the small-signal Jacobian and J′ is the
same with the gate column of the device cut.

Two consequences:

- This is not Bode's return ratio of the device's gm·v_gs. The two differ whenever the
  device's source is a free node, as in a differential pair's tail.
- A probe at the gate pin of a real device reads a different return ratio, because the
  device's gate capacitances then sit on the device side of the cut. Both have the
  closed-loop natural frequencies as the zeros of 1 + T, but magnitude and phase differ.
  `spicecheck` logs the difference per file.

The bounds on unity-gain frequency and phase margin are statements about the theorem's T,
not about what a pin probe reads. The ngspice cross-check builds a deck whose probe reads
the theorem's T exactly (`gen/tests/net/test_tian.py` checks this on the float model).

### Two capacitance models

| | Overlap only | With Meyer gate capacitance |
|---|---|---|
| Capacitances | `C` cards and constant gate overlaps | the same, plus the intrinsic gate capacitance by region |
| Ranges-file key | `cgso`, `cgdo` | also `cox` (F/µm²) |
| Lean statement | `Net.MeetsUGF` | `Net.MeetsUGF2` |
| Shipped files | `Ota5UnityUgf` (18 MHz), `Miller2UnityUgf` (11.5 MHz) | `Ota5UnityUgfCox` (20 MHz), `Miller2UnityUgfCox` (13 MHz) |

With `cox` set, every MOS also carries the Meyer gate capacitance X = cox·W·L, by the
device's region at the DC solution:

- saturation: Cgs = 2/3·X;
- triode: Cgs in [1/2, 2/3]·X and Cgd in [0, 1/2]·X;
- cutoff: Cgs in [0, 2/3]·X and Cgb in [0, 1]·X.

`Net.MeetsUGF2` (`AnalogLean/Net/FreqS2.lean`) says that |T(jω)| ≥ 1 on the band for every
capacitance matrix these intervals admit. In the shipped files every device is saturated,
so that set is a single matrix.

Neither model includes junction capacitances, gate-bulk overlap or other bias-dependent
capacitances. Relative to a full device model the effect of the omitted capacitances is
unknown in sign; these are not bounds on silicon.

The bounds with Meyer capacitance are higher than without it only because they were set
closer to the sampled value. Adding the Meyer capacitances lowers the sampled unity-gain
frequency (for the Miller buffer from 16.8 to 15.9 MHz).

## Phase margin and crossover

A ranges file with a loop-gain spec (`min ≥ 1`) may add a phase-margin spec (§13.11), alone
or together with `[spec.ugf]`:

```toml
[spec.pm]
break = "M1.g"         # the same break as [spec.gain]
min_deg = 30           # decimal, 0 < min_deg < 90
```

The theorem `pm` adds `Net.MeetsPM2`. In words: at every finite ω ≥ 0 where the loop gain
has |T(jω)| ≥ 1, the unsigned angle between T(jω) and the negative real axis is at least
the stated angle, for every admissible gate-capacitance matrix of the Meyer model. So the
phase margin is at least 30° at every crossing of |T| = 1, several crossings included.

The file `Miller2UnityPmCox` states the angle as arctan(2887/5000). That this is at least
30° is arithmetic outside that theorem. The crossover file below states the angle in
degrees inside the theorem.

What it does not say:

- It is not a closed-loop stability claim. That would also need the broken-loop system to
  have no right-half-plane poles, which is neither stated nor checked.
- No gain margin: where |T| < 1 the locus may come arbitrarily close to −1.
- Nothing at ω = ∞.
- Only the loop through the break device is examined.
- The angle is unsigned: a phase lag of 200° reads as 20°.

**Crossover bracket** (§13.13). With `[spec.xover] max_hz = fhi` next to `[spec.ugf]` and
`[spec.pm]`, the theorem `pmx` also states:

- |T(jω)| < 1 at every ω ≥ 2π·fhi, and |T| = 1 at some ω in [2π·f, 2π·fhi]
  (`Net.MeetsXover2`). So every frequency with |T| < 1 is above f, and every frequency with
  |T| ≥ 1 is below fhi.
- |arg(−T)| ≥ θ·π/180 wherever |T| ≥ 1, with θ in degrees inside the theorem
  (`Net.MeetsPMDeg2`).

So the first drop of |T| below 1 lies in the half-open interval [f, fhi), and |T| = 1 at
least once in [f, fhi]. The theorem does not claim there is only one crossing.
`Miller2UnityXoverCox` proves this with
f = 13 MHz, fhi = 34.2 MHz and θ = 30°, together with loop gain ≥ 4000.

## Closed-loop stability

Files `Ota5UnityStabCox` and `Miller2UnityStabCox`; statement `Net.StableAt2` (§19).

At every parameter point of the ranges, at the proven DC operating point, linearise the
circuit: J is the conductance Jacobian and C the capacitance matrix. The theorem says that
every natural frequency s of C·ẋ = −J·x has Re s < −σ, for every capacitance matrix the
capacitance model admits. Every solution of the linearised equations therefore decays at
least as fast as e^(−σt).

| File | σ | Time constant at most |
|---|---|---|
| `Ota5UnityStabCox` | 10⁸ rad/s | 10 ns |
| `Miller2UnityStabCox` | 10⁷ rad/s | 100 ns |

For a designer this is small-signal stability of that one DC point, with a decay margin:
no oscillation and no slow mode around the bias point.

What it does not say:

- It is not a large-signal statement: no slewing, no region of attraction.
- It is not a start-up statement: other DC solutions are not excluded beyond the isolation
  radius.
- It is not a phase-margin or bandwidth statement: a circuit can be stable with margin σ and
  still ring.

What is fixed and what is ranged:

- The robustness over capacitance covers only the Meyer intervals of devices in triode or
  cutoff. In saturation each Meyer value is a single point.
- The load and compensation capacitors, `cox` and the overlap capacitances are the deck's
  fixed values.
- Sources are ideal: the rails and the input are AC ground, and a current source has no
  impedance or capacitance.
- Junction capacitances, gate-bulk overlap, wiring capacitance and supply impedance are not
  modelled. Relative to a full device model the effect of what is omitted is unknown in
  sign; this is not a bound on silicon.

σ was chosen below the slowest pole found by sampling the float model.

## Closed-loop bandwidth

File `Ota5UnityBw25Cox`; statement `Net.MeetsBW2` (§20).

The theorem says everything `Ota5UnityStabCox` says (σ = 10⁸ rad/s), and bounds the
linearised closed-loop transfer H from `vcm` to `OUT`:

- |H(jω)| ≥ 0.708·|H(0)| (−3 dB) for every frequency up to 25 MHz;
- |H(jω)| ≤ 1.0592·|H(0)| (+0.5 dB) at every frequency.

Both hold for every admissible capacitance choice. H(0) is the DC closed-loop gain at that
operating point, about A/(1 + A), so the bounds are relative to it, not to 1.

As for stability, this is about the circuit linearised at the proven operating point, with
the same capacitance model and the same omissions. No peaking was seen in the float model
(a comment in the ranges file records it), so the 0.5 dB bound is slack, not a measured
margin.

## Mismatch

File `Ota5UnityMm`; statement `Net.MeetsDiff` (§16.8).

Every MOS has its own threshold offset ΔVt and gain-factor offset δβ. Each is ranged over
±3σ, with Pelgrom's σ = A/√(2·W·L), A_vt = 5 mV·µm and A_β = 1 %·µm for both polarities:

| Devices | ΔVt | δβ |
|---|---|---|
| M1, M2 | ±3.75 mV | ±0.75 % |
| M3, M4 | ±3.06 mV | ±0.61 % |
| M5, MB1 | ±2.65 mV | ±0.53 % |

The theorem says: at every point of the full ranges and at every combination of the
offsets, the circuit has an operating point in its windows with the saturation margin,
locally unique, and −20 mV ≤ V(OUT) − V(vcm) ≤ 20 mV.

How to read it:

- It is a deterministic worst case over the box. It is not a σ and not a yield figure.
- σ is per device. At a corner of the box a matched pair's difference reaches ±6σ of one
  device, which is ±4.24σ of the pair.
- The window is on the **follower output error**. It contains the offsets, the finite-gain
  and common-mode terms and the model's systematic offset. It is not an input-referred
  offset.
- Only per-device ΔVt and δβ are modelled: no gradients, no correlation, one temperature
  for all devices.

The ranges file is written by `gen.net.pelgrom` from `ota5_unity_mm_base.toml`.

## Sizing

File `Ota5UnitySzg`; statement `Net.MeetsGainX` (§16.9).

The theorem holds for every device width in a box: W(M1, M2) from 7.36 to 8.48 µm and
W(M3, M4) from 11.28 to 12.72 µm, at fixed length. For every sizing in the box and every
point of the other ranges, the circuit has an operating point in its windows and a loop
gain of at least 88 at M2's gate.

- A width enters only as the gain factor, so the theorem covers DC currents and the DC loop
  gain. Capacitances stay at the nominal width. No frequency statement covers the box.
- M5 and MB1 are not sized.
- This file has no mismatch and no offset window.

The mismatch, sizing and bandwidth theorems are over different boxes. They do not combine
into one design claim: no theorem states the output error, the bandwidth and the gain
together over one box.

The ranges file is written by `gen.net.sizing` from `ota5_unity_szg_base.toml`.

## Counting DC solutions

A states theorem (§14) counts the DC solutions of a circuit. A file of this kind proves two
theorems:

- `states : Net.AllStates …`: at every parameter point of the ranges, every DC solution with
  its node voltages in the search box lies in one of the listed windows, and each window
  holds exactly one;
- `count`: the DC solutions in the search box are exactly K.

| File | Circuit | DC solutions in the box |
|---|---|---|
| `LatchStates` | resistor-load latch | 3 |
| `CmosLatchStates`, `CmosLatchStatesLam` | two cross-coupled CMOS inverters | 3 |
| `CmosLatchStatesLin`, `CmosLatchStatesBD` | the same latch over the demonstration models | 3 |
| `BetaMultStartupPdStates` | self-biased reference with pull-down start-up | 1 |
| `BetaMultStartupNom`, `BetaMultStartupCold`, `BetaMultStartupPdNom` | references with start-up, **point** ranges | 1 |

What a count means:

- It is for the DC model as defined. The square-law model has no subthreshold conduction,
  no leakage and no junction currents.
- It is for node voltages inside the search box only.
- A metastable equilibrium is a DC solution and counts as one. The theorems do not say
  which solutions are stable.

A **dead-state** file (`BetaMultDead`, `BetaMultLinDead`, `PtatDiodeDead`) proves `dead`, a
DC solution with every MOS carrying no current, and `two_states`, two distinct DC solutions
at every parameter point. `two_states` rests on the operating-point theorem of the same
circuit.

The sampling cross-check of a states file starts Newton's method from many points and
checks that every float solution found in the box lies in a window. The ngspice cross-check
runs one `.op` per window. ngspice finds one solution per run: it checks each window, not
that there are no other solutions.

## The self-biased reference and its start-up

The beta multiplier is a self-biased current reference. Without a start-up circuit it has a
dead state. Several files describe it.

| File | Start-up circuit | Ranges | Proven |
|---|---|---|---|
| `BetaMult` | none | full | an operating point exists |
| `BetaMultDead` | none | full | a dead state exists; so two DC solutions |
| `BetaMultStartupPd` | pull-down | full | an operating point exists, with G in [0.5044, 0.6480] V |
| `BetaMultStartupPdConfine` | pull-down | full | every DC solution in the box has G in [0.30, 0.75] V |
| `BetaMultStartupPdConfineT8` | pull-down | full, 8 temperature slices | the same with a lower limit per slice |
| `BetaMultStartupPdStates` | pull-down | full | exactly one DC solution in the box |
| `BetaMultStartupPdNom` | pull-down | point | exactly one DC solution in the box |
| `BetaMultStartupNom`, `BetaMultStartupCold` | another start-up circuit | point | exactly one DC solution in the box |

The search box is [−0.1, 1.95] V at every node; it covers ground and the supply range with
room on both sides. "Full ranges" here are temperature, supply and the per-polarity process
values. The resistors and λ0 are fixed, and there is no mismatch.

**Confinement** (`Net.Confined`). `BetaMultStartupPdConfine` is weaker than uniqueness. At
every parameter point, no DC solution with every node in the box has G below 0.30 V or above
0.75 V. The dead state of the reference without start-up has G = 0 V, so a state of that
kind is excluded inside the box. The file does not say that a solution exists in the
interval, or how many there are.

**Confinement per temperature slice** (`Net.ConfinedSliced`). `BetaMultStartupPdConfineT8`
splits the temperature range into 8 slices of 20.625 °C and proves a confinement in each.
The upper limit is 0.75 V in every slice. The lower limit follows the NMOS threshold down
with temperature: 0.444, 0.423, 0.403, 0.382, 0.361, 0.341, 0.320 and 0.300 V from the
coldest slice to the hottest. Between a slice's lower limit and the operating range
(G ≥ 0.504 V) nothing is proven by this file.

**Exactly one solution.** `BetaMultStartupPdStates` counts the solutions over the full
ranges. At every parameter point the circuit has exactly one DC solution with every node
voltage in the box, and it lies in the window G 0.49–0.66 V, P 0.90–1.18 V, S 0.02–0.15 V,
X −0.01–0.03 V. Its certificate is split into 497 shards over one skeleton, each evaluated
by its own `native_decide`.

**The point theorems** cover a small neighbourhood of one parameter point each. They say
nothing about the rest of the full ranges.

Not claimed by any of these files: anything outside the search box; start-up dynamics
(power-on, a supply ramp, stability); or a low-current state carried by subthreshold or
leakage current, which the square-law model cannot have, because a MOS in cutoff carries
exactly zero current in it.

*Proven in Lean and seen in simulation, kept apart.* Proven in Lean, for the square-law
equations over the ranges named: without a start-up circuit an operating point exists in
the windows (`BetaMult.dc`) and an all-off DC solution exists (`BetaMultDead.dead`), so
there are at least two DC solutions (`two_states`); with the pull-down start-up circuit
there is exactly one DC solution with every node in the box (`BetaMultStartupPdStates`).
These theorems count DC solutions of that model. They do not say which solutions are stable,
where a supply ramp ends, or how many DC solutions a foundry model has. Simulation only, not
proven: a simulator with a foundry model can show a different number of DC operating
points for a cell of this kind, depending on leakage paths in the deck. No such simulation
is part of this repository. The number of DC solutions depends on the device model, and
the count proven here for the square-law model is not a count for silicon.

## Diodes

Files `PtatDiode` and `PtatDiodeDead`; §17. The circuit is a PTAT cell with three diodes and
two resistors (`specs/net/ptat_diode.sp`).

- `PtatDiode.dc`: an operating point exists over the full ranges.
- `PtatDiodeDead.dead`: a DC solution exists with every MOS at exactly 0 µA and every diode
  at zero bias.
- `PtatDiodeDead.two_states`: two distinct DC solutions at every parameter point.

The diode law is SPICE's diode law with its exponent clamped at 128 (`Net.Dev.Shockley`).
Above the clamp it is a constant current; the DC checks keep the proven points below it.
Not modelled: series resistance, breakdown, capacitance, leakage, high injection. In
silicon the dead state carries leakage.

## Fitted devices, one corner

File `Ota5UnityFitGainTt27`; `device_model = "fit"`; §18.

This theorem's device law comes from a process design kit model, and what it says is
narrow. Its hypothesis is `Net.FitsAllF`: on each MOS card's window, the card's current is
differentiable and within a band of a fitted polynomial, and so are its three
partial derivatives. The window is a small box of bias voltages around the card's operating
bias.

The specification's §18 has a paragraph "What a fitted theorem covers" that states the same
limits. The theorem says: for every device family that meets those bands, at every point of
the ranges, the OTA has

- a DC operating point with every node in its window and every bias inside its fit window;
- no other DC solution within the isolation radii;
- a loop gain at M2's gate of at least 120.

**Not proven:** that Sky130's BSIM4 (corner tt, 27 °C) meets the bands. The fit file records
the evidence, per MOS card: 75 fit samples and 613 holdout samples in ngspice-47, plus
refinement samples around the worst points; band = 1.25 × the largest error found. The
bands are a hypothesis stated in the theorem.

The ranges are a point in everything but the sources: one corner, one temperature, vdd
1.79–1.81 V, vcm 0.89–0.91 V, iref 19.6–20.4 µA.

Not claimed: other corners or temperatures; other DC solutions, in particular any with a
bias outside the fit windows; saturation or headroom (only that each bias is in its
window); the junction, gate and substrate currents the device family omits; anything about
silicon.

The "Kernel-only" column of the table above says whether this file also has a kernel-only
proof. Such a proof removes the trust in compiled evaluation. It does not remove the
hypothesis, which stays in the statement.

## Fitted devices over a PVT box

Files `Ota5UnityW7Pvt` (theorem `dc`) and `Ota5UnityW7PvtGain` (theorem `gain`);
`device_model = "fitpvt"`; §18.8. The circuit is the OTA buffer with 7 µm devices
(`specs/net/ota5_unity_w7x.sp`).

The box:

| Quantity | Range |
|---|---|
| Temperature | −40 to 125 °C |
| Supply vdd | 1.71 to 1.89 V |
| Reference current iref | 19 to 21 µA |
| Input common mode vcm | 0.9 V (one value) |
| Process | 10 coordinates, each in [−1, 1] |

Each process coordinate is one variable of the foundry's Monte Carlo model, scaled so that
±1 is ±3σ: `lvtox`, `poly_cd` and `diff_cd` (read by both polarities), `lvn_threshold`,
`lvn_mobility`, `lvn_bodyeffect`, `lvp_threshold`, `lvp_mobility`, `lvp_subvt` and
`lvp_saturation`. Lean sees one real number per coordinate. The process is continuous: the
theorem holds at every point of the box, not at corners.

The hypothesis is `Net.FitsAllFP`: at every point of the box, each MOS card's current and
derivatives are within bands of a polynomial in the bias and the process coordinates, on
the card's fit window at that point.

Each theorem says that the hypothesis is satisfiable, and then, for every device family that
meets it and every point of the box:

- `Ota5UnityW7Pvt.dc`: the circuit has a DC solution with every node in its window (A
  0.4375–0.9623, P 0.1257–0.2588, OUT 0.8843–0.9121, VBN 0.5962–0.7411 V) and every MOS bias
  inside its fit window, with no other DC solution within its isolation radii.
- `Ota5UnityW7PvtGain.gain`: the circuit has a DC solution with every node in this file's
  own, narrower windows (A 0.4404–0.9563, P 0.1283–0.2560, OUT 0.8922–0.9038, VBN
  0.5969–0.7408 V) and every MOS bias inside its fit window, with no other DC solution within
  this file's own, smaller radii; and at that solution the loop gain broken at M2's gate is
  at least 100.

The two files have separate specifications. Neither theorem says that the two operating
points are the same point. The specification's §18 has a paragraph "What a fitted theorem
covers" on the hypothesis.

**Evidence, not proof.** That the foundry model meets the bands is not proven. The bands
were checked only at a finite number of ngspice samples of the foundry's Monte Carlo model.
They were also set from the same samples they are checked against, held-out sets included,
so no independent sample set remains. The theorem docstrings name the library files by
hash.

What the box is not:

- **Not a yield figure.** It is a worst-case box, not a probability statement.
- **Not the corner files.** The five foundry corner files (tt, ss, ff, sf, fs) are not
  inside the theorem. The theorem docstrings report how far a fit of each corner by the box
  coordinates misses; for sf and fs no fit within 10 % was found.
- **Three process variables were dropped** as coordinates (`lvn_saturation`, `lvn_subvt`,
  `lvp_bodyeffect`). Their measured effect is added to the bands.

Not claimed: mismatch; geometries other than those of the deck; junction, gate and
substrate currents; AC, noise or transient behaviour; other DC solutions, in particular any
with a bias outside the fit windows; silicon.

`Ota5UnityW7PvtGain` has 902 leaves in 8 parts and rests on 16 compiled checks. Neither
file has a kernel-only proof. The fit file,
`specs/net/ota5_unity_w7x_pvt_fit.toml`, is hash-bound to both theorem files; its evidence
logs are in `specs/net/ota5_unity_w7x_pvt_evidence/`.

## Demonstration device models

The device model of a theorem can be swapped: the ranges file's `device_model` key selects
it, and the generated statement names it (`Net.IsDCSolutionM <model>`). Two models exist to
demonstrate this. Neither describes a process, and neither has a matching ngspice model.

| Model | What differs from the square-law model | Files |
|---|---|---|
| `level1lin` | mobility falls linearly with temperature; channel-length modulation in saturation only | the ten files whose name ends in `Lin` or `LinDead` |
| `level1bd` | the threshold falls with vds; vdsat scaled by a ranged factor | `Ota5UnityBD`, `CmosLatchStatesBD` |

What can be swapped today is the current law. `level1lin` shares the reference model's
parameter record, threshold law, region rules and capacitance model, so swapping those has
not been exercised.

## What no theorem here says

- Nothing about silicon. Every statement is about a stated device model, or about every
  device law within stated fit bands.
- Nothing with subthreshold conduction, leakage, junction currents or junction capacitances
  under the square-law models.
- No transient behaviour, no large-signal stability, no noise.
- No mismatch beyond the DC output error of `Ota5UnityMm`: no gain, frequency or stability
  statement with mismatch.
- No closed-loop stability except in the two stability files and the bandwidth file. The
  other frequency rows bound a loop gain.
- No uniqueness of a DC solution outside a stated search box, or beyond the isolation
  radius where no states theorem exists.
