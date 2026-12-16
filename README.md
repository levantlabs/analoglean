# AnalogLean

AnalogLean turns an analog circuit netlist into a machine-checked Lean 4 theorem: for a stated
device model, the circuit meets its specification at **every** point of stated ranges of
process, supply, temperature and bias. A proof over the whole range, in place of a list of
simulation corners.

Examples of what is proven today:

- **Gain:** loop gain ≥ 100 for a 5-transistor OTA, over a PVT box on fitted Sky130 devices.
- **Bandwidth:** −3 dB bandwidth ≥ 25 MHz, peaking ≤ 0.5 dB, for an OTA buffer.
- **Phase margin:** ≥ 30° for a two-stage Miller buffer.
- **Start-up:** a bias cell without start-up circuitry has a dead state and an operating
  point; with it, the cell has exactly one DC solution within a stated box of node voltages.

You give it a SPICE netlist and a file of ranges. It searches for a proof, has Lean check it,
and writes a theorem file you can audit. It is for analog designers who want more than corner
simulation, and for Lean users who want to see real circuits verified.

## Try it

What it costs to try:

| | |
|---|---|
| System | Linux, with git, curl and Python 3.12 (tested on Ubuntu 24.04) |
| Disk | about 12.5 GB: 8.8 GB in `.lake`, 3.1 GB Lean toolchain, 0.5 GB Mathlib download |
| Time | 10 to 12 minutes on a 4-core / 8-thread laptop, depending on download speed |
| Memory | about 8 GB at the peak |
| Optional | ngspice and the Sky130 PDK, for cross-checks only |

Three commands:

```sh
git clone https://github.com/levantlabs/analoglean.git analoglean && cd analoglean
./analog setup --install-elan
./analog example
```

- `./analog setup --install-elan` installs Lean's version manager (elan) into your home
  directory if it is missing; it needs no sudo and does not edit your shell profile. It then
  downloads the pinned Lean and Mathlib, builds the checker and verifies the result. It can
  be run again: finished steps are skipped.
- `./analog example` proves a shipped example, a five-transistor amplifier, and prints the
  theorem and where the theorem file is.

These figures are measured. Two setups from nothing on that laptop took 9 min 51 s and
11 min 24 s, and the example took 31 s.
[What setup and the first proof print](docs/usage.md#what-setup-and-the-first-proof-print)
shows the output of both commands.

New here? Do the 10-minute tutorial, [Your first proof](docs/tutorial.md). To set up by hand,
see [Manual setup](docs/usage.md#manual-setup). Then try
[your own circuit](#use-it-on-your-own-circuit).

## What is proven

Each row is a Lean theorem in `AnalogLeanCerts/`, for the device model named. These are ten
of the 53 theorem files; [docs/theorems.md](docs/theorems.md) lists them all.

| Theorem file | Circuit | Proven at every point of the ranges | Device model |
|---|---|---|---|
| `Ota5UnityW7PvtGain` | 5-transistor OTA buffer | loop gain ≥ 100 | fitted, PVT box |
| `Ota5UnityW7Pvt` | same | operating point inside proven node windows | fitted, PVT box |
| `Ota5UnityFitGainTt27` | same | loop gain ≥ 120 | fitted, one corner |
| `FcUnityGain` | folded cascode, 19 MOS | loop gain ≥ 1000 | square law |
| `Miller2UnityXoverCox` | two-stage Miller buffer | phase margin ≥ 30° | square law |
| `Ota5UnityStabCox` | OTA buffer | natural frequencies: Re s < −10⁸ rad/s | square law |
| `Ota5UnityBw25Cox` | OTA buffer | −3 dB bandwidth ≥ 25 MHz; peaking ≤ 0.5 dB | square law |
| `Ota5UnityMm` | OTA buffer | output error within ±20 mV over ±3σ mismatch | square law |
| `BetaMultDead` | bias cell, no start-up circuitry | two DC solutions: a dead state and an operating point | square law |
| `BetaMultStartupPdStates` | bias cell with start-up circuitry | exactly one DC solution within the stated box | square law |

Each gain, frequency and stability theorem also states an operating point of its own, with
its own node windows. The two bias-cell rows are statements about DC solutions only, not about
start-up dynamics or stability. The ranges:

- **PVT box** (`Ota5UnityW7Pvt`, `Ota5UnityW7PvtGain`): ten continuous process coordinates,
  each within ±3σ of a Sky130 process variable; −40 to 125 °C; supply 1.71–1.89 V (1.8 V ±5 %);
  bias current 19–21 µA; input common mode fixed at 0.9 V.
- **One corner** (`Ota5UnityFitGainTt27`): Sky130 corner tt at 27 °C; supply 1.79–1.81 V;
  input common mode 0.89–0.91 V; bias current 19.6–20.4 µA.
- **Square law**: −40 to 125 °C, a supply range (1.75–1.85 V for the OTA) and process ranges
  per polarity. These ranges are entered by hand; they are not fitted to a foundry model.

"Fitted" means the theorem holds for every device law that stays within stated error bands
around polynomials fitted to the Sky130 BSIM4 model. "Square law" is the project's reference
transistor model, `level1t`. The [glossary](docs/glossary.md) defines every term used here.

## What is not claimed

- **Not silicon.** Each theorem is about the equations of its stated device model. Of the 53
  files, 38 use the square-law model `level1t`, 12 use two demonstration variants of it, and
  3 use fitted devices.
- **The fit bands are assumed.** `Ota5UnityFitGainTt27`, `Ota5UnityW7Pvt` and
  `Ota5UnityW7PvtGain` hold for any device inside the fitted bands. That Sky130 BSIM4 is
  inside them rests on a finite number of simulator samples, the same ones the bands were
  set from, not on a proof.
- **Worst-case box, not yield.** The PVT box does not contain the five foundry corner files
  and says nothing about mismatch.
- **Compiled evaluation is trusted.** Certificate checks run with `native_decide`, so Lean's
  compiler, interpreter and runtime are trusted in addition to the kernel. Most files have
  one such check; there are 8 for `BetaMultStartupPdConfineT8`, 16 for `Ota5UnityW7PvtGain`
  and 498 for `BetaMultStartupPdStates`.
- **Kernel-only proofs are partial.** Some of the 53 theorem files have also been proved
  with the Lean kernel alone. Most have not: see the
  [table of theorem files](docs/theorems.md#every-theorem-file-at-a-glance) and
  [docs/trust.md](docs/trust.md).
- **DC and small-signal only.** No transients, noise or start-up dynamics. A DC theorem
  proves one operating point and excludes others only within a small stated radius, unless
  the file counts all DC solutions.
- **The netlist reader is trusted.** A theorem is about the netlist written in its theorem
  file. Cross-checks, not a proof, tie that to your `.sp` file.

## How it works

```
netlist + ranges ──► search ──► certificate ──► Lean checker ──► theorem file
                   (Python,                   (proven sound      (checked by Lean,
                    untrusted)                 in Lean)           then audited)
```

1. **Read.** The netlist and ranges are read as exact rationals and written out as Lean
   values (`netlist`, `ranges`, `spec`).
2. **Search.** A Python search splits the box of parameters into sub-boxes. For each it finds
   an approximate operating point and the data for an argument that a true one lies nearby.
3. **Certificate.** The sub-boxes and their data form the certificate. It is untrusted: a
   wrong certificate is rejected in the next step.
4. **Check.** The Lean checker program validates every certificate, in integer arithmetic.
   A theorem proven in Lean says: if the checker accepts, the specification holds at every
   point of the ranges.
5. **Theorem.** The generated file states the theorem and proves it by running the checker
   on the certificate inside Lean. Lean builds the file. An audit then checks the file's
   shape, its statement and its axioms.

### What you have to trust

- The Lean kernel, and Mathlib's definition of the real numbers.
- Lean's compiler, interpreter and runtime, for a file without a kernel-only proof.
- The definitions the statement uses: the device model and the meaning of "DC solution" and
  "meets the spec" (`AnalogLean/Net/`).
- The netlist reader, which turns your `.sp` file into the Lean value.
- For a fitted theorem, the band hypothesis.

You do not have to trust the search or the certificate.

## Use it on your own circuit

Write a netlist with plain MOS cards (`M<name> d g s b <model> W=<µm> L=<µm>`), resistors,
current sources and voltage sources to ground. Then write a ranges file: copy
`specs/net/ota5_unity.toml` and edit it. Its main parts, as an excerpt:

```toml
[temperature]
lo_c = -40
hi_c = 125
ref_c = 27

[process.n]                # NMOS; the file needs [process.p] too, with the same keys
mucox = [270, 330]         # µA/V²
vt0 = [0.40, 0.45]         # V at ref_c
eta = [0.15, 0.25]         # body-effect slope of the threshold
kappa = 0.001              # V/K
lambda0 = 0.08             # µm/V; lambda = lambda0 / L

[sources.vdd]              # one table per source you want ranged
value = [1.75, 1.85]       # V

[spec]
margin = 0.02              # required vds - vdsat, V
d_min = 0.02               # required overdrive vgs - vt, V
triode_by_design = []

[models]                   # model names on the MOS cards, and their polarity
nfet_01v8 = { pol = "n" }
pfet_01v8 = { pol = "p" }
```

Then run:

```sh
./analog prove my_circuit.sp my_circuit.toml
```

On success it prints `PROVEN` and the theorem, and writes `user_proofs/<Name>.lean`. Otherwise
it reports which check failed, or a parameter point where the float model violates the spec.
Further sections of the ranges file ask for a gain, a unity-gain frequency, a phase margin,
stability, bandwidth or mismatch.

Exit status: 0 proven, 1 not proven, 2 setup or usage error, 3 a point violating the spec was
found, 6 unsupported request. `./analog check <file>` re-checks a theorem file later, and
`./analog list` lists the shipped ones. Lean can run code while it checks a file, so check
only theorem files you generated yourself, or use a sandbox.
[docs/usage.md](docs/usage.md) has every option, the exit codes and the common errors.

## Documentation

- [docs/tutorial.md](docs/tutorial.md): your first proof, step by step, in ten minutes.
- [docs/usage.md](docs/usage.md): setup, every command, exit codes, errors, your own netlist.
- [docs/theorems.md](docs/theorems.md): every theorem file, and what each kind of result says.
- [docs/trust.md](docs/trust.md): what is proven and assumed; kernel-only proofs per file.
- [docs/envelopes.md](docs/envelopes.md): a separate result, a folded cascode over envelopes.
- [docs/development.md](docs/development.md): layout, build, tests, regenerating a file.
- [docs/glossary.md](docs/glossary.md): plain definitions of the terms used here.
- [docs/net-checker-spec.md](docs/net-checker-spec.md): the checker's specification.
- Working with a coding assistant: see [AGENTS.md](AGENTS.md); `CLAUDE.md` has the same text.

## Licence

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). Copyright 2026 Levant Labs.
