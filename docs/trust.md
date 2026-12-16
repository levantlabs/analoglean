# What is proven and what is trusted

This page says what a theorem of this project rests on: what Lean has proven, what the
statement assumes, which software is trusted, and which checks back the parts that are not
proven. It also gives the state of the kernel-only proofs. Terms are defined in the
[glossary](glossary.md).

Contents:

- [Summary](#summary)
- [What PROVEN means](#what-proven-means)
- [What PROVEN does not mean](#what-proven-does-not-mean)
- [What is proven and what is assumed](#what-is-proven-and-what-is-assumed)
- [What "reviewed" means](#what-reviewed-means)
- [The netlist reader](#the-netlist-reader)
- [Cross-checks](#cross-checks)
- [The audit of a theorem file](#the-audit-of-a-theorem-file)
- [Kernel-only proofs](#kernel-only-proofs)
- [How a kernel-only proof is made](#how-a-kernel-only-proof-is-made)

## Summary

**The Lean libraries have no `sorry` and no `axiom`.** That covers `AnalogLean`,
`AnalogLeanTests`, `NetCheck`, `NetCheckTests` and `AnalogLeanCerts`. `AnalogLean` and
`AnalogLeanTests` use no `native_decide`: `#print axioms` on their top results shows only
`propext`, `Classical.choice` and `Quot.sound`. The soundness theorems of the checker are
among those results.

**The generated theorem files rest on more.** Each file under `AnalogLeanCerts/` evaluates
its certificate with `native_decide`, which runs the checker outside the kernel. Lean's
compiler, interpreter and runtime are therefore trusted in addition to the kernel.
`#print axioms` shows one extra axiom per evaluation. That is one for most files, 8 for
`BetaMultStartupPdConfineT8` (one per temperature slice), 16 for `Ota5UnityW7PvtGain` (8
parts, 7 splits and the join conditions) and 498 for `BetaMultStartupPdStates` (one per
shard and one for the skeleton).

**Some files also have a kernel-only proof.** Some of the 53 theorem files have also been
proved with the kernel alone, and most have not. The column "Kernel-only" of the
[table of theorem files](theorems.md#every-theorem-file-at-a-glance) says which, and the line
above that table gives the current counts. No kernel-only proof exists for any folded-cascode, unity-gain-frequency, phase-margin, confinement,
bandwidth, mismatch, sizing or PVT-box file. Three files are dead-state files:
`dead` uses kernel evaluation and adds no axiom, and `two_states` is as trusted as the
operating-point file it rests on.

**Fitted theorems carry a hypothesis.** A theorem over fitted devices
(`Ota5UnityFitGainTt27`, `Ota5UnityW7Pvt` and `Ota5UnityW7PvtGain`; `./analog list` marks
them) holds for every device law within stated bands of a fitted polynomial. No proof
discharges that hypothesis: that the foundry model lies within the bands is supported by a
finite number of simulator samples only.

The conformance tests in `NetCheckTests` use `native_decide` too. No result depends on
them.

## What PROVEN means

When `./analog prove` or `./analog check` prints `PROVEN`, Lean has checked a theorem about
the *equations* in the file:

- the DC equations (and, where stated, the small-signal equations) of the named transistor
  model;
- with the `netlist`, `ranges` and `spec` values written out in the file as exact
  rationals;
- for *every* parameter point in the ranges, not a sample.

The proof rests on Lean's kernel **and** on `native_decide`, which evaluates the certificate
check as compiled or interpreted code. Lean's compiler, interpreter and runtime, with its
big-integer library, are trusted in addition to the kernel. A fault in any of them could let
a false theorem through. The lines under `PROVEN` say so, and say whether the checker ran
compiled or interpreted in this build.

A file that `./analog prove` has just written has no kernel-only proof.
`./analog signoff <Name>` proves a shipped file again with the kernel alone, for some kinds
of file and slowly. Only some of the shipped files have such a proof; see
[Kernel-only proofs](#kernel-only-proofs).

A theorem over fitted devices has one more assumption, written as a hypothesis in the
theorem itself: that the device law stays within the fitted bands. For the simulator's
model that rests on a finite sample of simulator runs, not on a proof.

## What PROVEN does not mean

- **It is not a statement about silicon.** The square-law models are not foundry models, and
  their ranges are entered by hand. The fitted files use polynomials fitted to a Sky130
  BSIM4 model and assume the fit bands; they are not statements about silicon either.
- **It says nothing about other DC solutions** outside the isolation radius, unless the file
  is a states theorem. A self-biased circuit can have a dead state.
- **It says nothing about** transients, noise, subthreshold conduction or leakage.
- **Stability and bandwidth** are covered only by the stability and bandwidth files, and
  only for the circuit linearised at its operating point.
- **Mismatch** is covered by one file, for a DC output error.
- **It is about the netlist as the tool read it.** The cross-checks compare that reading
  with a float model and with ngspice, but they prove nothing.

## What is proven and what is assumed

This table is for the square-law theorems. The fitted theorems replace the device model by
the band hypothesis; see [theorems.md](theorems.md#fitted-devices-one-corner).

| Aspect | Status |
|---|---|
| Definitions in the statement | **Trusted**, and reviewed in the sense of [the next section](#what-reviewed-means). |
| Operating point | **Proven.** Its existence at every parameter point of the box is derived from the circuit equations, not assumed. |
| Other DC solutions | **Not excluded** by a `dc` theorem. It says only that no other solution lies within the isolation radius (28 µV to 441 µV in the two base circuits). The states theorems exclude others inside a search box. |
| Device model | **Assumed.** `Net.IsDCSolution` uses the square-law model `level1t`: square law with `(1 + λ·vds)` in triode and saturation, threshold `vt0 − κ·(T − T0) + η·vsb`, gain factor `µCox·W/L·(T/T0)^(−3/2)`. It is not a foundry model and is not shown to match silicon. |
| What the DC equations model | Kirchhoff's current law at every free node; ideal voltage sources to ground and ideal current sources; resistors; capacitors open; no gate or bulk current; a symmetric channel. |
| What they do not model | Subthreshold current (the cutoff current is exactly 0), junction diodes, leakage, gate current, velocity saturation, mobility degradation, self-heating. |
| MOS bulk | Must be tied to ground or a supply rail. A well tied to an internal node is rejected. |
| Process and mismatch | Process values are shared by all devices of a polarity and range independently per polarity. Geometry is exact, from the deck. **No mismatch**, except in `Ota5UnityMm` and, for widths, `Ota5UnitySzg`. |
| Temperature | All devices at the same temperature, over the whole range. |
| Channel-length modulation λ0 | Fixed per polarity by default: the theorem then holds at that one value. Given as a range, the theorem holds for every λ0 in it. |
| Capacitances (frequency results) | Capacitor cards, constant gate overlaps and, where stated, Meyer gate capacitances. No junction capacitances, no gate-bulk overlap. Relative to a full device model the effect of the omitted capacitances is unknown in sign; these are not bounds on silicon. |
| Soundness of the checker | **Proven in Lean**, with only the three standard axioms: for example `NetSound.checkCert_sound` (DC), `NetSound.checkGCert_sound` (gain), `NetSound.checkFCert_sound` (gain without feedback), `NetSound.checkUCert_sound` and `NetSound.checkUCert2_sound` (unity-gain frequency), `NetSound.checkPMCert2_sound` (phase margin). |
| Evaluation of each certificate | **Trusted software.** The checker runs on the certificate under `native_decide`, outside the kernel; one extra axiom per evaluation. A kernel-only proof removes this. |
| Search | **Untrusted.** A wrong certificate is rejected by the checker. |
| Netlist reader | **Trusted.** The theorem is about the `netlist` value in the generated file. Nothing in Lean ties that value to the `.sp` file. See the next section. |
| Cross-checks | **Evidence only.** Sampling and ngspice can find a mistake; they prove nothing. |

## What "reviewed" means

A proof cannot vouch for the definitions its statement uses: `Net.IsDCSolution`,
`Net.MeetsSpec`, `Net.MeetsGain` and the others say what "DC solution", "meets the spec" and
"gain" mean. If one of them said something other than intended, the theorem would be true
and useless.

The column "Definitions" of the [table of theorem files](theorems.md#every-theorem-file-at-a-glance)
says "reviewed" for every file. It means this, and no more:

- Each definition was read against its intended meaning by a reviewer who did not write it.
- The reviewers were part of the development team. It was not an external audit.
- The review records are development notes and are not included in this repository.

So the column is a statement by the authors, not something a reader can check from the
repository. The definitions are in `AnalogLean/Net/`; each theorem file's docstring names the
ones it uses. Read them before relying on a theorem.

A checker needs no such review to be trusted, because its soundness is proven in Lean
against these definitions.

One checker and its soundness proof have had no independent review at all: the sharded
all-states checker behind `BetaMultStartupPdStates` (specification §14.15). Lean checks that
proof, so the theorem does not rest on a review of it. The definition the theorem concludes,
`Net.AllStates`, has been reviewed.

## The netlist reader

The theorem is about the `netlist`, `ranges` and `spec` values written in the theorem file.
The step from your files to those values is not proven. These guards back it:

1. **Exact reading.** Values are read from the deck text as decimals and become rationals.
   There is no floating-point rounding.
2. **Round trip.** The emitted Lean value is printed back as canonical SPICE and compared
   with the canonical form of the input.
3. **Regeneration.** `prove --check <file>` regenerates the whole file from the input files
   and the embedded certificate and requires it byte for byte.
4. **ngspice.** The ngspice cross-check runs on the original deck text (next section).
5. **A second reader**, when available. During development the deck was also read by silk,
   a separate SPICE library, and the two readings had to agree. silk is not published, so a
   public checkout runs without this guard and `prove` says so.

## Cross-checks

Cross-checks compare a theorem with computations that do not share its proof. A passing
cross-check is evidence, not proof.

**Sampling** (`gen.net.cli sample … --lean <file>`). The float model is solved at all
corners of the parameter box and at random points.

1. A plain solve, which knows nothing of the proven windows, is run at each point, and the
   number of solutions inside the windows is counted.
2. Where the plain solve lands elsewhere (a circuit with another DC solution, such as a
   dead state), a solve restricted to the windows looks for the theorem's solution. A point
   where it finds none is a violation.

The margin, overdrive and any gain or frequency bound are checked at the solution.

**ngspice** (`gen.net.cli spicecheck … --lean <file>`). ngspice solves the original deck
text at the nominal point and at corners of temperature, sources and process, with Level-1
model cards computed for each point. Every node voltage must lie inside the proven windows
and within 1 µV of the float model.

What the ngspice check covers: the reading of the deck (connectivity, terminal order, W/L
ratios, where the sources connect) and the device equations, against a second
implementation.

What it shares with the tool, and so cannot check: the values of ranged sources, each
model's polarity, and the parameter laws that both sides take from the ranges file.

What it cannot detect: a swapped drain and source. The channel is symmetric in both models,
so a swapped card is the same circuit to ngspice. This is harmless for the proof: the
checker requires vds > 0 as labelled for every device, so such a card makes `prove` fail
instead of proving something wrong.

For the fitted theorems the ngspice cross-check runs the Sky130 BSIM4 model itself, not the
fitted polynomials, and checks that every bias stays inside its fit window and every node
inside the proven windows.

## The audit of a theorem file

`./analog prove` and `./analog check` do more than build the file. After Lean accepts it,
an audit (`scripts/audit_one.py`, `scripts/check_cert_axioms.py`) requires that:

- the file has the shape the generator writes, with no extra declarations and none of the
  commands a generated file never uses (`set_option`, `macro`, `elab`, `#eval`, …);
- no theorem has hypotheses of its own, and every statement matches the fixed template of
  its kind, so a hypothesis written into a statement fails;
- `#print axioms` of each result is exactly the three standard axioms plus the file's own
  `native_decide` axioms.

A file that merely compiles (with a `sorry`, a local axiom or a weakened statement) fails
the audit. The sharded states file `BetaMultStartupPdStates` is too large for the one-file
audit; `./analog list` names the audit that supports it.

## Kernel-only proofs

A kernel-only proof (also called a kernel sign-off) proves a shipped theorem again with the
Lean kernel as the only evaluator. `#print axioms` then shows only `propext`,
`Classical.choice` and `Quot.sound`.

**What it removes from the trusted base:** Lean's compiler and code generator, the
interpreter that runs the checker under `native_decide`, the compiled code, the runtime, and
the extra axiom behind each `native_decide`.

**What stays trusted:**

- the kernel, including its built-in arithmetic on natural-number literals, which runs on
  the GMP big-integer library;
- the compiled `.olean` files that carry the partial results to the final step, unless
  `--replay` re-checks them with the toolchain's `leanchecker`;
- the definitions and the statement, as for any theorem file;
- for a fitted theorem, the band hypothesis.

### What the cells of the table mean

The column "Kernel-only" of the
[table of theorem files](theorems.md#every-theorem-file-at-a-glance) uses these forms:

| Cell | Meaning |
|---|---|
| `yes (stamped <date>)` | Proved with the kernel alone, and every file the proof rests on is unchanged since. |
| `yes at <commit>, sources changed since` | Proved with the kernel alone against earlier versions of the Lean sources the file imports. Against the current sources it is proved with `native_decide` only, until the kernel-only proof is run again. |
| `no: stamp is of an earlier file` | The theorem file itself has changed since its kernel-only proof. It is not counted as kernel-only. |
| `yes (re-run in acceptance)` | The full acceptance run proves it with the kernel alone every time. It has no stamp. |
| `no` | Never proved with the kernel alone. It rests on `native_decide`. |

A stamp is one line of `docs/kernel-signoffs.tsv`: file, theorems, kind, options, date,
commit, the file's sha256, Lean and wall seconds, peak memory and axioms. Earlier runs of a
file stay in it as history.

**A cell is decided by content.** `docs/kernel-signoffs-sources.tsv` records, for every
stamp, the sha256 of the theorem file, its part files, each Lean source it imports directly
or indirectly, `lean-toolchain` and `lake-manifest.json`, as they were when the proof ran.
The cell is generated by comparing those hashes with the files today
(`python -m gen.net.trust readme --write`; a test and an acceptance step compare). The
check shows only that the files are the ones the proof ran on. It does not re-run the
proof.

**The commit in a stamp is provenance only.** It is shown, never compared against. The
stamps were made in the development repository, so in a public checkout those commits do
not exist. Such a stamp is marked "(historical sign-off: its commit is not in this
checkout's history; checked by the source manifest)" by `python -m gen.net.trust stamps`
and `./analog list`, and it is judged by the same content rule.

### The stamped files

The latest stamp of each file, copied from `docs/kernel-signoffs.tsv`; a test compares this
table with that file. Every run ended with exactly the three standard axioms.

| File | Theorems | Date | Lean time (s) | Peak memory (GB) |
|---|---|---|---|---|
| `BetaMultStartupCold` | `states`, `count` | 2026-12-16 | 541.3 | 6.7 |
| `CmosLatchStates` | `states`, `count` | 2026-12-15 | 194.5 | 6.7 |
| `CmosLatchStatesLam` | `states`, `count` | 2026-12-16 | 698.9 | 6.8 |
| `Miller2Unity` | `dc` | 2026-12-16 | 305.5 | 6.7 |
| `Miller2UnityGain` | `gain` | 2026-12-16 | 866.7 | 6.6 |
| `Miller2UnityStabCox` | `stab` | 2026-12-16 | 3635.4 | 6.7 |
| `Ota5Open` | `gain` | 2026-12-16 | 647.8 | 6.7 |
| `Ota5OpenLam` | `gain` | 2026-12-16 | 2195.3 | 6.5 |
| `Ota5OpenLin` | `gain` | 2026-12-16 | 805.5 | 6.6 |
| `Ota5UnityFitGainTt27` | `gain` | 2026-12-15 | 12.5 | 6.7 |
| `Ota5UnityGain` | `gain` | 2026-12-16 | 496.9 | 6.7 |
| `Ota5UnityGainLam` | `gain` | 2026-12-16 | 1085.1 | 6.5 |
| `Ota5UnityGainLin` | `gain` | 2026-12-16 | 620.8 | 6.7 |
| `Ota5UnityLam` | `dc` | 2026-12-16 | 351.6 | 6.7 |
| `Ota5UnityLin` | `dc` | 2026-12-15 | 204.0 | 6.7 |
| `Ota5UnityStabCox` | `stab` | 2026-12-16 | 1460.0 | 6.7 |
| `Ota5UnityTf` | `gain` | 2026-12-16 | 268.3 | 6.7 |
| `PtatDiode` | `dc` | 2026-12-16 | 3581.9 | 6.9 |

Lean time is the sum over all steps; a long run may be split over several invocations.
The peak memory is that of the last step, which imports Mathlib.

Two more files, `Ota5Unity` and `BetaMultStartupNom`, are proved with the kernel alone in
every full acceptance run and have no stamp.

### Files without a kernel-only proof

| Files | Why not |
|---|---|
| Folded cascode (`FcUnity`, `FcUnityLam`, `FcUnityGain`, `FcOpen`) | Not run: the certificates are large, and the two gain files need a staged proof per leaf to stay within memory. |
| Unity-gain frequency, phase margin, crossover | Not run. A path exists for unity-gain frequency. |
| `Ota5UnityMm`, `Ota5UnitySzg` | Not run. A path exists; the certificates are large. |
| `LatchStates` | Not run. |
| Confinement files, the sharded `BetaMultStartupPdStates` | `signoff` has no path for them and refuses them. |
| PVT-box files, `Ota5UnityBw25Cox`, `Ota5UnityBD`, the other demonstration-model files, `BetaMult`, `BetaMultStartupPd`, `BetaMultStartupPdNom` | Not run. |

## How a kernel-only proof is made

`./analog signoff <Name>` (or `python -m gen.net.cli signoff AnalogLeanCerts/<Name>.lean`)
writes its files into a fresh temporary directory, never into the repository:

| File | Content |
|---|---|
| `Base` | the theorem file's definitions and the box of every node of the cover tree |
| `Shard<k>` | 16 leaves each; every leaf check proved by kernel evaluation (`decide +kernel`) |
| `Join` | the cover check assembled from the shard theorems by lemmas in `NetCheck/`; no leaf is evaluated again |
| `Final` | imports Mathlib and proves the shipped statement itself (`theorem dc : type_of% <Name>.dc`) |

It checks the files one Lean process at a time, prints the time and peak memory of each,
and fails unless `#print axioms` is exactly the three standard axioms.

| Option | Effect |
|---|---|
| `--stamp` | on success, append one line to `docs/kernel-signoffs.tsv` |
| `--budget SEC`, `--work DIR`, `--resume` | pause before a step that would pass the budget; continue later. A resumed run re-checks hashes of its inputs and of every reused step, and always runs `Final` again |
| `--replay` | also re-check `Base`, the shards and `Join` with `leanchecker` |
| `--staged` | prove each leaf from several smaller facts, for leaves too large for one kernel evaluation |
| `--node-shard M` | states files: split a leaf whose node tree has more than M nodes (default 2000) |
| `--slice K` | check only the first K leaves: a timing sample that prints `NOT A SIGN-OFF` and exits with status 4 |

Before writing any file the command refuses a theorem file whose definitions contain a
command a generated file never uses.
