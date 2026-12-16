# Using AnalogLean

This page is the reference for running the tool: setup, every command with its options and
exit codes, the input files, what the errors mean, and how to run it on your own netlist. The
[README](../README.md) has the three-command start and the [tutorial](tutorial.md) a first
proof step by step; terms are defined in the [glossary](glossary.md).

Contents:

- [Setup](#setup)
- [Commands](#commands)
- [Exit codes](#exit-codes)
- [Input files](#input-files)
- [What you can ask for](#what-you-can-ask-for)
- [Supported claims](#supported-claims)
- [Common errors](#common-errors)
- [Run it on your own netlist](#run-it-on-your-own-netlist)
- [What a failure looks like](#what-a-failure-looks-like)
- [Change a range or tighten a bound](#change-a-range-or-tighten-a-bound)
- [Choose or add a device model](#choose-or-add-a-device-model)
- [Cross-check a theorem](#cross-check-a-theorem)

## Setup

The tool runs on Linux. It was tested on Ubuntu 24.04 with Python 3.12. It needs git, curl,
about 12.5 GB of disk and about 8 GB of memory.

One command does the setup:

```sh
./analog setup --install-elan
```

It installs Lean's version manager (elan) into your home directory if it is missing, without
sudo and without editing your shell profile. It then downloads the pinned Lean toolchain and
the prebuilt Mathlib, creates the Python environment, builds the checker and runs
`./analog doctor`. It can be run again: a finished step is skipped.

| Option | Effect |
|---|---|
| (none) | do every step that is not done; if elan is absent, print how to install it and stop (exit 1) |
| `--install-elan` | also install elan with its official install command when it is absent |
| `--check` | list what is missing and what setup would do; change nothing (exit 0 when nothing is missing, else 1) |
| `--jobs N` | run the Lean build on at most N processors |
| `--verbose` | show the whole output of the two Lean steps, not a progress count |

Each step prints what it does and, when it ends, how long it took. The two Lean steps show a
progress count; their whole output goes to `.lake/analog-setup-mathlib.log` and
`.lake/analog-setup-build.log`, and is printed when a step fails.

### What setup and the first proof print

The two runs below are stored real runs on a clean machine (a 4-core / 8-thread laptop,
30 GB of memory, 2026-12-15), shown unedited except for three directory names. The run
pointed elan and Mathlib's download cache at empty directories, shown as `<elan-home>` and
`<mathlib-cache>`; by default these are `~/.elan` and `~/.cache/mathlib`. `<repo>` is the
clone. The machine has no systemd user scope, which is what the two `note:` lines say.

```
$ ./analog setup --install-elan
disk: 198.5 GB free in <repo>, about 12.5 GB needed there (Lean toolchain 3.1 GB in <elan-home>, Mathlib archives 0.5 GB in <mathlib-cache>, Mathlib 7.4 GB in .lake, the build 1.4 GB in .lake, Python packages 0.3 GB in .venv)
time: about 10 minutes on a 4-core / 8-thread laptop (measured) when everything is still to do, most of it the Lean build; this machine has 8 processors
[1/5] Lean installer (elan): installing elan into <elan-home> with its official command (a few MB; no sudo; --no-modify-path: setup does not edit your shell profile)
    curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none --no-modify-path
note: no systemd user scope on this machine: memory is not capped for this command (only a time limit; no address-space limit; scripts/capped.sh)
info: downloading installer
    done in 1 s
[2/5] Lean toolchain leanprover/lean4:v4.36.0: download it with elan, about 3.1 GB into <elan-home>
info: downloading https://releases.lean-lang.org/lean4/v4.36.0/lean-4.36.0-linux.tar.zst
info: installing <elan-home>/toolchains/leanprover--lean4---v4.36.0

leanprover/lean4:v4.36.0 installed - Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

    done in 1 min 59 s
[3/5] Python environment .venv with requirements.txt: create .venv and pip install -r requirements.txt (sympy, numpy, scipy, pytest; about 0.3 GB)
    done in 20 s
[4/5] Prebuilt Mathlib (.lake): lake exe cache get: download prebuilt Mathlib (archives of about 0.5 GB into <mathlib-cache>) and unpack it, about 7.4 GB into .lake, 1-2 min
    (the step's whole output: .lake/analog-setup-mathlib.log)
    Attempting to download 9117 file(s) from leanprover-community/mathlib4 cache at https://cache.mathlib.org/mathlib4-master
    Attempting to download 1 file(s) from leanprover-community/mathlib4 cache at https://cache.mathlib.org/mathlib4-master
    Decompressed 9117 file(s)
    done in 1 min 48 s
[5/5] Lean build of the checker: lake build AnalogLean NetCheck netcheck: the longest step, about 7 of the 10 minutes on the reference laptop
    (the step's whole output: .lake/analog-setup-build.log)
    100 files done
    200 files done
    300 files done
    316 files done
    done in 7 min 12 s

note: lean and lake are in <elan-home>/bin, which is not on your PATH. ./analog finds them
there by itself. To run lake yourself, add this line to your shell profile (~/.profile):
    export PATH="<elan-home>/bin:$PATH"

Checking the result (./analog doctor):
ok    lake: Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
ok    Mathlib cache present
ok    python: 3.12.3
ok    Python packages (numpy, scipy, sympy)
ok    Lean checker executable: .lake/build/bin/netcheck (answers for specs/net/ota5_unity.toml)
ok    ngspice (optional cross-check)
doctor: ready (./analog prove <deck.sp> <ranges.toml>)

setup: ready in 11 min 24 s. For a first proof (the shipped amplifier example), type:

    ./analog example
```

Measured in that run and one more from nothing: the setup took 11 min 24 s and 9 min 51 s
(the Lean build 7 min 12 s and 7 min 15 s; the rest is downloads), with a peak of 7.8 GB of
memory. Afterwards the clone's `.lake` holds 8.8 GB, elan's directory 3.1 GB and Mathlib's
download cache 0.5 GB. Running setup again takes about 10 s.

```
$ ./analog example
note: no systemd user scope on this machine: memory is not capped for this command (only a time limit; address space 12G + 64G per process; scripts/capped.sh)
== search and certificate (untrusted search; each sub-box judged by the gate named below)
prove: silk cross-check: skipped (silk is not available: optional second deck reader, not published); the deck was read by the project's reader only
search specs/net/ota5_unity.sp specs/net/ota5_unity.toml T=[-40.00, 125.00] C rule=tight theta_column=True aux=True quad=True target margin +1.0 mV jobs=4
search: 16 tasks after 15 boxes in the main process
search done: leaves 34, boxes tried 67, open 0, covered 100.0000 %, wall 2.6 s, cpu 1.7 s (of which Lean gate (wall) 7.3 s)
  total ops 0, ops/leaf 0
  splits: region 12 (of which ambiguous on the centre forms 0), contraction 21, self-map 0, spec 0, no-solve 0; float-accepted leaves rejected by the gate (lean): 0
  certificate written to /tmp/tmpk7zp54bg/cert.json
  claim written to /tmp/tmpk7zp54bg/cert.json.claim.json (Lean checker: certificate accepted with it)
prove: gate: Lean checker accepts the certificate (nc1, 34 leaves) with the claim
  gate: Lean checker EVAL of the module's checked expressions: ok
prove: wrote user_proofs/Ota5Unity.lean (27043 bytes, 34 leaves, search 5.3 s, total 7.4 s)
  A      window [0.9908, 1.2899] V  isolation radius 0.000168 V
  P      window [0.1548, 0.5261] V  isolation radius 0.000340 V
  OUT    window [0.7874, 1.0172] V  isolation radius 0.000317 V
  VBN    window [0.3992, 0.5995] V  isolation radius 0.000028 V
  spec: every MOS not exempt has vds - vdsat >= 0.02 V and vgs - vt >= 0.02 V; exempt (triode_by_design): none
  model: level1t (the reference level-1 model), hand-entered ranges (ota5_unity.toml); not fitted to a PDK, not a statement about silicon
== Lean check and audit of user_proofs/Ota5Unity.lean
   building what the file imports: NetCheck AnalogLean.Net.Sound

/-- The ranges contain a parameter point, and for every parameter point in the ranges the circuit
has a DC solution that meets the spec, isolated within the claimed radius at every node.
Other DC solutions outside the isolation radius are not excluded (a self-biased circuit may have dead states).
Devices exempt from the saturation requirement (declared triode by design): none. -/
theorem dc :
    (∃ p : Net.Params 3, p.In ranges) ∧
    ∀ p : Net.Params 3, p.In ranges → ∃ v : Fin 4 → ℝ,
      Net.IsDCSolution netlist p v ∧ Net.MeetsSpec netlist spec p v ∧
      ∀ v' : Fin 4 → ℝ, Net.IsDCSolution netlist p v' →
        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v

PROVEN in Lean for every parameter point of the ranges: user_proofs/Ota5Unity.lean
Result: theorem dc; device model level1t.
Audited: generated-file shape, statement template, and axioms: the three standard ones plus
this file's own native_decide axioms, 1 (one per compiled check of a certificate or of a part of it).
Trust: the Lean kernel AND Lean's compiler, interpreter and runtime, which evaluate the
certificate checks under native_decide; here the checker's code is run by Lean's interpreter (NetCheck is not precompiled).
This run is not a kernel-only proof (./analog signoff <Name> is, for a committed module of a kind it supports).
Audit command: ./analog check user_proofs/Ota5Unity.lean
About: the project's transistor model (level1t) with the ranges of ota5_unity.toml
(hand-entered values, not fitted to a foundry model). Not a statement about silicon.

What was proven: The ranges contain a parameter point, and for every parameter point in the ranges the circuit has a DC solution that meets the spec, isolated within the claimed radius at every node.
Device model: level1t (the project's transistor model, with hand-entered values, not fitted to a foundry model; not a statement about silicon).
Theorem file: user_proofs/Ota5Unity.lean (theorem dc)
```

The example took 31 s, with a peak of 6.9 GB of memory.

### Manual setup

The same steps by hand, from the repository root:

```sh
# 1. Lean, through elan (then open a new login shell)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf \
  | sh -s -- -y --default-toolchain none
# 2. Prebuilt Mathlib (7.4 GB into .lake/), then the proof libraries and the checker program
lake exe cache get
lake build AnalogLean NetCheck netcheck
# 3. Python packages
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
```

- elan installs `lean` and `lake` into `~/.elan/bin` and adds that directory to `PATH` in
  `~/.profile`. `./analog` finds `~/.elan/bin` on its own.
- The repository pins the Lean version (`lean-toolchain`: Lean 4.36.0, which elan downloads
  on first use, 3.1 GB into `~/.elan`) and Mathlib (`v4.36.0`). Never run `lake update`.
- The first `lake build` takes about 7 minutes on a 4-core / 8-thread laptop; later ones
  take seconds. It builds what `./analog prove` needs. It does not build the shipped
  theorem files; see
  [development.md](development.md#building-every-shipped-theorem) for that.
- `netcheck` is the Lean checker compiled to a program (`.lake/build/bin/netcheck`).
  `./analog prove` stops without it. Rebuild it with `lake build netcheck` after any change
  under `NetCheck/` or `NetCheckExe/`; a program that is older than its sources is refused.
  The environment variable `NETCHECK_EXE` can name another build.

### Check the setup

```
$ ./analog doctor
ok    lake: Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
ok    Mathlib cache present
ok    python: 3.12.3
ok    Python packages (numpy, scipy, sympy)
ok    Lean checker executable: .lake/build/bin/netcheck (answers for specs/net/ota5_unity.toml)
ok    ngspice (optional cross-check)
ok    memory cap available
doctor: ready (./analog prove <deck.sp> <ranges.toml>)
```

`./analog doctor` checks each thing `./analog prove` uses, the way it is used: the pinned
Lean version, the downloaded Mathlib, the Python packages (by importing them) and the checker
program (by sending it the example of the tutorial). A line starting with `MISSING` names the
command that fixes it, and `doctor` then exits with status 1. `./analog prove` runs the same
checks first and stops on the same lines. This transcript is a copy of a real run.

### Optional tools

| Optional | What it is for |
|---|---|
| ngspice (tested with ngspice-47; `NGSPICE` or `PATH`) | cross-checking a theorem against a circuit simulator |
| The Sky130 PDK | audits and ngspice cross-checks of the three fitted theorem files only |
| A user systemd session (`systemd-run --user`) | a memory cap for the heavy steps |
| silk, a second netlist reader | a cross-check of the netlist reader; not published, so not installable |

- **Sky130 PDK.** The fit files' library hashes were taken from open_pdks version
  `c6d73a35f524070e85faff4a6a9eef49553ebc2b`. One way to install it is
  [volare](https://github.com/efabless/volare): `pip install volare`, then
  `volare enable --pdk sky130 --pdk-root <dir> c6d73a35f524070e85faff4a6a9eef49553ebc2b`.
  Set `PDK_ROOT=<dir>`, the directory that contains `sky130A/`. The quick start does not
  need the PDK. `./analog check Ota5UnityW7Pvt` does, and says so before it starts Lean. The
  other steps that need it fail with a message that names `PDK_ROOT`.
- **Memory cap.** With a user systemd session, `./analog` and `scripts/capped.sh` run the
  heavy steps in a memory-capped scope. Without one they fall back to `ulimit -v` and
  `timeout`, and say so. The header of `scripts/capped.sh` explains the limits.
- **silk.** Without it the netlist is read once, by the project's own reader, and `prove`
  prints `silk cross-check: skipped (silk is not available: optional second deck reader, not
  published)`. The theorem file is byte-identical either way.

## Commands

`./analog` is the entry point for users.

| Command | What it does |
|---|---|
| `./analog setup` | installs, downloads and builds what is missing; see [Setup](#setup) |
| `./analog doctor` | reports what is installed and what is missing |
| `./analog example` | proves the shipped amplifier example; the same as `./analog prove` on `specs/net/ota5_unity.sp` and `.toml` |
| `./analog prove <deck.sp> <ranges.toml>` | searches, writes the theorem file, has Lean check it, audits it |
| `./analog check [--time-cap S] <Name\|File.lean>` | re-checks a theorem file in Lean and prints its statement |
| `./analog signoff <Name>` | proves a shipped theorem file again with the Lean kernel alone (slow) |
| `./analog list` | lists the shipped theorem files |

Options of `./analog prove`:

| Option | Meaning |
|---|---|
| `-o File.lean` | where to write the theorem file (default `user_proofs/<Name>.lean`; the file name is the Lean namespace) |
| `--jobs N` | number of search workers |
| `--time-cap S` | search time limit in seconds (default 900) |
| `--tighten` | raise one bound to the highest value that still closes; see [below](#change-a-range-or-tighten-a-bound) |
| `--budget SECONDS` | with `--tighten`: time budget for the probes (default 120) |
| `--write-ranges FILE` | with `--tighten`: where to write the tightened copy of the ranges file |

`./analog list` shows, for each shipped theorem file, its result theorems, its device model,
the number of compiled checks (`native_decide`) it rests on, the state of its kernel-only
proof and the command that audits it.

Two more commands help before and after a proof. They are run through Python directly:

| Command | What it does |
|---|---|
| `.venv/bin/python -m gen.net.cli sample <deck> <ranges>` | solves the float model at corners and random points; prints each device's smallest headroom |
| `.venv/bin/python -m gen.net.cli spicecheck <deck> <ranges> --lean <file>` | compares a theorem file with ngspice on the original deck |

Neither proves anything; see [Cross-check a theorem](#cross-check-a-theorem).

The theorem files that count DC solutions, the dead-state files and the confinement files
are written by further commands of the generator, not by `./analog prove`:
`gen.net.cli states`, `gen.net.cli dead` and `gen.net.cli confine`. Each prints its options
with `-h`. They are maintainer commands, and this page does not cover them. The shipped
examples `specs/net/cmos_latch.toml` (section `[states]`) and
`specs/net/beta_mult_startup_pd_confine.toml` (section `[confine]`) show their inputs.

**Check only files you trust.** Checking a `.lean` file runs Lean on it, and Lean can execute
code while it reads a file. `./analog check` first reads the file's text and refuses every
command a generated theorem file never uses (`run_tac`, `by_elab`, `elab`, `macro`, `#eval`,
`set_option` and others; the list is in `scripts/check_cert_axioms.py`). That text check is
not a sandbox. Check a file you did not generate yourself only inside a container or virtual
machine without your credentials or network.

## Exit codes

Exit codes of `./analog prove`:

| Code | Outcome |
|---|---|
| 0 | proven: the theorem file was written and Lean and the audit accepted it |
| 1 | not proven: the search did not cover the ranges, or a check of the written file failed |
| 2 | usage or setup error (missing tool, wrong option, checker program missing or stale) |
| 3 | not proven, and a parameter point violating the spec was found on the float model |
| 6 | unsupported: this device model with this property has no checker; nothing was searched or written |
| 7 | refused: `ANALOG_GATE=python-reference` is set (see below); unset it |
| 124 | stopped by the time limit before a step finished: not a verdict |
| 137 | killed by the memory limit, or after the time limit: not a verdict |

The theorem file goes to `user_proofs/<Name>.lean` unless `-o` says otherwise.

Exit 3 means a parameter point that violates the spec was found on the float model; the
report prints the point. Exit 1 is inconclusive: no proof and no violating point.

`./analog check` exits 0 when Lean and the audit accept the file and 1 when they reject it.
2, 124 and 137 mean the same as above: no verdict. `./analog signoff` uses the same codes,
and 3 when it pauses on a time budget.
`check` also exits 2, with `NOT CHECKED`, for a file it does not support or cannot audit on
this machine. That is not a verdict on the theorem.

The default time limit of `./analog check` is 120 minutes.
`Ota5UnityW7Pvt`, which covers a process and temperature range, took about 40
minutes of Lean and about 8.8 GB of memory on a 4-core / 8-thread laptop. Its check also
needs the Sky130 PDK (`PDK_ROOT`, see [Setup](#setup)): the audit reads the library files
its fit file pins. Without them `check` stops in seconds, before any Lean work, with exit 2.
The larger file for the same range, `Ota5UnityW7PvtGain`, is made of several parts;
`./analog check` does not support it: it ends with `NOT CHECKED`, exit 2, builds nothing and
names the commands that do check it. The same holds for `BetaMultStartupPdStates`.

When `check` does not accept a file, its last line says which step it was: Lean rejected
the file, the audit found a problem, or the file's imports did not build.

### Time and memory limits

Every heavy step runs under a time limit and, with a user systemd session, a memory limit.
A step that a limit stops was not judged. The command then ends with exit 124 or 137, says
which limit it was, and prints the command to rerun. It never reports this as a rejection.

| Step | Time limit |
|---|---|
| search of `./analog prove` | 30 minutes, or 15 minutes more than `--time-cap` plus `--budget` when that is longer |
| Lean check of `./analog check` and at the end of `./analog prove` | 2 hours |
| `./analog signoff` | 1 hour |
| each step of `./analog setup` | 90 minutes |

`CAP_TIME` sets another limit for every step of a command, and `CAP_MEM` another memory
limit (12 GB by default): `CAP_TIME=4h ./analog check <Name>`. `./analog check --time-cap S`
gives the limit in seconds.

**The Python integer checker is deprecated.** Its code is kept (entry points listed in
`gen/net/pyref.py`), but no command calls it: the Lean checker executable is the only gate.
`ANALOG_GATE=python-reference` is refused with exit 7 by `./analog` and acceptance, and
`./analog doctor` reports it. Calling one of its functions prints a `DEPRECATED` notice.
Only its own unit tests (pytest marker `deprecated_pyref`) still run it.

## Input files

`./analog prove` takes two files.

**The netlist** (for example `specs/net/ota5_unity.sp`) is a SPICE deck with:

- `M` cards: drain, gate, source, bulk, model name, `W=` and `L=` in µm, optional `m=`;
- `R` and `I` cards;
- `V` cards from a node to ground;
- optionally `C` cards (used by frequency specs) and `D` cards (diodes).

The first line must be a comment; SPICE reads it as the title. The bulk of every MOS must be
tied to ground or a supply rail. Where the ranges file gives a source a range, the deck's
nominal value must lie inside the range and plays no part in the theorem.

**The ranges file** (for example `specs/net/ota5_unity.toml`) is a TOML file with:

| Section | Content |
|---|---|
| `[temperature]` | `lo_c`, `hi_c`, and the reference temperature `ref_c`, in °C |
| `[process.n]`, `[process.p]` | ranges of `mucox` (µA/V²), `vt0` (V, at `ref_c`) and the body-effect slope `eta`; fixed `kappa` (threshold temperature coefficient, V/K) and `lambda0` (µm/V; λ = λ0/L) |
| `[sources.<name>]` | `value = [lo, hi]` for each source to range (V or µA) |
| `[spec]` | `margin` (required `vds − vdsat`, V), `d_min` (required overdrive `vgs − vt`, V), `triode_by_design` (devices exempt from the saturation requirement) |
| `[models]` | each model name used on a MOS card, with its polarity |
| `device_model` (top level, optional) | the device model; default `level1t` |

`lambda0` may be a range `[lo, hi]` instead of one value; the theorem then holds for every
λ0 in the range. Further optional sections ask for more than a DC operating point; see the
next section.

The shipped inputs are in `specs/net/`. One deck usually has several ranges files:
`<deck>.toml` for the DC operating point, `<deck>_gain.toml` with a gain spec, `_ugf`,
`_pm_cox` and `_xover_cox` for frequency specs, and `_lin` and `_bd` for the demonstration
models. `specs/net/models.toml` maps model names on MOS cards to a polarity.

**The output** is one Lean file. It contains the netlist, the ranges and the spec as exact
rationals (the decimals of your files, with no floating-point rounding), the certificate,
and the theorem. For a DC spec the theorem is `dc`:

> For every parameter point in the ranges, there are node voltages that solve the circuit's
> DC equations, lie inside the proven window of every node, and put every transistor that is
> not exempt in saturation with at least the stated overdrive and margin. No other DC
> solution lies within the isolation radius of that one at every node.

In Lean, for the five-transistor OTA (4 unknown nodes, 3 ranged sources):

```lean
theorem dc :
    (∃ p : Net.Params 3, p.In ranges) ∧
    ∀ p : Net.Params 3, p.In ranges → ∃ v : Fin 4 → ℝ,
      Net.IsDCSolution netlist p v ∧ Net.MeetsSpec netlist spec p v ∧
      ∀ v' : Fin 4 → ℝ, Net.IsDCSolution netlist p v' →
        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v :=
  NetSound.checkCert_sound_nonvacuous netlist ranges spec cert checked
```

The first part says that the ranges contain a parameter point, so the statement is not true
merely because the box is empty. The node windows and isolation radii are part of `spec`.
The certificate data never appear in the statement.

## What you can ask for

Each kind of spec is a section of the ranges file and gives one Lean theorem that holds at
every parameter point of the ranges. [theorems.md](theorems.md) explains each statement.

| Ranges-file section | Theorem | What it adds |
|---|---|---|
| `[spec]` only | `dc` | an operating point inside proven node windows, every device in saturation with margin |
| `[spec.gain]` with `break` | `gain` | a lower bound on the DC loop gain, broken at a MOS gate |
| `[spec.gain]` with `from`, `to` | `gain` | a lower bound on the DC transfer gain from a source to a node |
| `[solve]` with `[spec.gain]` | `gain` | the gain of a stage without feedback, with its output held over a swing, and a bound on the input offset |
| `[spec.ugf]` | `ugf` | the loop-gain magnitude is at least 1 up to a stated frequency |
| `[spec.pm]` | `pm` | a phase-margin bound on the loop gain |
| `[spec.xover]` | `pmx` | a bracket for the frequency where the loop gain crosses 1 |
| `[spec.stab]` | `stab` | closed-loop small-signal stability with a decay margin |
| `[spec.bw]` | `bw` | closed-loop bandwidth and peaking |
| `[spec.offset]` with `[mismatch]` | `dc` | a window on a voltage difference, for every per-device offset in a mismatch box |
| `[sizing]` with `[spec.gain]` | `gain` | a gain bound for every device width in a sizing box |

The frequency, stability and bandwidth specs need capacitances: `C` cards in the deck, the
gate overlap capacitances `cgso` and `cgdo`, and optionally the gate oxide capacitance `cox`,
all per polarity under `[process.n]` and `[process.p]`. The ranges files for mismatch and
sizing are written by helper programs (`gen.net.pelgrom`, `gen.net.sizing`) from a base file;
`specs/net/ota5_unity_mm_base.toml` and `ota5_unity_szg_base.toml` are examples.

## Supported claims

Which device model can be combined with which property is one table in the code
(`gen/net/routing.py`). A pair that is not in it is refused as unsupported (exit 6) before
anything is searched.

During the search, each sub-box is judged by a gate before it becomes part of the
certificate. The next paragraph is the text that `routing.gate_summary()` produces from the
table; a test requires the two to be equal.

The Lean checker executable judges every sub-box of the search for the reference model
`level1t`: operating point, gain, gain with a forced output, unity-gain frequency, phase margin,
crossover, stability, bandwidth, operating point with diodes, device offsets or variables,
difference windows, gain with device offsets or sizing; fitted devices (`fit`): gain;
process-box fits (`fitpvt`): operating point, gain. The Python integer check judges them for the
demonstration models, `level1lin`: operating point, gain, gain with a forced output, unity-gain
frequency, phase margin, crossover; `level1bd`: operating point, gain, gain with a forced
output, unity-gain frequency.

`./analog prove` runs with the Lean checker as its gate. Under that gate a pair that the
table gives to the Python integer check is refused as unsupported (exit 6): the Python check
decides nothing there. So `./analog prove` cannot write a new theorem file over `level1lin`
or `level1bd` today. The shipped files over those two models were generated earlier; Lean
checks them like every other theorem file.

Whichever gate judged a search, a theorem is proven only when the Lean checker accepts the
certificate inside Lean, in the written theorem file.

**Claim pinning.** `prove --check` compares a theorem file's claim (its node windows and
isolation radii) with the claim its certificate supports, as derived by the Lean checker
program. A written claim that differs, wider or narrower, is reported as stale. Two groups of
shipped files are not pinned this way, and the check prints `claim NOT pinned` for each:

- the files over `level1lin` and `level1bd`, whose properties the checker program does not
  serve; their written claim is evaluated by the Lean checker as it stands;
- the PVT-box files, which are pinned by a separate command,
  `prove --pin-pvt-claim --check` (one Lean pass over every leaf).

## Common errors

| What you see | What it means, what to do |
|---|---|
| `doctor: NOT ready` with `MISSING …` lines | A prerequisite is absent. Each line names the command that fixes it. `./analog prove` stops on the same lines. |
| ``prove: Lean checker gate: … NETCHECK_EXE=…: out of date with its sources (lake: …): rebuild it with `lake build netcheck` in …`` (exit 2) | The checker program is older than its sources. Run `lake build netcheck`. |
| `UNSUPPORTED (exit 6)`, `prove: unsupported: …` | This device model with this property has no checker. The line lists what is supported for the model. Nothing was searched or written. |
| `prove: requested but not proven: [section] …` (exit 1) | The ranges file asks for something the theorem file would not conclude. The line names the command that proves that section, or says none does. |
| `… unknown key …` or `… unknown keys […]` for a ranges file | The reader does not know a key, for example a misspelt section. The line lists the known keys. |
| `prove: VIOLATED at p = {…}` (exit 3) | The spec is false on the float model at that parameter point. Loosen the spec or change the circuit. |
| `prove: search did not cover the ranges …`, `NOT PROVEN` (exit 1) | No counterexample and no proof: the search ran out of time or depth. `gen.net.cli sample` shows which device has the least headroom. `--time-cap` raises the limit. |
| `<File>: NOT BOUND: the supplied netlist/ranges file … is not the … this module was generated from` (exit 1) | `prove DECK RANGES --check FILE` was given inputs that are not the ones FILE's header names. Prove those inputs, or check FILE alone with `prove --check FILE`. |
| `NOT CHECKED`, `NOT PROVEN` or `NOT SIGNED OFF` with `(exit 124)` or `(exit 137)`: `the step did not finish` | A time or memory limit stopped the step. That is not a verdict. The line above names the limit; the last line gives the command to rerun with a longer one. See [Time and memory limits](#time-and-memory-limits). |
| `… refusing to write … it is this run's input …` | The output path is one of the files the run reads. Choose another `-o`. |
| `error: unrecognized arguments: …` (exit 2) | The option belongs to another command. |
| `AUDIT: …` after the Lean check | The written file is not a generated theorem file of a supported shape, or its axioms or statement differ from those of its kind. |

## Run it on your own netlist

1. **Write the netlist** with plain `M` cards (`M<name> d g s b <model> W=<µm> L=<µm>`,
   optional `m=`), `R` and `I` cards, and `V` cards to ground. The first line is a comment.
   Tie every bulk to ground or a rail.
2. **Name the models.** Map each model name to its polarity in the ranges file's `[models]`
   table and in `specs/net/models.toml`.
3. **Write the ranges file.** Copy `specs/net/ota5_unity.toml` and edit it. Every source you
   want ranged gets `[sources.<name>] value = [lo, hi]`.
4. **Explore first.** `.venv/bin/python -m gen.net.cli sample <deck> <ranges>` solves the
   float model at the corners and at random points. It prints each device's smallest headroom
   and overdrive, and marks a device `BELOW margin`.
5. **Prove.** `./analog prove <deck> <ranges>`. The theorem file goes to
   `user_proofs/<Name>.lean`.

**Before you share a theorem file.** Its header names its inputs with their sha256. An input
inside the repository is recorded by its repository-relative path. An input outside it is
recorded by its absolute path, which names your directories and often your user name; `prove`
prints a warning when that happens. To share a file, copy its inputs under neutral names
inside the repository (for example `specs/net/<name>.sp` and `.toml`), regenerate, and read
the header. A theorem file also contains the circuit itself: netlist, sizes, ranges and
certificate. Do not attach a theorem file about a proprietary circuit to a bug report;
reproduce the problem on a public deck.

**The second reader.** `prove --second-reader require` fails without silk and
`--second-reader off` skips it. silk runs in its own Python interpreter, named by
`SILK_PYTHON`; `SILK_PYTHON=none` behaves as without silk. An explicitly set `SILK_PYTHON`
that is not an executable is an error (exit 1, nothing written), not a skip.

## What a failure looks like

The tutorial walks through a real failing run and explains every line of its report:
[Your first proof, "Make it fail"](tutorial.md#make-it-fail). In short:

- Exit 3 and `prove: VIOLATED at p = {…}`: a falsifier found a parameter point where the
  float model violates the spec. The line names the device, the value and the requirement.
  Nothing is written.
- Exit 1 and `NOT PROVEN`: the search ran out of time or depth, and no violating point was
  found. `--time-cap S` raises the search limit, which is 15 minutes by default.

## Change a range or tighten a bound

To change a range, edit the ranges file and run `./analog prove` again. A wider range usually
needs more sub-boxes; a range that makes the spec false ends with exit 3 and the violating
point.

A stated bound (a gain, a frequency, a phase margin) is one the certificate meets, not the
tightest one. `./analog prove … --tighten` raises one bound by bisection towards the float
model's sampled worst case. It keeps the highest bound whose check closes within `--budget`
seconds and writes it to a copy of the ranges file (`<ranges>.tight.toml`, or
`--write-ranges FILE`). The theorem file's header names that copy.

A shipped theorem file is hash-bound to its inputs. Do not edit a shipped ranges file in
place: copy it, change the copy and prove the copy.

## Choose or add a device model

The top-level key `device_model` of the ranges file selects the device model:

| `device_model` | Model |
|---|---|
| `level1t` (default) | the square-law reference model, with hand-entered ranges |
| `level1lin`, `level1bd` | two demonstration variants of it; a new proof over them is refused today (exit 6) |
| `fit` | devices within fit bands around polynomials fitted at one corner and temperature |
| `fitpvt` | devices within fit bands over a continuous PVT box |

The generated statement names the model. [Supported claims](#supported-claims) lists which
properties each model supports. The fitted models need a fit file made from the Sky130 PDK;
[theorems.md](theorems.md#fitted-devices-one-corner) describes the shipped ones.

Adding a new device model is a change to the Lean libraries, not to a ranges file: the model
needs Lean definitions, a checker record and a proof that the checker is sound for it.
[development.md](development.md#adding-a-circuit-or-a-device-model) lists the parts.

The envelope result has its own, separate recipes for changing a range and adding a model:
see [envelopes.md](envelopes.md).

## Cross-check a theorem

Two commands compare a theorem file with independent computations. They can find a mistake in
the reading of the netlist or in the model; they prove nothing.

- `.venv/bin/python -m gen.net.cli sample <deck> <ranges> -n 10000 --lean <file>` solves the
  float model at all corners of the parameter box plus random points, and checks that every
  solution lies inside the theorem's windows and meets its bounds.
- `.venv/bin/python -m gen.net.cli spicecheck <deck> <ranges> --lean <file>` runs ngspice on
  the original deck text at the nominal point and at corners, and checks that every node
  voltage lies inside the proven windows and within 1 µV of the float model. Without ngspice
  it prints `spicecheck: ngspice not found (set NGSPICE to the executable or put ngspice on
  PATH)` and exits with status 2.

[trust.md](trust.md#cross-checks) says what these checks cover and what they cannot detect.
