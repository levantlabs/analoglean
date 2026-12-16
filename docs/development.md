# Development

This page is for people who change the project: the repository layout, how to build and
test, the full acceptance run, and the recipes for regenerating a theorem file and for
adding a circuit or a device model. Users of the tool need only [usage.md](usage.md).

Contents:

- [Rules](#rules)
- [Layout](#layout)
- [Build and test](#build-and-test)
- [Acceptance](#acceptance)
- [Building every shipped theorem](#building-every-shipped-theorem)
- [Regenerating a theorem file (maintainers)](#regenerating-a-theorem-file-maintainers)
- [Adding a circuit or a device model](#adding-a-circuit-or-a-device-model)
- [Earlier results](#earlier-results)

## Rules

- No `sorry` and no `axiom` in the Lean libraries. `native_decide` appears only in the
  generated theorem files and in the checker's conformance tests.
- Generated files (`AnalogLeanCerts/`, `AnalogLean/Gen/`) are never edited by hand.
  Regenerate them and check them with `prove --check`.
- `NetCheck/` uses Lean core only, without Mathlib.
- The Lean version and Mathlib are pinned. Never run `lake update`.
- Heavy commands go through `scripts/capped.sh`, which caps memory, processes and time.

## Layout

The netlist-to-theorem tool:

| Path | Content |
|---|---|
| `analog` | the entry script for users |
| `NetCheck/` | the checker, in Lean core only: data types, fixed-point and affine arithmetic, certificate parser, leaf and cover checks ([net-checker-spec.md](net-checker-spec.md)) |
| `NetCheckExe/` | the checker compiled to a program (`netcheck`) |
| `AnalogLean/Net/` | circuit semantics (`IsDCSolution`, `MeetsSpec`, …) and the soundness proofs of the checker (`Sound/`, `Dev/`) |
| `AnalogLeanCerts/` | generated theorem files, one per result |
| `NetCheckTests/` | conformance tests of the Lean checker against stored vectors |
| `AnalogLeanTests/` | numeric instances and the axiom audit (`Axioms.lean`) |
| `gen/net/` | netlist reader, search, generator, float model, cross-checks; each module's docstring says what it does |
| `specs/net/` | netlists, ranges files, fit files, `models.toml` |
| `scripts/` | `capped.sh`, `acceptance.sh`, the audits |
| `docs/` | these pages, the checker specification, the kernel-only proof records, the stored transcripts |

The envelope result ([envelopes.md](envelopes.md)):

| Path | Content |
|---|---|
| `AnalogLean/Env/Basic.lean` | the model-independent core: `Device`, `Envelope`, the region and small-signal layers |
| `AnalogLean/Env/FoldedCascode.lean` | the folded cascode on envelopes only: `in_region`, `gain`, `composed` |
| `AnalogLean/Env/Tactic.lean` | `env_side`, which proves the numeric side conditions of an instance |
| `AnalogLean/Models/Temp.lean` | `(T/T0)^(−3/2)` and its rational bounds over a temperature range |
| `AnalogLean/Models/Level1T.lean` | the reference model, with the proof that it satisfies its envelope |
| `AnalogLean/Models/MobDeg.lean` | a second model with mobility degradation, with the same proof |
| `AnalogLean/FC/Ref.lean`, `AnalogLean/FC/MobDeg.lean` | per-model glue |
| `AnalogLean/Gen/FoldedCascodeRef.lean`, `…MobDeg.lean` | generated instances |
| `specs/folded_cascode.toml`, `specs/folded_cascode_mobdeg.toml` | every range and the target gain |
| `gen/instance.py` | configuration to Lean instance; `--check` tests that a generated file is current |
| `gen/envcheck.py` | explores a configuration: provable bounds, failed conditions, sampled gain |
| `gen/fcconfig.py`, `gen/fcenv.py`, `gen/fcnum.py` | configuration loader, side conditions in exact rationals, numeric circuit model |
| `gen/models/` | Python counterparts of the two Lean models |

## Build and test

```sh
lake exe cache get                        # prebuilt Mathlib
lake build AnalogLean AnalogLeanTests     # the libraries and the axiom audit
lake build NetCheck NetCheckTests netcheck
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
.venv/bin/python -m pytest gen/tests -q -m "not slow"
```

- The tests marked `slow` check generated Lean in Lean and regenerate the conformance
  vectors. Run them by leaving out `-m "not slow"`.
- The ngspice tests need ngspice (`NGSPICE` or `PATH`) and are skipped without it.
- The tests of the second netlist reader need silk, which is not published; they are
  skipped without it. `SILK_PYTHON=none` runs the suite as without it.
- Byte-for-byte tests regenerate the shipped envelope instances and theorem files and
  compare them with the checked-in files.

## Acceptance

`scripts/acceptance.sh` runs every check in order and stops at the first failure: the cheap
text checks first, then the builds and the long per-file steps. It has 27 steps. Run it as

```sh
CAP_TIME=300m scripts/capped.sh scripts/acceptance.sh
```

No run of all 27 steps has been timed as one run. The step times measured one by one on a
12-thread machine add up to about 3.5 to 4 hours with the libraries built; the header of the
script lists them.

- `--list` prints the steps; `--only N[,M]` runs just those; `--from-step N` resumes after a
  failure.
- Only a run of every step prints `acceptance PASSED (all N steps, …)`. A selection prints
  `acceptance PARTIAL: K of N steps run …`. A failing run keeps its logs and says where.
- It needs the build above, ngspice and `PDK_ROOT` (see [usage.md](usage.md#setup)).
- silk is optional: without it the silk tests are skipped and the run says so in one line.

What the steps cover:

- no `sorry`, `axiom` or `native_decide` in `AnalogLean` and `AnalogLeanTests`; the
  core-only rule for `NetCheck`; a word check of `AnalogLeanCerts`;
- the Lean builds, and the axiom audit of the results named in `AnalogLeanTests/Axioms.lean`;
- the axiom and statement audit of every theorem file (`scripts/check_cert_axioms.py`);
- every theorem file is current: regenerating it from its inputs gives the same bytes
  (`prove --check` and its counterparts for states, confinement and dead-state files);
- the checker program answers every kind of request of the routing table;
- kernel checks: a three-leaf kernel sample, the kernel-only proofs of `Ota5Unity` and
  `BetaMultStartupNom`, and one staged leaf of `Ota5UnityGain`;
- the sampling and ngspice cross-checks of every theorem file;
- the Python tests, slow ones included;
- the envelope result: its import rule, both generated instances current, `envcheck` on
  both configurations, `fullcheck`;
- the "Kernel-only" cells of [theorems.md](theorems.md) match the stamp records.

`gen/tests/test_acceptance_lines.py` parses every command line of the script in seconds, so
an argument slip fails the fast tests instead of a late acceptance step.

## Building every shipped theorem

This is not needed for your own circuit: `./analog prove` and `./analog check <Name>` build
only what the checked file imports. To have Lean check every shipped theorem file:

| Command | What it builds | Cost |
|---|---|---|
| `lake build AnalogLeanCerts` | every theorem file except the sharded ones | 682 s |
| `lake build AnalogLeanCertsSharded` | the sharded `BetaMultStartupPdStates` and the two PVT-box files | 3902 s for the first, plus about 40 minutes for the other two |

The costs are full rebuilds measured on a 12-thread machine, as recorded in the header of
`scripts/acceptance.sh`. Both libraries are also built by that script. Neither is a default
target of `lake build`.

## Regenerating a theorem file (maintainers)

A shipped theorem file is regenerated by the generator itself, not by the `./analog`
wrapper, with the checker program named explicitly:

```
lake build AnalogLean NetCheck netcheck
export NETCHECK_EXE="$PWD/.lake/build/bin/netcheck"
.venv/bin/python -m gen.net.cli prove specs/net/ota5_unity.sp specs/net/ota5_unity.toml \
    -o AnalogLeanCerts/Ota5Unity.lean --jobs 4
lake build AnalogLeanCerts.Ota5Unity
.venv/bin/python -m gen.net.cli prove --check AnalogLeanCerts/Ota5Unity.lean
```

- This runs a new search, so the certificate and the file's bytes can differ from the
  shipped ones.
- `prove --regenerate AnalogLeanCerts/<Name>.lean` instead rewrites a file from its inputs
  and the certificate it already holds. Use it after a change of the generator.
- Without `NETCHECK_EXE` the generator stops with "no Lean checker executable".
- A changed theorem file is no longer the file its kernel-only proof was made for. Run
  `python -m gen.net.trust readme --write` to update its cell in
  [theorems.md](theorems.md), and run the kernel-only proof again
  ([trust.md](trust.md#kernel-only-proofs)).

## Adding a circuit or a device model

**A circuit.**

1. Put the netlist in `specs/net/<name>.sp` and the ranges in `specs/net/<name>.toml`. Add
   new model names to `specs/net/models.toml`.
2. Run `gen.net.cli sample <deck> <ranges>` until every device clears the margin with room.
3. Generate the theorem file as in the recipe above, with
   `-o AnalogLeanCerts/<Name>.lean`. The file name is the Lean namespace.
4. Add `import AnalogLeanCerts.<Name>` to `AnalogLeanCerts.lean`, and the file's entries to
   the audits (`scripts/check_cert_axioms.py`, `scripts/axiom_names.txt`).
5. Add a row to the table in [theorems.md](theorems.md). A test requires one row per file.
6. Run `lake build AnalogLeanCerts`, then acceptance.

**A device model.** A new model for the netlist tool has these parts:

1. the trusted model in `AnalogLean/Net/Dev/Models/<Name>.lean`: the current law, with a
   docstring that says what it models and what it does not;
2. a checker record in `NetCheck/Dev/`, in Lean core only;
3. a contract in `AnalogLean/Net/Dev/<Name>Contract.lean`: the proof that the checker
   record is sound for the model;
4. the model's operation order in the checker specification;
5. a Python module in `gen/net/devmodels/` with the same law, for the float model and the
   search;
6. its rows in the routing table `gen/net/routing.py`, which says which properties the
   model supports.

`level1lin` and `level1bd` are worked examples. The envelope result has its own, smaller
recipe: see [envelopes.md](envelopes.md#add-a-device-model).

## Earlier results

These files predate the netlist tool. They use textbook formulas at a single temperature,
are unchanged and still build.

| File in `AnalogLean/` | What is proven |
|---|---|
| `Mosfet.lean` | Level-1 NMOS model; current mirror ratio, compliance, λ error bound, threshold-mismatch bound |
| `BetaMultiplier.lean` | self-biased reference: dead states exist, unique on-state, a start-up contract |
| `LDO.lean` | DC regulation window of a low-dropout regulator from block contracts |
| `FoldedCascode.lean` | 11-transistor folded cascode: exact small-signal gain from Kirchhoff's current law, and gain ≥ 900 on a box of small-signal parameters (`gain_cert`) |
| `FCSizes.lean` | sizes to small-signal boxes to gain ≥ 900 (`FC.gain_from_sizes`) |
| `FCRoute2.lean` | a hierarchical proof with reusable cascode and transconductor blocks (`FC.gain_route2`) |
| `FCSat.lean` | all devices saturated, output in [0.55, 1.05] V, zero margin (`FC.all_saturated`) |
| `StrongArm.lean` | StrongARM latch: a 26 mV input gives a 40 mV lead, and regeneration keeps it; a decision theorem with two explicit hypotheses |

The folded-cascode gain and the StrongARM results use an earlier certificate pipeline in
`gen/`: Python derives the exact equations, finds a certificate by linear programming,
re-solves it in exact rational arithmetic and emits Lean (`gen/certgen.py`).
`gen/fullcheck.py` is an independent numeric cross-check on the full netlist.
