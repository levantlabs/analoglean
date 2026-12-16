# AnalogLean: notes for coding assistants

AnalogLean produces machine-checked Lean 4 theorems that an analog circuit netlist meets its
specification at every point of stated ranges, for a stated device model. A Python search
finds a certificate; a checker written in Lean, proven sound in Lean, validates it.

This file is the short version. Read the page for your task (last section) before acting.

## Setup (first time)

Linux, git, curl, Python 3.12. About 12.5 GB of disk (8.8 GB in `.lake/`, 3.1 GB Lean
toolchain in `~/.elan`, 0.5 GB Mathlib download) and about 8 GB of memory. 10 to 12 minutes
on a 4-core / 8-thread laptop.

    ./analog setup --install-elan    # elan, toolchain, Mathlib cache, .venv, checker build
    ./analog doctor                  # what is installed, what is missing

By hand instead:

    lake exe cache get
    lake build AnalogLean NetCheck netcheck
    python3 -m venv .venv && .venv/bin/pip install -r requirements.txt

## Quick start

    ./analog example
    ./analog prove specs/net/ota5_unity.sp specs/net/ota5_unity.toml --jobs 1

Both prove the shipped amplifier example and write `user_proofs/Ota5Unity.lean`. Exit status
of `./analog prove`: 0 proven, 1 not proven, 2 setup or usage error, 3 a violating point was
found, 6 unsupported request.

## Tests

- Fast tests: `.venv/bin/python -m pytest gen/tests -q -m "not slow"`.
- One acceptance step: `scripts/capped.sh scripts/acceptance.sh --only N`
  (`--list` names the 27 steps).
- Every check: `CAP_TIME=300m scripts/capped.sh scripts/acceptance.sh` (about 3.5 to 4 hours;
  needs ngspice and `PDK_ROOT`).
- Every shipped theorem: `lake build AnalogLeanCerts` (682 s measured) and
  `lake build AnalogLeanCertsSharded` (well over an hour, up to 8 GB per file). Not needed
  for `./analog prove`.

## Hard rules

- Never run `lake update`. The Lean version and Mathlib are pinned.
- Never edit a file under `AnalogLeanCerts/` or `AnalogLean/Gen/` by hand. Regenerate it
  (`docs/development.md`) and check it with `prove --check`.
- Never edit a shipped input under `specs/` in place: theorem files are bound to their
  inputs by hash. Copy the file and work on the copy.
- No `sorry`, no `axiom`. `native_decide` only in generated theorem files and in the
  checker's conformance tests.
- Only a Lean theorem is "proven". Results from sampling, a simulator, floating point or
  Python are "measured", "sampled" or "cross-checked". A theorem is about its stated device
  model or fit bands, never about silicon.
- Run heavy commands (Lean builds, searches, acceptance) through `scripts/capped.sh`, which
  caps memory, processes and time.
- Check only theorem files generated here: Lean can run code while it checks a file.

## Where to read, by task

| Task | Page |
|---|---|
| First proof, step by step | `docs/tutorial.md` |
| Run a command, read an error or an exit code, prove your own netlist | `docs/usage.md` |
| Know what a shipped theorem says, or what a kind of result means | `docs/theorems.md` |
| Know what a proof rests on; kernel-only proofs; cross-checks | `docs/trust.md` |
| Change code, run tests, regenerate a theorem file, add a circuit or model | `docs/development.md` |
| Work on the device-envelope result (`AnalogLean/Env/`, `gen/instance.py`) | `docs/envelopes.md` |
| Look up a term | `docs/glossary.md` |
| Change the checker or a certificate format | `docs/net-checker-spec.md` |
