"""Kernel-only sign-off of a generated certificate module (no `native_decide`).

  python -m gen.net.cli signoff AnalogLeanCerts/<Name>.lean [--shard-leaves N] [--replay]
                                [--keep] [--slice K] [--work DIR] [--budget SEC] [--resume]

Only a module of the library is accepted: a file elsewhere is refused before anything runs
(the sign-off builds and imports `AnalogLeanCerts.<Name>`; `library_problem`). The one exception
is `--outside-library`, for negative tests: a tampered copy's leaves and definitions are checked
against the library module's statement, and a pass exits 4 (NOT a sign-off; never stamped).

A module in `AnalogLeanCerts/` proves its theorem (`dc`, or `gain` for a gain or forced module)
from one `native_decide` evaluation of its certificate, which trusts Lean's compiler and
interpreter. This command proves the same statement again with Lean's kernel as the only
evaluator, and checks that the result depends on the three standard axioms only.

It reads the module's definitions (`netlist`, `ranges`, `spec`, and `gainSpec`, `solveSpec` if
present) and its certificate text, and writes Lean files into a fresh scratch directory (a
`mktemp` directory unless `--work`; deleted at the end unless `--keep` or a failure):

  Signoff/Base.lean     core only: the module's definitions verbatim; `bx_<path>`, the box of
                        every tree node, as `rootBox ranges` (`forcedRoot ranges solveSpec`) and
                        `lowerBox`/`upperBox` of its parent, so no box is computed in Python.
  Signoff/Shard<k>.lean core only: N leaves, each as typed literals (`LeafData`, `GainData`)
                        and a theorem `leafOk<i>` (the leaf check on its box) by `decide +kernel`.
  Signoff/Join.lean     core only: the tree as definitions and the cover check from the shard
                        theorems with `NetCheck.Join` (no leaf evaluated again): one theorem
                        per node (splits by `splitOk … = true` by `decide +kernel`), then
                        `covered`.
  Signoff/Final.lean    imports `AnalogLean.Net.Sound` and the committed module, and proves
                        `theorem <thm> : type_of% <Name>.<thm>`, the committed statement
                        itself, from `covered` with the soundness theorems; `#print axioms`.

A states module (spec §14, `schecked` over `checkSCert`, or §14.14 over `checkSCert2`) is signed
off the same way: one `decide +kernel` fact per parameter leaf (`checkSLeaf`/`checkSLeaf2` with the
fixed-point windows `wF`, search box `bF` and, v1, the DC spec `spS` that `checkStates` passes
down; records and node tree as `SRec`/`SRec2`/`NTree` literals), the tree rebuilt in Join with
`NetCheck/JoinStates.lean` plus one `structOk` fact, and Final proving both `states` (from
`NetSound.States.checkStates_sound`/`checkStates2_sound`; no certificate string reaches the
kernel) and `count` (the module's own proof over `Signoff.states`); both axioms lines must be the
three standard. The build step is `lake build NetCheck.JoinStates`; `--staged` is refused.

A fitted gain module (spec §18, `gchecked` over `NetCheck.Dev.Fit.checkGCert fits`, kind
`gain_fit`) and a stability module over the reference record (spec §19, `stchecked` over
`NetCheck.Dev.checkStabCert NetCheck.Dev.level1t`, kind `stab2`) are signed off the same way,
each leaf from two `decide +kernel` facts (its DC part, `Fit.checkLeaf` / `Dev.checkLeaf`, then
its gain stage `Fit.checkGainLeaf` or its `Y` stage `Dev.stabLeafOk`, the `Y` data as `YData`
literals), joined with `NetCheck/JoinFitStab.lean`; `Final` proves `gain` from
`NetSound.Fit.checkCoverGain_soundF`, or `stab` from `NetSound.checkCoverStab_soundM` at
`level1tContract`/`level1tContractC` and `Net.stableAt2M_level1t`. `--staged` is refused for
both. The build step is `lake build NetCheck.JoinFitStab`.

The modules of spec §16/§17 over the reference record are signed off the same way, joined with
`NetCheck/JoinX.lean`: a DC module with offsets, ranged resistors or diodes (`checked` over
`NetCheck.Dev.checkCertX NetCheck.Dev.level1t NetCheck.Dev.shockleyDio`, kind `dcx`; one fact
per leaf, `Dev.checkLeafX`), the same with difference windows (`checkCertXW`, kind `dcxw`; each
leaf from `Dev.checkLeafX` and `Dev.diffsOk … wins`) and a gain module with offsets (`gchecked`
over `NetCheck.Dev.checkGCertX NetCheck.Dev.level1t`, kind `gainx`; each leaf from
`Dev.checkLeafX` and `Dev.checkGainLeafX`). `Final` proves `dc` or `gain` from
`NetSound.checkCoverX_soundM`, `checkCoverXW_soundM` or `checkCoverGainX_soundM` at
`level1tContract`, with non-emptiness from `rangesOk`. `--staged` is refused. The build step is
`lake build NetCheck.JoinX`.

The files are checked one Lean process at a time (`lean -DElab.async=false -o …`, the shards
writing `.olean`s that the next files import), each step's time and peak memory are printed,
and the command fails unless the axioms line is exactly `[propext, Classical.choice,
Quot.sound]`. Run it under `scripts/capped.sh` (kernel runs: `CAP_MEM=8G`).

What it does not re-check: declarations imported from `.olean` files are not re-checked by the
kernel when imported, so Final trusts that the shard `.olean`s came from the `lean` runs above.
`--replay` re-checks Base, every shard and Join with the toolchain's `leanchecker` (it replays
each module's declarations through the kernel; about the cost of the shard runs again).

A long run can be split into invocations that each fit a time cap: `--budget SEC` pauses (exit
3) before a step that would end after SEC seconds, estimated from the longest step so far, and
prints the command that continues it (`--work DIR --resume`; the steps done are read from
`DIR/timings.tsv` and not rerun; the reported totals add up all invocations).

`--staged` proves every leaf from several smaller kernel facts instead of one (for leaves whose
single `decide +kernel` does not fit in memory, such as the folded cascode's gain and forced
leaves). Per shard: `Lits<k>` (the leaf literals and the small intermediate values `B2`, `ρ2`
and for gain/forced `Bg2`, `Rg3`, computed in Python as untrusted literals: no verdict, each is
then a kernel-checked fact), `Shard<k>S<j>` (stage j of
every leaf of the shard by `decide +kernel`, one file and so one Lean process per stage: the
tube-form checks, `B2 = …`, `ρ2 = …`, the gain bounds `= …`, the comparisons on the values),
and `Shard<k>` (each leaf theorem from its stage facts with `NetCheck.Join.leaf_of_parts`,
`gleaf_of_parts`, `fleaf_of_parts`). The values come from the reference but are not trusted:
each is proved equal to its stage function by the kernel.

`--slice K` checks only the first K leaves (no Join, no Final): a timed sample for estimating a
long run. Before the Lean steps it runs `lake build NetCheck.Join AnalogLeanCerts.<Name>` (the
committed module must be built for the `type_of%` tie; that build evaluates its `native_decide`,
which the sign-off does not rely on).
"""
import argparse
import hashlib
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

from . import lakeguard, vectors

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
AXIOMS_OK = "[propext, Classical.choice, Quot.sound]"
# Committed record of successful sign-offs (`--stamp`): one tab-separated line
# per run, appended, never rewritten.
STAMPS = pathlib.Path("docs") / "kernel-signoffs.tsv"
# The files each stamp rests on, hashed (gen/net/trust.py: SOURCES); written with the stamp.
SOURCES = pathlib.Path("docs") / "kernel-signoffs-sources.tsv"
STAMP_FIELDS = ("module", "theorems", "kind", "options", "date", "commit", "module_sha256",
                "lean_s", "wall_s", "peak_gb", "axioms")
SLICE_EXIT = 4        # --slice: a timing sample, never a sign-off
# Words that must not occur in a module's definitions copied into Base (acceptance's word list
# for AnalogLeanCerts, plus any command line starting with `#`).
BANNED = ("sorry", "axiom", "open", "notation", "instance", "set_option", "macro", "elab",
          "attribute", "unsafe", "implemented_by", "extern", "opaque", "run_cmd", "syntax",
          "macro_rules", "elab_rules", "infix", "infixl", "infixr", "prefix", "postfix",
          "notation3", "export", "alias", "declare_syntax_cat", "binder_predicate", "unif_hint",
          "run_elab", "run_meta", "local", "scoped", "omit", "deriving")
MAX_SPLITS = vectors.MAX_SPLITS


class SignoffError(Exception):
    pass


# ------------------------------------------------------------------ reading the module

def _parse_ugf(text):
    """The plain gain tree of an `NC4` text with each leaf's slice ends appended to its tuple
    (index 9), or None."""
    from .freq import parse_ugf_text
    r = parse_ugf_text(text)
    if r is None:
        return None
    tree, slices = r

    def attach(t, path):
        if t[0] == "split":
            return (t[0], t[1], t[2], attach(t[3], path + "0"), attach(t[4], path + "1"))
        return t + (slices[path],)
    return attach(tree, "")


def _parse_stab(text):
    """The plain DC tree of an `NC6` text with each leaf's `Y` data appended to its tuple, or
    None."""
    from .stab import parse_stab_text
    r = parse_stab_text(text)
    if r is None:
        return None
    tree, ys = r

    def attach(t, path):
        if t[0] == "split":
            return (t[0], t[1], t[2], attach(t[3], path + "0"), attach(t[4], path + "1"))
        return t + (ys[path],)
    return attach(tree, "")


KINDS = {
    # kind: (certificate def, text parser, theorem)
    "dc": ("cert", vectors.parse_lean_text, "dc"),
    # a DC module over a device-model record (`NetCheck.Dev.checkCert <record>`): the leaves are
    # `NetCheck.Dev.checkLeaf <record>`, the tree is joined with NetCheck/JoinDev.lean, and `Final`
    # applies `NetSound.checkCover_soundM <contract>` (both names read from the module)
    "dcdev": ("cert", vectors.parse_lean_text, "dc"),
    # gain, forced and UGF (S1) modules over a record (`NetCheck.Dev.check{G,F,U}Cert <record>`):
    # leaves over the record, joined with NetCheck/JoinDev.lean, `Final` from the generic cover
    # soundness lemma with the module's contract; no `--staged`
    "gaindev": ("gcert", vectors.parse_gain_text, "gain"),
    "forceddev": ("fcert", vectors.parse_forced_text, "gain"),
    "ugfdev": ("ucert", _parse_ugf, "ugf"),
    "gain": ("gcert", vectors.parse_gain_text, "gain"),
    "forced": ("fcert", vectors.parse_forced_text, "gain"),
    "ugf": ("ucert", _parse_ugf, "ugf"),
    # states modules (spec §14 v1, §14.14 v2): the text is decoded later with the netlist's
    # names (`states_tree`); both theorems `states` and `count` are signed off
    "states": ("scert", lambda s: s, "states"),
    "states2": ("scert", lambda s: s, "states"),
    # a gain module over a fit table (spec §18, `NetCheck.Dev.Fit.checkGCert fits`): each leaf is
    # proved from its DC part (`Fit.checkLeaf`) and its gain stage (`Fit.checkGainLeaf`), joined
    # with NetCheck/JoinFitStab.lean; `Final` from `NetSound.Fit.checkCoverGain_soundF`
    "gain_fit": ("gcert", vectors.parse_gain_text, "gain"),
    # a stability module over the reference record (spec §19, `checkStabCert level1t`): each leaf
    # from its DC leaf check and its `Y` stage (`stabLeafOk`), joined with JoinFitStab.lean;
    # `Final` from `NetSound.checkCoverStab_soundM` and `Net.stableAt2M_level1t`
    "stab2": ("scert", _parse_stab, "stab"),
    # modules of spec §16/§17 over the reference record (`checkCertX`, `checkCertXW`,
    # `checkGCertX` with `level1t`): leaves from `Dev.checkLeafX` (and the window check or the
    # gain stage), joined with NetCheck/JoinX.lean; `Final` from the cover-level soundness lemma
    "dcx": ("cert", vectors.parse_lean_text, "dc"),
    "dcxw": ("cert", vectors.parse_lean_text, "dc"),
    "gainx": ("gcert", vectors.parse_gain_text, "gain"),
}
# kinds joined with NetCheck/JoinFitStab.lean
FS_KINDS = ("gain_fit", "stab2")
# kinds joined with NetCheck/JoinX.lean
X_KINDS = ("dcx", "dcxw", "gainx")
STATES_KINDS = ("states", "states2")
DEV_KINDS = ("dcdev", "gaindev", "forceddev", "ugfdev")


def base_kind(kind):
    """The level1t kind a record kind follows (`gaindev` -> `gain`)."""
    return kind[:-3] if kind in DEV_KINDS else kind


def nc(kind, dev, fn):
    """`NetCheck.<fn>` for a level1t kind, `NetCheck.Dev.<fn> <record>` for a record kind."""
    return f"NetCheck.Dev.{fn} {dev[0]}" if kind in DEV_KINDS else f"NetCheck.{fn}"


# Module kinds `signoff` does not handle, each refused before any file is written: (theorem whose
# declaration identifies the kind, optional statement pattern, reason).
REFUSED = (
    ("dchecked", None,
     "a dead-state module (spec §15): `dchecked` and `achecked` are already proved by `decide "
     "+kernel` (no `native_decide`), so there is nothing to sign off; `two_states` rests on the "
     "DC module it imports, so sign off that module (kind dc) instead"),
    ("pchecked", None,
     "a phase-margin module (spec §13.11, `checkPMCert2`): no kernel sign-off path yet (sharded "
     "PM sign-off, spec §13.12, has lemmas in NetCheck/JoinPM.lean but no generator)"),
    ("checked", r"\s*:\s*NetCheck\.Dev\.checkCertXW?\s+"
     r"(?!NetCheck\.Dev\.level1t\s+NetCheck\.Dev\.shockleyDio\s)",
     "a DC module of spec §16/§17 (`checkCertX`/`checkCertXW`) over a record other than "
     "`level1t` with `shockleyDio`: `signoff` proves these modules over the reference record "
     "only (NetCheck/JoinX.lean, `level1tContract`)"),
    ("xchecked", None,
     "a crossover / phase-margin-in-degrees module (spec §13.13, `checkPMXCert`): no kernel "
     "sign-off path yet (as for a phase-margin module)"),
    ("cchecked", r"(_[0-9]+)?\b",
     "a confinement module (spec §14.16, `checkCCert`, `Net.Confined`, or sliced with one "
     "`cchecked_k` per slice, `Net.ConfinedSliced`): no kernel sign-off path yet (its node trees "
     "would need sharded join lemmas, as the states checks have)"),
    ("joined_0", None,
     "a sharded states v3 module (spec §14.15.8, `checkSShards3`): no kernel sign-off path yet "
     "(its shards would need v3 join lemmas, as the v2 states checks have)"),
    ("skchecked", None,
     "the Base file of a sharded states v3 module: sign-off is per module, and sharded states v3 "
     "modules have no kernel sign-off path yet"),
    ("stchecked", r"\s*:\s*NetCheck\.Dev\.checkStabCert\s+(?!NetCheck\.Dev\.level1t\s)",
     "a stability module over a device-model record other than level1t (spec §19): `signoff` "
     "proves stability modules over the reference record only"),
    ("bchecked", None,
     "a bandwidth module (spec §20, `checkBWCert`, `Net.MeetsBW2`): no kernel sign-off path yet "
     "(its leaves would need stability and bandwidth join lemmas)"),
    ("gchecked", r"\s*:\s*NetCheck\.Dev\.checkGCertX\s+(?!NetCheck\.Dev\.level1t\s)",
     "a gain module with per-device offsets (spec §16.9, `checkGCertX`) over a record other "
     "than `level1t`: `signoff` proves these modules over the reference record only "
     "(NetCheck/JoinX.lean, `level1tContract`)"),
    ("(?:gain|dc)", r"\s*:(?s:.*?)NetSound\.FitPVT\.checkCover\w*_soundC\b",
     "a sharded module over a process-box fit table (spec §18.8, final file of Base + parts): "
     "no kernel sign-off path yet (per-leaf files over the coordinate fit and the "
     "NetCheck/JoinFitPVT.lean tree lemmas)"),
    ("g?checked", r"\s*:\s*NetCheck\.Dev\.FitPVT\.",
     "a module over a process-box fit table (spec §18.8, `NetCheck.Dev.FitPVT`): no kernel "
     "sign-off path yet (it would need per-leaf files over the coordinate fit and the "
     "NetCheck/JoinFitPVT.lean tree lemmas)"),
    ("uchecked", r"\s*:\s*NetCheck\.checkUCert2\b",
     "an S2 UGF module (`checkUCert2`, `MeetsUGF2`): `signoff` proves S1 UGF modules only "
     "(`checkULeaf`, `checkCoverUgf_sound`); an S2 path would need `checkULeaf2` and the "
     "`utree2` lemmas of NetCheck/JoinPM.lean"),
)


def read_module(path):
    """(name, kind, defs text, plain tree) of a generated module."""
    p = pathlib.Path(path)
    name = p.stem
    src = p.read_text()
    for thm, pat, why in REFUSED:
        if re.search(rf"^theorem {thm}" + (pat or r"\b"), src, re.M):
            raise SignoffError(f"{path}: {why}")
    xk = None
    if re.search(r"^theorem checked\s*:\s*NetCheck\.Dev\.checkCertXW\s", src, re.M):
        xk = "dcxw"
    elif re.search(r"^theorem checked\s*:\s*NetCheck\.Dev\.checkCertX\s", src, re.M):
        xk = "dcx"
    elif re.search(r"^theorem gchecked\s*:\s*NetCheck\.Dev\.checkGCertX\s", src, re.M):
        xk = "gainx"
    m = None if xk else re.search(r"^theorem ([a-z])checked\s*:\s*NetCheck\.Dev\.(\w+)\s", src,
                                  re.M)
    if m and m.group(2) not in ("checkCert", "checkGCert", "checkFCert", "checkUCert"):
        raise SignoffError(
            f"{path}: a module over a device-model record checked by `NetCheck.Dev.{m.group(2)}`: "
            "`signoff` proves DC, gain, forced and UGF (stage S1) modules over a record only "
            "(NetCheck/JoinDev.lean)")
    m = None if xk else re.search(r"^theorem ([gfu])checked\s*:\s*NetCheck\.Dev\.check[GFU]Cert\s",
                                  src, re.M)
    if xk:
        kind = xk
    elif re.search(r"^theorem gchecked\s*:\s*NetCheck\.Dev\.Fit\.checkGCert\s", src, re.M):
        kind = "gain_fit"
    elif re.search(r"^theorem stchecked\s*:\s*NetCheck\.Dev\.checkStabCert\s+"
                   r"NetCheck\.Dev\.level1t\s", src, re.M):
        kind = "stab2"
    elif m:
        kind = {"g": "gaindev", "f": "forceddev", "u": "ugfdev"}[m.group(1)]
    elif re.search(r"^theorem schecked ", src, re.M):
        kind = ("states2" if re.search(r"^theorem schecked\s*:\s*NetCheck\.checkSCert2\b", src,
                                       re.M) else "states")
    elif re.search(r"^theorem fchecked ", src, re.M):
        kind = "forced"
    elif re.search(r"^theorem uchecked ", src, re.M):
        kind = "ugf"
    elif re.search(r"^theorem gchecked ", src, re.M):
        kind = "gain"
    elif re.search(r"^theorem checked\s*:\s*NetCheck\.Dev\.checkCert\b", src, re.M):
        kind = "dcdev"
    elif re.search(r"^theorem checked ", src, re.M):
        kind = "dc"
    else:
        raise SignoffError(f"{path}: no `checked`, `gchecked`, `fchecked`, `uchecked` or "
                           "`schecked` theorem")
    cdef, parse, thm = KINDS[kind]
    ns = src.find(f"namespace {name}\n")
    m = re.search(rf'^def {cdef} : String := "([^"]*)"', src, re.M | re.S)
    if ns < 0 or m is None:
        raise SignoffError(f"{path}: namespace {name} or def {cdef} not found")
    defs = src[ns + len(f"namespace {name}\n"):m.start()]
    # drop the certificate's docstring (it documents the text, not kept here)
    i = defs.rfind("/--")
    if i >= 0 and defs[i:].rstrip().endswith("-/") and "\ndef " not in defs[i:]:
        defs = defs[:i]
    if not re.search(rf"^theorem {thm}\b", src, re.M):
        raise SignoffError(f"{path}: no theorem {thm}")
    bad = sorted({w for w in BANNED if re.search(rf"(?<![\w.]){re.escape(w)}(?![\w.])", defs)})
    if bad or re.search(r"^\s*#", defs, re.M):
        raise SignoffError(f"{path}: the definitions contain "
                           + (", ".join(f"`{w}`" for w in bad) if bad else "a `#` command")
                           + "; refusing to copy them into the sign-off files")
    tree = parse(m.group(1))
    if tree is None:
        raise SignoffError(f"{path}: the certificate text does not parse")
    return name, kind, defs.strip() + "\n", tree


def dev_info(path):
    """(record, record module, contract) of a module over a record: the record from its
    `*checked` theorem, the contract from its main theorem's proof, the record's checker module
    from the `NetCheck/Dev/*.lean` file that defines it."""
    src = pathlib.Path(path).read_text()
    m = re.search(r"^theorem [gfu]?checked\s*:\s*NetCheck\.Dev\.check[GFU]?Cert\s+"
                  r"(NetCheck\.Dev\.[\w']+)\s", src, re.M)
    c = re.search(r"NetSound\.check[GFU]?Cert_soundM(?:_nonvacuous)?\s+(NetSound\.[\w']+)\s", src)
    if m is None or c is None:
        raise SignoffError(f"{path}: the record (`*checked`) or the contract (main theorem) not "
                           "found")
    short = m.group(1).split(".")[-1]
    mods = [f for f in sorted((ROOT / "NetCheck" / "Dev").glob("*.lean"))
            if re.search(rf"^def {re.escape(short)}\s*:\s*DevCheck\b", f.read_text(), re.M)]
    if len(mods) != 1:
        raise SignoffError(f"{path}: the record {m.group(1)} is defined in {len(mods)} files of "
                           "NetCheck/Dev (expected one)")
    return m.group(1), "NetCheck.Dev." + mods[0].stem, c.group(1)


def nodes_of(tree):
    """Pre-order (path, node, depth): path 'r', children path+'0' (lower) and path+'1'."""
    out = []

    def walk(t, path, depth):
        out.append((path, t, depth))
        if t[0] == "split":
            walk(t[3], path + "0", depth + 1)
            walk(t[4], path + "1", depth + 1)
    walk(tree, "r", 0)
    return out


# ------------------------------------------------------------------ writing the files

def _rows(M):
    return "[" + ", ".join(vectors.llist(r) for r in M) + "]"


def leaf_literal(t):
    c0, S, C, w, regions = t[1:6]
    regs = "[" + ", ".join("." + vectors.REGION_NAME[x] for x in regions) + "]"
    return f"⟨{vectors.llist(c0)}, {_rows(S)}, {_rows(C)}, {vectors.llist(w)}, {regs}⟩"


def gain_literal(t):
    Cg, xg, wg = t[6:9]
    return f"⟨{_rows(Cg)}, {vectors.llist(xg)}, {vectors.llist(wg)}⟩"


def y_literal(y):
    return f"⟨{vectors.llist(y.X)}, {vectors.llist(y.LX)}, {vectors.llist(y.LQ)}⟩"


def fs_leaf_facts(kind, i, path):
    """A leaf of a JoinFitStab kind: its literals and two `decide +kernel` facts (the DC part,
    then the gain or `Y` stage), joined into `leafOk<i>`."""
    if kind == "gain_fit":
        return (f"theorem dOk{i} : NetCheck.Dev.Fit.checkLeaf fits netlist bx_{path} leaf{i} spec "
                "= true := by\n  decide +kernel\n\n"
                f"theorem sOk{i} : NetCheck.Dev.Fit.checkGainLeaf fits netlist gainSpec bx_{path} "
                f"leaf{i} gd{i} = true := by\n  decide +kernel\n\n"
                f"theorem leafOk{i} : NetCheck.Dev.Fit.checkGLeaf fits netlist bx_{path} leaf{i} "
                f"spec gainSpec gd{i} = true :=\n  NetCheck.JoinFitStab.fgleaf_of_parts dOk{i} "
                f"sOk{i}\n\n")
    return (f"theorem dOk{i} : NetCheck.Dev.checkLeaf NetCheck.Dev.level1t netlist bx_{path} "
            f"leaf{i} spec = true := by\n  decide +kernel\n\n"
            f"theorem sOk{i} : NetCheck.Dev.stabLeafOk NetCheck.Dev.level1t netlist bx_{path} "
            f"leaf{i} stabSpec.sigma y{i} = true := by\n  decide +kernel\n\n"
            f"theorem leafOk{i} : NetCheck.Dev.checkStabLeaf NetCheck.Dev.level1t netlist "
            f"bx_{path} leaf{i} spec stabSpec.sigma y{i} = true :=\n"
            f"  NetCheck.JoinFitStab.stabLeaf_of_parts dOk{i} sOk{i}\n\n")


def x_leaf_facts(kind, i, path):
    """A leaf of a JoinX kind: one `decide +kernel` fact (`dcx`) or two (the DC leaf check, then
    the window check or the gain stage), joined into `leafOk<i>`."""
    d = (f"NetCheck.Dev.checkLeafX NetCheck.Dev.level1t netlist bx_{path} leaf{i} spec")
    if kind == "dcx":
        return f"theorem leafOk{i} : {d} = true := by\n  decide +kernel\n\n"
    out = f"theorem dOk{i} : {d} = true := by\n  decide +kernel\n\n"
    if kind == "dcxw":
        return (out + f"theorem sOk{i} : NetCheck.Dev.diffsOk netlist bx_{path} leaf{i} wins = true "
                ":= by\n  decide +kernel\n\n"
                f"theorem leafOk{i} : NetCheck.Dev.checkLeafXW NetCheck.Dev.level1t netlist "
                f"bx_{path} leaf{i} spec wins = true :=\n"
                f"  NetCheck.JoinX.xwleaf_of_parts dOk{i} sOk{i}\n\n")
    return (out + f"theorem sOk{i} : NetCheck.Dev.checkGainLeafX NetCheck.Dev.level1t netlist "
            f"gainSpec bx_{path} leaf{i} gd{i} = true := by\n  decide +kernel\n\n"
            f"theorem leafOk{i} : NetCheck.Dev.checkGLeafX NetCheck.Dev.level1t netlist bx_{path} "
            f"leaf{i} spec gainSpec gd{i} = true :=\n"
            f"  NetCheck.JoinX.gxleaf_of_parts dOk{i} sOk{i}\n\n")


def leaf_check(kind, i, path, dev=None):
    b = base_kind(kind)
    if b == "dc":
        return f"{nc(kind, dev, 'checkLeaf')} netlist bx_{path} leaf{i} spec"
    if b == "gain":
        return f"{nc(kind, dev, 'checkGLeaf')} netlist bx_{path} leaf{i} spec gainSpec gd{i}"
    if b == "ugf":
        return (f"{nc(kind, dev, 'checkULeaf')} netlist bx_{path} leaf{i} spec gainSpec ugfSpec "
                f"gd{i} ws{i}")
    return (f"{nc(kind, dev, 'checkForcedLeaf')} netlist spec gainSpec solveSpec bx_{path} "
            f"leaf{i} gd{i}")


def base_file(name, kind, defs, nodes, dev=None):
    root = ("NetCheck.forcedRoot ranges solveSpec" if base_kind(kind) == "forced"
            else "NetCheck.rootBox ranges")
    byp = {p: t for p, t, _ in nodes}
    out = [f"/- Kernel sign-off of AnalogLeanCerts/{name}.lean: definitions copied verbatim, and "
           "the box of every tree node. Generated by `gen.net.cli signoff`. -/\n",
           "import NetCheck\n" + ("import NetCheck.Dev.DC\nimport NetCheck.Dev.Forced\n"
                                   f"import NetCheck.Dev.Freq\nimport {dev[1]}\n" if dev else "")
           + ("import NetCheck.Dev.FitGain\n" if kind == "gain_fit" else "")
           + ("import NetCheck.Dev.Stab\nimport NetCheck.Dev.Level1T\n" if kind == "stab2"
              else "")
           + ("import NetCheck.Dev.DiffX\nimport NetCheck.Dev.GainX\nimport NetCheck.Dev.Level1T\n"
              if kind in X_KINDS else "")
           + "\nnamespace Signoff\n\n", defs, "\n"]
    for path, t, _ in nodes:
        if path == "r":
            out.append(f"def bx_r : NetCheck.Box := {root}\n")
        else:
            par = byp[path[:-1]]
            fn = "lowerBox" if path[-1] == "0" else "upperBox"
            out.append(f"def bx_{path} : NetCheck.Box := NetCheck.{fn} bx_{path[:-1]} "
                       f"{par[1]} {vectors.lint(par[2])}\n")
    out.append("\nend Signoff\n")
    return "".join(out)


def shard_file(kind, items, dev=None):
    """items: (leaf index, path, leaf node)."""
    out = ["import Signoff.Base\n" + ("import NetCheck.JoinFitStab\n" if kind in FS_KINDS else "")
           + ("import NetCheck.JoinX\n" if kind in X_KINDS else "")
           + "\nnamespace Signoff\n\n"]
    for i, path, t in items:
        out.append(f"def leaf{i} : NetCheck.LeafData := {leaf_literal(t)}\n\n")
        if kind in X_KINDS:
            if kind == "gainx":
                out.append(f"def gd{i} : NetCheck.GainData := {gain_literal(t)}\n\n")
            out.append(x_leaf_facts(kind, i, path))
            continue
        if kind == "stab2":
            out.append(f"def y{i} : NetCheck.YData := {y_literal(t[-1])}\n\n"
                       + fs_leaf_facts(kind, i, path))
            continue
        if kind == "gain_fit":
            out.append(f"def gd{i} : NetCheck.GainData := {gain_literal(t)}\n\n"
                       + fs_leaf_facts(kind, i, path))
            continue
        if kind not in ("dc", "dcdev"):
            out.append(f"def gd{i} : NetCheck.GainData := {gain_literal(t)}\n\n")
        out.append(f"theorem leafOk{i} : {leaf_check(kind, i, path, dev)} = true := by\n"
                   f"  decide +kernel\n\n")
    out.append("end Signoff\n")
    return "".join(out)


def fs_join_file(kind, nodes, leaf_index, n_shards, n):
    """`Join` of a JoinFitStab kind (`gain_fit`, `stab2`; `n` free nodes): the tree, one theorem
    per node, the cover's own conjuncts by `decide +kernel`, and `covered`."""
    fit = kind == "gain_fit"
    tty = "NetCheck.GTree" if fit else "NetCheck.YTree"
    pre = "fgtree" if fit else "ytree"
    if fit:
        chk = lambda k, p: f"NetCheck.Dev.Fit.checkGTree fits netlist spec gainSpec {k} tr_{p} bx_{p}"
    else:
        chk = lambda k, p: (f"NetCheck.Dev.checkYTree NetCheck.Dev.level1t netlist spec "
                            f"stabSpec.sigma {k} tr_{p} bx_{p}")
    out = ["".join(f"import Signoff.Shard{k}\n" for k in range(n_shards)),
           "import NetCheck.JoinFitStab\n\nnamespace Signoff\n\n"]
    for path, t, _ in reversed(nodes):
        if t[0] == "split":
            out.append(f"def tr_{path} : {tty} := .split {t[1]} {vectors.lint(t[2])} "
                       f"tr_{path}0 tr_{path}1\n")
        else:
            i = leaf_index[path]
            out.append(f"def tr_{path} : {tty} := .leaf leaf{i} " + (f"gd{i}" if fit else f"y{i}")
                       + "\n")
    out.append("\n")
    for path, t, depth in reversed(nodes):
        k = MAX_SPLITS - depth
        if t[0] == "split":
            out.append(f"theorem ok_{path} : {chk(k, path)} = true :=\n"
                       f"  NetCheck.JoinFitStab.{pre}_split (k := {k - 1})\n"
                       f"    (by decide +kernel : NetCheck.splitOk bx_{path} {t[1]} "
                       f"{vectors.lint(t[2])} = true)\n"
                       f"    ok_{path}0 ok_{path}1\n\n")
        else:
            out.append(f"theorem ok_{path} : {chk(k, path)} = true :=\n"
                       f"  NetCheck.JoinFitStab.{pre}_leaf leafOk{leaf_index[path]}\n\n")
    dk = lambda nm, prop: f"theorem {nm} : {prop} = true := by decide +kernel\n\n"
    out += [dk("hSg", "NetCheck.specSignsOk netlist spec"), dk("hP", "netlist.plainVals"),
            dk("hR", "NetCheck.rangesOk ranges")]
    if fit:
        out += [dk("hT", 'netlist.tagsOk (.named "fit")'),
                dk("hF", "NetCheck.Dev.Fit.fitsOk fits"),
                dk("hW", "netlist.mosList.all (fun M => (NetCheck.Dev.Fit.win fits M.name).isSome)"),
                dk("hL", f"decide (spec.rads.length = {n})"),
                dk("hGm", "decide (0 < gainSpec.min.num)"),
                "theorem covered :\n"
                "    NetCheck.Dev.Fit.checkCoverGain fits netlist ranges spec gainSpec tr_r = true :=\n"
                "  NetCheck.JoinFitStab.coverFitGain hSg hP hT hR hF hW hL hGm ok_r\n\n"]
    else:
        out += [dk("hL", "NetCheck.Dev.layoutOk NetCheck.Dev.level1t netlist"),
                dk("hn", f"decide (0 < {n})"), dk("hs", "decide (0 ≤ stabSpec.sigma)"),
                dk("hcn", "decide (0 ≤ netlist.coxN)"), dk("hcp", "decide (0 ≤ netlist.coxP)"),
                "theorem covered :\n"
                "    NetCheck.Dev.checkCoverStab NetCheck.Dev.level1t netlist ranges spec "
                "stabSpec.sigma tr_r = true :=\n"
                "  NetCheck.JoinFitStab.coverStab hSg hP hL hR hn hs hcn hcp ok_r\n\n"]
    out.append("end Signoff\n")
    return "".join(out)


def x_join_file(kind, nodes, leaf_index, n_shards):
    """`Join` of a JoinX kind (`dcx`, `dcxw`, `gainx`): the tree, one theorem per node, the
    cover's own conjuncts by `decide +kernel`, and `covered`."""
    gain = kind == "gainx"
    tty = "NetCheck.GTree" if gain else "NetCheck.Tree"
    pre = {"dcx": "xtree", "dcxw": "xwtree", "gainx": "gxtree"}[kind]
    C = "NetCheck.Dev.level1t"
    chk = {"dcx": lambda k, p: f"NetCheck.Dev.checkTreeX {C} netlist spec {k} tr_{p} bx_{p}",
           "dcxw": lambda k, p: (f"NetCheck.Dev.checkTreeXW {C} netlist spec wins {k} tr_{p} "
                                 f"bx_{p}"),
           "gainx": lambda k, p: (f"NetCheck.Dev.checkGTreeX {C} netlist spec gainSpec {k} "
                                  f"tr_{p} bx_{p}")}[kind]
    out = ["".join(f"import Signoff.Shard{k}\n" for k in range(n_shards)),
           "import NetCheck.JoinX\n\nnamespace Signoff\n\n"]
    for path, t, _ in reversed(nodes):
        if t[0] == "split":
            out.append(f"def tr_{path} : {tty} := .split {t[1]} {vectors.lint(t[2])} "
                       f"tr_{path}0 tr_{path}1\n")
        else:
            i = leaf_index[path]
            out.append(f"def tr_{path} : {tty} := .leaf leaf{i}" + (f" gd{i}" if gain else "")
                       + "\n")
    out.append("\n")
    for path, t, depth in reversed(nodes):
        k = MAX_SPLITS - depth
        if t[0] == "split":
            out.append(f"theorem ok_{path} : {chk(k, path)} = true :=\n"
                       f"  NetCheck.JoinX.{pre}_split (k := {k - 1})\n"
                       f"    (by decide +kernel : NetCheck.splitOk bx_{path} {t[1]} "
                       f"{vectors.lint(t[2])} = true)\n"
                       f"    ok_{path}0 ok_{path}1\n\n")
        else:
            out.append(f"theorem ok_{path} : {chk(k, path)} = true :=\n"
                       f"  NetCheck.JoinX.{pre}_leaf leafOk{leaf_index[path]}\n\n")
    dk = lambda nm, prop: f"theorem {nm} : {prop} = true := by decide +kernel\n\n"
    out += [dk("hSg", "NetCheck.specSignsOk netlist spec"), dk("hV", "NetCheck.vtOffOk netlist"),
            dk("hB", "NetCheck.betaOffOk netlist ranges"),
            dk("hL", f"NetCheck.Dev.layoutOk {C} netlist"), dk("hR", "NetCheck.rangesOk ranges")]
    if gain:
        out += [dk("hGm", "decide (0 < gainSpec.min.num)"), dk("hX", "netlist.resx.isEmpty"),
                dk("hD", "netlist.diodes.isEmpty"),
                dk("hM", f"NetCheck.Dev.gainModelOk {C} netlist gainSpec"),
                dk("hO", "NetCheck.Dev.gainOffOk netlist gainSpec"),
                "theorem covered :\n"
                f"    NetCheck.Dev.checkCoverGainX {C} netlist ranges spec gainSpec tr_r = true :=\n"
                "  NetCheck.JoinX.coverGainX hSg hGm hX hD hV hB hL hM hO hR ok_r\n\n"]
    else:
        out.append(dk("hD", "netlist.diodes.all (fun d => NetCheck.Dev.shockleyDio.valsOk d.vals)"))
        if kind == "dcx":
            out.append("theorem covered :\n"
                       f"    NetCheck.Dev.checkCoverX {C} NetCheck.Dev.shockleyDio netlist ranges "
                       "spec tr_r = true :=\n"
                       "  NetCheck.JoinX.coverX hSg hV hB hD hL hR ok_r\n\n")
        else:
            out += [dk("hW", "(!wins.isEmpty)"), dk("hWo", "wins.all NetCheck.diffWinOk"),
                    "theorem covered :\n"
                    f"    NetCheck.Dev.checkCoverXW {C} NetCheck.Dev.shockleyDio netlist ranges "
                    "spec wins tr_r = true :=\n"
                    "  NetCheck.JoinX.coverXW hW hWo hSg hV hB hD hL hR ok_r\n\n"]
    out.append("end Signoff\n")
    return "".join(out)


def join_file(kind, nodes, leaf_index, n_shards, dev=None):
    b = base_kind(kind)
    tty = {"dc": "NetCheck.Tree", "ugf": "NetCheck.UTree"}.get(b, "NetCheck.GTree")
    pre = {"dc": "tree", "gain": "gtree", "forced": "ftree", "ugf": "utree"}[b]
    ns = "JoinDev" if kind in DEV_KINDS else "Join"
    if b == "dc":
        chk = lambda k, p: f"{nc(kind, dev, 'checkTree')} netlist spec {k} tr_{p} bx_{p}"
    elif b == "gain":
        chk = lambda k, p: f"{nc(kind, dev, 'checkGTree')} netlist spec gainSpec {k} tr_{p} bx_{p}"
    elif b == "ugf":
        chk = lambda k, p: (f"{nc(kind, dev, 'checkUTree')} netlist spec gainSpec ugfSpec {k} "
                            f"tr_{p} bx_{p}")
    else:
        chk = lambda k, p: (f"{nc(kind, dev, 'checkFTree')} netlist spec gainSpec solveSpec {k} "
                            f"tr_{p} bx_{p}")
    out = ["".join(f"import Signoff.Shard{k}\n" for k in range(n_shards)),
           f"import NetCheck.{ns}\n\nnamespace Signoff\n\n"]
    for path, t, _ in reversed(nodes):
        if t[0] == "split":
            out.append(f"def tr_{path} : {tty} := .split {t[1]} {vectors.lint(t[2])} "
                       f"tr_{path}0 tr_{path}1\n")
        else:
            i = leaf_index[path]
            out.append(f"def tr_{path} : {tty} := .leaf leaf{i}"
                       + ("" if b == "dc" else f" gd{i}")
                       + (f" ws{i}" if b == "ugf" else "") + "\n")
    out.append("\n")
    for path, t, depth in reversed(nodes):
        k = MAX_SPLITS - depth
        if t[0] == "split":
            out.append(f"theorem ok_{path} : {chk(k, path)} = true :=\n"
                       f"  NetCheck.{ns}.{pre}_split (k := {k - 1})\n"
                       f"    (by decide +kernel : NetCheck.splitOk bx_{path} {t[1]} "
                       f"{vectors.lint(t[2])} = true)\n"
                       f"    ok_{path}0 ok_{path}1\n\n")
        else:
            out.append(f"theorem ok_{path} : {chk(k, path)} = true :=\n"
                       f"  NetCheck.{ns}.{pre}_leaf leafOk{leaf_index[path]}\n\n")
    out.append("theorem hR : NetCheck.rangesOk ranges = true := by decide +kernel\n\n")
    # every cover check requires a plain netlist (spec §16.6)
    out.append("theorem hP : netlist.plainVals = true := by decide +kernel\n\n")
    # the spec-sign precondition of every theorem-stating cover (spec §7), and the gain min
    out.append("theorem hSg : NetCheck.specSignsOk netlist spec = true := by decide +kernel\n\n")
    if kind not in ("dc", "dcdev"):
        out.append("theorem hGm : decide (0 < gainSpec.min.num) = true := by decide +kernel\n\n")
    if kind == "dc":
        out.append("theorem covered : NetCheck.checkCover netlist ranges spec tr_r = true :=\n"
                   "  NetCheck.Join.cover hSg hP hR ok_r\n\n")
    elif kind == "dcdev":
        out.append(f"theorem hL : NetCheck.Dev.layoutOk {dev[0]} netlist = true := by "
                   "decide +kernel\n\n"
                   f"theorem covered :\n    NetCheck.Dev.checkCover {dev[0]} netlist ranges spec tr_r"
                   " = true :=\n  NetCheck.JoinDev.cover hSg hP hL hR ok_r\n\n")
    elif kind in DEV_KINDS:
        hl = (f"theorem hL : NetCheck.Dev.layoutOk {dev[0]} netlist = true := by "
              "decide +kernel\n\n")
        hm = (f"theorem hM : NetCheck.Dev.gainModelOk {dev[0]} netlist gainSpec = true := by "
              "decide +kernel\n\n")
        if b == "gain":
            out.append(hl + hm + "theorem covered :\n"
                       f"    NetCheck.Dev.checkCoverGain {dev[0]} netlist ranges spec gainSpec tr_r"
                       " = true :=\n  NetCheck.JoinDev.coverGain hSg hGm hP hL hM hR ok_r\n\n")
        elif b == "ugf":
            out.append(hl + hm + "theorem hS : NetCheck.ugfStructureOk netlist gainSpec ugfSpec = "
                       "true := by\n  decide +kernel\n\n"
                       "theorem covered :\n"
                       f"    NetCheck.Dev.checkCoverUgf {dev[0]} netlist ranges spec gainSpec "
                       "ugfSpec tr_r = true :=\n"
                       "  NetCheck.JoinDev.coverUgf hSg hGm hP hL hM hS hR ok_r\n\n")
        else:
            out.append(hl + f"theorem hF : NetCheck.Dev.modelFree {dev[0]} netlist solveSpec.free"
                       " = true := by\n  decide +kernel\n\n"
                       f"theorem hF' : NetCheck.Dev.modelFree {dev[0]} netlist solveSpec.ref"
                       " = true := by\n  decide +kernel\n\n"
                       "theorem hS : NetCheck.forcedSpecOk netlist gainSpec solveSpec = true := by\n"
                       "  decide +kernel\n\n"
                       "theorem covered :\n"
                       f"    NetCheck.Dev.checkCoverForced {dev[0]} netlist ranges spec gainSpec "
                       "solveSpec tr_r = true :=\n"
                       "  NetCheck.JoinDev.coverForced hSg hGm hP hL hF hF' hR hS ok_r\n\n")
    elif kind == "gain":
        out.append("theorem covered :\n"
                   "    NetCheck.checkCoverGain netlist ranges spec gainSpec tr_r = true :=\n"
                   "  NetCheck.Join.coverGain hSg hGm hP hR ok_r\n\n")
    elif kind == "ugf":
        out.append("theorem hS : NetCheck.ugfStructureOk netlist gainSpec ugfSpec = true := by\n"
                   "  decide +kernel\n\n"
                   "theorem covered :\n"
                   "    NetCheck.checkCoverUgf netlist ranges spec gainSpec ugfSpec tr_r = true :=\n"
                   "  NetCheck.Join.coverUgf hSg hGm hP hS hR ok_r\n\n")
    else:
        out.append("theorem hS : NetCheck.forcedSpecOk netlist gainSpec solveSpec = true := by\n"
                   "  decide +kernel\n\n"
                   "theorem covered :\n"
                   "    NetCheck.checkCoverForced netlist ranges spec gainSpec solveSpec tr_r = true"
                   " :=\n  NetCheck.Join.coverForced hSg hGm hP hR hS ok_r\n\n")
    out.append("end Signoff\n")
    return "".join(out)


def final_file(name, kind, dev=None, loopdev=None):
    """`dev`: (record, record module, contract) of a record kind; `loopdev`: the loop gain's
    device name as written in the module (a Lean string body, escapes kept), for a UGF module."""
    thm = KINDS[kind][2]
    if kind == "gain_fit":
        proof = ("NetSound.Fit.checkCoverGain_soundF fits netlist ranges spec gainSpec tr_r "
                 "covered")
    elif kind == "stab2":
        proof = ("by\n"
                 "  obtain ⟨hne, hall⟩ := NetSound.checkCoverStab_soundM NetSound.level1tContract\n"
                 "    NetSound.level1tContractC netlist ranges spec stabSpec.sigma tr_r covered\n"
                 "  refine ⟨hne, fun p hp => ?_⟩\n"
                 "  obtain ⟨v, h1, h2, h3, h4⟩ := hall p hp\n"
                 "  exact ⟨v, h1, h2, h3, (Net.stableAt2M_level1t netlist p v stabSpec.sigma).1 h4⟩")
    elif kind in X_KINDS:
        fn = {"dcx": "checkCoverX_soundM", "dcxw": "checkCoverXW_soundM",
              "gainx": "checkCoverGainX_soundM"}[kind]
        args = {"dcx": "spec", "dcxw": "spec wins", "gainx": "spec gainSpec"}[kind]
        proof = ("⟨Net.exists_in_of_rangesOk hR,\n"
                 f"    NetSound.{fn} NetSound.level1tContract netlist ranges {args} tr_r "
                 "covered⟩")
    elif kind == "dc":
        proof = ("⟨NetSound.checkCover_nonempty covered,\n"
                 "    NetSound.checkCover_sound netlist ranges spec tr_r covered⟩")
    elif kind == "dcdev":
        # `dev` = (record, record module, contract)
        proof = ("⟨Net.exists_in_of_rangesOk hR,\n"
                 f"    NetSound.checkCover_soundM {dev[2]} netlist ranges spec tr_r covered⟩")
    elif kind == "gaindev":
        proof = ("⟨Net.exists_in_of_rangesOk hR,\n"
                 f"    NetSound.checkCoverGain_soundM {dev[2]} netlist ranges spec gainSpec tr_r "
                 "covered⟩")
    elif kind == "forceddev":
        proof = (f"NetSound.checkCoverForced_soundM {dev[2]} netlist ranges spec gainSpec "
                 "solveSpec tr_r covered")
    elif kind == "ugfdev":
        proof = (f'NetSound.checkCoverUgf_soundM {dev[2]} netlist ranges spec gainSpec ugfSpec '
                 f'"{loopdev}" rfl tr_r covered')
    elif kind == "gain":
        proof = ("⟨NetSound.checkCoverGain_nonempty covered,\n"
                 "    NetSound.checkCoverGain_sound netlist ranges spec gainSpec tr_r covered⟩")
    elif kind == "ugf":
        # `dev` is the device name as written in the module (a Lean string body, escapes kept)
        proof = (f'NetSound.checkCoverUgf_sound netlist ranges spec gainSpec ugfSpec "{loopdev}"'
                 " rfl tr_r covered")
    else:
        proof = ("NetSound.checkCoverForced_sound netlist ranges spec gainSpec solveSpec tr_r "
                 "covered")
    imp = ("import AnalogLean.Net.Dev.DiffXSound\nimport AnalogLean.Net.Dev.GainXSound\n"
           if kind in X_KINDS else "")
    return (f"import AnalogLean.Net.Sound\n{imp}import AnalogLeanCerts.{name}\nimport Signoff.Join\n\n"
            "namespace Signoff\n\n"
            f"/-- The statement of `{name}.{thm}`, proved with the kernel as the only evaluator. -/\n"
            f"theorem {thm} : type_of% {name}.{thm} :=\n  {proof}\n\n"
            f"end Signoff\n\n#print axioms Signoff.{thm}\n")



# ------------------------------------------------------------------ staged leaves (--staged)

def module_inputs(path):
    """(net, rg) of a generated module, from the deck and ranges paths in its header, read by
    the project's own deck reader (as the conformance vectors do; no silk front end: the values
    only seed literals that the kernel re-derives)."""
    from . import header_path, netlist, ranges
    src = pathlib.Path(path).read_text()
    m1 = re.search(r"^netlist: (\S+) sha256", src, re.M)
    m2 = re.search(r"^ranges: (\S+) sha256", src, re.M)
    if not (m1 and m2):
        raise SignoffError(f"{path}: no netlist/ranges lines in the header")
    rg = ranges.load(str(ROOT / header_path.decode(m2.group(1))))
    return netlist.load(str(ROOT / header_path.decode(m1.group(1))), models=rg.models), rg


def stage_literals(net, rg, kind, tree):
    """path -> {'B2', 'rho2'[, 'Bg2', 'Rg3']}: the small intermediate values of every leaf from
    the Python reference (bit-exact with NetCheck; each is re-derived by its own kernel fact).
    For a forced module `check.leaf_stages` gives B2 on J_s and the forced ρ2."""
    from . import check, gain as _gain
    mos = [e.name for e in net.mos]
    out = {}

    def walk(t, box, path):
        if t[0] == "split":
            _, dim, cut, lo, hi = t
            b1 = list(box); b1[dim] = (box[dim][0], cut)
            b2 = list(box); b2[dim] = (cut, box[dim][1])
            walk(lo, b1, path + "0")
            walk(hi, b2, path + "1")
            return
        c0, S, C, w, regions = t[1:6]
        gd = _gain.GainData(C=t[6], x=t[7], w=t[8]) if kind != "dc" else None
        leaf = check.Leaf(box=box, c0=c0, S=S, C=C, w=w,
                          regions={nm: vectors.REGION_NAME[x] for nm, x in zip(mos, regions)},
                          gain=gd)
        st = check.leaf_stages(net, rg, leaf, verdict=False)
        if "structure" in st:
            raise SignoffError(f"leaf {path}: structure: {st['structure']}")
        v = {"B2": st["B2"], "rho2": st["rho2"]}
        if kind != "dc":
            gs = _gain.gain_stages(net, rg, leaf, verdict=False)
            if "structure" in gs:
                raise SignoffError(f"leaf {path}: gain structure: {gs['structure']}")
            v["Bg2"], v["Rg3"] = gs["Bg2"], gs["Rg3"]
        out[path] = v
    walk(tree, check.root_box(net, rg), "r")
    return out


def stage_facts(kind, n, i, path):
    """[(stage, statement)] of leaf i: every statement is proved by `decide +kernel` in its own
    file; `assemble` joins them with the `NetCheck.Join.*_of_parts` lemmas."""
    bx, L, g = f"bx_{path}", f"leaf{i}", f"gd{i}"
    b2, rho, bg, rg = f"b2_{i}", f"rho_{i}", f"bg_{i}", f"rg_{i}"
    lt = "(NetCheck.tubeLt netlist)"
    if kind == "forced":
        T = f"(NetCheck.fTube netlist solveSpec {bx} {L})"
        return [
            ("S1", f"NetCheck.forcedStructureOk netlist spec gainSpec solveSpec {bx} {L} {g} = true"
                   f" ∧\n    NetCheck.guardsOk {L} {T} = true ∧ NetCheck.specsOk netlist spec {T} = true ∧"
                   f"\n    NetCheck.offsetOk solveSpec (NetCheck.offsetForm netlist solveSpec {bx} {L}) = true ∧"
                   f"\n    NetCheck.claimOk spec {T}.X {L}.w = true"),
            ("S2", f"NetCheck.fB netlist solveSpec {bx} {L} = {b2}"),
            ("S3", f"NetCheck.fRho netlist solveSpec {bx} {L} = {rho}"),
            ("S4", f"NetCheck.gainBg {n} {lt} {g} {T}.jac = {bg} ∧\n    NetCheck.gainRg {n} {lt} {g} "
                   f"{T}.jac (NetCheck.fR netlist solveSpec {bx} {L}) = {rg}"),
            ("S5", f"NetCheck.contractionOk {n} {b2} {L}.w = true ∧ NetCheck.selfMapOk {n} {b2} {rho} "
                   f"{L}.w = true ∧\n    NetCheck.gainRowsOk {n} {bg} {rg} {g}.w = true ∧\n    "
                   f"NetCheck.gainMinOk gainSpec (NetCheck.gainBound (NetCheck.gainSg gainSpec) {g}.x "
                   f"{g}.w solveSpec.node.val) = true"),
        ]
    T = f"(NetCheck.circuitForms netlist {bx} {L})"
    facts = [
        ("S1", f"NetCheck.structureOk netlist {bx} {L} spec = true ∧ NetCheck.guardsOk {L} {T} = true"
               f" ∧\n    NetCheck.specsOk netlist spec {T} = true ∧ NetCheck.claimOk spec {T}.X {L}.w = true"),
        ("S2", f"NetCheck.boundBOf {n} {lt} {L}.C {T}.jac = {b2}"),
        ("S3", f"NetCheck.residualRho netlist {bx} {L} = {rho}"),
        ("S5", f"NetCheck.contractionOk {n} {b2} {L}.w = true ∧ NetCheck.selfMapOk {n} {b2} {rho} "
               f"{L}.w = true"),
    ]
    if kind in ("gain", "ugf"):
        M = f"(NetCheck.gainM netlist gainSpec {bx} {L})"
        facts += [
            ("S4", f"NetCheck.gainBg {n} {lt} {g} {M} = {bg} ∧\n    NetCheck.gainRg {n} {lt} {g} {M} "
                   f"(NetCheck.gainR netlist gainSpec {bx} {L}) = {rg}"),
            ("S6", f"NetCheck.gainStructureOk netlist gainSpec {bx} {g} = true ∧\n    "
                   f"NetCheck.gainRowsOk {n} {bg} {rg} {g}.w = true ∧\n    NetCheck.gainMinOk gainSpec "
                   f"(NetCheck.gainBound (NetCheck.gainSg gainSpec) {g}.x {g}.w "
                   f"(NetCheck.gainOut netlist gainSpec)) = true"),
        ]
    return facts


def slice_facts(n, i, path, ws, kind="ugf", dev=None):
    """[(name, statement)] of the UGF stage of leaf i: the slice list, then every slice
    `[ω_{j-1}, ω_j]` (ω_0 = 0) of the leaf's gain system, each its own kernel fact."""
    bx, L = f"bx_{path}", f"leaf{i}"
    gm, gr = nc(kind, dev, "gainM"), nc(kind, dev, "gainR")
    out = [(f"U0_{i}", f"NetCheck.slicesOk ugfSpec.f ws{i} = true")]
    prev = 0
    for j, w in enumerate(ws, 1):
        out.append((f"U{j}_{i}",
                    f"NetCheck.sliceOk {n} (NetCheck.tubeLt netlist) (NetCheck.gainOut netlist "
                    f"gainSpec)\n    (NetCheck.gainSg gainSpec) ({gm} netlist gainSpec {bx} "
                    f"{L})\n    ({gr} netlist gainSpec {bx} {L}) (NetCheck.capC netlist) "
                    f"{prev} {w} = true"))
        prev = w
    return out


def assemble(kind, i, staged=True, n_slices=0):
    """The leaf theorem `leafOk<i>` from the stage facts of leaf i."""
    f = lambda st: f"{st}_{i}"
    if base_kind(kind) == "ugf":
        g = assemble("gain", i) if staged else f"G_{i}"
        chain = "NetCheck.Join.slicesPass_nil"
        for j in range(n_slices, 0, -1):
            chain = f"(NetCheck.Join.slicesPass_cons U{j}_{i}\n      {chain})"
        ns = "JoinDev" if kind in DEV_KINDS else "Join"
        return f"NetCheck.{ns}.uleaf_of_parts\n    ({g})\n    U0_{i}\n    {chain}"
    if kind == "dc":
        return f"NetCheck.Join.leaf_of_parts {f('S1')} {f('S2')} {f('S3')} {f('S5')}"
    if kind == "gain":
        return (f"NetCheck.Join.gleaf_of_parts\n    (NetCheck.Join.leaf_of_parts {f('S1')} {f('S2')} "
                f"{f('S3')} {f('S5')})\n    {f('S4')} {f('S6')}")
    return f"NetCheck.Join.fleaf_of_parts {f('S1')} {f('S2')} {f('S3')} {f('S4')} {f('S5')}"


STAGES = {"dc": ["S1", "S2", "S3", "S5"], "gain": ["S1", "S2", "S3", "S5", "S4", "S6"],
          "forced": ["S1", "S2", "S3", "S4", "S5"], "ugf": ["S1", "S2", "S3", "S5", "S4", "S6"]}


def staged_shard_files(kind, n, k, items, lits, slices_per_file=24, dev=None):
    """[(module, text)] of staged shard k.
    - Lits<k>: the leaf literals (`ws<i>`, the slice ends, for a UGF leaf) and, with `lits`, the
      small intermediate values.
    - Shard<k>S<j>: stage j of every leaf of the shard, by `decide +kernel`; one file per stage,
      so each Lean process holds one stage. Without `lits` (a UGF module not staged) one stage
      `G`: the whole gain leaf per leaf.
    - Shard<k>U<c> (UGF): the slice-list facts and one fact per slice, at most
      `slices_per_file` per file.
    - Shard<k>: the leaf theorems from their facts."""
    staged = lits is not None
    out = ["import Signoff.Base\n\nnamespace Signoff\n\n"]
    for i, path, t in items:
        out.append(f"def leaf{i} : NetCheck.LeafData := {leaf_literal(t)}\n\n")
        if kind != "dc":
            out.append(f"def gd{i} : NetCheck.GainData := {gain_literal(t)}\n\n")
        if base_kind(kind) == "ugf":
            out.append(f"def ws{i} : List Nat := {vectors.llist(t[9])}\n\n")
        if staged:
            v = lits[path]
            out.append(f"def b2_{i} : List (List Int) := {_rows(v['B2'])}\n\n")
            out.append(f"def rho_{i} : List Int := {vectors.llist(v['rho2'])}\n\n")
            if kind != "dc":
                out.append(f"def bg_{i} : List (List Int) := {_rows(v['Bg2'])}\n\n")
                out.append(f"def rg_{i} : List Int := {vectors.llist(v['Rg3'])}\n\n")
    out.append("end Signoff\n")
    files = [(f"Lits{k}", "".join(out))]
    head = f"import Signoff.Lits{k}\n\nnamespace Signoff\n\n"
    thm = lambda name, stmt: f"theorem {name} :\n    {stmt} := by\n  decide +kernel\n\n"
    stages = STAGES[kind] if staged else ["G"]
    for st in stages:
        body = [head]
        for i, path, _ in items:
            stmt = (dict(stage_facts(kind, n, i, path))[st] if staged else
                    f"{nc(kind, dev, 'checkGLeaf')} netlist bx_{path} leaf{i} spec gainSpec gd{i} "
                    "= true")
            body.append(thm(f"{st}_{i}", stmt))
        body.append("end Signoff\n")
        files.append((f"Shard{k}{st}", "".join(body)))
    if base_kind(kind) == "ugf":
        facts = [f for i, path, t in items for f in slice_facts(n, i, path, t[9], kind, dev)]
        for c in range(0, len(facts), slices_per_file):
            body = [head] + [thm(nm, st) for nm, st in facts[c:c + slices_per_file]]
            body.append("end Signoff\n")
            files.append((f"Shard{k}U{c // slices_per_file}", "".join(body)))
    body = ["".join(f"import Signoff.{mod}\n" for mod, _ in files[1:]),
            "import NetCheck.Join\n" + ("import NetCheck.JoinDev\n" if dev else "")
            + "\nnamespace Signoff\n\n"]
    for i, path, t in items:
        asm = (assemble(kind, i, staged, len(t[9])) if base_kind(kind) == "ugf"
               else assemble(kind, i))
        body.append(f"theorem leafOk{i} : {leaf_check(kind, i, path, dev)} = true :=\n"
                    f"  {asm}\n\n")
    body.append("end Signoff\n")
    files.append((f"Shard{k}", "".join(body)))
    return files


def write_files(work, name, kind, defs, tree, shard_leaves, slice_k=None, lits=None,
                slices_per_file=24, dev=None):
    """Write the sign-off files into `work`; returns (steps, number of leaves). With `lits`
    (path -> intermediate values, `stage_literals`) every shard is staged."""
    nodes = nodes_of(tree)
    leaves = [(path, t) for path, t, _ in nodes if t[0] == "leaf"]
    leaf_index = {path: i for i, (path, _) in enumerate(leaves)}
    d = pathlib.Path(work) / "Signoff"
    d.mkdir(parents=True, exist_ok=True)
    steps = []

    def put(mod, text):
        (d / f"{mod}.lean").write_text(text)
        steps.append(f"Signoff.{mod}")
    put("Base", base_file(name, kind, defs, nodes, dev))
    todo = leaves if slice_k is None else leaves[:slice_k]
    shards = [todo[i:i + shard_leaves] for i in range(0, len(todo), shard_leaves)]
    n = int(re.search(r"Netlist (\d+) ", defs).group(1))
    for k, sh in enumerate(shards):
        items = [(leaf_index[p], p, t) for p, t in sh]
        if kind in FS_KINDS or kind in X_KINDS or (lits is None and base_kind(kind) != "ugf"):
            put(f"Shard{k}", shard_file(kind, items, dev))
        else:
            for mod, text in staged_shard_files(kind, n, k, items, lits, slices_per_file, dev):
                put(mod, text)
    if slice_k is None:
        put("Join", fs_join_file(kind, nodes, leaf_index, len(shards), n) if kind in FS_KINDS
            else x_join_file(kind, nodes, leaf_index, len(shards)) if kind in X_KINDS
            else join_file(kind, nodes, leaf_index, len(shards), dev))
        ugf = base_kind(kind) == "ugf"
        ld = re.search(r'kind := \.loop "((?:[^"\\]|\\.)*)"', defs) if ugf else None
        if ugf and ld is None:
            raise SignoffError("a UGF module needs a loop gain spec (`kind := .loop \"<dev>\"`)")
        put("Final", final_file(name, kind, dev, ld.group(1) if ld else None))
    return steps, len(leaves)


# ------------------------------------------------------------------ states modules (§14)
#
# One `decide +kernel` fact per parameter leaf (`checkSLeaf` / `checkSLeaf2` with exactly the
# arguments `checkStates` / `checkStates2` passes down), the tree rebuilt in `Join` with
# `NetCheck/JoinStates.lean`, and `Final` from the tree-level soundness lemma (no certificate
# string reaches the kernel). The tree written here need not be the module's `scert`: `Final`
# proves the module's statements (`type_of%`) from whatever tree passes.

def states_tree(module, text, kind):
    """(net, rg, tree) of a states module: the deck and ranges from its header, `text` decoded
    with their names (v1 `states.from_text`, v2 `states_v2.from_text`)."""
    from . import states, states_cli, states_v2
    _, net, rg = states_cli._module_inputs(module)
    tree = (states_v2 if kind == "states2" else states).from_text(text, net, rg)
    if tree is None:
        raise SignoffError(f"{module}: the certificate text does not decode")
    return net, rg, tree


def states_nodes(tree):
    """Pre-order (path, node, depth) of a states parameter tree, paths as `nodes_of`."""
    out = []

    def walk(t, path, depth):
        out.append((path, t, depth))
        if "split" in t:
            walk(t["lo"], path + "0", depth + 1)
            walk(t["hi"], path + "1", depth + 1)
    walk(tree, "r", 0)
    return out


def states_base_file(name, kind, defs, nodes, rg):
    out = [f"/- Kernel sign-off of AnalogLeanCerts/{name}.lean: definitions copied verbatim, the "
           "fixed-point windows and search box and (v1) the DC spec exactly as `checkStates"
           + ("2" if kind == "states2" else "") + "` passes them to its leaves, and the box of "
           "every tree node. Generated by `gen.net.cli signoff`. -/\n",
           "import NetCheck\nimport NetCheck.States\n\nnamespace Signoff\n\n", defs, "\n",
           "def wF : List (List NetCheck.States.Iv) := windows.map fun w => "
           "w.map NetCheck.States.ivFix\n",
           "def bF : List NetCheck.States.Iv := box.map NetCheck.States.ivFix\n"]
    if kind == "states":
        out.append("def spS := NetCheck.States.minSpec netlist box\n")
    out.append("\n")
    byp = {p: t for p, t, _ in nodes}
    for path, t, _ in nodes:
        if path == "r":
            out.append("def bx_r : NetCheck.Box := NetCheck.rootBox ranges\n")
        else:
            sp = byp[path[:-1]]["split"]
            fn = "lowerBox" if path[-1] == "0" else "upperBox"
            out.append(f"def bx_{path} : NetCheck.Box := NetCheck.{fn} bx_{path[:-1]} "
                       f"{rg.param_names.index(sp['param'])} {vectors.lint(sp['at'])}\n")
    out.append("\nend Signoff\n")
    return "".join(out)


def states_leaf_check(kind, i, path):
    if kind == "states":
        return f"NetCheck.States.checkSLeaf netlist spS wF bF bx_{path} recs{i} x{i}"
    return f"NetCheck.States.checkSLeaf2 netlist wF bF bx_{path} recs{i} x{i}"


def states_shard_file(kind, items, net):
    """items: (leaf index, path, leaf node)."""
    from . import states_lean
    mos = [e.name for e in net.mos]
    ty = "NetCheck.SRec2" if kind == "states2" else "NetCheck.SRec"
    out = ["import Signoff.Base\n\nnamespace Signoff\n\n"]
    for i, path, t in items:
        lf = t["leaf"]
        recs = [states_lean.lrec(r) if kind == "states2" else states_lean.lsrec(r, mos)
                for r in lf["states"]]
        out.append(f"def recs{i} : List {ty} := [{', '.join(recs)}]\n\n")
        out.append(f"def x{i} : NetCheck.NTree := {states_lean.lntree(lf['xtree'], net)}\n\n")
        out.append(f"theorem leafOk{i} : {states_leaf_check(kind, i, path)} = true := by\n"
                   f"  decide +kernel\n\n")
    out.append("end Signoff\n")
    return "".join(out)


def states_join_file(kind, nodes, leaf_index, n_shards, rg):
    v2 = kind == "states2"
    tty = "NetCheck.STree2" if v2 else "NetCheck.STree"
    sfx = "2" if v2 else ""
    if v2:
        chk = lambda k, p: f"NetCheck.States.checkSTree2 netlist wF bF {k} tr_{p} bx_{p}"
    else:
        chk = lambda k, p: f"NetCheck.States.checkSTree netlist spS wF bF {k} tr_{p} bx_{p}"
    out = ["".join(f"import Signoff.Shard{k}\n" for k in range(n_shards)),
           "import NetCheck.JoinStates\n\nnamespace Signoff\n\n"]
    for path, t, _ in reversed(nodes):
        if "split" in t:
            sp = t["split"]
            out.append(f"def tr_{path} : {tty} := .split {rg.param_names.index(sp['param'])} "
                       f"{vectors.lint(sp['at'])} tr_{path}0 tr_{path}1\n")
        else:
            i = leaf_index[path]
            out.append(f"def tr_{path} : {tty} := .leaf recs{i} x{i}\n")
    out.append("\n")
    for path, t, depth in reversed(nodes):
        k = MAX_SPLITS - depth
        if "split" in t:
            sp = t["split"]
            dim, cut = rg.param_names.index(sp["param"]), vectors.lint(sp["at"])
            out.append(f"theorem ok_{path} : {chk(k, path)} = true :=\n"
                       f"  NetCheck.JoinStates.stree{sfx}_split (k := {k - 1})\n"
                       f"    (by decide +kernel : NetCheck.splitOk bx_{path} {dim} {cut} = true)\n"
                       f"    ok_{path}0 ok_{path}1\n\n")
        else:
            out.append(f"theorem ok_{path} : {chk(k, path)} = true :=\n"
                       f"  NetCheck.JoinStates.stree{sfx}_leaf leafOk{leaf_index[path]}\n\n")
    out.append("theorem hS : NetCheck.States.structOk netlist ranges box windows = true := by\n"
               "  decide +kernel\n\n"
               f"theorem covered : NetCheck.checkStates{sfx} netlist ranges box windows tr_r = true"
               f" :=\n  NetCheck.JoinStates.states{sfx}_cover hS ok_r\n\n")
    out.append("end Signoff\n")
    return "".join(out)


def states_final_file(name, kind):
    sound = "checkStates2_sound" if kind == "states2" else "checkStates_sound"
    return (f"import AnalogLeanCerts.{name}\nimport Signoff.Join\n\n"
            "namespace Signoff\n\n"
            f"/-- The statement of `{name}.states`, proved with the kernel as the only evaluator. -/\n"
            f"theorem states : type_of% {name}.states :=\n"
            f"  NetSound.States.{sound} netlist ranges box windows tr_r covered\n\n"
            f"/-- The statement of `{name}.count`, from `Signoff.states` (the module's own proof). -/\n"
            f"theorem count : type_of% {name}.count := by\n"
            "  intro p hp\n"
            "  have h := Net.AllStates.ncard states hp\n"
            "  rw [NetSound.States.winF_length] at h\n"
            "  exact h\n\n"
            "end Signoff\n\n#print axioms Signoff.states\n#print axioms Signoff.count\n")


# ---- node-tree sharding inside a v2 leaf (`--node-shard M`)
#
# A v2 leaf whose node tree has more than M nodes is not one `decide +kernel` fact: its record
# check (`checkRecs2 … = some hs`, the hulls `hs` as a literal), `leafPre`, the length check and
# `devsOk` are separate facts; the node tree is cut into subtrees of at most M nodes, each a fact
# on its own box (`checkNTree … f sub Y`); `Join` rebuilds the tree with
# `NetCheck.JoinStates.ntree_split` and the leaf with `sleaf2_of_parts`. The boxes `Y` are
# definitions (`List.set` of the parent box), so nothing about them is trusted from Python.

def ntree_size(xt):
    return 1 + ntree_size(xt["lo"]) + ntree_size(xt["hi"]) if "split" in xt else 1


def ntree_cut(xt, limit):
    """Pre-order (path, node, depth, is_unit) over the node tree, path 'n', children +'0'/'1';
    a unit is a subtree of at most `limit` nodes proved as one fact (its descendants are not
    listed); the other listed nodes are splits joined in `Join`."""
    out = []

    def walk(t, path, depth):
        if ntree_size(t) <= limit or "split" not in t:
            out.append((path, t, depth, True))
            return
        out.append((path, t, depth, False))
        walk(t["lo"], path + "0", depth + 1)
        walk(t["hi"], path + "1", depth + 1)
    walk(xt, "n", 0)
    return out


def lhull(rec):
    from .states_lean import lvec
    return f"⟨{lvec(rec['c0'])}, {lvec(rec['c0'])}, {lvec(rec['wide'])}⟩"


def big_leaf_defs(i, path, lf, net, cut):
    """Base definitions of a sharded leaf: records, hulls, `es`, the node boxes and subtrees."""
    from . import states_lean
    idx = {nd: j for j, nd in enumerate(net.nodes)}
    recs = [states_lean.lrec(r) for r in lf["states"]]
    out = [f"def recs{i} : List NetCheck.SRec2 := [{', '.join(recs)}]\n",
           f"def hs{i} : List NetCheck.States.Hull := [{', '.join(lhull(r) for r in lf['states'])}]\n",
           f"def es{i} := NetCheck.States.prep netlist bx_{path} "
           f"(NetCheck.leafTheta netlist bx_{path})\n",
           f"def ybx{i}_n : List NetCheck.States.Iv := bF\n"]
    byp = {q: t for q, t, _, _ in cut}
    for q, t, _, unit in cut:
        if q != "n":
            sp = byp[q[:-1]]["split"]
            j, c = idx[sp["node"]], vectors.lint(sp["at"])
            par = f"ybx{i}_{q[:-1]}"
            lo, hi = ((f"({par}[{j}]?.getD (0, 0)).1", c) if q[-1] == "0"
                      else (c, f"({par}[{j}]?.getD (0, 0)).2"))
            out.append(f"def ybx{i}_{q} : List NetCheck.States.Iv := {par}.set {j} ({lo}, {hi})\n")
        if unit:
            out.append(f"def nx{i}_{q} : NetCheck.NTree := {states_lean.lntree(t, net)}\n")
    for q, t, _, unit in reversed(cut):
        if not unit:
            sp = t["split"]
            out.append(f"def nx{i}_{q} : NetCheck.NTree := .split {idx[sp['node']]} "
                       f"{vectors.lint(sp['at'])} nx{i}_{q}0 nx{i}_{q}1\n")
    out.append(f"def x{i} : NetCheck.NTree := nx{i}_n\n\n")
    return "".join(out)


def big_leaf_unit_facts(i, path, cut):
    """(fact text, nodes) per unit subtree, then the leaf's pre facts."""
    facts = []
    for q, t, depth, unit in cut:
        if unit:
            facts.append((f"theorem nt{i}_{q} : NetCheck.States.checkNTree netlist bx_{path} es{i} "
                          f"hs{i} {MAX_SPLITS - depth} nx{i}_{q} ybx{i}_{q} = true := by\n"
                          "  decide +kernel\n\n", ntree_size(t)))
    pre = (f"theorem pre{i} : NetCheck.States.leafPre netlist bx_{path} = true := by decide +kernel\n\n"
           f"theorem len{i} : (recs{i}.length == wF.length) = true := by decide +kernel\n\n"
           f"theorem dev{i} : NetCheck.States.devsOk es{i} = true := by decide +kernel\n\n"
           f"theorem rec{i} : NetCheck.States.checkRecs2 netlist bx_{path} es{i} recs{i} wF [] = "
           f"some hs{i} := by\n  decide +kernel\n\n")
    return facts, pre


def big_leaf_join(i, path, cut, net):
    """Join text of a sharded leaf: the node tree from its units, then `leafOk{i}`."""
    idx = {nd: j for j, nd in enumerate(net.nodes)}
    out = []
    for q, t, depth, unit in reversed(cut):
        f = MAX_SPLITS - depth
        if unit:
            out.append(f"theorem nok{i}_{q} : NetCheck.States.checkNTree netlist bx_{path} es{i} "
                       f"hs{i} {f} nx{i}_{q} ybx{i}_{q} = true := nt{i}_{q}\n\n")
        else:
            sp = t["split"]
            j, c = idx[sp["node"]], vectors.lint(sp["at"])
            out.append(f"theorem nok{i}_{q} : NetCheck.States.checkNTree netlist bx_{path} es{i} "
                       f"hs{i} {f} nx{i}_{q} ybx{i}_{q} = true :=\n"
                       f"  NetCheck.JoinStates.ntree_split (f := {f - 1}) (i := {j}) (c := {c})\n"
                       f"    (p := ybx{i}_{q}[{j}]?.getD (0, 0))\n"
                       f"    (by decide +kernel) (by decide +kernel) nok{i}_{q}0 nok{i}_{q}1\n\n")
    out.append(f"theorem leafOk{i} : NetCheck.States.checkSLeaf2 netlist wF bF bx_{path} recs{i} x{i} "
               f"= true :=\n  NetCheck.JoinStates.sleaf2_of_parts pre{i} len{i} dev{i} rec{i} "
               f"nok{i}_n\n\n")
    return "".join(out)


def states_write_files(work, name, kind, defs, net, rg, tree, shard_leaves, slice_k=None,
                       node_shard=None):
    """`write_files` for a states module; returns (steps, number of leaves)."""
    nodes = states_nodes(tree)
    leaves = [(path, t) for path, t, _ in nodes if "leaf" in t]
    leaf_index = {path: i for i, (path, _) in enumerate(leaves)}
    d = pathlib.Path(work) / "Signoff"
    d.mkdir(parents=True, exist_ok=True)
    steps = []

    def put(mod, text):
        (d / f"{mod}.lean").write_text(text)
        steps.append(f"Signoff.{mod}")
    todo = leaves if slice_k is None else leaves[:slice_k]
    big = {}
    if node_shard and kind == "states2":
        for p, t in todo:
            if ntree_size(t["leaf"]["xtree"]) > node_shard:
                big[p] = ntree_cut(t["leaf"]["xtree"], node_shard)
    base = states_base_file(name, kind, defs, nodes, rg)
    if big:
        extra = "".join(big_leaf_defs(leaf_index[p], p, dict(todo)[p]["leaf"], net, big[p])
                        for p in big)
        base = base.replace("\nend Signoff\n", "\n" + extra + "end Signoff\n")
    put("Base", base)
    small = [(p, t) for p, t in todo if p not in big]
    shards = [small[i:i + shard_leaves] for i in range(0, len(small), shard_leaves)]
    n_sh = 0
    for sh in shards:
        put(f"Shard{n_sh}", states_shard_file(kind, [(leaf_index[p], p, t) for p, t in sh], net))
        n_sh += 1
    # sharded leaves: pre facts, then unit facts grouped into files of about 4·node_shard nodes
    for p in big:
        i = leaf_index[p]
        facts, pre = big_leaf_unit_facts(i, p, big[p])
        groups, cur, size = [], [pre], 0
        for txt, sz in facts:
            if size + sz > 4 * node_shard and size:
                groups.append(cur)
                cur, size = [], 0
            cur.append(txt)
            size += sz
        groups.append(cur)
        for g in groups:
            put(f"Shard{n_sh}", "import Signoff.Base\nimport NetCheck.JoinStates\n\n"
                "namespace Signoff\n\n" + "".join(g)
                + "end Signoff\n")
            n_sh += 1
    if slice_k is None:
        join = states_join_file(kind, nodes, leaf_index, n_sh, rg)
        if big:
            bj = "".join(big_leaf_join(leaf_index[p], p, big[p], net) for p in big)
            join = join.replace("namespace Signoff\n\n", "namespace Signoff\n\n" + bj, 1)
        put("Join", join)
        put("Final", states_final_file(name, kind))
    return steps, len(leaves)


# ------------------------------------------------------------------ running Lean

def lean_env():
    """The environment `lake env` gives (LEAN_PATH with the project's and Mathlib's oleans)."""
    try:
        r = lakeguard.run(["env", "env", "-0"], ROOT, capture_output=True)
    except lakeguard.LakeRefused as e:
        raise SignoffError(str(e))
    if r.returncode != 0:
        raise SignoffError("lake env failed: " + r.stderr.decode(errors="replace"))
    env = dict(kv.split("=", 1) for kv in r.stdout.decode().split("\0") if "=" in kv)
    return env


def run_measured(cmd, env, cwd):
    """(returncode, output, seconds, peak RSS in bytes) of one process (a `lake` command only
    where the packages are present: `lakeguard`)."""
    if cmd and cmd[0] == "lake":
        lakeguard.require_packages(cwd)
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, env=env, cwd=cwd, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    out = p.stdout.read()
    _, status, ru = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    return p.returncode, out.decode(errors="replace"), time.monotonic() - t0, ru.ru_maxrss * 1024


def fmt_gb(b):
    return f"{b / 1e9:.2f} GB"


def axioms_line(out, thm):
    """The axioms list `#print axioms Signoff.<thm>` printed (Lean wraps a long list onto
    indented continuation lines; they are joined), "[]", or None."""
    lines = out.splitlines()
    for k, line in enumerate(lines):
        if line.startswith(f"'Signoff.{thm}' depends on axioms:"):
            got = line.split(":", 1)[1].strip()
            while not got.endswith("]") and k + 1 < len(lines) and lines[k + 1][:1].isspace():
                k += 1
                got += " " + lines[k].strip()
            return " ".join(got.split())
        if line.startswith(f"'Signoff.{thm}' does not depend on any axioms"):
            return "[]"
    return None


RECORD_COLS = 5   # step, seconds, peak bytes, sha256 of the step's .lean, sha256 of its .olean


def _sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def _load_records(work):
    """step -> (seconds, peak bytes, sha256 of source, sha256 of .olean), in file order, from a
    previous invocation (`--resume`). A malformed line aborts."""
    rec = {}
    f = work / "timings.tsv"
    if f.exists():
        for line in f.read_text().splitlines():
            parts = line.split("\t")
            if len(parts) != RECORD_COLS:
                raise SignoffError(f"--resume: malformed line in {f}: {line!r}")
            rec[parts[0]] = (float(parts[1]), int(parts[2]), parts[3], parts[4])
    return rec


def _save_records(work, rec):
    (work / "timings.tsv").write_text("".join(
        f"{k}\t{v[0]:.3f}\t{v[1]}\t{v[2]}\t{v[3]}\n" for k, v in rec.items()))


def _stamp(a, name, env, lean):
    """What a resumed run must share with the run it continues: the module, the options, the
    Lean toolchain, this file, the built NetCheck library (every NetCheck .olean, a superset of
    NetCheck.Join's import closure) and the built committed module."""
    lib = ROOT / ".lake" / "build" / "lib" / "lean"
    ver = subprocess.run([lean, "--version"], env=env, capture_output=True, text=True).stdout
    netcheck = sorted([lib / "NetCheck.olean"] + list((lib / "NetCheck").rglob("*.olean")))
    h = hashlib.sha256()
    for f in netcheck:
        h.update(f"{f.relative_to(lib)} {_sha(f)}\n".encode())
    return "".join([
        f"module {pathlib.Path(a.module).resolve()} {_sha(a.module)}\n",
        f"options shard_leaves={a.shard_leaves} slice={a.slice} staged={a.staged} "
        f"slices_per_file={a.slices_per_file} replay={a.replay} node_shard={a.node_shard}\n",
        f"lean {ver.strip()}\n",
        f"signoff.py {_sha(__file__)}\n",
        f"NetCheck oleans {h.hexdigest()} ({len(netcheck)} files)\n",
        f"committed module olean {_sha(lib / 'AnalogLeanCerts' / (name + '.olean'))}\n",
    ])


def stamp_commit(name) -> str:
    """HEAD's commit, with `+dirty` when the module, `AnalogLeanCerts.lean` or the Lean sources it
    rests on (`NetCheck`, `AnalogLean`) differ from HEAD (then the stamp names a tree that no
    commit holds)."""
    head = subprocess.run(["git", "rev-parse", "--short=12", "HEAD"], cwd=ROOT,
                          capture_output=True, text=True).stdout.strip() or "unknown"
    st = subprocess.run(["git", "status", "--porcelain", "--", f"AnalogLeanCerts/{name}.lean",
                         "AnalogLeanCerts.lean", "NetCheck", "NetCheck.lean", "AnalogLean",
                         "AnalogLean.lean", "lean-toolchain", "lake-manifest.json"],
                        cwd=ROOT, capture_output=True, text=True).stdout
    return head + ("+dirty" if st.strip() else "")


def stamp_record(a, name, kind, thm, lean_s, peak_bytes, wall_s, axioms) -> dict:
    """The stamp of a passed sign-off of `name` with options `a` (fields `STAMP_FIELDS`)."""
    return dict(module=name, theorems=thm + (",count" if kind in STATES_KINDS else ""),
                kind=kind,
                options=(f"shard_leaves={a.shard_leaves} staged={a.staged} "
                         f"slices_per_file={a.slices_per_file} replay={a.replay} "
                         f"node_shard={a.node_shard}" + (" resumed" if a.resume else "")),
                date=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                commit=stamp_commit(name), module_sha256=_sha(a.module),
                lean_s=float(lean_s), wall_s=float(wall_s), peak_gb=float(peak_bytes) / 1e9,
                axioms=axioms)


def write_stamp(root, rec) -> None:
    """Record a passed sign-off: the stamp line (`append_stamp`) and the source manifest's rows
    for it (gen/net/trust.py: the module, its parts, its import closure and the toolchain pins,
    hashed now), so that a clone without this repository's history can tell whether the stamp
    is current. The manifest rows are written first: a stamp line never lacks them."""
    from . import trust
    rows = trust.source_manifest_rows(rec["module"], rec["date"], root)
    mod = f"AnalogLeanCerts/{rec['module']}.lean"
    if not any(r["path"] == mod and r["sha256"] == rec["module_sha256"] for r in rows):
        raise SignoffError(f"{mod} changed during the sign-off (its sha256 is not the stamp's)")
    trust.append_source_rows(pathlib.Path(root) / SOURCES, rows)
    append_stamp(pathlib.Path(root) / STAMPS, rec)


def append_stamp(path, rec) -> None:
    """Append one line (fields `STAMP_FIELDS`) to the stamps file, writing the header first if
    the file is new or empty."""
    path = pathlib.Path(path)
    vals = []
    for k in STAMP_FIELDS:
        v = rec[k]
        v = f"{v:.1f}" if isinstance(v, float) else str(v)
        if "\t" in v or "\n" in v:
            raise SignoffError(f"stamp field {k} contains a tab or newline: {v!r}")
        vals.append(v)
    header = "\t".join(STAMP_FIELDS)
    old = path.read_text() if path.exists() else ""
    if old and old.splitlines()[0] != header:
        raise SignoffError(f"{path}: the first line is not the stamps header ({header})")
    with open(path, "a", encoding="utf-8") as f:
        if not old:
            f.write(header + "\n")
        f.write("\t".join(vals) + "\n")


def library_problem(path) -> str:
    """'' if `path` is a module of the library (`AnalogLeanCerts/<Name>.lean` of this tree), else
    why `signoff` refuses it. The sign-off builds and imports
    `AnalogLeanCerts.<Name>` and ties its result to that module's theorem; a file elsewhere, even
    one with a library module's name, would be checked against the library's module, not the
    file."""
    p = pathlib.Path(path).resolve()
    lib = (ROOT / "AnalogLeanCerts").resolve()
    if p.parent == lib and p.suffix == ".lean":
        return ""
    return (f"{path} is not a module of the library (AnalogLeanCerts/<Name>.lean of {ROOT}): the "
            f"sign-off builds and imports AnalogLeanCerts.{p.stem} and ties its theorem to that "
            "module, so it signs off library modules only; to sign off this file, put it at "
            f"AnalogLeanCerts/{p.stem}.lean and add `import AnalogLeanCerts.{p.stem}` to "
            "AnalogLeanCerts.lean")


def run(a) -> int:
    if a.outside_library and a.stamp:
        print("signoff: --outside-library is a negative-test mode, never a sign-off; it cannot "
              "be stamped", file=sys.stderr)
        return 1
    why = library_problem(a.module)
    if why and not a.outside_library:
        print(f"signoff: {why}", file=sys.stderr)
        return 1
    if a.outside_library:
        print(f"signoff: --outside-library: definitions and certificate from {a.module}, the "
              f"statement tie to the library module of the same name; a pass is NOT A SIGN-OFF "
              f"of this file (exit {SLICE_EXIT})")
    from . import outguard
    if a.work and outguard.inside(a.module, pathlib.Path(a.work) / "Signoff"):
        print(f"signoff: refusing to use {a.work} as the scratch directory: the module "
              f"{a.module} lies in its Signoff/ directory, where the sign-off files are "
              "written; nothing was written. Choose another --work.", file=sys.stderr)
        return 1
    try:
        name, kind, defs, tree = read_module(a.module)
    except (OSError, SignoffError) as e:
        print(f"signoff: {e}", file=sys.stderr)
        return 1
    thm = KINDS[kind][2]
    work = pathlib.Path(a.work) if a.work else pathlib.Path(tempfile.mkdtemp(prefix="signoff-"))
    if a.resume:
        if not (work / "stamp.txt").exists():
            print(f"signoff: --resume: {work} holds no sign-off of this module with these options",
                  file=sys.stderr)
            return 1
    elif work.exists() and any(work.iterdir()):
        print(f"signoff: {work} is not empty (use --resume to continue a paused run)",
              file=sys.stderr)
        return 1
    work.mkdir(parents=True, exist_ok=True)
    lits = None
    if kind in STATES_KINDS and a.staged:
        print("signoff: --staged is not available for states modules", file=sys.stderr)
        return 1
    if kind in FS_KINDS and a.staged:
        print(f"signoff: --staged is not available for a {kind} module (each leaf is already "
              "proved from two facts, its DC part and its gain or Y stage)", file=sys.stderr)
        return 1
    if kind in X_KINDS and a.staged:
        print(f"signoff: --staged is not available for a {kind} module (the stage lemmas of "
              "NetCheck/Join.lean are the plain checker's; each leaf is proved from "
              "`Dev.checkLeafX` and, for dcxw/gainx, its window check or gain stage)",
              file=sys.stderr)
        return 1
    if kind in DEV_KINDS and a.staged:
        print("signoff: --staged is not available for a module over a device-model record (the "
              "stage lemmas of NetCheck/Join.lean are level1t's)", file=sys.stderr)
        return 1
    dev = None
    if kind in DEV_KINDS:
        try:
            dev = dev_info(a.module)
        except SignoffError as e:
            print(f"signoff: {e}", file=sys.stderr)
            return 1
    if a.staged:
        try:
            net, rg = module_inputs(a.module)
            lits = stage_literals(net, rg, kind, tree)
        except Exception as e:  # front end or reference failure: nothing to sign off
            print(f"signoff: --staged: {e}", file=sys.stderr)
            return 1
    try:
        if kind in STATES_KINDS:
            net, rg, stree = states_tree(a.module, tree, kind)
            steps, n_leaves = states_write_files(work, name, kind, defs, net, rg, stree,
                                                 a.shard_leaves, a.slice, a.node_shard)
        else:
            steps, n_leaves = write_files(work, name, kind, defs, tree, a.shard_leaves, a.slice,
                                          lits, a.slices_per_file, dev)
    except SignoffError as e:
        print(f"signoff: {e}", file=sys.stderr)
        return 1
    n_shards = sum(1 for s in steps if re.fullmatch(r"Signoff\.Shard\d+", s))
    print(f"signoff {name} ({kind}, theorem {thm}): {n_leaves} leaves"
          + (f", slice of {a.slice}" if a.slice else "")
          + f", {n_shards} shards of at most {a.shard_leaves}; files in {work}")
    sys.stdout.flush()
    try:          # before any lake call: never fetch packages into a tree that lacks them
        lakeguard.require_packages(ROOT)
    except lakeguard.LakeRefused as e:
        print(f"signoff FAILED: {e}")
        return 1
    t_all = time.monotonic()
    rc, out, sec, rss = run_measured(
        ["lake", "build", ("NetCheck.JoinStates" if kind in STATES_KINDS else
                           "NetCheck.JoinDev" if kind in DEV_KINDS else
                           "NetCheck.JoinFitStab" if kind in FS_KINDS else
                           "NetCheck.JoinX" if kind in X_KINDS else "NetCheck.Join"),
         f"AnalogLeanCerts.{name}"], None, ROOT)
    print(f"  {'lake build (Join lemmas, committed module)':44s} {sec:8.1f} s  {fmt_gb(rss)}")
    if rc != 0:
        print(out)
        print("signoff FAILED: lake build")
        return 1
    env = dict(os.environ)
    env.update(lean_env())
    build = work / "build"
    (build / "Signoff").mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = f"{build}:{env.get('LEAN_PATH', '')}"
    lean = shutil.which("lean", path=env.get("PATH")) or "lean"
    chk = shutil.which("leanchecker", path=env.get("PATH")) or "leanchecker"
    stamp = _stamp(a, name, env, lean)
    rec = {}
    if a.resume:
        old = (work / "stamp.txt").read_text()
        if old != stamp:
            diff = [ln for ln in stamp.splitlines() if ln not in old.splitlines()]
            print(f"signoff FAILED: --resume: the state differs from the paused run "
                  f"({'; '.join(d.split(' ')[0] for d in diff)} changed); start a fresh run")
            return 1
        try:
            rec = _load_records(work)
        except SignoffError as e:
            print(f"signoff FAILED: {e}")
            return 1
    else:
        (work / "stamp.txt").write_text(stamp)
    src_of = lambda mod: work / (mod.replace(".", "/") + ".lean")
    olean_of = lambda mod: build / (mod.replace(".", "/") + ".olean")
    jobs = [(mod, mod, [lean, "-DElab.async=false", f"--root={work}", "-o", str(olean_of(mod)),
                        str(src_of(mod))]) for mod in steps]
    if a.replay:
        jobs += [("leanchecker " + mod, mod, [chk, mod]) for mod in steps if mod != "Signoff.Final"]
    # A resumed run reuses only an unbroken prefix of recorded steps, each with its recorded
    # source and .olean hashes; `Final` always runs again (its axioms line is never read back).
    done, reuse = {}, True
    for step, mod, _ in jobs:
        r = rec.get(step)
        if not (reuse and r and step != "Signoff.Final"):
            reuse = False
            continue
        if not olean_of(mod).exists() or r[2] != _sha(src_of(mod)) or r[3] != _sha(olean_of(mod)):
            print(f"signoff FAILED: --resume: {step}: its source or .olean differs from the "
                  f"recorded hash; start a fresh run (files kept in {work})")
            return 1
        done[step] = r
    longest = max([v[0] for v in done.values()] + [0.0])
    axioms = None
    for step, mod, cmd in jobs:
        if step in done:
            print(f"  {step:44s} {done[step][0]:8.1f} s  {fmt_gb(done[step][1])}  (earlier run, "
                  "hashes checked)")
            continue
        used = time.monotonic() - t_all
        if a.budget and used + longest > a.budget:
            _save_records(work, done)
            print(f"signoff PAUSED before {step} ({used:.0f} s used of the {a.budget} s budget); "
                  f"continue with: python -m gen.net.cli signoff {a.module} --work {work} "
                  f"--resume" + (f" --shard-leaves {a.shard_leaves}" if a.shard_leaves != 16
                                 else "") + (" --replay" if a.replay else "")
                  + (f" --slice {a.slice}" if a.slice else "") + (" --staged" if a.staged else "")
                  + (f" --slices-per-file {a.slices_per_file}" if a.slices_per_file != 24 else "")
                  + (f" --node-shard {a.node_shard}" if a.node_shard != 2000 else "")
                  + (" --keep" if a.keep else "") + f" --budget {a.budget}")
            return 3
        rc, out, sec, rss = run_measured(cmd, env, work)
        print(f"  {step:44s} {sec:8.1f} s  {fmt_gb(rss)}")
        sys.stdout.flush()
        if rc != 0 or re.search(r"^\S+:\d+:\d+: error", out, re.M):
            print(out)
            print(f"signoff FAILED at {step} (files kept in {work})")
            return 1
        longest = max(longest, sec)
        if step == "Signoff.Final":
            axioms = axioms_line(out, thm)
            if kind in STATES_KINDS and axioms == AXIOMS_OK:
                c = axioms_line(out, "count")
                axioms = AXIOMS_OK if c == AXIOMS_OK else f"count: {c or 'not printed'}"
        done[step] = (sec, rss, _sha(src_of(mod)), _sha(olean_of(mod)))
        _save_records(work, done)
    total = sum(v[0] for v in done.values())
    peak = max(v[1] for v in done.values())
    print(f"  Lean steps: {total:.1f} s, peak {fmt_gb(peak)}; this invocation "
          f"{time.monotonic() - t_all:.1f} s wall clock with the build")
    if a.slice:
        print(f"slice: {a.slice} leaves checked by the kernel; NOT A SIGN-OFF (no Join, no Final, "
              "no theorem)")
        if not a.keep:
            shutil.rmtree(work, ignore_errors=True)
        return SLICE_EXIT
    if axioms != AXIOMS_OK:
        print(f"signoff FAILED: #print axioms Signoff.{thm}: {axioms or 'not printed'} "
              f"(want {AXIOMS_OK}); files kept in {work}")
        return 1
    print(f"axioms of Signoff.{thm} (= type_of% {name}.{thm}): {axioms}")
    if kind in STATES_KINDS:
        print(f"axioms of Signoff.count (= type_of% {name}.count): {axioms}")
    if a.outside_library:
        print(f"PASSED (not a library module; not a sign-off): {a.module}")
        if not a.keep:
            shutil.rmtree(work, ignore_errors=True)
        return SLICE_EXIT
    print(f"signoff PASSED: {name}.{thm}" + (" and count" if kind in STATES_KINDS else "")
          + " hold" + ("" if kind in STATES_KINDS else "s") + " with the kernel as the only evaluator"
          + (" (Base, shards and Join replayed by leanchecker)" if a.replay else ""))
    if a.stamp:
        rec = stamp_record(a, name, kind, thm, total, peak, time.monotonic() - t_all, axioms)
        try:
            write_stamp(ROOT, rec)
            print(f"stamp appended to {STAMPS}, its files to {SOURCES}")
        except (OSError, SignoffError, ValueError) as e:
            print(f"signoff: the sign-off PASSED but the stamp was not written: {e}")
            return 1
    if not a.keep:
        shutil.rmtree(work, ignore_errors=True)
    return 0


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m gen.net.cli signoff",
                                 description=__doc__.split("\n\n")[0])
    ap.add_argument("module", help="AnalogLeanCerts/<Name>.lean")
    ap.add_argument("--shard-leaves", type=int, default=16, metavar="N",
                    help="leaves per shard file (default 16)")
    ap.add_argument("--replay", action="store_true",
                    help="re-check Base, the shards and Join with leanchecker")
    ap.add_argument("--slice", type=int, default=None, metavar="K",
                    help="check only the first K leaves (timing sample; no theorem)")
    ap.add_argument("--staged", action="store_true",
                    help="prove each leaf from stage facts (one file per stage; for leaves too "
                    "large for one decide +kernel)")
    ap.add_argument("--slices-per-file", type=int, default=24, metavar="K",
                    help="UGF modules: slice facts per file (default 24)")
    ap.add_argument("--node-shard", type=int, default=2000, metavar="M",
                    help="states v2: a leaf whose node tree has more than M nodes is proved from "
                    "subtrees of at most M nodes (default 2000; 0 = never)")
    ap.add_argument("--keep", action="store_true", help="keep the scratch directory")
    ap.add_argument("--outside-library", action="store_true",
                    help="negative tests only: accept a file outside AnalogLeanCerts/ (a tampered "
                    "copy); its definitions and certificate are checked, but the statement is "
                    "tied to the library module of the same name, so a pass says nothing about "
                    f"the file: it prints 'PASSED (not a library module; not a sign-off)' and "
                    f"exits {SLICE_EXIT}; never stamped")
    ap.add_argument("--stamp", action="store_true",
                    help=f"on success append one line to {STAMPS} (module, theorems, kind, "
                    "options, date, commit, module sha256, Lean and wall seconds, peak GB, "
                    "axioms); off by default, so acceptance and tests leave the tree unchanged")
    ap.add_argument("--work", help="scratch directory (default: a new mktemp directory); "
                    "must be empty or absent unless --resume")
    ap.add_argument("--resume", action="store_true",
                    help="continue a paused run in --work (steps done earlier are not rerun)")
    ap.add_argument("--budget", type=int, default=None, metavar="SEC",
                    help="pause (exit 3) before a step that would end after SEC seconds, "
                    "estimated from the longest step so far; continue with --resume")
    a = ap.parse_args(argv)
    if a.shard_leaves < 1 or a.slices_per_file < 1 or (a.slice is not None and a.slice < 1):
        ap.error("--shard-leaves and --slice must be positive")
    if a.resume and not a.work:
        ap.error("--resume needs --work")
    return run(a)
