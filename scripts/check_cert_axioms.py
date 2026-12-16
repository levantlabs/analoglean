"""Axiom audit of the generated circuit certificates (`AnalogLeanCerts/`).

    python scripts/check_cert_axioms.py            # runs `lake env lean` (needs a current build)
    python scripts/check_cert_axioms.py --stdin M1,M2 <output.txt   # check given output only

For every module `AnalogLeanCerts/<Name>.lean`, the module's theorem must show exactly
`propext`, `Classical.choice`, `Quot.sound` and one axiom of that module's one `native_decide`
call (which evaluates the certificate check):
- a DC module: `#print axioms <Name>.dc`, axiom `<Name>.checked._native.native_decide.ax_<...>`;
- a gain module (one that declares `theorem gain`; docs/net-checker-spec.md §9):
  `#print axioms <Name>.gain`, axiom `<Name>.gchecked._native.native_decide.ax_<...>`;
- a forced gain module (one that declares `theorem fchecked`; gain form 3, §12):
  `#print axioms <Name>.gain`, axiom `<Name>.fchecked._native.native_decide.ax_<...>`;
- a UGF module (one that declares `theorem uchecked`; §13): `#print axioms <Name>.ugf`, axiom
  `<Name>.uchecked._native.native_decide.ax_<...>`;
- a PM module (one that declares `theorem pchecked`; §13.11): `#print axioms <Name>.pm`,
  axiom `<Name>.pchecked._native.native_decide.ax_<...>` (kind `pmugf2` when it also declares
  `ugfSpec` and states `MeetsUGF2`, else `pm2`);
- a crossover module (one that declares `theorem xchecked`; §13.13, kind `pmx2`):
  `#print axioms <Name>.pmx`, axiom `<Name>.xchecked._native.native_decide.ax_<...>`;
- a bandwidth module (one that declares `theorem bchecked`; §20, kind `bw2`, or
  `bw2_<model>` over a model with a capacitance model): `#print axioms <Name>.bw`, axiom
  `<Name>.bchecked._native.native_decide.ax_<...>`;
- a gain module with per-device offsets (`theorem gchecked` over `NetCheck.Dev.checkGCertX`;
  §16.9, kind `gainx`, `gainx_loop` for a loop gain): `#print axioms <Name>.gain`, axiom
  `<Name>.gchecked._native.native_decide.ax_<...>`; a transfer gain also `<Name>.srcfree`
  (`by decide`), exactly the three standard axioms;
- a states module (one that declares `theorem schecked`; all DC states, §14): both
  `#print axioms <Name>.states` and `#print axioms <Name>.count`, each with the axiom
  `<Name>.schecked._native.native_decide.ax_<...>`.
- a v2 states module (`theorem schecked` over `NetCheck.checkSCert2`; §14.14): as a
  states module.
- a dead-state module (one that declares `theorem dchecked`; §15): `#print axioms <Name>.dead`
  is exactly the three standard axioms (no native axiom: `dchecked` is `decide +kernel`); with
  `theorem two_states` (built on the DC module `<Dc>` it imports), `#print axioms
  <Name>.two_states` is the three plus exactly one `<Dc>.checked._native.native_decide.ax_<...>`.
- a dead-state module with branches (`theorem dchecked` over `NetCheck.Dev.checkDeadX`; §15
  with §16/§17: ranged resistors, diodes): as a dead-state module without `two_states`.
Every `theorem` of a generated module must have no binders (nothing between its name and the
colon): a hypothesis left as an argument would make the module's result conditional. The
statement shape is checked from the module text (no Lean run): the module declares exactly the
definitions and theorems of its kind, each `def`/`theorem` at the start of a line with no
modifier (outside comments and string literals, which may span lines, no declaration keyword
appears anywhere else), every theorem of its kind has a statement of the form
`theorem <name> : … :=`, and every theorem's statement, whitespace normalised, matches the fixed template of
its kind (`STATEMENTS`), so a hypothesis written inside the type (`theorem dc : P → …`) or a
weakened conclusion fails. The text is what Lean elaborates: generated modules may not use
`open`, `notation`, `macro`, … (the acceptance word check), and a module-local definition that
could shadow a `Net.`/`NetCheck.`/`NetSound.` name is excluded by the fixed list of names.
Any other axiom, a second native axiom, a native axiom of another module or of the other
check, or a module without its theorem fails. The modules found on disk must be exactly
the ones `AnalogLeanCerts.lean` imports. Exits 0 when everything passes; otherwise prints one
line per problem and exits 1.
"""
import argparse
import pathlib
import re
import subprocess
import sys
import tempfile
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NONE = re.compile(r"'([^']+)' does not depend on any axioms")


def modules_on_disk() -> list:
    return sorted(p.stem for p in (ROOT / "AnalogLeanCerts").glob("*.lean"))


# A sharded states v3 module (`cli states3`, spec §14.15.8) is the final file
# AnalogLeanCerts/<Name>.lean plus the directory AnalogLeanCerts/<Name>/ with Base.lean and
# Part0.lean … Part<P-1>.lean, all in `namespace <Name>`. Only the final file is a module on disk
# (and an import of AnalogLeanCerts.lean); Base and the parts come in through its imports. The
# audit reads the three kinds of file as one text (Base, parts, final), so the declaration lists,
# templates, binders, elaborated statements and values cover every file; `sharded_file_problems`
# pins the file set and the imports.
SHARD_BASE_IMPORTS = ("NetCheck", "NetCheck.Dev.States3Shard")
SHARD_FINAL_IMPORTS = ("AnalogLean.Net.Sound", "AnalogLean.Net.States",
                       "AnalogLean.Net.Sound.States", "AnalogLean.Net.Dev.States3ShardSound")


def shard_files(module: str, root: pathlib.Path = None) -> list:
    """[(path relative to AnalogLeanCerts/, text)] of a sharded module's directory (Base first,
    then the parts by number, then anything else there, sorted); [] for a plain module. The
    files are read one at a time and a part's long string literals (its certificate text) are
    elided (`elide_strings`), so the list stays small however large the directory (a sharded
    states module's parts are about 113 MiB together); a file that is not `.lean` (a PVT
    module's `cert.nc2`) is listed with the text "" and not read (its pin is hashed in
    chunks, `pvt_cert_pin_problems`)."""
    d = (root or ROOT) / "AnalogLeanCerts" / module
    if not d.is_dir():
        return []
    def order(p):
        m = re.fullmatch(r"Part(\d+)\.lean", p.name)
        return (0 if p.name == "Base.lean" else 1 if m else 2, int(m.group(1)) if m else 0,
                str(p))
    files = sorted((p for p in d.rglob("*") if p.is_file()), key=order)
    out = []
    for p in files:
        rel = str(p.relative_to(d.parent))
        if p.suffix != ".lean":
            out.append((rel, ""))
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        if re.fullmatch(r"Part\d+\.lean", p.name):
            text = elide_strings(text)
        out.append((rel, text))
    return out


ELIDE_OVER = 4096       # a string literal longer than this is elided from a shard part's text
_SPECIAL = re.compile(r"['r/\-\"]")
_IN_STR = re.compile(r'[\\"]')
_BLOCK = re.compile(r"/-|-/")


def elide_strings(text: str, limit: int = ELIDE_OVER) -> str:
    """`text` with the contents of every ordinary string literal longer than `limit` characters
    replaced by a short placeholder (no quote, backslash or newline in it). Tokens are `_mask`'s
    (`_spans`: comments, nested block comments, character literals, raw strings, escapes), so
    everything outside string literals is unchanged, and `_mask` of the result differs from
    `_mask` of `text` only inside the shortened literals. The audit's checks read declarations,
    statements and imports, never a certificate's characters (Lean evaluates the
    certificates), so a part's text is the same to them with its certificate elided."""
    out, pos = [], 0
    for kind, a, b in _spans(text):
        if kind == "string" and b - a > limit:
            out.append(text[pos:a])
            out.append(f"<{b - a} characters elided by the audit's reader>")
            pos = b
    out.append(text[pos:])
    return "".join(out)


def module_text(module: str, root: pathlib.Path = None) -> str:
    """The text the audit reads for a module: the file, or for a sharded module Base, the parts
    (their certificate literals elided, `shard_files`) and the final file concatenated (each
    file ends with `end <Name>`)."""
    p = (root or ROOT) / "AnalogLeanCerts" / f"{module}.lean"
    final = p.read_text(encoding="utf-8") if p.exists() else ""
    parts = [t for rel, t in shard_files(module, root) if rel.endswith(".lean")]
    return "\n".join(parts + [final]) if parts else final


def sharded_file_problems(module: str, root: pathlib.Path = None) -> list:
    """The file set and imports of a sharded module: the directory holds exactly Base.lean and
    Part0 … Part<P-1>.lean; Base imports exactly SHARD_BASE_IMPORTS, every part exactly
    AnalogLeanCerts.<Name>.Base, the final file exactly the P parts and SHARD_FINAL_IMPORTS;
    every file declares `namespace <Name>`. A directory beside a plain module is a problem too."""
    root = root or ROOT
    files = shard_files(module, root)
    final = (root / "AnalogLeanCerts" / f"{module}.lean").read_text(encoding="utf-8")
    pvt = bool(re.search(r"^theorem joined\s*:\s*NetCheck\.Dev\.FitPVT\.checkCoverGain\b",
                         _mask(final), re.M))
    sharded = pvt or bool(re.search(r"^theorem joined_0\b", _mask(final), re.M))
    base_imports = PVT_SHARD_BASE_IMPORTS if pvt else SHARD_BASE_IMPORTS
    final_imports = () if pvt else SHARD_FINAL_IMPORTS
    if not files:
        return [f"{module}: a sharded module without its directory AnalogLeanCerts/{module}/"] \
            if sharded else []
    if not sharded:
        return [f"{module}: a directory AnalogLeanCerts/{module}/ beside a module that is not "
                "sharded (only a sharded states v3 or PVT-box gain module has one)"]
    out = []
    names = [rel.split("/", 1)[1] for rel, _ in files]
    nparts = sum(1 for x in names if re.fullmatch(r"Part\d+\.lean", x))
    want = ["Base.lean"] + [f"Part{j}.lean" for j in range(nparts)] + (["cert.nc2"] if pvt else [])
    if names != want:
        out.append(f"{module}: AnalogLeanCerts/{module}/ holds {names}, expected {want}")
    imps = lambda t: re.findall(r"^import (\S+)\s*$", t, re.M)
    texts = dict(zip(names, (t for _, t in files)))
    if "Base.lean" in texts and sorted(imps(texts["Base.lean"])) != sorted(base_imports):
        out.append(f"{module}/Base.lean: imports {imps(texts['Base.lean'])}, expected "
                   f"{list(base_imports)}")
    for j in range(nparts):
        t = texts.get(f"Part{j}.lean")
        if t is not None and imps(t) != [f"AnalogLeanCerts.{module}.Base"]:
            out.append(f"{module}/Part{j}.lean: imports {imps(t)}, expected "
                       f"['AnalogLeanCerts.{module}.Base']")
    fw = sorted([f"AnalogLeanCerts.{module}.Part{j}" for j in range(nparts)] +
                list(final_imports))
    if sorted(imps(final)) != fw:
        out.append(f"{module}: the final file imports {imps(final)}, expected {fw}")
    if pvt:
        out += pvt_cert_pin_problems(module, final, root)
    for nm, t in list(texts.items()) + [(f"{module}.lean", final)]:
        if nm == "cert.nc2":
            continue
        if not re.search(rf"^namespace {re.escape(module)}\s*$", t, re.M):
            out.append(f"{module}: {nm} does not declare `namespace {module}`")
    return out


CERT_ROOTS = ("AnalogLeanCerts.lean", "AnalogLeanCertsSharded.lean")


def cert_imports() -> str:
    """`import` lines for every certificate library root on disk (a Lean file that audits the
    modules must import the sharded library too: it is outside `AnalogLeanCerts`'s import tree)."""
    return "".join(f"import {r[:-len('.lean')]}\n" for r in CERT_ROOTS if (ROOT / r).exists())


def modules_imported() -> list:
    """The certificate modules the library roots import (the sharded library has its own
    root, outside the default certificate build)."""
    out = []
    for r in CERT_ROOTS:
        p = ROOT / r
        if p.exists():
            out += re.findall(r"^import AnalogLeanCerts\.(\S+)\s*$",
                              p.read_text(encoding="utf-8"), flags=re.M)
    return sorted(out)


KINDS = {"dc": ("dc", "checked"), "gain": ("gain", "gchecked"), "forced": ("gain", "fchecked"),
         "ugf": ("ugf", "uchecked"), "ugf2": ("ugf", "uchecked"),
         "pm2": ("pm", "pchecked"), "pmugf2": ("pm", "pchecked"), "pmx2": ("pmx", "xchecked"),
         "stab2": ("stab", "stchecked"),
         # closed-loop bandwidth and peaking (spec §20): `bw`, the native axiom `bchecked`'s
         "bw2": ("bw", "bchecked"),
         # gain with per-device offsets (spec §16.9): `gain` over `gchecked`'s native axiom;
         # a transfer gain also `srcfree` (`by decide`: no native axiom). "{M}": this module
         "gainx": (("gain", "srcfree"), {"gain": ("{M}", "gchecked"), "srcfree": None}),
         "gainx_loop": ("gain", "gchecked"),
         "states": (("states", "count"), "schecked"),
         "states2": (("states", "count"), "schecked"),
         # dead state (spec §15): no native axiom in `dead`; `two_states` exactly one, the DC
         # module's `checked` one (through `<Dc>.dc`); the DC module's name is read per module
         "dead": (("dead",), {"dead": None}),
         # dead state with branches (ranged resistors, diodes; checkDeadX): as dead
         "deadx": (("dead",), {"dead": None}),
         # over a device model other than the reference (gen/net/devmodels/): kind
         # "<base>_<model>" as its base kind (added below from MODEL_KINDS)
         "deadpair": (("dead", "two_states"), {"dead": None, "two_states": ("{DC}", "checked")}),
         # DC check with extra branches (spec §16.6, §17.6a): level1t MOS, Shockley diodes
         "dcx": ("dc", "checked"), "dcxw": ("dc", "checked"),
         # dead state with branches plus two_states over a `dcx` DC module {DC}
         "deadpairx": (("dead", "two_states"), {"dead": None, "two_states": ("{DC}", "checked")}),
         # confinement: every DC solution in the search box lies in the region
         "confine": ("confine", "cchecked")}

# ---- statement shape (from the module text)

# definitions and theorems of each kind, exactly
DECLS = {
    "dc": ({"netlist", "ranges", "spec", "cert"}, {"checked", "dc"}),
    "gain": ({"netlist", "ranges", "spec", "gainSpec", "gcert"}, {"gchecked", "gain"}),
    "forced": ({"netlist", "ranges", "spec", "gainSpec", "solveSpec", "fcert"},
               {"fchecked", "gain"}),
    "ugf": ({"netlist", "ranges", "spec", "gainSpec", "ugfSpec", "ucert"}, {"uchecked", "ugf"}),
    "ugf2": ({"netlist", "ranges", "spec", "gainSpec", "ugfSpec", "ucert"}, {"uchecked", "ugf"}),
    "stab2": ({"netlist", "ranges", "spec", "stabSpec", "scert"}, {"stchecked", "stab"}),
    "bw2": ({"netlist", "ranges", "spec", "stabSpec", "bwSpec", "bcert"}, {"bchecked", "bw"}),
    "gainx": ({"netlist", "ranges", "spec", "gainSpec", "gcert"}, {"gchecked", "gain", "srcfree"}),
    "gainx_loop": ({"netlist", "ranges", "spec", "gainSpec", "gcert"}, {"gchecked", "gain"}),
    "pm2": ({"netlist", "ranges", "spec", "gainSpec", "pmSpec", "pcert"}, {"pchecked", "pm"}),
    "pmugf2": ({"netlist", "ranges", "spec", "gainSpec", "ugfSpec", "pmSpec", "pcert"},
               {"pchecked", "pm"}),
    "pmx2": ({"netlist", "ranges", "spec", "gainSpec", "ugfSpec", "pmSpec", "xSpec", "pcert"},
             {"xchecked", "pmx"}),
    "states": ({"netlist", "ranges", "box", "windows", "scert"}, {"schecked", "states", "count"}),
    "states2": ({"netlist", "ranges", "box", "windows", "scert"},
                {"schecked", "states", "count"}),
    "dead": ({"netlist", "ranges", "cand"}, {"dchecked", "dead"}),
    "deadx": ({"netlist", "ranges", "cand"}, {"dchecked", "dead"}),
    "deadpair": ({"cand"}, {"dchecked", "dead", "achecked", "two_states"}),
    "dcx": ({"netlist", "ranges", "spec", "cert"}, {"checked", "dc"}),
    "dcxw": ({"netlist", "ranges", "spec", "wins", "cert"}, {"checked", "dc"}),
    "deadpairx": ({"cand"}, {"dchecked", "dead", "achecked", "two_states"}),
    "confine": ({"netlist", "ranges", "box", "region", "ccert"}, {"cchecked", "confine"}),
}

_DC_CORE = ("(∃ p : Net.Params {NX}, p.In ranges) ∧ ∀ p : Net.Params {NX}, p.In ranges → "
            "∃ v : Fin {N} → ℝ, Net.IsDCSolution netlist p v ∧ Net.MeetsSpec netlist spec p v ∧ ")
_ISO = ("∀ v' : Fin {N} → ℝ, Net.IsDCSolution netlist p v' → "
        "(∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v")
# device models other than the reference: model -> (checker record, trusted `Net.DevModel`). A
# module over one has kind "<base>_<model>" for base dc, gain, forced or ugf (UGF stage S1): its
# checked lemma is over `NetCheck.Dev.check*Cert <record>` and its theorem over the `…M <model>`
# definitions (both pinned here, not read from the module; the contract is the proof's business:
# any proof of the pinned statement is sound).
MODELS = {"level1lin": ("NetCheck.Dev.level1lin", "Net.Dev.Level1Lin.model"),
          "level1bd": ("NetCheck.Dev.level1bd", "Net.Dev.Level1BD.model")}
MODEL_BASES = ("dc", "gain", "forced", "ugf")
CHECKED_LEMMA = {"dc": ("checked", "checkCert"), "gain": ("gchecked", "checkGCert"),
                 "forced": ("fchecked", "checkFCert"), "ugf": ("uchecked", "checkUCert")}
# kind -> (checker record, model) for every model kind
DEV_MODELS = {f"{b}_{m}": rm for m, rm in MODELS.items() for b in MODEL_BASES}
# dead state over a device model (spec §15 port): model -> its dead-state record (`DevCheckD`);
# kinds dead_<model> and deadpair_<model> (`checkDeadD`, `IsDCSolutionM`/`OffAtM`/`MeetsSpecM`)
DEAD_MODELS = {"level1lin": "NetCheck.Dev.level1linD"}
# S2 capacitances over a device model: model -> its capacitance model (`Net.CapModel`); kinds
# ugf2_<model>, pm2_<model>, pmugf2_<model>, pmx2_<model> pin the triple record / model / cap
# model (the checked lemma over `NetCheck.Dev.check{UCert2,PMCert2,PMXCert} <record>`, the
# theorem over `Net.Meets…M <model> <cap model>`)
CAP_MODELS = {"level1lin": "Net.Dev.Level1Lin.capModel"}
CAP_BASES = ("ugf2", "pm2", "pmugf2", "pmx2")
DEV_MODELS.update({f"{b}_{m}": (DEAD_MODELS[m], MODELS[m][1])
                   for m in DEAD_MODELS for b in ("dead", "deadpair")})
DEV_MODELS.update({f"{b}_{m}": MODELS[m] for m in CAP_MODELS
                   for b in CAP_BASES + ("stab2", "bw2")})
# states v2 over a device model (spec §14.14.9): model -> its states record (`DevCheckS`); kind
# states2_<model> (`checkSCert2G <record>`, `Net.AllStatesM <model>`, `IsDCSolutionM` in `count`)
STATES_MODELS = {"level1bd": "NetCheck.Dev.level1bdS",
                 "level1lin": "NetCheck.Dev.level1linS"}
DEV_MODELS.update({f"states2_{m}": (STATES_MODELS[m], MODELS[m][1]) for m in STATES_MODELS})


def _core_model(model: str) -> str:
    sol, msp = f"Net.IsDCSolutionM {model}", f"Net.MeetsSpecM {model}"
    return ("(∃ p : Net.Params {NX}, p.In ranges) ∧ ∀ p : Net.Params {NX}, p.In ranges → "
            f"∃ v : Fin {{N}} → ℝ, {sol} netlist p v ∧ {msp} netlist spec p v ∧ ")


def _iso_model(model: str) -> str:
    sol = f"Net.IsDCSolutionM {model}"
    return (f"∀ v' : Fin {{N}} → ℝ, {sol} netlist p v' → "
            "(∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v")


def _dc_model(model: str) -> str:
    return _core_model(model) + _iso_model(model)


_STATES = ("Net.AllStates netlist ranges (NetSound.States.boxF {N} box) "
           "(NetSound.States.winF {N} windows)")
_COUNT = ("∀ p : Net.Params {NX}, p.In ranges → "
          "{{v : Fin {N} → ℝ | Net.InBox (NetSound.States.boxF {N} box) v ∧ "
          "Net.IsDCSolution netlist p v}}.Finite ∧ "
          "{{v : Fin {N} → ℝ | Net.InBox (NetSound.States.boxF {N} box) v ∧ "
          "Net.IsDCSolution netlist p v}}.ncard = {K}")
_DEAD = ("(∃ p : Net.Params {{NX}}, p.In {RG}) ∧ ∀ p : Net.Params {{NX}}, p.In {RG} → "
         "Net.IsDCSolution {NL} p (Net.candPt cand p) ∧ Net.OffAt {NL} p 0 (Net.candPt cand p)")
# the statement of every theorem of each kind; {N}, {NX}, {K} stand for numerals (the same value
# wherever the same letter occurs in one module), {DEV} for a string literal, {DC} for a module
# name (an identifier starting with a capital letter)
STATEMENTS = {
    "dc": {"checked": "NetCheck.checkCert netlist ranges spec cert = true",
           "dc": _DC_CORE + _ISO},
    "gain": {"gchecked": "NetCheck.checkGCert netlist ranges spec gainSpec gcert = true",
             "gain": _DC_CORE + "(" + _ISO + ") ∧ Net.MeetsGain netlist gainSpec p v"},
    "forced": {"fchecked": "NetCheck.checkFCert netlist ranges spec gainSpec solveSpec fcert "
                           "= true",
               "gain": "Net.MeetsForced netlist ranges spec gainSpec solveSpec"},
    "ugf": {"uchecked": "NetCheck.checkUCert netlist ranges spec gainSpec ugfSpec ucert = true",
            "ugf": _DC_CORE + "(" + _ISO + ") ∧ Net.MeetsGain netlist gainSpec p v ∧ "
                   "Net.MeetsUGF netlist p v {DEV} (ugfSpec.f : ℝ)"},
    # S2 (Meyer capacitances, spec §13.10): checkUCert2, conclusion MeetsUGF2
    "ugf2": {"uchecked": "NetCheck.checkUCert2 netlist ranges spec gainSpec ugfSpec ucert = true",
             "ugf": _DC_CORE + "(" + _ISO + ") ∧ Net.MeetsGain netlist gainSpec p v ∧ "
                    "Net.MeetsUGF2 netlist p v {DEV} (ugfSpec.f : ℝ)"},
    # S3 phase margin (spec §13.11): checkPMCert2; with [spec.ugf] also MeetsUGF2
    "pm2": {"pchecked": "NetCheck.checkPMCert2 netlist ranges spec gainSpec pmSpec pcert = true",
            "pm": _DC_CORE + "(" + _ISO + ") ∧ Net.MeetsGain netlist gainSpec p v ∧ "
                  "Net.MeetsPM2 netlist p v {DEV} pmSpec.t"},
    "pmugf2": {"pchecked": "NetCheck.checkPMCert2 netlist ranges spec gainSpec pmSpec pcert = true",
               "pm": _DC_CORE + "(" + _ISO + ") ∧ Net.MeetsGain netlist gainSpec p v ∧ "
                     "Net.MeetsUGF2 netlist p v {DEV} (ugfSpec.f : ℝ) ∧ "
                     "Net.MeetsPM2 netlist p v {DEV} pmSpec.t"},
    # crossover bracket and phase margin in degrees (spec §13.13): checkPMXCert
    "pmx2": {"xchecked": "NetCheck.checkPMXCert netlist ranges spec gainSpec pmSpec xSpec pcert "
                         "= true",
             "pmx": _DC_CORE + "(" + _ISO + ") ∧ Net.MeetsGain netlist gainSpec p v ∧ "
                    "Net.MeetsUGF2 netlist p v {DEV} (ugfSpec.f : ℝ) ∧ "
                    "Net.MeetsXover2 netlist p v {DEV} (ugfSpec.f : ℝ) (xSpec.fhi : ℝ) ∧ "
                    "Net.MeetsPMDeg2 netlist p v {DEV} xSpec.deg"},
    "states": {"schecked": "NetCheck.checkSCert netlist ranges box windows scert = true",
               "states": _STATES, "count": _COUNT},
    "states2": {"schecked": "NetCheck.checkSCert2 netlist ranges box windows scert = true",
                "states": _STATES, "count": _COUNT},
    # dead state (spec §15): own netlist/ranges, or (deadpair) those of the DC module {DC}
    "dead": {"dchecked": "NetCheck.Dead.checkDead netlist ranges cand = true",
             "dead": _DEAD.format(NL="netlist", RG="ranges")},
    # dead state with branches (spec §15 over §16/§17): the MOS record and model (level1tD,
    # level1tModel), the diode checker record (shockleyDio) and the diode model (Shockley) are
    # pinned here, not read from the module
    "deadx": {"dchecked": "NetCheck.Dev.checkDeadX NetCheck.Dev.level1tD NetCheck.Dev.shockleyDio "
                          "netlist ranges cand = true",
              "dead": "(∃ p : Net.Params {NX}, p.In ranges) ∧ ∀ p : Net.Params {NX}, p.In ranges → "
                      "Net.IsDCSolutionX Net.level1tModel Net.Dev.Shockley.model netlist p "
                      "(Net.candPt cand p) ∧ Net.OffAtM Net.level1tModel netlist p 0 "
                      "(Net.candPt cand p)"},
    "deadpair": {"dchecked": "NetCheck.Dead.checkDead {DC}.netlist {DC}.ranges cand = true",
                 "dead": _DEAD.format(NL="{DC}.netlist", RG="{DC}.ranges"),
                 "achecked": "NetCheck.Dead.apartDC {DC}.spec {DC}.ranges cand = true",
                 "two_states": "∀ p : Net.Params {NX}, p.In {DC}.ranges → ∃ v v' : Fin {N} → ℝ, "
                               "v ≠ v' ∧ Net.IsDCSolution {DC}.netlist p v ∧ "
                               "Net.MeetsSpec {DC}.netlist {DC}.spec p v ∧ "
                               "Net.IsDCSolution {DC}.netlist p v' ∧ "
                               "Net.OffAt {DC}.netlist p 0 v' ∧ v' = Net.candPt cand p"},
}

# confinement (level1t, plain netlist): `Net.Confined` (AnalogLean/Net/Dev/ConfineSem.lean)
# already states that the ranges are non-empty and the box well formed, so no `∃ p` prefix
STATEMENTS["confine"] = {
    "cchecked": "NetCheck.checkCCert netlist ranges box region ccert = true",
    "confine": "Net.Confined netlist ranges (NetSound.States.boxF {N} box) "
               "(NetSound.States.boxF {N} region)"}

# sliced confinement (`Net.ConfinedSliced`, reviewed 2026-12-11): K
# slices, each with its own ranges_k, region_k, ccert_k and cchecked_k (one native axiom each),
# a slice tree `slices` and `covered` (`decide +kernel`, no axiom). Kind "confine_sliced_K",
# registered by `sliced_kind(K)` when kind_of first sees a module with K slices.
def sliced_kind(k: int) -> str:
    """Register (once) and return the kind name of a sliced confinement module with k slices."""
    kind = f"confine_sliced_{k}"
    if kind in KINDS:
        return kind
    idx = range(k)
    # `covered` (decide +kernel) is not printed on its own: `confine` uses it, so its axioms
    # are among `confine`'s, which must be the three standard plus one native per slice
    KINDS[kind] = (("confine",), {"confine": [f"cchecked_{i}" for i in idx]})
    DECLS[kind] = ({"netlist", "ranges", "box", "slices"} |
                   {f"{d}_{i}" for i in idx for d in ("ranges", "region", "ccert")},
                   {"covered", "confine"} | {f"cchecked_{i}" for i in idx})
    st = {f"cchecked_{i}": f"NetCheck.checkCCert netlist ranges_{i} box region_{i} ccert_{i} = true"
          for i in idx}
    st["covered"] = ("NetCheck.checkSliceCover ranges [" +
                     ", ".join(f"ranges_{i}" for i in idx) + "] slices = true")
    st["confine"] = ("Net.ConfinedSliced netlist ranges (NetSound.States.boxF {N} box) [" +
                     ", ".join(f"(ranges_{i}, NetSound.States.boxF {{N}} region_{i})" for i in idx) +
                     "]")
    STATEMENTS[kind] = st
    return kind


# sharded states v3 (`cli states3`, spec §14.15.8): K shards. Kind "states3s_K",
# registered by `sharded_kind(K)`. The audited theorems are `states` and `count`, each with the
# three standard axioms plus exactly one native axiom of `skchecked` and of every `schecked_k`.
_SHARD_FROM = "NetCheck.Dev.shardsFrom3 NetCheck.Dev.level1tS NetCheck.Dev.level1t true"


def sharded_kind(k: int) -> str:
    """Register (once) and return the kind name of a sharded states v3 module with k shards."""
    kind = f"states3s_{k}"
    if kind in KINDS:
        return kind
    lemmas = ["skchecked"] + [f"schecked_{i}" for i in range(k)]
    KINDS[kind] = (("states", "count"), {"states": lemmas, "count": lemmas})
    DECLS[kind] = ({"netlist", "ranges", "box", "windows", "skel", "pboxes"} |
                   {f"scert_{i}" for i in range(k)} | {f"ss_{i}" for i in range(k + 1)},
                   {"skchecked", "lenchecked", "states", "count"} |
                   {f"schecked_{i}" for i in range(k)} |
                   {f"joined_{i}" for i in range(k + 1)})
    st = {"skchecked": "NetCheck.checkSSkel3 netlist ranges box windows skel pboxes = true",
          "lenchecked": "(ss_0.length == pboxes.length) = true",
          "states": _STATES, "count": _COUNT}
    for i in range(k):
        st[f"schecked_{i}"] = (f"NetCheck.checkSShardAt3 netlist box windows pboxes {i} "
                               f"scert_{i} = true")
    for i in range(k + 1):
        st[f"joined_{i}"] = f"{_SHARD_FROM} netlist box windows pboxes {i} ss_{i} = true"
    STATEMENTS[kind] = st
    return kind


def shard_list_problems(module: str, code: str, k: int) -> list:
    """The shard lists are the generated chain: `ss_k := scert_k :: ss_(k+1)`, `ss_K := []`
    (`joined_0` then checks the shards in order 0 … K−1, each on its own box)."""
    out = []
    for i in range(k + 1):
        body = "[]" if i == k else f"scert_{i} :: ss_{i + 1}"
        if not re.search(rf"^def ss_{i} : List String := {re.escape(body)}[ \t]*$", code, re.M):
            out.append(f"{module}: `ss_{i}` is not `def ss_{i} : List String := {body}`")
    return out


_X = "Net.level1tModel Net.Dev.Shockley.model"
STATEMENTS["deadpairx"] = {
    "dchecked": "NetCheck.Dev.checkDeadX NetCheck.Dev.level1tD NetCheck.Dev.shockleyDio "
                "{DC}.netlist {DC}.ranges cand = true",
    "dead": ("(∃ p : Net.Params {NX}, p.In {DC}.ranges) ∧ ∀ p : Net.Params {NX}, p.In {DC}.ranges → "
             f"Net.IsDCSolutionX {_X} {{DC}}.netlist p (Net.candPt cand p) ∧ "
             "Net.OffAtM Net.level1tModel {DC}.netlist p 0 (Net.candPt cand p)"),
    "achecked": "NetCheck.Dead.apartDC {DC}.spec {DC}.ranges cand = true",
    "two_states": ("∀ p : Net.Params {NX}, p.In {DC}.ranges → ∃ v v' : Fin {N} → ℝ, v ≠ v' ∧ "
                   f"Net.IsDCSolutionX {_X} {{DC}}.netlist p v ∧ "
                   f"Net.MeetsSpecX {_X} {{DC}}.netlist {{DC}}.spec p v ∧ "
                   f"Net.IsDCSolutionX {_X} {{DC}}.netlist p v' ∧ "
                   "Net.OffAtM Net.level1tModel {DC}.netlist p 0 v' ∧ v' = Net.candPt cand p")}

# a deck with diodes (spec §17): the DC theorem over the extended semantics with the Shockley law
# and the reference MOS model (`NetSound.checkCertX_soundM_nonvacuous`, which needs no vt0
# offsets; the netlist's `vtOff` and `resx` stay refused below)
_DCX = "Net.level1tModel Net.Dev.Shockley.model"
STATEMENTS["dcx"] = {
    "checked": "NetCheck.Dev.checkCertX NetCheck.Dev.level1t NetCheck.Dev.shockleyDio netlist "
               "ranges spec cert = true",
    "dc": ("(∃ p : Net.Params {NX}, p.In ranges) ∧ ∀ p : Net.Params {NX}, p.In ranges → "
           f"∃ v : Fin {{N}} → ℝ, Net.IsDCSolutionX {_DCX} netlist p v ∧ "
           f"Net.MeetsSpecX {_DCX} netlist spec p v ∧ "
           f"∀ v' : Fin {{N}} → ℝ, Net.IsDCSolutionX {_DCX} netlist p v' → "
           "(∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v")}
# the same with difference windows (mismatch, `Net.MeetsDiff`; diffwin review 5): the dcx `dc`
# with exactly one inserted conjunct `Net.MeetsDiff netlist wins p v ∧` after MeetsSpecX, on the
# same v as the local-uniqueness clause (NetSound.checkCertXW_soundM_nonvacuous)
STATEMENTS["dcxw"] = {
    "checked": "NetCheck.Dev.checkCertXW NetCheck.Dev.level1t NetCheck.Dev.shockleyDio netlist "
               "ranges spec wins cert = true",
    "dc": STATEMENTS["dcx"]["dc"].replace("netlist spec p v ∧ ",
                                          "netlist spec p v ∧ Net.MeetsDiff netlist wins p v ∧ ")}
assert STATEMENTS["dcxw"]["dc"].count("Net.MeetsDiff") == 1

# linearised stability (spec §19, `Net.StableAt2`): the reviewed DC conjuncts plus
# StableAt2 at the same v; `stchecked` over `NetCheck.Dev.checkStabCert <record>` (kind `stab2`:
# the reference record `NetCheck.Dev.level1t`; `stab2_<model>` for a model with a capacitance
# model, over `Net.StableAt2M <model> <cap model>`).
STATEMENTS["stab2"] = {
    "stchecked": "NetCheck.Dev.checkStabCert NetCheck.Dev.level1t netlist ranges spec "
                "stabSpec.sigma scert = true",
    "stab": _DC_CORE + "(" + _ISO + ") ∧ Net.StableAt2 netlist p v stabSpec.sigma"}

# closed-loop bandwidth and peaking (spec §20, `Net.MeetsBW2`; NetSound.checkBWCert_sound):
# the stab2 statement plus MeetsBW2 at the same v (MeetsBW2 alone says nothing for an unstable
# loop, so the StableAt2 conjunct is part of the template); `bw2_<model>` over StableAt2M and
# MeetsBW2M with the model's capacitance model (checkBWCert_soundM)
_BW = "bwSpec.src bwSpec.out (bwSpec.f : ℝ) bwSpec.a bwSpec.b"
STATEMENTS["bw2"] = {
    "bchecked": "NetCheck.Dev.checkBWCert NetCheck.Dev.level1t netlist ranges spec "
                "stabSpec.sigma bwSpec bcert = true",
    "bw": STATEMENTS["stab2"]["stab"] + f" ∧ Net.MeetsBW2 netlist p v {_BW}"}

# gain with per-device offsets (spec §16.9): the dcx conjuncts with the
# uniqueness clause parenthesised, then MeetsGainX (NetSound.checkGCertX_soundM_nonvacuous); a
# transfer gain from external parameter {SRC} also carries `srcfree` (by `decide`: the source
# occurs in no vtOff/betaOff expression, so the gain is the frozen-offset one,
# NetSound.transferGainX_iff_frozen). {SRC} is pinned to gainSpec's source below.
_GX_DC = STATEMENTS["dcx"]["dc"]
_GX_ISO = _GX_DC[_GX_DC.index("∀ v' "):]
STATEMENTS["gainx"] = {
    "gchecked": "NetCheck.Dev.checkGCertX NetCheck.Dev.level1t netlist ranges spec gainSpec "
                "gcert = true",
    "gain": _GX_DC[:_GX_DC.index("∀ v' ")] + "(" + _GX_ISO + ") ∧ "
            f"Net.MeetsGainX {_DCX} netlist gainSpec p v",
    "srcfree": "netlist.offUses {SRC} = false"}
STATEMENTS["gainx_loop"] = {k: v for k, v in STATEMENTS["gainx"].items() if k != "srcfree"}

for _m, (_rec, _model) in MODELS.items():
    _gm = f"Net.MeetsGainM {_model} netlist gainSpec p v"
    _core, _iso = _core_model(_model), _iso_model(_model)
    STATEMENTS[f"dc_{_m}"] = {
        "checked": f"NetCheck.Dev.checkCert {_rec} netlist ranges spec cert = true",
        "dc": _dc_model(_model)}
    STATEMENTS[f"gain_{_m}"] = {
        "gchecked": f"NetCheck.Dev.checkGCert {_rec} netlist ranges spec gainSpec gcert = true",
        "gain": _core + "(" + _iso + ") ∧ " + _gm}
    STATEMENTS[f"forced_{_m}"] = {
        "fchecked": f"NetCheck.Dev.checkFCert {_rec} netlist ranges spec gainSpec solveSpec "
                    "fcert = true",
        "gain": f"Net.MeetsForcedM {_model} netlist ranges spec gainSpec solveSpec"}
    STATEMENTS[f"ugf_{_m}"] = {
        "uchecked": f"NetCheck.Dev.checkUCert {_rec} netlist ranges spec gainSpec ugfSpec ucert "
                    "= true",
        "ugf": _core + "(" + _iso + ") ∧ " + _gm + " ∧ "
               f"Net.MeetsUGFM {_model} netlist p v {{DEV}} (ugfSpec.f : ℝ)"}
    for _b in MODEL_BASES:
        KINDS[f"{_b}_{_m}"] = KINDS[_b]
        DECLS[f"{_b}_{_m}"] = DECLS[_b]
    if _m in CAP_MODELS:
        _cm = CAP_MODELS[_m]
        _s2 = lambda nm: f"Net.{nm}M {_model} {_cm} netlist p v {{DEV}}"
        _head = _core + "(" + _iso + ") ∧ " + _gm + " ∧ "
        STATEMENTS[f"ugf2_{_m}"] = {
            "uchecked": f"NetCheck.Dev.checkUCert2 {_rec} netlist ranges spec gainSpec ugfSpec "
                        "ucert = true",
            "ugf": _head + _s2("MeetsUGF2") + " (ugfSpec.f : ℝ)"}
        STATEMENTS[f"pm2_{_m}"] = {
            "pchecked": f"NetCheck.Dev.checkPMCert2 {_rec} netlist ranges spec gainSpec pmSpec "
                        "pcert = true",
            "pm": _head + _s2("MeetsPM2") + " pmSpec.t"}
        STATEMENTS[f"pmugf2_{_m}"] = {
            "pchecked": f"NetCheck.Dev.checkPMCert2 {_rec} netlist ranges spec gainSpec pmSpec "
                        "pcert = true",
            "pm": _head + _s2("MeetsUGF2") + " (ugfSpec.f : ℝ) ∧ " + _s2("MeetsPM2")
                  + " pmSpec.t"}
        STATEMENTS[f"pmx2_{_m}"] = {
            "xchecked": f"NetCheck.Dev.checkPMXCert {_rec} netlist ranges spec gainSpec pmSpec "
                        "xSpec pcert = true",
            "pmx": _head + _s2("MeetsUGF2") + " (ugfSpec.f : ℝ) ∧ " + _s2("MeetsXover2")
                   + " (ugfSpec.f : ℝ) (xSpec.fhi : ℝ) ∧ " + _s2("MeetsPMDeg2") + " xSpec.deg"}
        for _b in CAP_BASES:
            KINDS[f"{_b}_{_m}"] = KINDS[_b]
            DECLS[f"{_b}_{_m}"] = DECLS[_b]
        STATEMENTS[f"stab2_{_m}"] = {
            "stchecked": f"NetCheck.Dev.checkStabCert {_rec} netlist ranges spec stabSpec.sigma "
                        "scert = true",
            "stab": _core + "(" + _iso + ") ∧ " + f"Net.StableAt2M {_model} {_cm} netlist p v "
                    "stabSpec.sigma"}
        KINDS[f"stab2_{_m}"] = KINDS["stab2"]
        DECLS[f"stab2_{_m}"] = DECLS["stab2"]
        STATEMENTS[f"bw2_{_m}"] = {
            "bchecked": f"NetCheck.Dev.checkBWCert {_rec} netlist ranges spec stabSpec.sigma "
                        "bwSpec bcert = true",
            "bw": STATEMENTS[f"stab2_{_m}"]["stab"] + f" ∧ Net.MeetsBW2M {_model} {_cm} "
                  f"netlist p v {_BW}"}
        KINDS[f"bw2_{_m}"] = KINDS["bw2"]
        DECLS[f"bw2_{_m}"] = DECLS["bw2"]
    if _m in DEAD_MODELS:
        _rd = DEAD_MODELS[_m]
        _dead = lambda nl, rg: (f"(∃ p : Net.Params {{NX}}, p.In {rg}) ∧ ∀ p : Net.Params {{NX}}, "
                                f"p.In {rg} → Net.IsDCSolutionM {_model} {nl} p (Net.candPt cand p) "
                                f"∧ Net.OffAtM {_model} {nl} p 0 (Net.candPt cand p)")
        STATEMENTS[f"dead_{_m}"] = {
            "dchecked": f"NetCheck.Dev.checkDeadD {_rd} netlist ranges cand = true",
            "dead": _dead("netlist", "ranges")}
        STATEMENTS[f"deadpair_{_m}"] = {
            "dchecked": f"NetCheck.Dev.checkDeadD {_rd} {{DC}}.netlist {{DC}}.ranges cand = true",
            "dead": _dead("{DC}.netlist", "{DC}.ranges"),
            "achecked": "NetCheck.Dead.apartDC {DC}.spec {DC}.ranges cand = true",
            "two_states": "∀ p : Net.Params {NX}, p.In {DC}.ranges → ∃ v v' : Fin {N} → ℝ, "
                          f"v ≠ v' ∧ Net.IsDCSolutionM {_model} {{DC}}.netlist p v ∧ "
                          f"Net.MeetsSpecM {_model} {{DC}}.netlist {{DC}}.spec p v ∧ "
                          f"Net.IsDCSolutionM {_model} {{DC}}.netlist p v' ∧ "
                          f"Net.OffAtM {_model} {{DC}}.netlist p 0 v' ∧ v' = Net.candPt cand p"}
        for _b in ("dead", "deadpair"):
            KINDS[f"{_b}_{_m}"] = KINDS[_b]
            DECLS[f"{_b}_{_m}"] = DECLS[_b]
    if _m in STATES_MODELS:
        _sol = f"Net.IsDCSolutionM {_model} netlist p v"
        STATEMENTS[f"states2_{_m}"] = {
            "schecked": f"NetCheck.Dev.checkSCert2G {STATES_MODELS[_m]} netlist ranges box "
                        "windows scert = true",
            "states": f"Net.AllStatesM {_model} " + _STATES[len("Net.AllStates "):],
            "count": _COUNT.replace("Net.IsDCSolution netlist p v", _sol)}
        KINDS[f"states2_{_m}"] = KINDS["states2"]
        DECLS[f"states2_{_m}"] = DECLS["states2"]

_HOLE = re.compile(r"\{(N|NX|K|DEV|DC|SRC)\}")


def _template_re(t: str):
    """The regex of a statement template: literal text, numerals for {N}/{NX}/{K} (backreferenced
    on repeats), a string literal without escapes for {DEV}."""
    out, seen, pos = [], set(), 0
    t = t.replace("{{", "\x00").replace("}}", "\x01")
    for m in _HOLE.finditer(t):
        out.append(re.escape(t[pos:m.start()]).replace("\x00", r"\{").replace("\x01", r"\}"))
        h = m.group(1)
        if h in seen:
            out.append(f"(?P={h})")
        else:
            seen.add(h)
            out.append(f"(?P<{h}>" + (r'"[A-Za-z0-9_]+"' if h == "DEV" else
                                      "[A-Z][A-Za-z0-9]*" if h == "DC" else "[0-9]+") + ")")
        pos = m.end()
    out.append(re.escape(t[pos:]).replace("\x00", r"\{").replace("\x01", r"\}"))
    return re.compile("".join(out))


# A Lean character literal: `'a'`, `'"'`, `'\''`, `'\n'`, `'\x41'`, `'\u{3b1}'`. Only where a
# `'` cannot be part of an identifier (`h'`, `x''`), i.e. not right after an identifier character.
_CHAR = re.compile(r"'(?:\\(?:[\\\"'nrt0]|x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]{1,6}\})|[^\\'\n])'")
# A raw string literal: `r"…"`, `r#"…"#`, … (no escapes; ends at `"` and as many `#`).
_RAW = re.compile(r'r(#*)"')


def _spans(text: str):
    """The masked spans of a Lean text, in order, as (kind, start, end): "comment" for a `--`
    line comment (to the newline) or a `/- … -/` block comment (nested; both ends included),
    "string" for the contents of an ordinary string literal (between the quotes; escapes
    included), "raw" for the contents of a raw literal `r#"…"#`. A character literal (`'"'`) is
    skipped as one token, so its quote never opens a string; a `'` or `r` right after an
    identifier character is part of the identifier. An unterminated comment or literal runs to
    the end. Found by regular-expression jumps, so a long certificate literal costs no Python
    loop per character."""
    i, n = 0, len(text)
    ident = lambda k: k > 0 and (text[k - 1].isalnum() or text[k - 1] in "_'!?.")
    while i < n:
        m = _SPECIAL.search(text, i)
        if not m:
            return
        i = m.start()
        c = text[i]
        if c == "'" and not ident(i):
            mc = _CHAR.match(text, i)
            i = mc.end() if mc else i + 1
        elif c == "r" and not ident(i) and _RAW.match(text, i):
            mr = _RAW.match(text, i)
            close = '"' + mr.group(1)
            j = text.find(close, mr.end())
            j = n if j < 0 else j
            yield "raw", mr.end(), j
            i = min(n, j + len(close))
        elif text.startswith("/-", i):
            j, depth = i + 2, 1
            while depth:
                mb = _BLOCK.search(text, j)
                if not mb:
                    j = n
                    break
                depth += 1 if mb.group() == "/-" else -1
                j = mb.end()
            yield "comment", i, j
            i = j
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            yield "comment", i, j
            i = j
        elif c == '"':
            j = i + 1
            while True:
                ms = _IN_STR.search(text, j)
                if not ms:
                    j = n
                    break
                if ms.group() == "\\":
                    j = ms.end() + 1
                    continue
                j = ms.start()
                break
            j = min(j, n)
            yield "string", i + 1, j
            i = j + 1
        else:
            i += 1


_NOT_NL = re.compile(r"[^\n]")


def _mask(text: str, strings: bool = True) -> str:
    """The module text with every comment (`--` to the end of the line, `/- … -/`, nested) and,
    when `strings`, the contents of every string literal (escapes included; literals may span
    lines; raw literals `r#"…"#` too) replaced by spaces. A character literal (`'"'`) is skipped
    as one token, so its quote never opens a string. Newlines and every other character keep
    their position, so indices into the result are indices into `text`. An unterminated comment
    or string is masked to the end (Lean rejects such a file anyway). Tokens: `_spans`."""
    out, pos = [], 0
    for kind, a, b in _spans(text):
        if kind != "comment" and not strings:
            continue
        out.append(text[pos:a])
        out.append(_NOT_NL.sub(" ", text[a:b]))
        pos = b
    out.append(text[pos:])
    return "".join(out)


def _strip(text: str) -> str:
    """The module text without comments and string-literal contents (positions kept)."""
    return _mask(text)


_THM = re.compile(r"^theorem[ \t]+(\S+)[ \t]*:", re.M)


def statements(text: str) -> dict:
    """theorem name -> its statement (between `theorem <name> :` at the start of a line and the
    next `:=`), whitespace normalised. Headers and the `:=` are found outside comments and
    string literals (so a decoy inside a certificate string is not a theorem); the statement
    text keeps its string literals (the UGF device name)."""
    code, keep = _mask(text), _mask(text, strings=False)
    out = {}
    for m in _THM.finditer(code):
        end = code.find(":=", m.end())
        if end >= 0:
            out.setdefault(m.group(1), " ".join(keep[m.end():end].split()))
    return out


_KEYWORDS = re.compile(r"(?<![\w.'])(?:def|theorem|lemma|abbrev|structure|inductive|class|example|"
                       r"instance|opaque|axiom|mutual|universe|variable|section|initialize|"
                       r"noncomputable|private|protected|partial|unsafe)(?![\w'])")


# Commands that change how later text elaborates without declaring anything the declaration
# scan would count: notations and operators (a `(priority := high)` infix could redefine `≤`
# inside a statement), name aliases and exports, opens, options, attributes, syntax and
# elaborator extensions, evaluation commands. No generated module uses any of them; checked on
# the masked text, so a word inside a comment or a string literal does not count.
_BANNED_CMDS = re.compile(r"(?<![\w.'])(?:infix|infixl|infixr|prefix|postfix|notation|notation3|"
                          r"export|alias|open|set_option|attribute|syntax|macro|macro_rules|"
                          r"elab|elab_rules|declare_syntax_cat|binder_predicate|unif_hint|"
                          r"local|scoped|omit|include|run_cmd|run_elab|run_meta|run_tac|"
                          r"by_elab|implemented_by|extern|sorry|deriving)(?![\w'])|#[a-z]")


# The fields a generated netlist may set (`def netlist : NetCheck.Netlist n r nx where`, one
# `  <field> := …` line each, continuation lines indented further). Not listed, so refused:
# `vtOff` (spec §16: no module kind states it), and `resx`, `diodes` outside BRANCH_FIELDS.
# the spec §16/§17 fields a kind's netlist may set: the dead check with branches takes ranged
# resistors and diodes (`checkDeadX`), the DC module of a deck with diodes only diodes
# (`checkCertX` is sound without vt0 offsets; `prove` refuses ranged element values)
BRANCH_FIELDS = {"deadx": ("resx", "diodes"),
                 # the DC check with extra branches is sound with vt0 and gain-factor offsets
                 # (checkCertX_soundM / checkCertXW_soundM on the X semantics, pAt); these fields
                 # are refused in every other kind (diffwin review 2: a module with them must be
                 # stated over IsDCSolutionX)
                 "dcx": ("diodes", "vtOff", "betaOff", "resx"),
                 "dcxw": ("diodes", "vtOff", "betaOff", "resx"),
                 # gain with offsets: offsets only (checkGCertX refuses resx and diodes)
                 "gainx": ("vtOff", "betaOff"), "gainx_loop": ("vtOff", "betaOff")}
# betaOff scales the model's slot 0 (µCox); it means a gain-factor change only for a model with
# `Net.DevModel.Slot0Gain` (AnalogLean/Net/Dev/BetaScale.lean). The X kinds
# pin `Net.level1tModel`; this table names the models with the lemma.
SLOT0GAIN_MODELS = {"Net.level1tModel": "Net.level1tModel_slot0Gain",
                    "Net.Dev.Level1Lin.model": "Net.level1lin_slot0Gain",
                    "Net.Dev.Level1BD.model": "Net.level1bd_slot0Gain"}
X_MOS_MODEL = {"dcx": "Net.level1tModel", "dcxw": "Net.level1tModel",
               "gainx": "Net.level1tModel", "gainx_loop": "Net.level1tModel",
               "deadx": "Net.level1tModel"}
NETLIST_FIELDS = {"nodeNames", "rails", "techN", "techP", "T0", "elems", "ovN", "ovP", "coxN",
                  "coxP", "modelN", "modelP"}


def netlist_problems(module: str, code: str, kind: str, keep: str = None) -> list:
    """The netlist of a module must be the generated `where` literal: header
    `def netlist : NetCheck.Netlist <n> <r> <nx> where`, then field lines `  <field> := …` with
    fields from NETLIST_FIELDS, each at most once, and continuation lines indented by four or more
    spaces; no `with`, no `.mk` (an anonymous constructor or a structure update could set a field
    without naming it). `resx`/`diodes` only in the kinds of BRANCH_FIELDS (deadx: both;
    dcx: diodes), `vtOff` in none. A level1t module may not set modelN/modelP (level1t reads no model
    parameter, so the lists would be ignored by the statement). `code` is the stripped text;
    `keep` the text with comments masked and string literals kept, at the same positions (the
    model name of a `(.named "…")` tag is read from it; default `code`)."""
    out = []
    m = re.search(r"^def netlist\b[^\n]*$", code, re.M)
    if not m:
        return [f"{module}: no `def netlist` at the start of a line"]
    if not re.fullmatch(r"def netlist : NetCheck\.Netlist \d+ \d+ \d+ where[ \t]*", m.group(0)):
        out.append(f"{module}: the netlist is not a generated `where` literal: "
                   f"{m.group(0).strip()[:80]}")
    end = re.compile(r"^\S", re.M).search(code, m.end() + 1)
    body = code[m.end():end.start() if end else len(code)]
    kbody = (keep if keep is not None else code)[m.end():end.start() if end else len(code)]
    if re.search(r"(?<![\w.])with\b|\.mk\b|\bmk\b", body):
        out.append(f"{module}: the netlist uses `with` or `.mk` (a field could be set without "
                   "being named)")
    seen = set()
    for line in body.split("\n"):
        if not line.strip() or line.startswith("    "):
            continue
        f = re.match(r"  ([A-Za-z_][A-Za-z0-9_]*) := ", line)
        if not f:
            out.append(f"{module}: a netlist line that is not `  <field> := …`: {line.strip()[:60]}")
            continue
        name = f.group(1)
        if name in ("vtOff", "betaOff", "resx", "diodes") and \
                name not in BRANCH_FIELDS.get(kind, ()):
            out.append(f"{module}: a {kind} module whose netlist sets {name} (spec §16/§17): "
                       "only a module over the X semantics (IsDCSolutionX; kinds "
                       f"{sorted(k for k, v in BRANCH_FIELDS.items() if name in v)}) may, every "
                       "other check requires an empty list (plainVals)")
        elif name == "betaOff" and X_MOS_MODEL.get(kind) not in SLOT0GAIN_MODELS:
            out.append(f"{module}: betaOff over a MOS model without the Slot0Gain lemma "
                       "(it would not be a gain-factor offset)")
        elif name not in NETLIST_FIELDS and name not in ("vtOff", "betaOff", "resx", "diodes"):
            out.append(f"{module}: the netlist sets an unknown field `{name}`")
        elif name in seen:
            out.append(f"{module}: the netlist sets `{name}` twice")
        elif name in ("modelN", "modelP") and kind not in DEV_MODELS and \
                not is_fitpvt(kind):
            out.append(f"{module}: a {kind} module (level1t) whose netlist sets modelN/modelP: "
                       "level1t reads no model parameter (nq = 0), so the lists would be ignored "
                       "by the statement; only a device-model module may carry them")
        seen.add(name)
    # MOS card tags: the reference record accepts any tag, so a reference
    # module must carry `.level1t` on every card; a device-model module carries `(.named "…")`,
    # whose name its record checks (`Netlist.tagsOk` in `layoutOk`). The audit pins the exact
    # name of the kind's model: the states v2 check (`layoutOkS`) reads no tag
    if kind in DEV_MODELS:
        mname = next(m for m in MODELS if kind.endswith("_" + m))
        want, tag = re.escape(f'(.named "{mname}")'), f'(.named "{mname}")'
    elif kind in FIT_KINDS:             # spec §18.2: the fit check requires `tagsOk (.named "fit")`
        want, tag = re.escape('(.named "fit")'), '(.named "fit")'
    elif is_fitpvt(kind):               # spec §18.8: `(.named "fitpvt")` on every card
        want, tag = re.escape('(.named "fitpvt")'), '(.named "fitpvt")'
    else:
        want, tag = r"\.level1t", ".level1t"
    # every `mos` token must be a leading-dot card: a qualified or bare constructor
    # (`NetCheck.Elem.mos`, `@Elem.mos`, `mos` under an `open`) would escape the card pin
    for mm in re.finditer(r"\bmos\b", body):
        i = mm.start()
        prev2 = body[i - 2] if i >= 2 else " "
        if not (i >= 1 and body[i - 1] == "." and not (prev2.isalnum() or prev2 in "._'")):
            out.append(f"{module}: a MOS constructor that is not a leading-dot `.mos` card: "
                       f"{body[max(0, mm.start() - 20):mm.start() + 20].strip()}")
    for mm in re.finditer(r"(?<![\w.])\.mos\b", body):
        if not re.match(r'\.mos[ \t]+"[^"\n]*"[ \t]+' + want + r"[ \t]", kbody[mm.start():]):
            out.append(f"{module}: a MOS card whose model tag is not {tag}: "
                       f"{kbody[mm.start():mm.start() + 40].strip()}")
    return out


def _def_body(code: str, name: str) -> str:
    """The text of `def <name>` up to the next line that starts in column 0 ('' if absent)."""
    m = re.search(r"^def " + name + r"\b[^\n]*$", code, re.M)
    if not m:
        return ""
    end = re.compile(r"^\S", re.M).search(code, m.end() + 1)
    return code[m.end():end.start() if end else len(code)]


_NODE = r"(?:\.gnd|\(\.(?:rail|free)[ \t]+\d+\))"


def source_index_problems(module: str, code: str, defs_want) -> list:
    """The gain spec's transfer index and the solve spec's `free`/`ref` are bare
    external-parameter indices; the semantics does not require them to name a source (a ranged
    `λ0` or model parameter is also an external parameter), the checker does (`modelFree`). The
    audit pins it on the text: each such index must be the `.ext k` of a rail or a current source
    of the netlist literal. Fail-closed: a `kind`, `free` or `ref` field not in the generated form
    is a problem. `code` is the stripped text."""
    out = []
    net = _def_body(code, "netlist")
    rails = re.search(r"^  rails :=(.*?)(?=^  \S)", net + "\n  end", re.M | re.S)
    srcs = set(int(k) for k in re.findall(r"\(\.ext[ \t]+(\d+)\)", rails.group(1))) if rails else set()
    srcs |= set(int(k) for k in re.findall(
        r'\.isrc[ \t]+"[^"\n]*"[ \t]+' + _NODE + r"[ \t]+" + _NODE + r"[ \t]+\(\.ext[ \t]+(\d+)\)", net))
    want = []
    if "gainSpec" in defs_want:
        g = _def_body(code, "gainSpec")
        km = re.search(r"^  kind :=[ \t]*(.*?)[ \t]*$", g, re.M)
        if not km or not re.fullmatch(r'\.loop "[^"\n]*"|\.transfer \d+ \d+', km.group(1)):
            out.append(f"{module}: gainSpec.kind is not `.loop \"<MOS>\"` or `.transfer <k> <node>`: "
                       f"{km.group(1)[:60] if km else '(missing)'}")
        elif km.group(1).startswith(".transfer"):
            want.append(("gainSpec.kind (transfer source)", int(km.group(1).split()[1])))
    if "bwSpec" in defs_want:
        f = bwspec_fields(code)
        if f is not None:
            want.append(("bwSpec.src", f["src"]))
    if "solveSpec" in defs_want:
        sv = _def_body(code, "solveSpec")
        for fld in ("free", "ref"):
            fm = re.search(r"^  " + fld + r" :=[ \t]*(\S*)[ \t]*$", sv, re.M)
            if not fm or not fm.group(1).isdigit():
                out.append(f"{module}: solveSpec.{fld} is not a numeral: "
                           f"{fm.group(1)[:40] if fm else '(missing)'}")
            else:
                want.append((f"solveSpec.{fld}", int(fm.group(1))))
    for what, k in want:
        if k not in srcs:
            out.append(f"{module}: {what} is external parameter {k}, which is not the value of a "
                       f"rail or current source of the netlist (sources: {sorted(srcs)}; "
                       "the statement does not require it, only the checker does)")
    return out


def srcfree_problems(module: str, code: str) -> list:
    """Gain with offsets: a transfer-gain module carries
    `theorem srcfree : netlist.offUses <src> = false := by decide` with <src> the gain spec's
    transfer source (the statement's template fixes the form, this pins the numeral; the value
    audit recomputes offUses from the printed offset expressions)."""
    g = _def_body(code, "gainSpec")
    km = re.search(r"^  kind :=[ \t]*\.transfer (\d+) \d+[ \t]*$", g, re.M)
    sm = re.search(r"^theorem srcfree : netlist\.offUses (\d+) = false :=[ \t]*\n"
                   r"[ \t]+by decide[ \t]*$", code, re.M)
    if not km:
        return [f"{module}: a gain-with-offsets module with `srcfree` but no `.transfer` gainSpec"]
    if not sm:
        return [f"{module}: srcfree is not `theorem srcfree : netlist.offUses <k> = false :=` "
                "followed by `by decide` (a kernel decision, no native axiom)"]
    if sm.group(1) != km.group(1):
        return [f"{module}: srcfree is about external parameter {sm.group(1)}, the gain's source "
                f"is {km.group(1)}"]
    return []


_BWF = ("src", "out", "f", "a", "b")


def bwspec_fields(code: str):
    """`def bwSpec : NetCheck.BWSpec n nx where` with one `  <field> := <value>` line per field
    of _BWF in order (src, out numerals; f, a, b `(p / q : Rat)`): {field: int or Fraction}, or
    None when it is not of that form (the emitter's form)."""
    m = re.search(r"^def bwSpec : NetCheck\.BWSpec \d+ \d+ where[ \t]*\n((?:  .*\n?){5})", code,
                  re.M)
    if not m:
        return None
    out = {}
    for line, f in zip(m.group(1).splitlines(), _BWF):
        if f in ("src", "out"):
            v = re.fullmatch(rf"  {f} := (\d+)[ \t]*", line)
            if not v:
                return None
            out[f] = int(v.group(1))
        else:
            v = re.fullmatch(rf"  {f} := \((-?\d+) / (\d+) : Rat\)[ \t]*", line)
            if not v or int(v.group(2)) == 0:
                return None
            out[f] = Fraction(int(v.group(1)), int(v.group(2)))
    return out


def bwspec_text_problems(module: str, code: str) -> list:
    """The bandwidth spec on the text: f > 0, 0 < a ≤ 1, b ≥ 1 (at ω = 0 |H| = |z₀|, so other
    values make the statement false; the checker refuses the same; the audit does not rest on it); `out` a free node of the netlist;
    `bwSpec : NetCheck.BWSpec n nx` with the netlist's n and nx."""
    f = bwspec_fields(code)
    if f is None:
        return [f"{module}: bwSpec is not the generated `where` literal (src, out numerals; f, a, "
                "b rationals, in that order)"]
    out = []
    if f["f"] <= 0:
        out.append(f"{module}: bwSpec.f = {f['f']} Hz is not positive")
    if f["a"] <= 0:
        out.append(f"{module}: bwSpec.a = {f['a']} is not positive (the droop bound says nothing)")
    if f["a"] > 1:
        out.append(f"{module}: bwSpec.a = {f['a']} > 1 (a droop bound above the DC gain)")
    if f["b"] < 1:
        out.append(f"{module}: bwSpec.b = {f['b']} < 1 (a peaking bound below the DC gain)")
    net = re.search(r"^def netlist : NetCheck\.Netlist (\d+) \d+ (\d+) where", code, re.M)
    hd = re.search(r"^def bwSpec : NetCheck\.BWSpec (\d+) (\d+) where", code, re.M)
    if net and hd and hd.groups() != net.groups():
        out.append(f"{module}: bwSpec is over BWSpec {hd.group(1)} {hd.group(2)}, the netlist has "
                   f"{net.group(1)} nodes and {net.group(2)} external parameters")
    if net and f["out"] >= int(net.group(1)):
        out.append(f"{module}: bwSpec.out = {f['out']} is not a free node (n = {net.group(1)})")
    return out


def shape_problems(module: str, text: str, kind: str) -> list:
    """Problems with the declarations and theorem statements of a module of the given kind."""
    out = []
    defs_want, thms_want = DECLS[kind]
    code = _strip(text)
    decl = re.compile(r"^[ \t]*(?:@\[|private\b|protected\b|noncomputable\b|partial\b|unsafe\b|"
                      r"def\b|theorem\b|lemma\b|abbrev\b|structure\b|inductive\b|class\b|"
                      r"example\b|instance\b|opaque\b|axiom\b|mutual\b|universe\b|"
                      r"variable\b|section\b|deriving\b|initialize\b|local\b|scoped\b)", re.M)
    for m in _KEYWORDS.finditer(code):
        ls = code.rfind("\n", 0, m.start()) + 1
        if code[ls:m.start()].strip():
            out.append(f"{module}: a declaration keyword not at the start of a line: "
                       f"{' '.join(code[ls:m.end() + 40].split())[:80]}")
    for m in _BANNED_CMDS.finditer(code):
        ls = code.rfind("\n", 0, m.start()) + 1
        out.append(f"{module}: a command or attribute no generated module uses: "
                   f"`{m.group(0)}` in {' '.join(code[ls:m.end() + 40].split())[:80]}")
    defs, thms = [], []
    for m in decl.finditer(code):
        end = code.find("\n", m.start())
        line = code[m.start():end if end >= 0 else len(code)]
        d = re.match(r"(def|theorem) ([A-Za-z_][A-Za-z0-9_.]*)", line.strip())
        if not d or line[:len(line) - len(line.lstrip())]:
            out.append(f"{module}: declaration not of the generated form: {line.strip()[:80]}")
            continue
        (defs if d.group(1) == "def" else thms).append(d.group(2))
    if is_fitpvt(kind):
        # the fixed definitions plus the generated fit table's (fit_def_problems pins the
        # exact set: every one named by `fits` or by a `fitK`, nothing else)
        gen = sorted(d for d in defs if d not in defs_want)
        bad = [d for d in gen if not FITPVT_DEF.fullmatch(d)]
        if bad:
            out.append(f"{module}: definitions {bad} are neither {sorted(defs_want)} nor generated "
                       f"fit-table definitions `fitK`, `fitK_g0|d0|b0|tJ` ({kind})")
        if sorted(d for d in defs if d in defs_want) != sorted(defs_want) or \
                len(defs) != len(set(defs)):
            out.append(f"{module}: definitions {sorted(d for d in defs if d in defs_want)} (each "
                       f"once), expected {sorted(defs_want)} ({kind})")
        out += fit_def_problems(module, code, [d for d in gen if d not in bad])
    elif sorted(defs) != sorted(defs_want):
        out.append(f"{module}: definitions {sorted(defs)}, expected {sorted(defs_want)} ({kind})")
    if sorted(thms) != sorted(thms_want):
        out.append(f"{module}: theorems {sorted(thms)}, expected {sorted(thms_want)} ({kind})")
    if "netlist" in defs_want:   # a deadpair module reads another module's (audited) netlist
        out += netlist_problems(module, code, kind, _mask(text, strings=False))
    if (kind == "ugf" or kind.startswith("ugf_")) and re.search(r"\bcox[NP]\s*:=", code):
        out.append(f"{module}: an S1 UGF module (checkUCert, MeetsUGF) whose netlist sets coxN/coxP: "
                   "S1 ignores the Meyer capacitance, so the module would not state it (S2 needs "
                   "checkUCert2 and MeetsUGF2)")
    out += states_box_problems(module, code, kind)
    if kind in FIT_KINDS:
        out += fit_text_problems(module, code, _mask(text, strings=False))
    if is_fitpvt(kind):
        out += fit_text_problems(module, code, _mask(text, strings=False), models=True)
        out += model_list_problems(module, code)
        if kind in FITPVT_KINDS:        # a sharded module's imports: sharded_file_problems
            out += pvt_import_problems(module, text, kind)
        else:
            out += pvt_shard_problems(module, text, int(kind.rsplit("_", 1)[1]))
    if "wins" in DECLS[kind][0]:
        out += wins_text_problems(module, code)
    if "gainSpec" in defs_want or "solveSpec" in defs_want or "bwSpec" in defs_want:
        out += source_index_problems(module, code, defs_want)
    if kind == "gainx":
        out += srcfree_problems(module, code)
    if "bwSpec" in defs_want:
        out += bwspec_text_problems(module, code)
    st = statements(text)
    for name, tmpl in STATEMENTS[kind].items():
        if name not in st:
            out.append(f"{module}.{name}: no statement found (a {kind} module states it as "
                       f"`theorem {name} : … :=` at the start of a line)")
        elif not _template_re(tmpl).fullmatch(st[name]):
            out.append(f"{module}.{name}: the statement is not the {kind} form: {st[name][:160]}")
    return out


def _intervals(lit: str) -> list:
    """The bracket structure of a `List Interval` or `List (List Interval)` literal: a list of
    interval counts per inner list (one entry for a flat list), or None if it is not of the
    generated form."""
    lit = "".join(lit.split())
    if not (lit.startswith("[") and lit.endswith("]")):
        return None
    body = lit[1:-1]
    if body.startswith("["):
        inner = re.findall(r"\[([^\[\]]*)\]", body)
        if ",".join(f"[{x}]" for x in inner) != body:
            return None
        return [x.count("⟨") for x in inner]
    return [body.count("⟨")] if "[" not in body else None


def states_box_problems(module: str, code: str, kind: str) -> list:
    """`NetSound.States.boxF n B` reads node i of `B` as `B.getD i ⟨0, 0⟩`, so a
    box or window list shorter than the netlist's node count would put the default ⟨0, 0⟩ into
    the trusted statement. The checker refuses such lists (structure check); the audit pins it
    too: `box` and every window list `n` intervals, `n` the netlist's free-node count, the same
    `n` as the statement's `Fin n`."""
    sliced = kind.startswith("confine_sliced_")
    if sliced:
        lists = (("box", True),) + tuple((f"region_{i}", True)
                                         for i in range(int(kind.rsplit("_", 1)[1])))
    else:
        lists = ((("box", True), ("region", True)) if kind == "confine" else
                 (("box", True), ("windows", False)))
    if kind not in ("states", "states2", "confine") and not kind.startswith("states2_") \
            and not sliced and not kind.startswith("states3s_"):
        return []
    out = []
    m = re.search(r"^def netlist\s*:\s*NetCheck\.Netlist\s+(\d+)\s", code, re.M)
    if not m:
        return [f"{module}: no `def netlist : NetCheck.Netlist n …` (states box audit)"]
    n = int(m.group(1))
    if (kind == "confine" or sliced) and n == 0:
        return [f"{module}: a confinement module over a netlist with no free node (the claim "
                "would be trivial)"]
    for name, flat in lists:
        d = re.search(rf"^def {name}\s*:[^\n]*:=\s*(\[.*?\])\s*(?=^\S|\Z)", code, re.M | re.S)
        counts = _intervals(d.group(1)) if d else None
        if counts is None or (flat and len(counts) != 1):
            out.append(f"{module}: `{name}` is not a literal list of the generated form")
        elif any(c != n for c in counts):
            out.append(f"{module}: `{name}` has {counts} interval(s) per box, the netlist {n} free "
                       "nodes (boxF would fill the rest with ⟨0, 0⟩)")
    for fin in re.findall(r"\bFin (\d+)\b", code):
        if int(fin) != n:
            out.append(f"{module}: `Fin {fin}` in a statement, the netlist has {n} free nodes")
            break
    for bf in re.findall(r"\bNetSound\.States\.boxF (\d+)\b", code):
        if int(bf) != n:
            out.append(f"{module}: `boxF {bf}` in a statement, the netlist has {n} free nodes")
            break
    if kind == "confine" and not out:
        out += confine_region_problems(module, code)
    if sliced and not out:
        out += sliced_region_problems(module, code, int(kind.rsplit("_", 1)[1]))
    if kind.startswith("states3s_"):
        out += shard_list_problems(module, code, int(kind.rsplit("_", 1)[1]))
    return out


_IV = re.compile(r"⟨\((-?\d+) / (\d+) : Rat\), \((-?\d+) / (\d+) : Rat\)⟩")


def _ivs(code: str, name: str):
    """The intervals of the flat `List Interval` literal `def <name>` as Fractions, or None."""
    d = re.search(rf"^def {name}\s*:[^\n]*:=\s*(\[.*?\])\s*(?=^\S|\Z)", code, re.M | re.S)
    if not d:
        return None
    lit = " ".join(d.group(1).split())
    ivs = [(Fraction(int(a), int(b)), Fraction(int(c), int(e))) for a, b, c, e in _IV.findall(lit)]
    if "[" + ", ".join(m.group(0) for m in _IV.finditer(lit)) + "]" != lit:
        return None
    return ivs


def confine_region_problems(module: str, code: str) -> list:
    """`Net.Confined` holds for any region that contains every solution in the box, so the
    theorem says something only where the region is narrower than the box. The audit pins what
    the module docstring says: `region` equals `box` at every node but the confined
    ones, and at a confined node it lies inside the box and is strictly narrower (else the claim
    there is empty or the region reaches outside the box)."""
    box, reg = _ivs(code, "box"), _ivs(code, "region")
    if box is None or reg is None:
        return [f"{module}: `box` or `region` is not a literal list of rational intervals"]
    out, narrowed = [], 0
    for i, ((bl, bh), (rl, rh)) in enumerate(zip(box, reg)):
        if (rl, rh) == (bl, bh):
            continue
        if not (bl <= rl <= rh <= bh):
            out.append(f"{module}: region node {i} [{rl}, {rh}] is not inside box [{bl}, {bh}]")
        else:
            narrowed += 1
    if not out and narrowed == 0:
        out.append(f"{module}: `region` equals `box` (the confinement claim would be empty)")
    return out


def sliced_region_problems(module: str, code: str, k: int) -> list:
    """Sliced confinement: `Net.ConfinedSliced` asks each slice to differ from the
    box at SOME node, so one slice could confine the output and another an unrelated node. The
    audit pins: at least one slice; every region inside the box; every slice confines the same
    set of nodes (those where it differs from the box), and is strictly narrower than the box at
    each of them (its interval differs from the box's there)."""
    if k == 0:
        return [f"{module}: a sliced confinement module with no slice"]
    box = _ivs(code, "box")
    regs = [_ivs(code, f"region_{i}") for i in range(k)]
    if box is None or any(r is None for r in regs):
        return [f"{module}: `box` or a `region_k` is not a literal list of rational intervals"]
    out, sets = [], []
    for i, reg in enumerate(regs):
        nodes = set()
        for j, ((bl, bh), (rl, rh)) in enumerate(zip(box, reg)):
            if (rl, rh) == (bl, bh):
                continue
            if not (bl <= rl <= rh <= bh):
                out.append(f"{module}: region_{i} node {j} [{rl}, {rh}] is not inside box "
                           f"[{bl}, {bh}]")
            nodes.add(j)
        if not nodes:
            out.append(f"{module}: region_{i} equals `box` (that slice would claim nothing)")
        sets.append(nodes)
    if not out and any(s != sets[0] for s in sets):
        out.append(f"{module}: the slices confine different node sets "
                   f"{[sorted(s) for s in sets]} (every slice must confine the same "
                   "nodes)")
    return out


# fitted devices (spec §18): kind gain_fit, the gain module over a fit table. Its
# theorem quantifies over every device family meeting the table's bands (`Net.FitsAllF`; the
# template of AnalogLean/Net/Dev/LocalFit.lean with `MeetsGainF`); `fits` is the one extra def.
FIT_KINDS = ("gain_fit",)        # `prove` refuses a DC fit module: no dc_fit kind
KINDS["gain_fit"] = ("gain", "gchecked")
DECLS["gain_fit"] = ({"netlist", "ranges", "spec", "gainSpec", "fits", "gcert"},
                     {"gchecked", "gain"})
STATEMENTS["gain_fit"] = {
    "gchecked": "NetCheck.Dev.Fit.checkGCert fits netlist ranges spec gainSpec gcert = true",
    "gain": ("(∃ p : Net.Params {NX}, p.In ranges) ∧ "
             "(∃ D : Net.DevFam, Net.FitsAllF ranges fits D) ∧ "
             "∀ D : Net.DevFam, Net.FitsAllF ranges fits D → ∀ p : Net.Params {NX}, "
             "p.In ranges → ∃ v : Fin {N} → ℝ, Net.IsDCSolutionF netlist D p v ∧ "
             "Net.MeetsWindowsF netlist spec fits p v ∧ "
             "(∀ v' : Fin {N} → ℝ, Net.IsDCSolutionF netlist D p v' → "
             "(∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧ "
             "Net.MeetsGainF netlist gainSpec D p v")}


def fit_text_problems(module: str, code: str, keep: str, models: bool = False) -> list:
    """Fitted modules (fit audit rules 5 and 9): MOS card names unique (two cards of one name
    would share one device function, `fitsOf` reads every entry of the name); `spec.rads` a
    literal list of exactly n radii (`Spec.rad` reads 0 for a missing entry, which makes the
    uniqueness clause trivial at that node)."""
    out = []
    m = re.search(r"^def netlist\s*:\s*NetCheck\.Netlist\s+(\d+)\s", code, re.M)
    n = int(m.group(1)) if m else None
    names = re.findall(r'(?<![\w.])\.mos[ \t]+"([^"\n]*)"', keep)
    dup = sorted({x for x in names if names.count(x) > 1})
    if dup:
        out.append(f"{module}: MOS card names {dup} used more than once (one device function per "
                   "name; fit audit rule 5)")
    if not models and re.search(r"^  model[NP]\s*:=", code, re.M):
        out.append(f"{module}: the netlist sets `modelN`/`modelP`; a fitted netlist has no model "
                   "parameters (fit audit rule 8)")
    r = re.search(r"^  rads := \[([^\]\n]*)\][ \t]*$", code, re.M)
    if r is None:
        out.append(f"{module}: `spec.rads` is not a literal list on one line (fit audit rule 9)")
    else:
        k = len(re.findall(r"\(-?\d+ / \d+ : Rat\)", r.group(1)))
        if n is None or k != n:
            out.append(f"{module}: `spec.rads` has {k} radii, the netlist {n} free nodes "
                       "(Spec.rad reads 0 for a missing entry; fit audit rule 9)")
    return out


# PVT-box fitted devices (spec §18.8; trusted text: the Lean definitions of
# AnalogLean/Net/Dev/LocalFit.lean, gen/net/prove.py `pvt_statement`): kinds dc_fitpvt and gain_fitpvt. The
# theorem quantifies over every process-indexed family meeting the table's bands over the whole
# box (`Net.FitsAllFP`). Besides the fixed definitions the module declares the fit table's own:
# one `fitK : NetCheck.FitDataC nx` per distinct fit and its `NetCheck.CPoly` values `fitK_g0`,
# `fitK_d0`, `fitK_b0`, `fitK_t0` … (their number varies with the table, so the list is read
# from the text and pinned exactly by fit_def_problems). The netlist carries `modelN`/`modelP`
# (each entry `.ext k` or `.const`; which externals, against the foundry's readers, is the
# value audit's rule A5).
FITPVT_KINDS = ("dc_fitpvt", "gain_fitpvt")
KINDS["dc_fitpvt"] = ("dc", "checked")
KINDS["gain_fitpvt"] = ("gain", "gchecked")
DECLS["dc_fitpvt"] = ({"netlist", "ranges", "spec", "fits", "cert"}, {"checked", "dc"})
DECLS["gain_fitpvt"] = ({"netlist", "ranges", "spec", "gainSpec", "fits", "gcert"},
                        {"gchecked", "gain"})
FITPVT_DEF = re.compile(r"fit(?:0|[1-9]\d*)(?:_(?:g0|d0|b0|t(?:0|[1-9]\d*)))?")
FITPVT_IMPORTS = {"dc_fitpvt": ("NetCheck", "NetCheck.Dev.FitPVT",
                                "AnalogLean.Net.Dev.FitPVTSound"),
                  "gain_fitpvt": ("NetCheck", "NetCheck.Dev.FitPVTGain",
                                  "AnalogLean.Net.Dev.FitPVTGainSound")}
_PVT_CORE = ("(∃ p : Net.Params {NX}, p.In ranges) ∧ "
             "(∃ D, Net.FitsAllFP ranges netlist fits D) ∧ "
             "∀ D : Net.DevFamP, Net.FitsAllFP ranges netlist fits D → ∀ p : Net.Params {NX}, "
             "p.In ranges → ∃ v : Fin {N} → ℝ, Net.IsDCSolutionFP netlist D p v ∧ "
             "Net.MeetsWindowsFC netlist spec fits p v ∧ ")
_PVT_ISO = ("∀ v' : Fin {N} → ℝ, Net.IsDCSolutionFP netlist D p v' → "
            "(∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v")
STATEMENTS["dc_fitpvt"] = {
    "checked": "NetCheck.Dev.FitPVT.checkCertC fits netlist ranges spec cert = true",
    "dc": _PVT_CORE + _PVT_ISO}
STATEMENTS["gain_fitpvt"] = {
    "gchecked": "NetCheck.Dev.FitPVT.checkGCertC fits netlist ranges spec gainSpec gcert = true",
    "gain": _PVT_CORE + "(" + _PVT_ISO + ") ∧ Net.MeetsGainFP netlist gainSpec D p v"}


def is_fitpvt(kind: str) -> bool:
    """A PVT-box kind: dc_fitpvt, gain_fitpvt, or a sharded gain module gain_fitpvts_K."""
    return kind in FITPVT_KINDS or kind.startswith("gain_fitpvts_")


# A sharded PVT-box gain module (`prove --shard K`, gen/net/prove.py write_pvt_shards): Base.lean
# (the inputs and the fit table), Part<i>.lean (`part_i` an NC2 text of one subtree, `ptree_i`
# its parse, `pchecked_i` the coordinate-fit gain tree check of it on its box), and the final
# file (`tree`, the splits above the parts with `split_j : splitOk …`, `conds`, `joined` through
# NetCheck.JoinFitPVT, and `gain`, the unsharded module's statement by
# NetSound.FitPVT.checkCoverGain_soundC). Audited: `gain` is the gain_fitpvt template; its axioms
# are the three standard ones plus exactly one native axiom of each pchecked_i, split_j and
# conds; every pchecked_i/split_j states the check on the box of its position in `tree`
# (pvt_shard_problems).
PVT_SHARD_BASE_IMPORTS = ("NetCheck", "NetCheck.Dev.FitPVTGain",
                          "AnalogLean.Net.Dev.FitPVTGainSound", "NetCheck.JoinFitPVT")
_PVT_EMPTY = "(NetCheck.GTree.leaf ⟨[], [], [], [], []⟩ ⟨[], [], []⟩)"


PVT_CERT_PIN = re.compile(r"^certificate: (\S+) sha256 ([0-9a-f]{64})$", re.M)


def pvt_cert_pin_problems(module: str, final: str, root: pathlib.Path = None) -> list:
    """A sharded PVT-box gain module's final file pins its whole certificate: exactly one header
    line `certificate: <Name>/cert.nc2 sha256 <hex>` (relative to the final file's directory),
    the file's bytes hashing to it. That `tree` is the certificate's parse is checked in Lean
    by the value audit (check_cert_values: `treecert`)."""
    root = root or ROOT
    head = re.match(r"/-\n(.*?)\n-/\n", final, re.S)
    pins = PVT_CERT_PIN.findall(head.group(1)) if head else []
    if len(pins) != 1:
        return [f"{module}: the final file's header has {len(pins)} `certificate: … sha256 …` "
                "lines, expected one"]
    rec, sha = pins[0]
    if rec != f"{module}/cert.nc2":
        return [f"{module}: the certificate pin names {rec}, expected {module}/cert.nc2"]
    p = root / "AnalogLeanCerts" / rec
    if not p.is_file():
        return [f"{module}: the pinned certificate {rec} does not exist"]
    import hashlib
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    if h.hexdigest() != sha:
        return [f"{module}: {rec}: sha256 differs from the final file's certificate pin"]
    return []


def pvt_sharded_kind(k: int) -> str:
    """Register (once) and return the kind of a sharded PVT-box gain module with k parts."""
    kind = f"gain_fitpvts_{k}"
    if kind in KINDS:
        return kind
    lemmas = [f"pchecked_{i}" for i in range(k)] + [f"split_{j}" for j in range(k - 1)] + \
        ["conds"]
    KINDS[kind] = (("gain",), {"gain": lemmas})
    DECLS[kind] = ({"netlist", "ranges", "spec", "gainSpec", "fits", "tree"} |
                   {f"part_{i}" for i in range(k)} | {f"ptree_{i}" for i in range(k)},
                   set(lemmas) | {"joined", "gain"})
    STATEMENTS[kind] = {
        "conds": "NetCheck.JoinFitPVT.coverCondsGain fits netlist ranges spec gainSpec = true",
        "joined": ("NetCheck.Dev.FitPVT.checkCoverGain fits netlist ranges spec gainSpec tree "
                   "= true"),
        "gain": STATEMENTS["gain_fitpvt"]["gain"]}
    return kind


def _gtree(term: str):
    """The `tree` term: `ptree_i` or `(NetCheck.GTree.split dim (cut) lo hi)`, as nested tuples
    ("leaf", i) / ("split", dim, cut, lo, hi); None if it is not of that form."""
    toks = re.findall(r"\(NetCheck\.GTree\.split|\(-?\d+\)|\d+|ptree_\d+|\)|\S+", term)
    pos = [0]

    def nxt():
        t = toks[pos[0]] if pos[0] < len(toks) else None
        pos[0] += 1
        return t

    def node(depth=0):
        t = nxt()
        if t is not None and re.fullmatch(r"ptree_\d+", t):
            return ("leaf", int(t[6:]))
        if t != "(NetCheck.GTree.split" or depth > 200:
            return None
        d, c = nxt(), nxt()
        if d is None or not re.fullmatch(r"\d+", d) or c is None or \
                not re.fullmatch(r"\(-?\d+\)", c):
            return None
        lo = node(depth + 1)
        hi = node(depth + 1) if lo is not None else None
        if hi is None or nxt() != ")":
            return None
        return ("split", int(d), int(c[1:-1]), lo, hi)
    t = node()
    return t if t is not None and pos[0] == len(toks) else None


def pvt_shard_problems(module: str, text: str, k: int) -> list:
    """A sharded PVT-box gain module: each `ptree_i` is the parse of `part_i` (failing to the
    empty leaf); `tree` uses every `ptree_0` … `ptree_{k-1}` once, left to right, joined by
    splits; `pchecked_i` checks `ptree_i` on the box of its position with the remaining split
    depth, and `split_j` (pre-order) states `splitOk` of the j-th split on its box. Read on
    the text with comments masked and string literals kept."""
    code = _mask(text)
    out = []
    for i in range(k):
        want = f"def ptree_{i} : NetCheck.GTree := (NetCheck.parseGCert part_{i}).getD {_PVT_EMPTY}"
        if not re.search(rf"^{re.escape(want)}[ \t]*$", code, re.M):
            out.append(f"{module}: `ptree_{i}` is not `(NetCheck.parseGCert part_{i}).getD "
                       "<empty leaf>`")
        if not re.search(rf"^def part_{i} : String := \"", code, re.M):
            out.append(f"{module}: `part_{i}` is not a string literal")
    m = re.search(r"^def tree : NetCheck\.GTree :=[ \t]*\n((?:  .*\n?)+)", code, re.M)
    tree = _gtree(" ".join(m.group(1).split())) if m else None
    if tree is None:
        return out + [f"{module}: `tree` is not a literal of `ptree_i` joined by "
                      "`NetCheck.GTree.split dim (cut)`"]
    leaves, splits = [], []

    def walk(t, path, box):
        if t[0] == "leaf":
            leaves.append((t[1], path, box))
            return
        _, d, c, lo, hi = t
        splits.append((path, box, d, c))
        walk(lo, path + "0", f"(NetCheck.lowerBox {box} {d} ({c}))")
        walk(hi, path + "1", f"(NetCheck.upperBox {box} {d} ({c}))")
    walk(tree, "", "(NetCheck.rootBox ranges)")
    if [i for i, _, _ in leaves] != list(range(k)):
        out.append(f"{module}: `tree` names the parts {[i for i, _, _ in leaves]} left to right, "
                   f"expected 0 … {k - 1} once each")
    st = statements(text)
    for i, path, box in leaves:
        want = (f"NetCheck.Dev.FitPVT.checkGTree fits netlist spec gainSpec "
                f"(NetCheck.Parse.maxSplits - {len(path)}) ptree_{i} {box} = true")
        if " ".join(st.get(f"pchecked_{i}", "").split()) != want:
            out.append(f"{module}.pchecked_{i}: not the check of ptree_{i} on its box in `tree` "
                       f"(expected `{want[:120]}…`)")
    for j, (path, box, d, c) in enumerate(splits):
        want = f"NetCheck.splitOk {box} {d} ({c}) = true"
        if " ".join(st.get(f"split_{j}", "").split()) != want:
            out.append(f"{module}.split_{j}: not `splitOk` of split {j} of `tree` (pre-order) on "
                       f"its box")
    return out


def decl_names(text: str, kind: str = None) -> set:
    """The definitions a module of the kind declares: DECLS[kind][0], and for a PVT-box module
    also its generated fit-table definitions (`fitK`, `fitK_g0|d0|b0|tJ`) as declared in the
    text (shape_problems requires that set to be exactly the one `fits` and the `fitK` name)."""
    kind = kind or kind_of(text)
    fixed = set(DECLS[kind][0])
    if not is_fitpvt(kind):
        return fixed
    found = re.findall(r"^def ([A-Za-z_][A-Za-z0-9_.]*)", _mask(text), re.M)
    return fixed | {d for d in found if FITPVT_DEF.fullmatch(d)}


_RATL = r"\(-?\d+ / [1-9]\d* : Rat\)"
_CPOLY = re.compile(r"\[(?:\(\(\[\d+(?:, \d+)*\] : List Nat\), " + _RATL + r"\)"
                    r"(?:, \(\(\[\d+(?:, \d+)*\] : List Nat\), " + _RATL + r"\))*)?\]")
_COORD = re.compile(r"\((?:\.temp|\(\.ext (\d+)\)), " + _RATL + ", " + _RATL + r"\)")


def fit_def_problems(module: str, code: str, gen: list) -> list:
    """A PVT-box module's fit table, on the stripped text: `def fits : NetCheck.FitTableC nx`
    a literal list of `("<card>", [fitK])` rows, one per MOS card of the netlist in deck order
    (one window per name); the fitK it names are fit0 … fit(F-1), each declared as the
    generated `where` literal (coords, g0/d0/b0 := fitK_g0/d0/b0, hg/hd/hb, terms over
    fitK_t0 … in order, the four bands); every fitK_* a one-line `NetCheck.CPoly` literal. The
    generated definitions `gen` must be exactly the ones so named: an unreferenced or a missing
    one fails."""
    out = []
    net = re.search(r"^def netlist : NetCheck\.Netlist (\d+) (\d+) (\d+) where", code, re.M)
    if not net:
        return [f"{module}: no generated netlist header (fit table audit)"]
    nx = int(net.group(3))
    cards = re.findall(r'(?<![\w.])\.mos[ \t]+"([^"\n]*)"', _def_body(code, "netlist"))
    m = re.search(r"^def fits : NetCheck\.FitTableC (\d+) := \[[ \t]*\n((?:  .*\n?)*)", code,
                  re.M)
    if not m:
        return out + [f"{module}: `fits` is not `def fits : NetCheck.FitTableC nx := [` with its "
                      "rows on the following lines"]
    if int(m.group(1)) != nx:
        out.append(f"{module}: `fits` is a FitTableC {m.group(1)}, the netlist has nx = {nx}")
    body = "[" + " ".join(m.group(2).split())
    # the card names were masked to spaces: read them from the row count and order, the names
    # themselves are compared by the value audit (Lean prints them)
    rows = re.findall(r'\("[^"\n]*", \[(fit(?:0|[1-9]\d*))\]\)', body)
    if not re.fullmatch(r'\[\("[^"\n]*", \[fit\d+\]\)(?:, \("[^"\n]*", \[fit\d+\]\))*\]', body):
        out.append(f"{module}: `fits` is not a literal list of `(\"<card>\", [fitK])` rows")
    if len(rows) != len(cards):
        out.append(f"{module}: `fits` has {len(rows)} rows, the netlist {len(cards)} MOS cards "
                   "(one window per card, rule A7)")
    nfit = len(set(rows))
    if sorted(set(rows), key=lambda r: int(r[3:])) != [f"fit{k}" for k in range(nfit)]:
        out.append(f"{module}: `fits` names {sorted(set(rows))}, expected fit0 … fit{nfit - 1}")
    want = set()
    for k in range(nfit):
        name = f"fit{k}"
        want |= {name, f"{name}_g0", f"{name}_d0", f"{name}_b0"}
        d = re.search(rf"^def {name} : NetCheck\.FitDataC (\d+) where[ \t]*\n((?:  .*\n?)*)",
                      code, re.M)
        if not d:
            out.append(f"{module}: `{name}` is not `def {name} : NetCheck.FitDataC nx where`")
            continue
        if int(d.group(1)) != nx:
            out.append(f"{module}: `{name}` is a FitDataC {d.group(1)}, the netlist has nx = {nx}")
        lines = d.group(2).rstrip("\n").split("\n")
        fields = [re.match(r"  (\w+) := (.*)$", ln) for ln in lines if not ln.startswith("    ")]
        order = ["coords", "g0", "d0", "b0", "hg", "hd", "hb", "terms", "epsI", "epsGm",
                 "epsGds", "epsGmb"]
        if None in fields or [f.group(1) for f in fields] != order:
            out.append(f"{module}: `{name}`'s fields are not {order}, one per line")
            continue
        f = {x.group(1): x.group(2).strip() for x in fields}
        co = f["coords"]
        cs = list(_COORD.finditer(co))
        if not (co.startswith("[") and co.endswith("]")) or \
                ", ".join(c.group(0) for c in cs) != co[1:-1] or not cs:
            out.append(f"{module}: `{name}.coords` is not a literal list of (.temp | (.ext k), "
                       "mid, half)")
        elif any(c.group(1) is not None and int(c.group(1)) >= nx for c in cs):
            out.append(f"{module}: `{name}.coords` names an external parameter past nx = {nx}")
        for x in ("g0", "d0", "b0"):
            if f[x] != f"{name}_{x}":
                out.append(f"{module}: `{name}.{x}` is `{f[x][:40]}`, expected `{name}_{x}`")
        for x in ("hg", "hd", "hb", "epsI", "epsGm", "epsGds", "epsGmb"):
            if not re.fullmatch(_RATL, f[x]):
                out.append(f"{module}: `{name}.{x}` is not a rational literal")
        tl = " ".join((f["terms"] + " " + " ".join(ln.strip() for ln in lines
                                                    if ln.startswith("    "))).split()) \
            .replace("[ ", "[", 1)
        ts = re.findall(r"\(\((\d+), (\d+), (\d+)\), (" + name + r"_t\d+)\)", tl)
        tw = [f"{name}_t{j}" for j in range(len(ts))]
        if tl != "[" + ", ".join(f"(({a}, {b}, {c}), {t})" for a, b, c, t in ts) + "]" \
                or [t[3] for t in ts] != tw or not ts:
            out.append(f"{module}: `{name}.terms` is not the literal [((i, j, k), {name}_t0), …] "
                       "in order")
        want |= set(tw)
    for d in gen:
        if d not in want:
            out.append(f"{module}: `def {d}` is not part of the fit table `fits` names (a "
                       "generated definition nothing reads)")
    for d in sorted(want - set(gen)):
        if not re.fullmatch(r"fit\d+", d):
            out.append(f"{module}: `{d}` is named by the table but not declared")
    for d in gen:
        if re.fullmatch(r"fit\d+", d):
            continue
        lm = re.search(rf"^def {d} : NetCheck\.CPoly := (.*)$", code, re.M)
        if not lm or not _CPOLY.fullmatch(lm.group(1).rstrip()):
            out.append(f"{module}: `{d}` is not a one-line `NetCheck.CPoly` literal")
    return out


def model_list_problems(module: str, code: str) -> list:
    """A PVT-box netlist's `modelN` and `modelP`: both present, each a one-line literal list
    whose every entry is `(.ext k)` (k < nx) or `(.const <rational>)`; nothing else (no
    expression, no reference to another definition)."""
    out = []
    net = re.search(r"^def netlist : NetCheck\.Netlist \d+ \d+ (\d+) where", code, re.M)
    nx = int(net.group(1)) if net else 0
    body = _def_body(code, "netlist")
    ent = r"\(\.ext (\d+)\)|\(\.const " + _RATL + r"\)"
    for fld in ("modelN", "modelP"):
        m = re.search(rf"^  {fld} := \[(.*)\][ \t]*$", body, re.M)
        if not m:
            out.append(f"{module}: the netlist's `{fld}` is not a one-line literal list")
            continue
        es = list(re.finditer(ent, m.group(1)))
        if ", ".join(e.group(0) for e in es) != m.group(1).strip():
            out.append(f"{module}: `{fld}` has an entry that is not `(.ext k)` or `(.const q)`")
        elif any(e.group(1) is not None and int(e.group(1)) >= nx for e in es):
            out.append(f"{module}: `{fld}` names an external parameter past nx = {nx}")
    return out


def pvt_import_problems(module: str, text: str, kind: str) -> list:
    imps = re.findall(r"^import (\S+)\s*$", text, re.M)
    if tuple(imps) != FITPVT_IMPORTS[kind]:
        return [f"{module}: imports {imps}, expected {list(FITPVT_IMPORTS[kind])} ({kind})"]
    return []


def library_problems(modules: list, kinds: dict, root: pathlib.Path = None) -> list:
    """A PVT-box module (13 min, 8.3 GB to build) is imported by AnalogLeanCertsSharded.lean,
    not by the default certificate library AnalogLeanCerts.lean."""
    root = root or ROOT
    imps = lambda r: re.findall(r"^import AnalogLeanCerts\.(\S+)\s*$",
                                (root / r).read_text(encoding="utf-8"), re.M) \
        if (root / r).exists() else []
    main, sharded = imps(CERT_ROOTS[0]), imps(CERT_ROOTS[1])
    return [f"{m}: a {kinds[m]} module must be imported by {CERT_ROOTS[1]}, not "
            f"{CERT_ROOTS[0]}" for m in modules
            if is_fitpvt(kinds[m]) and (m in main or m not in sharded)]


_RAT = r"\((-?\d+) / (\d+) : Rat\)"
_WNODE = r"(\.gnd|\(?\.rail (\d+)\)?|\(?\.free (\d+)\)?)"


def wins_text_problems(module: str, code: str) -> list:
    """Difference windows (diffwin review 3; `Net.MeetsDiff` is true on `[]` and says nothing on
    a window whose ends do not depend on v): `def wins : List (NetCheck.DiffWin n r) :=` with
    n, r the netlist's, a one-line literal list `[⟨a, b, lo, hi⟩, …]`, non-empty; per window
    a ≠ b, at least one end `.free i` (i < n), a rail index < r, lo ≤ hi."""
    out = []
    net = re.search(r"^def netlist : NetCheck\.Netlist (\d+) (\d+) \d+ where", code, re.M)
    m = re.search(r"^def wins : List \(NetCheck\.DiffWin (\d+) (\d+)\) :=\n  \[(.*)\][ \t]*$",
                  code, re.M)
    if not m or not net:
        return [f"{module}: `wins` is not a generated one-line `List (NetCheck.DiffWin n r)` "
                "literal"]
    n, r = int(m.group(1)), int(m.group(2))
    if (n, r) != (int(net.group(1)), int(net.group(2))):
        out.append(f"{module}: `wins` is over DiffWin {n} {r}, the netlist has {net.group(1)} "
                   f"nodes and {net.group(2)} rails")
    body = m.group(3).strip()
    pat = re.compile(r"⟨" + _WNODE + r", " + _WNODE + r", " + _RAT + r", " + _RAT + r"⟩")
    ws = list(pat.finditer(body))
    if not ws:
        return out + [f"{module}: `wins` is empty (MeetsDiff would say nothing)"]
    if ", ".join(w.group(0) for w in ws) != body:
        return out + [f"{module}: `wins` is not a list of ⟨node, node, rat, rat⟩ literals"]
    for k, w in enumerate(ws):
        a, b = w.group(1), w.group(4)
        lo = (int(w.group(7)), int(w.group(8)))
        hi = (int(w.group(9)), int(w.group(10)))
        if a.strip("()") == b.strip("()"):
            out.append(f"{module}: window {k}: a = b ({a})")
        if not any(x and int(x) < n for x in (w.group(3), w.group(6))):
            out.append(f"{module}: window {k}: no free terminal below {n} (the difference would "
                       "not depend on the solution)")
        for x in (w.group(2), w.group(5)):
            if x is not None and int(x) >= r:
                out.append(f"{module}: window {k}: rail {x} past the netlist's {r} rails "
                           "(would read 0 V)")
        if lo[0] * hi[1] > hi[0] * lo[1]:
            out.append(f"{module}: window {k}: hi < lo (MeetsDiff false, the theorem vacuous "
                       "only if no solution exists; refused)")
    return out


def kind_of(text: str) -> str:
    """The kind of a module text (the key of KINDS), read outside comments and string
    literals."""
    text = _mask(text)
    if re.search(r"^theorem joined\s*:\s*NetCheck\.Dev\.FitPVT\.checkCoverGain\b", text, re.M):
        # a sharded PVT-box gain module: K from the final file's Part imports, so the final
        # file alone and the whole module give the same kind
        return pvt_sharded_kind(len(set(re.findall(
            r"^import AnalogLeanCerts\.[A-Za-z0-9_]+\.Part(\d+)\s*$", text, re.M))))
    if re.search(r"^theorem checked\s*:\s*NetCheck\.Dev\.FitPVT\.checkCertC\b", text, re.M):
        return "dc_fitpvt"
    if re.search(r"^theorem gchecked\s*:\s*NetCheck\.Dev\.FitPVT\.checkGCertC\b", text, re.M):
        return "gain_fitpvt"
    if re.search(r"^theorem gchecked\s*:\s*NetCheck\.Dev\.Fit\.checkGCert\b", text, re.M):
        return "gain_fit"
    if re.search(r"^theorem (?:skchecked|joined_0)\b", text, re.M):
        # sharded states v3: K from the joins (joined_0 … joined_K), so the final file alone
        # gives the same kind as the whole module
        return sharded_kind(max(0, len(set(re.findall(r"^theorem joined_(\d+)\b", text,
                                                      re.M))) - 1))
    if re.search(r"^theorem covered\b", text, re.M):
        k = len(set(re.findall(r"^theorem cchecked_(\d+)\b", text, re.M)))
        return sliced_kind(k)
    if re.search(r"^theorem cchecked\b", text, re.M):
        return "confine"
    if re.search(r"^theorem dchecked\b", text, re.M):
        if re.search(r"^theorem dchecked\s*:\s*NetCheck\.Dev\.checkDeadX\b", text, re.M):
            return "deadpairx" if re.search(r"^theorem two_states\b", text, re.M) else "deadx"
        base = "deadpair" if re.search(r"^theorem two_states\b", text, re.M) else "dead"
        m = re.search(r"^theorem dchecked\s*:\s*NetCheck\.Dev\.checkDeadD\s+(\S+)", text, re.M)
        if m:            # over a device model's dead-state record; unknown: the base kind fails
            return next((f"{base}_{mn}" for mn, rd in DEAD_MODELS.items() if rd == m.group(1)),
                        base)
        return base
    if re.search(r"^theorem checked\s*:\s*NetCheck\.Dev\.checkCertXW\b", text, re.M):
        return "dcxw"
    if re.search(r"^theorem checked\s*:\s*NetCheck\.Dev\.checkCertX\b", text, re.M):
        return "dcx"
    if re.search(r"^theorem bchecked\b", text, re.M):
        # bandwidth (spec §20): the reference record, or a model with a capacitance model; an
        # unknown record falls to `bw2`, whose template it then fails
        m = re.search(r"^theorem bchecked\s*:\s*NetCheck\.Dev\.checkBWCert\s+(\S+)", text, re.M)
        return next((f"bw2_{mn}" for mn, (rec, _) in MODELS.items()
                     if m and rec == m.group(1) and mn in CAP_MODELS), "bw2")
    if re.search(r"^theorem gchecked\s*:\s*NetCheck\.Dev\.checkGCertX\b", text, re.M):
        # gain with offsets: a transfer gain (gainSpec `.transfer`) carries `srcfree`
        return "gainx" if re.search(r"^  kind :=[ \t]*\.transfer\b", text, re.M) else "gainx_loop"
    if re.search(r"^theorem stchecked\b", text, re.M):
        # stability (spec §19): the reference record, or a model with a capacitance model; an
        # unknown record or another checker falls to `stab2`, whose template it then fails
        m = re.search(r"^theorem stchecked\s*:\s*NetCheck\.Dev\.checkStabCert\s+(\S+)", text,
                      re.M)
        return next((f"stab2_{mn}" for mn, (rec, _) in MODELS.items()
                     if m and rec == m.group(1) and mn in CAP_MODELS), "stab2")
    if re.search(r"^theorem schecked\b", text, re.M):
        m = re.search(r"^theorem schecked\s*:\s*NetCheck\.Dev\.checkSCert2G\s+(\S+)", text, re.M)
        if m:            # over a device model's states record; unknown: the base kind fails
            return next((f"states2_{mn}" for mn, rd in STATES_MODELS.items() if rd == m.group(1)),
                        "states2")
        return "states2" if re.search(r"^theorem schecked\s*:\s*NetCheck\.checkSCert2\b", text,
                                      re.M) else "states"
    def _cap(base, lemma, fn):
        # over a device record (`NetCheck.Dev.<fn> <record>`); an unknown record falls to the
        # base kind, whose template it then fails
        m = re.search(rf"^theorem {lemma}\s*:\s*NetCheck\.Dev\.{fn}\s+(\S+)", text, re.M)
        if m:
            return next((f"{base}_{mn}" for mn, (rec, _) in MODELS.items()
                         if rec == m.group(1) and mn in CAP_MODELS), base)
        return base
    if re.search(r"^theorem xchecked\b", text, re.M):
        return _cap("pmx2", "xchecked", "checkPMXCert")
    if re.search(r"^theorem pchecked\b", text, re.M):
        return _cap("pmugf2" if re.search(r"^def ugfSpec\b", text, re.M) else "pm2", "pchecked",
                    "checkPMCert2")
    if re.search(r"^theorem uchecked\s*:\s*NetCheck\.Dev\.checkUCert2\b", text, re.M):
        return _cap("ugf2", "uchecked", "checkUCert2")
    base = ("forced" if re.search(r"^theorem fchecked\b", text, re.M) else
            "gain" if re.search(r"^theorem gchecked\b", text, re.M) else "dc")
    if re.search(r"^theorem uchecked\b", text, re.M):
        base = "ugf"
    lemma, fn = CHECKED_LEMMA[base]
    m = re.search(rf"^theorem {lemma}\s*:\s*NetCheck\.Dev\.{fn}\s+(\S+)", text, re.M)
    if m:
        # a module over a device record; an unknown record falls to the base kind, whose
        # template it then fails
        return next((f"{base}_{mn}" for mn, (rec, _) in MODELS.items() if rec == m.group(1)),
                    base)
    if base == "ugf":
        return "ugf2" if re.search(r"^theorem uchecked\s*:\s*NetCheck\.checkUCert2\b", text,
                                   re.M) else "ugf"
    return base



def theorems(thm) -> tuple:
    """The audited theorems of a kind's first entry: one name, or a tuple of names (states)."""
    return thm if isinstance(thm, tuple) else (thm,)


def binder_problems(module: str, text: str) -> list:
    """One problem per `theorem` of the module text with a binder (anything but whitespace
    between the theorem's name and its colon)."""
    out = []
    text = _mask(text)
    for m in re.finditer(r"^theorem\s+([^\s:({\[⦃]+)\s*(\S)", text, re.M):
        if m.group(2) != ":":
            out.append(f"{module}.{m.group(1)}: the theorem has binders (arguments before its "
                       "colon); a generated theorem must take none")
    return out


def theorem_of(module: str) -> tuple:
    """(theorem, checked lemma) the module is audited by: ((states, count), schecked) for a
    states module, (ugf, uchecked) for a UGF module, (gain, fchecked) for a forced gain module,
    (gain, gchecked) for a gain module, else (dc, checked)."""
    text = module_text(module)
    k = kind_of(text)
    if is_pair(k):
        m = re.search(r"^import AnalogLeanCerts\.([A-Z][A-Za-z0-9]*)\s*$", text, re.M)
        return dead_kind(m.group(1) if m else "", k)
    return KINDS[k]


def is_pair(kind: str) -> bool:
    """A dead-state kind with `two_states` over a DC module (deadpair, deadpair_<model>,
    deadpairx)."""
    return kind.startswith("deadpair")


def dead_kind(dc: str, kind: str = "deadpair") -> tuple:
    """The `deadpair` (or `deadpair_<model>`) kind entry with the DC module's name filled in."""
    thms, chk = KINDS[kind]
    return thms, {t: (None if c is None else (c[0].replace("{DC}", dc), c[1]))
                  for t, c in chk.items()}


def check(text: str, modules: list, kinds: dict = None) -> list:
    """Problems in `#print axioms <M>.<thm>` output for the given modules (kinds: module ->
    (theorem, checked lemma); default (dc, checked)); empty when it passes."""
    problems = []
    flat = " ".join(text.split())
    results = {}
    found = [(name, [a.strip() for a in axioms.split(",") if a.strip()])
             for name, axioms in DEPENDS.findall(flat)] + [(name, []) for name in NONE.findall(flat)]
    for name, axs in found:
        if name in results:
            problems.append(f"{name}: more than one #print axioms result")
        results[name] = axs
    kinds = kinds or {}
    for m, thm, chk in [(m, t, kinds.get(m, ("dc", "checked"))[1]) for m in modules
                        for t in theorems(kinds.get(m, ("dc", "checked"))[0])]:
        name = f"{m}.{thm}"
        if name not in results:
            problems.append(f"{name}: no #print axioms result (module without `{thm}`?)")
            continue
        axs = results.pop(name)
        # owner module and checked lemma of the one native axiom; None: no native axiom at all
        want = chk[thm] if isinstance(chk, dict) else (m, chk)
        if isinstance(want, tuple) and want[0] == "{M}":       # this module's own lemma
            want = (m, want[1])
        if isinstance(want, list):       # sliced confinement: one native axiom per cchecked_k
            owns = []
            for lem in want:
                nat = re.compile(re.escape(m) + r"\." + lem +
                                 r"\._native\.native_decide\.ax_[A-Za-z0-9_]+")
                got = [a for a in axs if nat.fullmatch(a)]
                if len(got) != 1:
                    problems.append(f"{name}: expected exactly one {m}.{lem}._native."
                                    f"native_decide.ax_* axiom, found {len(got)}")
                owns += got
            other = sorted(set(axs) - STANDARD - set(owns))
            missing = sorted(STANDARD - set(axs))
            if other:
                problems.append(f"{name}: unexpected axioms {', '.join(other)}")
            if missing:
                problems.append(f"{name}: missing standard axioms {', '.join(missing)}")
            if len(axs) != len(set(axs)):
                problems.append(f"{name}: an axiom is listed twice")
            continue
        if want is None:
            own = []
        else:
            native = re.compile(re.escape(want[0]) + r"\." + want[1] +
                                r"\._native\.native_decide\.ax_[A-Za-z0-9_]+")
            own = [a for a in axs if native.fullmatch(a)]
        other = sorted(set(axs) - STANDARD - set(own))
        missing = sorted(STANDARD - set(axs))
        if want is not None and len(own) != 1:
            problems.append(f"{name}: expected exactly one {want[0]}.{want[1]}._native.native_decide.ax_* "
                            f"axiom, found {len(own)}")
        if other:
            problems.append(f"{name}: unexpected axioms {', '.join(other)}")
        if missing:
            problems.append(f"{name}: missing standard axioms {', '.join(missing)}")
        if len(axs) != len(set(axs)):
            problems.append(f"{name}: an axiom is listed twice")
    for name in sorted(results):
        problems.append(f"unexpected result {name}")
    if re.search(r"\berror\b", text):
        problems.append("the output contains an error")
    return problems


def run_lean(modules: list, kinds: dict) -> str:
    src = cert_imports() + "".join(f"#print axioms {m}.{t}\n" for m in modules
                                                for t in theorems(kinds[m][0]))
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "CertAxioms.lean"
        f.write_text(src, encoding="utf-8")
        sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "gen"))
        from net import lakeguard        # never fetch packages into a tree that lacks them
        try:
            r = lakeguard.run(["env", "lean", str(f)], ROOT, capture_output=True, text=True,
                              timeout=1800)
        except lakeguard.LakeRefused as e:
            return f"error: {e}"
    return r.stdout + r.stderr + ("" if r.returncode == 0 else f"\nerror: lean exit {r.returncode}")


def lean_src(src: str, name: str = "CertAudit.lean") -> str:
    """Lean's output (stdout and stderr) for a file with text `src`, run in the project's
    environment (`lake env lean`, never fetching packages)."""
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / name
        f.write_text(src, encoding="utf-8")
        sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "gen"))
        from net import lakeguard        # never fetch packages into a tree that lacks them
        try:
            r = lakeguard.run(["env", "lean", str(f)], ROOT, capture_output=True, text=True,
                              timeout=1800)
        except lakeguard.LakeRefused as e:
            return f"error: {e}"
    return r.stdout + r.stderr + ("" if r.returncode == 0 else f"\nerror: lean exit {r.returncode}")


def elab_entry(module: str, text: str) -> tuple:
    """(module, text, declared definitions, theorems, other modules it may use) for
    elab_audit: a deadpair module may use its DC module's definitions."""
    kind = kind_of(text)
    defs, thms = decl_names(text, kind), DECLS[kind][1]
    extra = []
    if is_pair(kind):
        m = re.search(r"^import AnalogLeanCerts\.([A-Z][A-Za-z0-9]*)\s*$", text, re.M)
        extra = [m.group(1)] if m else []
    return module, text, sorted(defs), sorted(thms), extra


def elab_problems(modules: list) -> list:
    """The elaborated-statement audit (scripts/elab_audit.py) of the modules on disk."""
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import elab_audit
    mods = [elab_entry(m, module_text(m)) for m in modules]
    return elab_audit.audit(mods, lean_src)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--stdin", metavar="MODULES",
                    help="check `#print axioms` output from stdin for these comma-separated "
                         "modules (no Lean run, no module discovery; `Name:gain` audits a gain "
                         "module, `Name:forced` a forced gain module, `Name:ugf` a UGF module, "
                         "`Name:ugf2` an S2 UGF module (checkUCert2), `Name:pm2` a PM module, "
                         "`Name:pmugf2` a combined UGF and PM module, `Name:states` a states module, "
                         "`Name:states2` a v2 states module, `Name:dead` a dead-state module, "
                         "`Name:deadx` one with branches, `Name:deadpair=Dc` one with `two_states` over the DC module Dc, "
                         "`Name:deadpairx=Dc` one with branches and `two_states` over the dcx module Dc)")
    ap.add_argument("--no-elab", action="store_true",
                    help="skip the elaborated-statement audit (scripts/elab_audit.py)")
    ap.add_argument("--no-values", action="store_true",
                    help="skip the value audit (scripts/check_cert_values.py)")
    a = ap.parse_args(argv)
    if a.stdin is not None:
        specs = [m for m in a.stdin.split(",") if m]
        modules = [m.split(":")[0] for m in specs]
        def kind(spec):
            k = spec.split(":")[1] if ":" in spec else "dc"
            if k.startswith("deadpair=") or k.startswith("deadpairx="):
                kk, dc = k.split("=", 1)
                return dead_kind(dc, kk)
            return KINDS[k]
        kinds = {m.split(":")[0]: kind(m) for m in specs}
        text = sys.stdin.read()
        problems = check(text, modules, kinds)
    else:
        modules = modules_on_disk()
        problems = []
        if not modules:
            problems.append("no modules under AnalogLeanCerts/")
        if modules != modules_imported():
            problems.append(f"modules on disk {modules} differ from the imports of "
                            f"AnalogLeanCerts.lean {modules_imported()}")
        kinds = {m: theorem_of(m) for m in modules}
        stray = sorted(p.name for p in (ROOT / "AnalogLeanCerts").iterdir()
                       if p.is_dir() and p.name not in modules)
        if stray:
            problems.append(f"directories under AnalogLeanCerts/ without a module file: {stray}")
        problems += library_problems(modules, {m: kind_of(module_text(m)) for m in modules})
        for m in modules:
            text = module_text(m)
            problems += sharded_file_problems(m)
            problems += binder_problems(m, text)
            problems += shape_problems(m, text, kind_of(text))
        text = run_lean(modules, kinds)
        print(text.strip())
        problems += check(text, modules, kinds)
        if not a.no_elab:
            ep = elab_problems(modules)
            problems += ep
            if not ep:
                print(f"elaborated statements OK: {len(modules)} modules (pp.all equal to their "
                      "templates; no module-local constant outside the declared definitions)")
        if not a.no_values:
            sys.path.insert(0, str(ROOT / "scripts"))
            import check_cert_values as cv
            vp = cv.audit(modules)
            print(cv.counts_line(modules))
            problems += vp
            if not vp:
                print(cv.OK_LINE.format(len(modules)))
    for p in problems:
        print(p)
    if not problems:
        print(f"cert axioms OK: {', '.join(m + '.' + t for m in modules for t in theorems(kinds[m][0]))}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
