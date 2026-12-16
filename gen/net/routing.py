"""Checker routing: which gate judges the leaves of the search and the cover of `prove`.

One explicit table, keyed on (device model, kind). A pair that is not in the table is
unsupported, a hard error (`RoutingError`; `cli prove` and `cli search` then exit with
`EXIT_UNSUPPORTED` before anything is searched or written): nothing is routed by default, by a
model hook or by the absence of a flag. Each row also names the Lean checks a module of that
pair may state, the theorems it must conclude and the command that proves it.
`search.gate_for`, `prove.lean_gated` and the executable's client (`leanexe.leaf_kind`,
`cert_kind`, `LeanChecker`) all read this table and nothing else.

Three outcomes of a run, three exit codes: unsupported (EXIT_UNSUPPORTED: no row, nothing
attempted), inconclusive (NOT PROVEN, exit 1; exit 3 when a violating point was found) and
proven (exit 0 with a theorem module).

Scope: the kinds `cli prove` proves. `cli states`, `dead` and `confine` have their own search
and Lean checks, never use the executable and refuse a model they have no record for
themselves; `SECTION_COMMAND` only names the command for their sections. The audits
(scripts/check_cert_axioms.py, scripts/check_cert_values.py, gen/net/audit_pvt.py) do not read this table:
a mistake in a row must stay detectable by them.

The Lean checker executable (`lake exe netcheck`, NetCheckExe/Main.lean) serves these request
kinds. Without a fit table in the circuit they check the reference model (device law
`level1t`, plain netlist: no diodes, per-device offsets, ranged resistors, [params] variables
or difference windows); `forced` needs the circuit's `gainSpec` and `solveSpec`; the `fit-`
kinds a `fits : FitTable`, the `pvt-` kinds a PVT-box fit table:

    LEAF dc        NetCheck.checkLeaf              CERT nc1      NetCheck.checkCert
    LEAF gain      NetCheck.checkGLeaf             CERT nc2      NetCheck.checkGCert
    LEAF forced    NetCheck.checkForcedLeaf        CERT nc3      NetCheck.checkFCert
    LEAF fit-gain  (Dev.Fit, gain leaf)            CERT fit-nc2  NetCheck.Dev.Fit.checkGCert
    LEAF pvt-dc    NetCheck.Dev.FitPVT.checkLeaf   CERT pvt-nc1  NetCheck.Dev.FitPVT.checkCertC
    LEAF pvt-gain  NetCheck.Dev.FitPVT.checkGLeaf  CERT pvt-nc2  NetCheck.Dev.FitPVT.checkGCertC
    LEAF xdc       NetCheck.Dev.checkLeafX         CERT xnc1     NetCheck.Dev.checkCertX
    LEAF xwdc      NetCheck.Dev.checkLeafXW        CERT xwnc1    NetCheck.Dev.checkCertXW
    LEAF xgain     NetCheck.Dev.checkGLeafX        CERT xnc2     NetCheck.Dev.checkGCertX
                                                   CERT nc4 / nc4-2 / nc5 / nc5x / nc6 / nc7
                                                   (FINAL_CERT: UGF S1/S2, PM, crossover,
                                                   stability, bandwidth; whole certificates)

(The executable also has fit-dc / fit-nc1; no row names them, because `prove` writes only the
gain module for fitted devices.) So only rows of the reference model may name the plain and x
kinds (the x kinds exactly for the x kinds of `kind_of`), only the `fit` gain row the `fit-`
kinds and only rows of `fitpvt` the `pvt-` kinds (the circuit source then carries the fit
table: the model's LEAN_GATE "source"; a model's hook cannot choose a kind). Every other row
names the Python reference: unsupported (exit 6), never judged by Python. To serve a new pair from the executable: add the kind to NetCheckExe, then
change its row here, the expected route in gen/tests/net/test_routing.py and a committed
module of that kind in gen/tests/net/test_exe_kinds.py.

The Lean gate is the only gate. The Python integer checker is DEPRECATED (user ruling
2026-12-14; gen/net/pyref.py): ANALOG_GATE=python-reference is refused (`ReferenceRefused`,
exit `EXIT_REFUSED` = 7) before anything is searched or written. A row that names the Python
reference for any stage is unsupported (RoutingError, exit 6): the demonstration models today
(`unsupported_under_lean()`), never judged by Python. The checker's own functions still run
when called directly with ANALOG_PYREF_UNIT=1 (`require_reference`): its deprecated unit tests
(pytest marker `deprecated_pyref`) and the deprecated vector generators, nothing shipped.
"""
import os
from collections import namedtuple

GATES = ("lean",)
PY = "python-reference"   # a row's stage judged by the (deprecated) Python reference

# kind of a (netlist, ranges) pair; an "x" suffix: the extended semantics (prove.x_path)
KINDS = ("dc", "gain", "forced", "ugf", "pm", "xover", "stab", "bw", "dcx", "dcxw", "gainx")


class RoutingError(RuntimeError):
    pass


class ReferenceRefused(RuntimeError):
    """ANALOG_GATE=python-reference: the deprecated Python checker is not a gate (exit 7)."""


EXIT_REFUSED = 7     # ANALOG_GATE=python-reference: refused, nothing attempted
REFUSED = ("ANALOG_GATE=python-reference is refused: the Python integer checker is DEPRECATED "
           "(user ruling 2026-12-14) and decides nothing; the Lean checker executable is the "
           "only gate. Unset ANALOG_GATE (see ./analog doctor; docs/net-checker-spec.md §21)")


# One row per supported (device model, kind):
#   search    gate of the search's leaves
#   leaf      the LEAF kind sent to the executable (None: none)
#   cert      the CERT kind of the search's certificate (None: none)
#   prove     gate of prove's cover and claim
#   checkers  the Lean checks a module of this pair may state in its `…checked` theorem (the
#             eligible checkers; more than one where a ranges-file option picks the stage)
#   theorems  the result theorems the module must conclude
#   command   the command that proves it
Route = namedtuple("Route", "search leaf cert prove checkers theorems command")

# kind -> (result theorems, command)
KIND_INFO = {
    "dc": (("dc",), "prove"), "dcx": (("dc",), "prove"), "dcxw": (("dc",), "prove"),
    "gain": (("gain",), "prove"), "gainx": (("gain",), "prove"),
    "forced": (("gain",), "prove"),
    "ugf": (("ugf",), "prove"), "pm": (("pm",), "prove"), "xover": (("pmx",), "prove"),
    "stab": (("stab",), "prove"), "bw": (("bw",), "prove"),
}

# the ranges-file sections that request a property, and the command that proves each (the
# commands with their own search and checkers, which never use the gate, included)
SECTION_COMMAND = {
    "spec": "prove", "spec.gain": "prove", "solve": "prove", "spec.ugf": "prove",
    "spec.pm": "prove", "spec.xover": "prove", "spec.stab": "prove", "spec.bw": "prove",
    "spec.offset": "prove", "states": "states", "confine": "confine",
}

_GATES = {
    "py": (PY, None, None, PY),
    "dc": ("lean", "dc", "nc1", "lean"),
    "gain": ("lean", "gain", "nc2", "lean"),
    "forced": ("lean", "forced", "nc3", "lean"),  # [solve]: NC3 leaves, spec §12.10
    "fit-gain": ("lean", "fit-gain", "fit-nc2", "lean"),
    "pvt-dc": ("lean", "pvt-dc", "pvt-nc1", "lean"),
    "pvt-gain": ("lean", "pvt-gain", "pvt-nc2", "lean"),
    # the X checkers (diodes, offsets, variables; with difference windows: XW)
    "xdc": ("lean", "xdc", "xnc1", "lean"),
    "xwdc": ("lean", "xwdc", "xwnc1", "lean"),
    "xgain": ("lean", "xgain", "xnc2", "lean"),
}

# The CERT kind of a module's whole certificate when it is not the search's own (NC4-NC7: the
# slices or Y data are produced after the search), by the checker the module states (a row's
# `checkers`); `prove` sends that certificate with the claim before it writes the module.
FINAL_CERT = {
    "NetCheck.checkUCert": "nc4",
    "NetCheck.checkUCert2": "nc4-2",
    "NetCheck.checkPMCert2": "nc5",
    "NetCheck.checkPMXCert": "nc5x",
    "NetCheck.Dev.checkStabCert NetCheck.Dev.level1t": "nc6",
    "NetCheck.Dev.checkBWCert NetCheck.Dev.level1t": "nc7",
}


def _row(kind, gates, *checkers):
    theorems, command = KIND_INFO[kind]
    return Route(*_GATES[gates], tuple("NetCheck." + c for c in checkers), theorems, command)


def _dev(model):
    """The rows of a device-model record `NetCheck.Dev.<model>`: the generic checks over it,
    all naming the DEPRECATED Python reference, i.e. unsupported under the Lean gate (exit 6;
    the executable has no kind for another device law)."""
    r = f" NetCheck.Dev.{model}"
    return {
        (model, "dc"): _row("dc", "py", "Dev.checkCert" + r),
        (model, "gain"): _row("gain", "py", "Dev.checkGCert" + r),
        (model, "forced"): _row("forced", "py", "Dev.checkFCert" + r),
        (model, "ugf"): _row("ugf", "py", "Dev.checkUCert" + r, "Dev.checkUCert2" + r),
    }


_T = " NetCheck.Dev.level1t"
TABLE = {
    # the reference model; plain DC and gain are the executable's own kinds
    ("level1t", "dc"): _row("dc", "dc", "checkCert"),
    ("level1t", "gain"): _row("gain", "gain", "checkGCert"),
    ("level1t", "forced"): _row("forced", "forced", "checkFCert"),
    # the search's leaves are DC+gain leaves; the slices (NC4, NC5) are produced after it and
    # the whole certificate goes to CERT FINAL_CERT[checker]
    ("level1t", "ugf"): _row("ugf", "gain", "checkUCert", "checkUCert2"),
    ("level1t", "pm"): _row("pm", "gain", "checkPMCert2"),
    ("level1t", "xover"): _row("xover", "gain", "checkPMXCert"),
    # the search's leaves are DC leaves; the Y data (NC6, NC7) after it, likewise
    ("level1t", "stab"): _row("stab", "dc", "Dev.checkStabCert" + _T),
    ("level1t", "bw"): _row("bw", "dc", "Dev.checkBWCert" + _T),
    # diodes, offsets, variables (X), with difference windows (XW): the executable's x kinds
    ("level1t", "dcx"): _row("dcx", "xdc", "Dev.checkCertX" + _T + " NetCheck.Dev.shockleyDio"),
    ("level1t", "dcxw"): _row("dcxw", "xwdc",
                              "Dev.checkCertXW" + _T + " NetCheck.Dev.shockleyDio"),
    ("level1t", "gainx"): _row("gainx", "xgain", "Dev.checkGCertX" + _T),
    # the demonstration models
    **_dev("level1lin"),
    ("level1lin", "pm"): _row("pm", "py", "Dev.checkPMCert2 NetCheck.Dev.level1lin"),
    ("level1lin", "xover"): _row("xover", "py", "Dev.checkPMXCert NetCheck.Dev.level1lin"),
    **_dev("level1bd"),
    # fitted devices: the executable's fit- kinds (the circuit carries the fit table)
    ("fit", "gain"): _row("gain", "fit-gain", "Dev.Fit.checkGCert"),
    # PVT-box fitted devices: the executable's pvt- kinds
    ("fitpvt", "dc"): _row("dc", "pvt-dc", "Dev.FitPVT.checkCertC"),
    ("fitpvt", "gain"): _row("gain", "pvt-gain", "Dev.FitPVT.checkGCertC"),
}
EXIT_UNSUPPORTED = 6     # exit code of a command stopped by RoutingError: nothing was attempted


def section_command(section: str) -> str:
    """The command that proves the property a ranges-file section requests ("spec.gain" ->
    "prove"). A section that requests none: KeyError."""
    return SECTION_COMMAND[section]


def base_kind(rg) -> str:
    """The module `prove` writes for the sections of a ranges file: THE dispatch order, read by
    the route (kind_of), by the requirement check (CONCLUDES, requirements.prove_concludes) and
    by prove's choice of writer (prove.writer_kind). One section wins; a section that loses is
    then reported by the requirement check as requested but not proven.
      [solve] > [spec.stab] (with [spec.bw]: the bandwidth module) > [spec.pm] (with
      [spec.xover]: the crossover module) > [spec.ugf] > [spec.gain] > the DC module."""
    has = lambda k: getattr(rg, k, None) is not None
    if has("solve"):
        return "forced"
    if has("stab"):
        return "bw" if has("bw") else "stab"
    if has("pm") or has("xover"):
        return "xover" if has("xover") else "pm"
    if has("ugf"):
        return "ugf"
    if has("gain"):
        return "gain"
    return "dc"


# base kind -> the requirements (requirements.py's names) its module's theorems conclude
CONCLUDES = {
    "forced": ("dc", "gain", "solve"),
    "stab": ("dc", "stab"),
    "bw": ("dc", "stab", "bw"),
    "pm": ("dc", "gain", "ugf", "pm"),
    "xover": ("dc", "gain", "ugf", "pm", "xover"),
    "ugf": ("dc", "gain", "ugf"),
    "gain": ("dc", "gain"),
    "dc": ("dc",),
}


def x_path(net, rg) -> bool:
    """The DC module states the extended semantics (`IsDCSolutionX`, kind `dcx`) when the
    deck has diodes or the ranges carry anything only that semantics reads: per-device offsets
    (vtOff, betaOff), ranged resistors (resx), [params] variables, or a difference window.
    The plain semantics would silently ignore them. (prove.x_path; here so that routing needs
    no search or numpy code.)"""
    return bool(net.diodes or getattr(rg, "dev_off", None) or getattr(rg, "elem_g", None)
                or getattr(rg, "vars", None) or getattr(rg, "offset", None) is not None)


def kind_of(net, rg) -> str:
    """The kind of a (netlist, ranges) pair: base_kind, with the suffix "x" when the module
    states the extended semantics (diodes, offsets, ranged resistors, variables, a difference
    window)."""
    base = base_kind(rg)
    if not x_path(net, rg):
        return base
    if base == "dc" and getattr(rg, "offset", None) is not None:
        return "dcxw"                   # checkCertXW: the difference windows `wins`
    return base + "x"


def gate_mode() -> str:
    """"lean", the only gate. ANALOG_GATE=python-reference: ReferenceRefused (exit 7); any
    other value: ValueError."""
    g = os.environ.get("ANALOG_GATE", "lean")
    if g == PY:
        raise ReferenceRefused(REFUSED)
    if g not in GATES:
        raise ValueError(f"ANALOG_GATE={g!r}: unset it (the Lean gate is the only gate)")
    return g


def table_route(net, rg) -> Route:
    """The table's row of this pair, whatever ANALOG_GATE says. No row: RoutingError."""
    key = (rg.device_model, kind_of(net, rg))
    if key not in TABLE:
        raise RoutingError(
            f"unsupported: no checker for device model {key[0]!r} with kind {key[1]!r} (the "
            "pair is not in gen/net/routing.py's table; nothing is routed to another model's "
            f"or kind's checker). Supported for {key[0]!r}: "
            f"{', '.join(sorted(k for m, k in TABLE if m == key[0])) or 'nothing'}")
    return TABLE[key]


class ReferenceUnderLeanGate(RuntimeError):
    """A deprecated Python reference verdict was called outside its unit tests."""


def require_reference(what: str):
    """Called first by every Python reference verdict (cert.check_cover, check_cover_parallel,
    the py_*_verdict functions): it raises unless ANALOG_PYREF_UNIT=1, which only the
    checker's deprecated unit tests (marker `deprecated_pyref`) and the deprecated vector
    generators set. No shipped command decides anything with the Python checker."""
    if os.environ.get("ANALOG_PYREF_UNIT") != "1":
        raise ReferenceUnderLeanGate(
            f"{what}: the Python integer checker is DEPRECATED and decides nothing (it runs "
            "only in its own deprecated unit tests, ANALOG_PYREF_UNIT=1); the Lean checker "
            "executable is the gate")


def lean_supported(r: Route) -> bool:
    """A row the Lean gate can run: every stage is the executable."""
    return r.search == "lean" and r.prove == "lean"


def unsupported_under_lean() -> list:
    """The (device model, kind) pairs whose row names the Python reference: under the Lean
    gate they are unsupported (exit 6), never judged by Python."""
    return sorted(k for k, r in TABLE.items() if not lean_supported(r))


def route(net, rg) -> Route:
    """The route of this run: the table's row. A row naming the Python reference is
    unsupported (RoutingError), never run on the reference."""
    r = table_route(net, rg)
    gate_mode()                         # ANALOG_GATE=python-reference: refused (exit 7)
    if not lean_supported(r):
        key = (rg.device_model, kind_of(net, rg))
        raise RoutingError(
            f"unsupported under the Lean gate: device model {key[0]!r} with kind {key[1]!r} "
            "has no Lean checker executable route (its row names the deprecated Python "
            "reference, which decides nothing)")
    return r


def final_cert(net, rg, checker: str) -> str:
    """The CERT kind of a module's whole certificate stated with `checker` (FINAL_CERT for the
    NC4-NC7 modules; else the row's own `cert`). A checker the row does not name: error."""
    r = route(net, rg)
    if checker not in r.checkers:
        raise RoutingError(f"checker {checker!r} is not one the row of "
                           f"({rg.device_model!r}, {kind_of(net, rg)!r}) names")
    return FINAL_CERT.get(checker, r.cert)


_MODEL_WORDS = {"level1t": "the reference model `level1t`", "fit": "fitted devices (`fit`)",
                "fitpvt": "process-box fits (`fitpvt`)", "level1lin": "`level1lin`",
                "level1bd": "`level1bd`"}
_KIND_WORDS = {"dc": "operating point", "gain": "gain", "forced": "gain with a forced output",
               "ugf": "unity-gain frequency", "pm": "phase margin", "xover": "crossover",
               "stab": "stability", "bw": "bandwidth",
               "dcx": "operating point with diodes, device offsets or variables",
               "dcxw": "difference windows", "gainx": "gain with device offsets or sizing"}


def gate_summary():
    """The sentence of docs/usage.md on which gate judges a search's sub-boxes, generated from
    TABLE (gen/tests/net/test_routing_readme.py checks that the page carries it verbatim)."""
    def side(lean):
        by = {}
        for (m, k), r in TABLE.items():
            if (r.search == "lean") == lean:
                by.setdefault(m, []).append(_KIND_WORDS.get(k, k))
        return "; ".join(f"{_MODEL_WORDS.get(m, m)}: {', '.join(ks)}" for m, ks in by.items())
    return (f"The Lean checker executable judges every sub-box of the search for {side(True)}. "
            f"The Python integer check judges them for the demonstration models, {side(False)}.")
