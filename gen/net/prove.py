"""`python -m gen.net.cli prove`: netlist + ranges -> certificate -> generated Lean module.

  prove NETLIST RANGES -o AnalogLeanCerts/<Name>.lean [options]
  prove --check AnalogLeanCerts/<Name>.lean
  prove NETLIST RANGES --check AnalogLeanCerts/<Name>.lean
      the same check, after binding the two supplied files to the module (bind_inputs.py: each
      must exist and have the sha256 the module's header pins; otherwise `NOT BOUND`, exit 1,
      and the module is not checked). One of the two alone is a usage error.

Steps (nothing is written to the output until every one has passed):
  1. read the deck with the project's reader (`silk_import.load_internal`; exact values from
     the deck tokens), cross-check it with silk as a second reader when silk is available
     (`--second-reader auto`, the default: skipped with a printed line when it is not;
     `require`: fail without it; `off`), read the ranges file, validate both;
  2. search a certificate (or `--cert` an existing one), every leaf checked by the Lean checker
     executable (leanexe.py; the Python integer checker is DEPRECATED and decides nothing);
  3. make the claim (windows outward to 0.1 mV, radii down to 1 µV) from the executable's
     leaves, check the certificate against the claim with the executable, then gate the
     emitted module by the executable's EVAL of its checked expressions;
  4. emit the Lean value of the netlist, read it back, print it as canonical SPICE and compare
     with the input's canonical form (round trip);
  5. write the module. Deterministic: same inputs and options give identical bytes.
Any failure prints one line per failure and exits 1. Before the search a quick falsifier
(`falsify.py`: every corner plus random points on the float model, each spec item) runs; when
the search does not cover the ranges a fuller one (more points, local descent, ngspice at the
point found) runs. Either reports `VIOLATED at p = {…}: <item> = <value> vs <bound>` and exits
3 (falsify.EXIT_VIOLATED), or `NOT PROVEN (no violation found …; tightest item …)` and exits 1.
A device model with a property it has no checker for is a third outcome, neither proven nor
NOT PROVEN: `prove: unsupported: …`, exit 6 (routing.EXIT_UNSUPPORTED), before any search.
`--no-falsify` skips both.

The module `AnalogLeanCerts/<Name>.lean` (namespace `<Name>`): `netlist`, `ranges`, `spec`,
`cert` (the one String literal), `checked : NetCheck.checkCert … = true := by native_decide`;
with `dc` (default; `--no-dc` omits it), the theorem about the circuit. `--shard N` (several String modules)
and the whole-certificate `--kernel` are not implemented for these kinds, see SHARD_NEEDS.
"""
import argparse
import dataclasses
import hashlib
import os
import pathlib
import re
import sys
import tempfile
import textwrap
import time
from fractions import Fraction

from . import (cert, check, devmodels, header_path, lean_emit, netlist, pexpr, ranges, search,
               silk_import, vectors)
from .netlist import NetlistError

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
TIME_CAP = 15 * 60.0                  # prove's default search time limit, s
QUICK_SAMPLES = 64                    # falsifier before the search: every corner plus these
GENERATOR = "gen/net/prove.py 2"      # 2: non-vacuous statements ((∃ p, p.In ranges) ∧ …)
DC_IMPORT = "AnalogLean.Net.Sound"        # module that provides NetSound.*
DC_THEOREM = "NetSound.checkCert_sound_nonvacuous"   # (N R Sp s) : checkCert … = true -> dc
DC_THEOREM_TREE = "NetSound.checkCover_sound"   # (N R Sp t) (h : checkCover N R Sp t = true)
SHARD_NEEDS = ("sharding needs, in NetCheck/Cover.lean, a lemma that "
               "`checkTree N Sp (k+1) (.split d c lo hi) B = true` splits into `splitOk`, "
               "`checkTree N Sp k lo (lowerBox B d c)` and `checkTree N Sp k hi (upperBox B d c)`, "
               "and the converse gluing (`checkCover` from the shard results at the shard boxes), "
               "stated for a tree given as a path-indexed list of subtrees; not available yet")


def sha(path) -> str:
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def relpath(p) -> str:
    """The path as the header records it: relative to the repository root when inside it, with
    '%', a '-' next to '/', and whitespace percent-encoded, so that no path can open or close
    a Lean comment ("/-", "-/") or split the header's fields. Repository paths are unchanged."""
    p = pathlib.Path(p).resolve()
    try:
        s = str(p.relative_to(ROOT))
    except ValueError:
        s = str(p)
        outside_warning(s)
    return header_path.encode(s)


_WARNED = set()


def outside_warning(path: str) -> None:
    """Warn once per path and process (stderr) that a header records an input by its resolved
    absolute path: the path names this machine's directories (often a user name). A module is
    meant to be shared only after its inputs are staged under repository-relative names and it
    is regenerated; it also contains the circuit itself (netlist, sizes, ranges)."""
    if path in _WARNED:
        return
    _WARNED.add(path)
    print(f"warning: {path} is outside the repository, so the module header records its "
          "absolute path (this machine's directories, often a user name). Before sharing the "
          "module, copy its inputs under repository-relative names (e.g. specs/net/) and "
          "regenerate; the module also contains the circuit itself.", file=sys.stderr)


def nc(s):
    """Text taken from the inputs (names, paths) made safe inside a Lean comment: a '-' next to
    '/' is percent-encoded, so it can neither open ("/-") nor close ("-/") a comment. None and
    text without such a pair are unchanged."""
    if s is None:
        return None
    return re.sub(r"(?<=/)-|-(?=/)", "%2D", str(s))


def lean_comments_ok(text) -> str:
    """'' if the Lean text's block comments are well formed with no nesting (every "/-" opens at
    depth 0 and is closed by the next "-/"; no "-/" outside a comment; none left open), string
    literals and line comments skipped; else a reason. A backstop for `nc`."""
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth == 0:
            if two == "--":
                j = text.find("\n", i)
                i = n if j < 0 else j
                continue
            if text[i] == '"':
                i += 1
                while i < n and text[i] != '"':
                    i += 2 if text[i] == "\\" else 1
                i += 1
                continue
            if two == "/-":
                depth, i = 1, i + 2
                continue
            if two == "-/":
                return f"a comment closes outside a comment at offset {i}"
        else:
            if two == "/-":
                return f"a comment opens inside a comment at offset {i}"
            if two == "-/":
                depth, i = 0, i + 2
                continue
        i += 1
    return "a comment is not closed" if depth else ""


def user_path(p) -> pathlib.Path:
    """The file a path typed by the user names: taken from the caller's working directory,
    symbolic links followed, nothing decoded. Absolute, so every later step opens this file
    whatever it would make of a relative name. (`resolve` below is for header paths only.)"""
    return pathlib.Path(os.path.realpath(os.fspath(p)))


def resolve(p) -> pathlib.Path:
    """The file a path written in a module HEADER names (inverse of `relpath`'s encoding;
    relative to the repository root). Never for a path the user typed: see `user_path`."""
    q = pathlib.Path(header_path.decode(str(p)))
    return q if q.is_absolute() else ROOT / q


def module_name(out) -> str:
    stem = pathlib.Path(out).stem
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", stem):
        raise ValueError(f"{out}: the file name must be an identifier starting with a capital "
                         "letter (it becomes the Lean namespace)")
    return stem


# ---------------------------------------------------------------- the Lean module

def other_model(rg):
    """The device model module of `rg` when it is not the reference model, else None."""
    dm = devmodels.get(rg.device_model)
    return None if dm.NAME == devmodels.DEFAULT else dm


# Lean modules of the generic (device-record) checks and their soundness, per module kind
MODEL_IMPORTS = {"gain": ["NetCheck.Dev.Gain", "AnalogLean.Net.Dev.GainSound"],
                 "forced": ["NetCheck.Dev.Forced", "AnalogLean.Net.Dev.ForcedSound"],
                 "ugf": ["NetCheck.Dev.Freq", "AnalogLean.Net.Dev.FreqSound"],
                 "ugf2": ["NetCheck.Dev.Freq", "AnalogLean.Net.Dev.FreqS2Sound"],
                 "pm": ["NetCheck.Dev.FreqPM", "AnalogLean.Net.Dev.FreqPMSound"],
                 "pmx": ["NetCheck.Dev.FreqPMX", "AnalogLean.Net.Dev.FreqPMXSound"]}
# kinds that state an S2 capacitance conclusion: they also import the model's capacitance model
# and its contract
CAP_KINDS = ("ugf2", "pm", "pmx")


def model_imports(dm, kind) -> list:
    return (["NetCheck"] + MODEL_IMPORTS[kind] + dm.LEAN_IMPORTS
            + (dm.LEAN_CAP_IMPORTS if kind in CAP_KINDS else []))


def cap_words(dm) -> str:
    """The capacitance-model sentence of an S2/PM/crossover docstring over a model `dm`."""
    return (f"Capacitance model: `{dm.LEAN_CAPMODEL}` (the admissible set of each MOS's 4×4 "
            "terminal capacitance matrices; the S2 conclusions hold for every admissible choice), "
            f"proven through the contract `{dm.LEAN_CONTRACTC}`; {dm.CAP_DESCRIPTION}.")


DIODE_MODEL = "Net.Dev.Shockley.model"
# the netlist literal of a deck with diodes (vectors.lean_inputs writes the field only then; the
# checker's diode record `shockleyDio` is also named by a module without diodes, e.g. mismatch)
DIODE_FIELD = "\n  diodes := ["


def model_header(rg) -> str:
    """The header lines naming the device model and what it is: in EVERY generated module (the
    `prove` kinds and the states, sharded states, confinement and dead emitters all call this
    one function). The reference model's status is in the words of the `prove` footer
    (gen/net/trust.py: PROJECT_MODEL, HAND_ENTERED, NOT_SILICON); a fitted family has its
    `device family:` line."""
    from . import trust
    dm = devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT))
    if dm.NAME == "fit":
        return fit_header(rg)
    if dm.NAME == "fitpvt":
        return pvt_header(rg)
    if dm.NAME == devmodels.DEFAULT:
        return (f"device model: {dm.NAME} ({trust.PROJECT_MODEL}, {dm.DESCRIPTION};\n"
                f"  {trust.HAND_ENTERED}). {trust.NOT_SILICON}\n")
    return (f"device model: {dm.NAME} (`{dm.LEAN_MODEL}`);\n  device cards carry the tag "
            f"`{dm.LEAN_TAG}`, checked by the record;\n  the model is the one named in the "
            "theorem statement;\n" +
            "".join(f"  {line}\n" for line in textwrap.wrap(dm.DESCRIPTION, 94,
                                                            break_long_words=False,
                                                            break_on_hyphens=False)))


def header(net_path, rg_path, opts, body, ignored=(), extra="", kernel=True) -> str:
    return ("/-\n"
            f"Generated by `python -m gen.net.cli prove` ({GENERATOR}). Do not edit; regenerate.\n"
            f"netlist: {relpath(net_path)} sha256 {sha(net_path)}\n"
            f"ranges: {relpath(rg_path)} sha256 {sha(rg_path)}\n"
            f"models: {relpath(silk_import.DEFAULT_MODELS)} sha256 "
            f"{sha(silk_import.DEFAULT_MODELS)}\n"
            f"options: {opts}\n"
            f"ignored: {nc(' '.join(f'{n}.{k}' for n, k in ignored)) or 'none'}\n"
            + extra
            + (f"diode model: {DIODE_MODEL}\n" if DIODE_FIELD in body else "") +
            "evaluation: `native_decide` with the checker interpreted (NetCheck is not "
            + ("precompiled);\n  kernel-only checks use `decide +kernel`\n" if kernel
               else "precompiled)\n") +
            f"body-sha256: {hashlib.sha256(body.encode()).hexdigest()}\n"
            "-/\n")


def options_string(o) -> str:
    s = (f"shard={o.shard} kernel={str(o.kernel).lower()} kernel_sample={o.kernel_sample} "
         f"with_dc={str(o.with_dc).lower()} rule={o.rule} aux={str(o.aux).lower()} "
         f"quad={str(o.quad).lower()}")
    # a gain module (ranges file with [spec.gain]) records it; a DC module's line is unchanged
    return (s + (" gain=true" if getattr(o, "gain", False) else "")
            + (" forced=true" if getattr(o, "forced", False) else "")
            + (" ugf=true" if getattr(o, "ugf", False) else "")
            + (" pm=true" if getattr(o, "pm", False) else "")
            + (" xover=true" if getattr(o, "xover", False) else "")
            + (" stab=true" if getattr(o, "stab", False) else "")
            # the bandwidth module ([spec.stab] with [spec.bw], theorem `bw`)
            + (" bw=true" if getattr(o, "bw", False) else ""))


CHECKED_KERNEL = ("/-- The cover check passes (kernel evaluation; slow). -/\n"
                  "theorem checked : NetCheck.checkCover netlist ranges spec tree = true := by\n"
                  "  decide +kernel\n")
CHECKED_STRING = ("/-- The cover check passes on this certificate (`native_decide`: the checker "
                  "is interpreted).\n-/\n"
                  "theorem checked : NetCheck.checkCert netlist ranges spec cert = true := by\n"
                  "  native_decide\n")

CHECKED_DCX = ("/-- The DC cover check with extra branches (spec §16.6, §17.6a), the Shockley "
               "diode shape `shockleyDio`,\npasses on this certificate (`native_decide`: the "
               "checker is interpreted). -/\n"
               "theorem checked : NetCheck.Dev.checkCertX NetCheck.Dev.level1t "
               "NetCheck.Dev.shockleyDio netlist ranges spec cert = true := by\n  native_decide\n")
# a deck with diodes (spec §17): the DC module of kind `dcx`
DCX_IMPORTS = ["AnalogLean.Net.Dev.LeafX", "AnalogLean.Net.Dev.Level1T"]
DCX_THEOREM = "NetSound.checkCertX_soundM_nonvacuous"   # (Kt N R Sp s) (h) -> dc
DCX_MODELS = "Net.level1tModel Net.Dev.Shockley.model"
# with [spec.offset] (spec §16.8): the difference windows `wins`, checked by checkCertXW
CHECKED_DCXW = ("/-- The DC cover check with extra branches and difference windows (spec "
                "§16.8), the Shockley\ndiode shape `shockleyDio`, passes on this certificate "
                "(`native_decide`: the checker is interpreted). -/\n"
                "theorem checked : NetCheck.Dev.checkCertXW NetCheck.Dev.level1t "
                "NetCheck.Dev.shockleyDio netlist ranges spec wins cert = true := by\n"
                "  native_decide\n")
DCXW_IMPORTS = ["AnalogLean.Net.Dev.DiffXSound", "AnalogLean.Net.Dev.Level1T"]
DCXW_THEOREM = "NetSound.checkCertXW_soundM_nonvacuous"   # (Kt N R Sp W s) (h) -> dc


def x_path(net, rg) -> bool:
    """The DC module states the extended semantics (`IsDCSolutionX`, kind `dcx`) when the
    deck has diodes or the ranges carry anything only that semantics reads: per-device offsets
    (vtOff, betaOff), ranged resistors (resx), [params] variables, or a difference window.
    The plain semantics would silently ignore them."""
    from . import routing
    return routing.x_path(net, rg)


def param_readers(rg) -> dict:
    """{[params]/[devices] variable: [(element, key)] reading it} over the device offsets and
    ranged conductances."""
    out = {v: [] for v in getattr(rg, "vars", ())}
    for (dev, k), e in sorted(getattr(rg, "dev_off", {}).items()):
        for nm in pexpr.names(e):
            out.setdefault(nm, []).append((dev, k))
    for name, e in sorted(getattr(rg, "elem_g", {}).items()):
        for nm in pexpr.names(e):
            out.setdefault(nm, []).append((name, "g"))
    return out


def unread_params(rg) -> list:
    """The variables of the ranges file that no device offset or conductance reads (refused:
    a mismatch parameter with no effect)."""
    return sorted(v for v, rd in param_readers(rg).items()
                  if not rd and v in getattr(rg, "vars", ()))


def mismatch_words(net, rg) -> str:
    """The mismatch sentences of a `dcx` module's `dc` docstring."""
    from . import pelgrom
    parts = []
    mm = getattr(rg, "mismatch", None)
    if mm is not None:
        parts.append(pelgrom.convention(mm) + ".")
        rs = pelgrom.device_ranges(net, mm)
        parts.append("Per device: " + "; ".join(
            f"`{nc(nm)}` W·L = {float(d['wl']):g} µm², ΔVt ±{float(d['hv']) * 1e3:.4f} mV, "
            f"δβ ±{float(d['hb']) * 100:.4f} %" for nm, d in rs.items()) + ".")
    rd = param_readers(rg)
    offs = getattr(rg, "dev_off", {})
    sz = getattr(rg, "sizing", None)
    if sz is not None:
        ws = []
        for v in sz["params"]:
            lo, hi = (Fraction(*x) for x in rg.param_range(v))
            for d, k in rd.get(v, []):
                e = net.element(d)
                w0 = Fraction(*e.wl) * Fraction(*e.l)
                ws.append(f"`{nc(d)}` W ∈ [{float(w0 * (1 + lo)):.3f}, {float(w0 * (1 + hi)):.3f}]"
                          f" µm (W = {float(w0):g}·(1 + `{nc(v)}`) µm, `{nc(v)}` ∈ "
                          f"[{float(lo):g}, {float(hi):g}], L = {float(Fraction(*e.l)):g} µm "
                          "fixed)")
        parts.append("Sizing box (gen/net/sizing.py; [sizing] params): " + "; ".join(ws) +
                     ". This holds for every sizing in the box at every point of the other "
                     "ranges (bias sources are ranged as written in `ranges`). A width enters as "
                     "the gain factor µCox·(1 + s) only (`betaOff`): it scales W at fixed L for "
                     "the DC currents and the DC gain; capacitances stay at the nominal W.")
    elif offs:
        what = {"dvt0": "vt0 + ΔVt", "dbeta": "µCox·(1 + δβ)"}
        parts.append("Parameters and the devices reading them: " + "; ".join(
            f"`{nc(v)}` → " + ", ".join(f"`{nc(d)}` {what.get(k, k)}" for d, k in readers)
            for v, readers in rd.items() if readers) + ".")
        parts.append("A deterministic worst case over the box, not a σ or yield figure "
                     "(independence matters only for a yield corollary, outside Lean); "
                     "per-device ΔVt and δβ only (no gradients or correlation, one "
                     "temperature for all devices); δβ scales the gain factor only (capacitances "
                     "are not in this statement).")
    o = getattr(rg, "offset", None)
    if o is not None:
        y = float(Fraction(*o.max)) * 1e3
        parts.append(f"Window `wins`: V({o.a}) − V({o.b}) ∈ [−{y:g}, +{y:g}] mV at the "
                     "solution (`Net.MeetsDiff`). For a unity follower this is the follower "
                     "output error, not an input-referred offset: it includes the offsets "
                     "through A/(1+A), the finite-gain and common-mode terms and the systematic "
                     "offset of the model; proven through "
                     "`NetSound.checkCertXW_soundM_nonvacuous` with `NetSound.level1tContract`.")
    return " ".join(parts)

NONEMPTY = "(∃ p : Net.Params {nx}, p.In ranges) ∧\n    "


def lambda_words(rg) -> str:
    """For a ranged λ0 (spec §4.2): the sentence that says the statement covers every λ0 of the
    range; '' when both are constant."""
    if not rg.lambdas:
        return ""
    srcs = list(rg.sources)
    parts = []
    for pol in ("n", "p"):
        nm = rg.lambda_name(pol)
        if nm:
            lo, hi = rg.sources[nm]
            parts.append(f"the {'NMOS' if pol == 'n' else 'PMOS'} channel-length coefficient "
                         f"lambda0 in [{lean_emit.qs(lo)}, {lean_emit.qs(hi)}] µm/V (external "
                         f"parameter {srcs.index(nm)}, `{nm}`)")
    return ("The ranges include " + " and ".join(parts) + ", so this holds for every lambda0 "
            "in that range.")


def dc_statement(n, nx, dm=None, dcx=False, wins=False) -> str:
    """The `dc` statement; over the device model `dm` (gen/net/devmodels/) when it is not the
    reference model (`Net.IsDCSolutionM <model>`, `Net.MeetsSpecM <model>`); with diodes
    (`dcx`) over the extended semantics with the Shockley law (`Net.IsDCSolutionX`,
    `Net.MeetsSpecX`, spec §16, §17.2)."""
    if dcx:
        sol, msp = (f"Net.IsDCSolutionX {DCX_MODELS}", f"Net.MeetsSpecX {DCX_MODELS}")
    elif dm is None or dm.NAME == devmodels.DEFAULT:
        sol, msp = "Net.IsDCSolution", "Net.MeetsSpec"
    else:
        sol, msp = f"Net.IsDCSolutionM {dm.LEAN_MODEL}", f"Net.MeetsSpecM {dm.LEAN_MODEL}"
    diff = "      Net.MeetsDiff netlist wins p v ∧\n" if wins else ""
    return (NONEMPTY.format(nx=nx) +
            f"∀ p : Net.Params {nx}, p.In ranges → ∃ v : Fin {n} → ℝ,\n"
            f"      {sol} netlist p v ∧ {msp} netlist spec p v ∧\n{diff}"
            f"      ∀ v' : Fin {n} → ℝ, {sol} netlist p v' →\n"
            f"        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v")


def checked_model(dm) -> str:
    """`checked` over the generic checker with the device record of `dm`."""
    return ("/-- The generic cover check with the device record `" + dm.LEAN_RECORD + "` passes "
            "on this certificate\n(`native_decide`: the checker is interpreted). -/\n"
            f"theorem checked : NetCheck.Dev.checkCert {dm.LEAN_RECORD} netlist ranges spec cert "
            "= true := by\n  native_decide\n")


def diode_words(net, rg) -> str:
    """The diode sentence of a `dcx` module's `dc` docstring (spec §17.2)."""
    names = ", ".join(f"`{nc(e.name)}`" for e in net.diodes)
    ranged = [m for m in sorted({e.model for e in net.diodes}) if rg.diodes[m].lnis is None]
    rw = (" The saturation current of " + ", ".join(f"`{nc(m)}`" for m in ranged) + " is "
          "ranged (external parameter `lnis_<model>`), so this holds for every value in its "
          "range." if ranged else "")
    return (f"Diodes {names}: `Net.Dev.Shockley.model`, SPICE's D law (IS, N, XTI, EG; area "
            "as ln(area) rounded at 1e-12) with its exponent clamped at 128, no series "
            "resistance, breakdown, capacitance or high injection; the MOS model is "
            "`Net.level1tModel`; proven through `NetSound.checkCertX_soundM_nonvacuous` with "
            "`NetSound.level1tContract`." + rw)


def model_words(dm) -> str:
    """The device-model sentence of a `dc` docstring for a model other than the reference."""
    return (f"Device model: `{dm.LEAN_MODEL}` (every MOS; device cards carry the tag "
            f"`{dm.LEAN_TAG}`, which the checker record requires; the semantics does not read "
            "it, the model is the one named in this statement), proven through the "
            f"contract `{dm.LEAN_CONTRACT}`; {dm.DESCRIPTION}." +
            ("" if dm.HAS_NGSPICE else " No ngspice model matches it, so there is no ngspice "
             "cross-check for this module."))


def lean_body(name, net, rg, claim, text, tree_plain, leaves, o) -> str:
    n, nx = len(net.nodes), len(rg.sources)
    dm = devmodels.get(rg.device_model)
    other = dm.NAME != devmodels.DEFAULT
    out = []
    dcx = x_path(net, rg)
    wins = getattr(rg, "offset", None) is not None
    if dcx and (other or o.kernel or leaves):
        raise ValueError("a deck with diodes, device offsets, ranged resistors or a difference "
                         "window: level1t only, no --kernel or --kernel-sample (the DC check "
                         "with extra branches has no kernel forms yet)")
    if dcx and unread_params(rg):
        raise ValueError(f"parameters no device reads: {', '.join(unread_params(rg))}")
    if dcx and wins:
        imports = ["NetCheck", "NetCheck.Dev.DiffX"] + (DCXW_IMPORTS if o.with_dc else [])
    elif dcx:
        imports = ["NetCheck", "NetCheck.Dev.DCX"] + (DCX_IMPORTS if o.with_dc else [])
    elif other:
        imports = ["NetCheck", "NetCheck.Dev.DC"] + (dm.LEAN_IMPORTS if o.with_dc else [])
    else:
        imports = ["NetCheck"] + ([DC_IMPORT] if o.with_dc else [])
    out.append("\n".join(f"import {m}" for m in imports) + "\n")
    out.append(f"namespace {name}\n")
    out.append(vectors.lean_inputs(net, rg, diodes=dcx))
    out.append(vectors.lean_spec("spec", net, rg, claim))
    if wins:
        out.append(vectors.lean_wins("wins", net, rg))
    if dcx and wins:
        out.append(f"/-- The certificate (Lean text format, docs/net-checker-spec.md §8.1). -/\n"
                   f"def cert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
        out.append(CHECKED_DCXW)
        sound = (f"{DCXW_THEOREM} NetSound.level1tContract netlist ranges spec wins cert "
                 "checked")
    elif dcx:
        out.append(f"/-- The certificate (Lean text format, docs/net-checker-spec.md §8.1). -/\n"
                   f"def cert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
        out.append(CHECKED_DCX)
        sound = f"{DCX_THEOREM} NetSound.level1tContract netlist ranges spec cert checked"
    elif other:
        if o.kernel or leaves:
            raise ValueError(f"device model {dm.NAME}: no kernel forms (--kernel, "
                             "--kernel-sample) yet")
        out.append(f"/-- The certificate (Lean text format, docs/net-checker-spec.md §8.1). -/\n"
                   f"def cert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
        out.append(checked_model(dm))
        sound = (f"NetSound.checkCert_soundM_nonvacuous {dm.LEAN_CONTRACT} netlist ranges "
                 "spec cert checked")
    elif o.kernel:
        out.append(f"/-- The cover tree as a structured value (kernel evaluation). -/\n"
                   f"def tree : NetCheck.Tree := {vectors.ltree(tree_plain)}\n")
        out.append(CHECKED_KERNEL)
        sound = (f"⟨NetSound.checkCover_nonempty checked, "
                 f"{DC_THEOREM_TREE} netlist ranges spec tree checked⟩")
    else:
        out.append(f"/-- The certificate (Lean text format, docs/net-checker-spec.md §8.1). -/\n"
                   f"def cert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
        out.append(CHECKED_STRING)
        sound = f"{DC_THEOREM} netlist ranges spec cert checked"
    mos = [e.name for e in net.mos]
    for k, (path, leaf) in enumerate(leaves):
        out.append(f"/-- Leaf `{path or 'root'}` of the cover on its box, by the kernel. -/\n"
                   f"def kbox{k} : NetCheck.Box := {vectors.lbox(leaf.box)}\n\n"
                   f"def kleaf{k} : NetCheck.LeafData := {vectors.lleaf(leaf, mos)}\n\n"
                   f"theorem kernel{k} : NetCheck.checkLeaf netlist kbox{k} kleaf{k} spec = true "
                   f":= by\n  decide +kernel\n")
    if o.with_dc:
        tbd = ", ".join(f"`{nc(d)}`" for d in rg.triode_by_design) or "none"
        lw = lambda_words(rg)
        out.append("/-- The ranges contain a parameter point, and for every parameter point in "
                   "the ranges the circuit\nhas a DC solution that meets the spec, isolated "
                   "within the claimed radius at every node.\nOther DC solutions outside the "
                   "isolation radius are not excluded (a self-biased circuit may have dead "
                   "states).\nDevices exempt from the saturation "
                   f"requirement (declared triode by design): {tbd}."
                   + (f"\n{_wrap(lw)}" if lw else "")
                   + (f"\n{_wrap(model_words(dm))}" if other else "")
                   + (f"\n{_wrap(diode_words(net, rg))}" if net.diodes else "")
                   + (f"\n{_wrap(mismatch_words(net, rg))}" if dcx and mismatch_words(net, rg)
                      else "") + " -/\n"
                   f"theorem dc :\n    {dc_statement(n, nx, dm, dcx, wins)} :=\n  {sound}\n")
    out.append(f"end {name}\n")
    return "\n".join(out)


# ---------------------------------------------------------------- the gain module (spec §9)

GAIN_THEOREM = "NetSound.checkGCert_sound_nonvacuous"   # (N R Sp G s) : checkGCert … = true -> …


def gain_words(net, rg) -> str:
    """The gain of the spec in plain words (for docstrings; no banned words of acceptance)."""
    g = rg.gain
    ukind = net.element(g.src).kind if g.kind != "loop" else None
    g = dataclasses.replace(g, dev=nc(g.dev), src=nc(g.src), out=nc(g.out))
    if g.kind == "loop":
        what = (f"the loop gain (return ratio) of the loop broken at the gate of `{g.dev}`: "
                f"`{g.dev}`'s gate driven by an independent test voltage, every other "
                "connection kept, the gain is minus the change of the gate node's voltage per "
                "unit test voltage (positive for negative feedback)")
        unit = "V/V"
    else:
        what = (f"the DC transfer gain from the source `{g.src}` to node `{g.out}` "
                f"(the derivative of `{g.out}`'s DC voltage with respect to `{g.src}`'s value)")
        unit = "V/µA" if ukind == "I" else "V/V"
    q = Fraction(*g.min)
    bound = (f"its negative is at least {lean_emit.qs(q)} {unit} (`inverting = true`: the "
             f"gain is at most {lean_emit.qs(-q)} {unit})" if g.inverting
             else f"it is at least {lean_emit.qs(q)} {unit}")
    return what, bound


def _wrap(s) -> str:
    import textwrap
    return "\n".join(textwrap.wrap(s, 96, break_long_words=False, break_on_hyphens=False))


def lean_gain_spec(net, rg) -> str:
    g = rg.gain
    n = len(net.nodes)
    what, bound = gain_words(net, rg)
    if g.kind == "loop":
        kind = f".loop {vectors.lstr(g.dev)}"
    else:
        k, o = list(rg.sources).index(g.src), net.nodes.index(g.out)
        kind = (f".transfer {k} {o}  -- from source {g.src} (external parameter {k}) "
                f"to node {g.out} (node {o})")
    doc = _wrap(f"The gain spec. Gain: {what}. Bound: {bound}.")
    return (f"/-- {doc} -/\n"
            f"def gainSpec : NetCheck.GainSpec {n} where\n"
            f"  kind := {kind}\n"
            f"  inverting := {'true' if g.inverting else 'false'}\n"
            f"  min := {vectors.lrat(g.min)}\n")


GCHECKED = ("/-- The gain cover check passes on this certificate (`native_decide`: the checker is "
            "interpreted).\n-/\n"
            "theorem gchecked : NetCheck.checkGCert netlist ranges spec gainSpec gcert = true := "
            "by\n  native_decide\n")


def _sem(dm):
    """(IsDCSolution, MeetsSpec, MeetsGain) names: the reference's, or the `…M <model>` ones."""
    if dm is None:
        return "Net.IsDCSolution", "Net.MeetsSpec", "Net.MeetsGain"
    return tuple(f"Net.{x}M {dm.LEAN_MODEL}" for x in ("IsDCSolution", "MeetsSpec", "MeetsGain"))


def gain_statement(n, nx, dm=None) -> str:
    sol, msp, mg = _sem(dm)
    return (NONEMPTY.format(nx=nx) +
            f"∀ p : Net.Params {nx}, p.In ranges → ∃ v : Fin {n} → ℝ,\n"
            f"      {sol} netlist p v ∧ {msp} netlist spec p v ∧\n"
            f"      (∀ v' : Fin {n} → ℝ, {sol} netlist p v' →\n"
            f"        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧\n"
            f"      {mg} netlist gainSpec p v")


def model_checked(dm, lemma, fn, args) -> str:
    """A checked lemma over the generic checker with the device record of `dm`."""
    return (f"/-- The generic check `{fn}` with the device record `{dm.LEAN_RECORD}` passes on "
            "this certificate\n(`native_decide`: the checker is interpreted). -/\n"
            f"theorem {lemma} : NetCheck.Dev.{fn} {dm.LEAN_RECORD} {args} = true := by\n"
            "  native_decide\n")


GCHECKED_X = ("/-- The gain cover check with offsets (spec §16.9) passes on this certificate "
              "(`native_decide`: the\nchecker is interpreted). -/\n"
              "theorem gchecked : NetCheck.Dev.checkGCertX NetCheck.Dev.level1t netlist ranges "
              "spec gainSpec gcert = true := by\n  native_decide\n")
GAINX_IMPORTS = ["NetCheck", "NetCheck.Dev.GainX", "NetCheck.Dev.Level1T"]
GAINX_DC_IMPORTS = ["AnalogLean.Net.Dev.GainXSound", "AnalogLean.Net.Dev.Level1T"]
GAINX_THEOREM = "NetSound.checkGCertX_soundM_nonvacuous"   # (Kt N R Sp G s) (h)


def gainx_statement(n, nx) -> str:
    sol = f"Net.IsDCSolutionX {DCX_MODELS}"
    return (NONEMPTY.format(nx=nx) +
            f"∀ p : Net.Params {nx}, p.In ranges → ∃ v : Fin {n} → ℝ,\n"
            f"      {sol} netlist p v ∧ Net.MeetsSpecX {DCX_MODELS} netlist spec p v ∧\n"
            f"      (∀ v' : Fin {n} → ℝ, {sol} netlist p v' →\n"
            f"        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧\n"
            f"      Net.MeetsGainX {DCX_MODELS} netlist gainSpec p v")


def lean_gainx_body(name, net, rg, claim, text, o) -> str:
    """The gain module with offsets (kind gainx / gainx_loop, spec §16.9)."""
    n, nx = len(net.nodes), len(rg.sources)
    if other_model(rg) is not None:
        raise ValueError("gain with offsets: level1t only for now")
    if unread_params(rg):
        raise ValueError(f"parameters no device reads: {', '.join(unread_params(rg))}")
    g = rg.gain
    out = ["\n".join(f"import {m}" for m in GAINX_IMPORTS + (GAINX_DC_IMPORTS if o.with_dc
                                                              else [])) + "\n",
           f"namespace {name}\n", vectors.lean_inputs(net, rg),
           vectors.lean_spec("spec", net, rg, claim), lean_gain_spec(net, rg),
           "/-- The gain certificate (Lean text format `NC2`, docs/net-checker-spec.md §8.4): "
           "one cover\ntree whose every leaf carries the DC leaf data and the gain data. -/\n"
           f"def gcert : String := {vectors.lean_string(vectors.wrap_text(text))}\n",
           GCHECKED_X]
    if g.kind != "loop":
        k = list(rg.sources).index(g.src)
        out.append(f"/-- The transfer source `{nc(g.src)}` (external parameter {k}) occurs in no "
                   "vt0 or gain-factor offset\nexpression, so the gain is the derivative with "
                   "respect to the source alone. -/\n"
                   f"theorem srcfree : netlist.offUses {k} = false :=\n  by decide\n")
    if o.with_dc:
        what, bound = gain_words(net, rg)
        tbd = ", ".join(f"`{nc(d)}`" for d in rg.triode_by_design) or "none"
        mw = mismatch_words(net, rg)
        doc = "\n\n".join(_wrap(s) for s in (
            "The ranges contain a parameter point, and for every parameter point in the ranges "
            "the circuit, with every device on its own vt0 and gain-factor offsets, has a DC "
            "solution that meets the spec, isolated within the claimed radius at every node, "
            "and at that solution the gain of `gainSpec` exists and meets its bound.",
            f"Gain: {what}.", f"Bound: {bound}.",
            "Small-signal at DC: the derivative of the DC residual with offsets at the "
            "solution (`Net.MeetsGainX`). Devices exempt from the saturation requirement "
            f"(declared triode by design): {tbd}.") + ((mw,) if mw else ())
            + ((lambda_words(rg),) if rg.lambdas else ()))
        out.append(f"/-- {doc} -/\n"
                   f"theorem gain :\n    {gainx_statement(n, nx)} :=\n  {GAINX_THEOREM} "
                   "NetSound.level1tContract netlist ranges spec gainSpec gcert gchecked\n")
    out.append(f"end {name}\n")
    return "\n".join(out)


def lean_gain_body(name, net, rg, claim, text, o) -> str:
    if is_pvt(rg):
        if not o.with_dc:
            raise ValueError("PVT-box module: the gain module always states `gain`")
        return lean_pvt_body(name, net, rg, claim, text, gain=True)
    if is_fit(rg):
        return lean_fit_gain_body(name, net, rg, claim, text, o)
    if gain_x(rg):
        return lean_gainx_body(name, net, rg, claim, text, o)
    n, nx = len(net.nodes), len(rg.sources)
    dm = other_model(rg)
    out = []
    if dm is not None:
        if not o.with_dc:
            raise ValueError(f"device model {dm.NAME}: a gain module always states `gain`")
        imports = model_imports(dm, "gain")
    else:
        imports = ["NetCheck"] + ([DC_IMPORT] if o.with_dc else [])
    out.append("\n".join(f"import {m}" for m in imports) + "\n")
    out.append(f"namespace {name}\n")
    out.append(vectors.lean_inputs(net, rg))
    out.append(vectors.lean_spec("spec", net, rg, claim))
    out.append(lean_gain_spec(net, rg))
    out.append("/-- The gain certificate (Lean text format `NC2`, docs/net-checker-spec.md §8.4): "
               "one cover\ntree whose every leaf carries the DC leaf data and the gain data. -/\n"
               f"def gcert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
    out.append(model_checked(dm, "gchecked", "checkGCert", "netlist ranges spec gainSpec gcert")
               if dm is not None else GCHECKED)
    if o.with_dc:
        what, bound = gain_words(net, rg)
        tbd = ", ".join(f"`{nc(d)}`" for d in rg.triode_by_design) or "none"
        doc = "\n\n".join(_wrap(s) for s in (
            "The ranges contain a parameter point, and for every parameter point in the ranges "
            "the circuit has a DC solution that meets "
            "the spec, isolated within the claimed radius at every node, and at that solution "
            "the gain of `gainSpec` exists (its small-signal DC equations, with the loop broken "
            "for a loop gain, have an invertible Jacobian) and meets its bound.",
            f"Gain: {what}.", f"Bound: {bound}.",
            "Small-signal at DC: the derivative of the DC residual at the solution, with the "
            f"device model and the {'' if rg.lambdas else 'fixed '}channel-length modulation "
            "of `netlist` and `ranges`. "
            f"Devices exempt from the saturation requirement (declared triode by design): "
            f"{tbd}.") + ((lambda_words(rg),) if rg.lambdas else ())
            + ((model_words(dm),) if dm is not None else ()))
        proof = (f"NetSound.checkGCert_soundM_nonvacuous {dm.LEAN_CONTRACT} netlist ranges spec "
                 "gainSpec gcert gchecked" if dm is not None
                 else f"{GAIN_THEOREM} netlist ranges spec gainSpec gcert gchecked")
        out.append(f"/-- {doc} -/\n"
                   f"theorem gain :\n    {gain_statement(n, nx, dm)} :=\n  {proof}\n")
    out.append(f"end {name}\n")
    return "\n".join(out)


# ---------------------------------------------------------------- fitted devices (spec §18)

FIT_GAIN_THEOREM = "NetSound.Fit.checkGCertF_sound"   # (fits N R Sp G s) : checkGCert … = true -> …
FIT_IMPORTS = ["NetCheck", "NetCheck.Dev.FitGain", "AnalogLean.Net.Dev.FitGainSound"]


def is_fit(rg) -> bool:
    return devmodels.get(rg.device_model).NAME == "fit"


def fit_file():
    """(path, parsed TOML with exact Fractions) of the loaded fit file (FIT_TOML, set by
    `fit.bind_ranges` from the ranges file's [fit] file, or by `fit.use_header`)."""
    import tomllib
    path = os.environ.get("FIT_TOML")
    if not path:
        raise ValueError("device model fit: FIT_TOML is not set")
    with open(path, "rb") as f:
        return path, tomllib.load(f, parse_float=lambda x: Fraction(x))


def fit_problems(net, rg, claim) -> list:
    """The generator's refusals for a fitted module: the audit rules the theorem's meaning
    rests on (`LocalFit.lean`), checked on the inputs."""
    from .devmodels import fit as FM
    path, t = fit_file()
    out = []
    names = [e.name for e in net.mos]
    dup = sorted({x for x in names if names.count(x) > 1})
    if dup:
        out.append(f"duplicate MOS card names {dup} (two cards would share one function)")
    for nm in names:
        if nm not in FM.DEV:
            out.append(f"MOS {nm} has no window in the fit file")
    for nm, F in FM.DEV.items():
        c, h = F["centre"], F.get("half", FM.HALF)
        if not c[1] - h[1] > 0:
            out.append(f"{nm}: d0 - hd = {c[1] - h[1]} is not > 0 (the window reaches vds = 0)")
        if any(x <= 0 for x in h):
            out.append(f"{nm}: a window half-width is not > 0")
        if any(x < 0 for x in F["eps"]):
            out.append(f"{nm}: a band is negative")
    if os.path.realpath(path) != os.path.realpath(os.path.join(str(ROOT), rg.fit_file)):
        out.append(f"the loaded fit file {relpath(path)} is not the ranges file's [fit] file "
                   f"{rg.fit_file}")
    if t.get("deck_sha256") != sha(net.path):
        out.append(f"the fit file's deck_sha256 is not the sha256 of {relpath(net.path)} "
                   "(the fit was made for another deck)")
    for e in net.mos:
        c = FM.DEV.get(e.name, {}).get("card")
        if c is None:
            out.append(f"MOS {e.name}: the fit file records no card (model, pol, w, l)")
            continue
        w = Fraction(*e.wl) * Fraction(*e.l)
        if (c.get("model"), c.get("pol"), Fraction(c.get("w", -1)), Fraction(c.get("l", -1))) \
                != (e.model, e.pol, w, Fraction(*e.l)):
            out.append(f"MOS {e.name}: the fit file's card {c} is not the deck's ({e.model}, "
                       f"{e.pol}, W={w}, L={Fraction(*e.l)})")
    if "band_factor" not in t or "band_rule" not in t:
        out.append("the fit file records no band_factor / band_rule")
    for pol, P in rg.process.items():
        for key in ("mucox", "vt0", "eta"):
            lo, hi = P[key]
            if Fraction(*lo) != Fraction(*hi):
                out.append(f"process.{pol}.{key} is ranged; a fitted ranges file has points "
                           "(the family does not read them)")
    tk = Fraction(t["temp_c"]) + ranges.KELVIN
    if not (Fraction(*rg.t_lo) == Fraction(*rg.t_hi) == tk):
        out.append(f"temperature [{Fraction(*rg.t_lo)}, {Fraction(*rg.t_hi)}] K is not the fit "
                   f"file's {tk} K")
    if any(nd not in claim.isolation for nd in net.nodes):
        out.append("the claim lacks a radius for some node")
    return out


def lean_fits(net) -> str:
    from .devmodels import fit as FM
    path, t = fit_file()
    fields = ("g0", "d0", "b0", "hg", "hd", "hb", "c0", "cg", "cd", "cb", "cgg", "cgd", "cdd",
              "cgb", "cdb", "cbb", "epsI", "epsGm", "epsGds", "epsGmb")
    rows = []
    for e in net.mos:
        F = FM.DEV[e.name]
        vals = (list(F["centre"]) + list(F.get("half", FM.HALF)) + [F[k] for k in FM.MON]
                + list(F["eps"]))
        body = ",\n      ".join(f"{k} := {vectors.lrat((Fraction(v).numerator, Fraction(v).denominator))}"
                                for k, v in zip(fields, vals))
        rows.append(f"({vectors.lstr(e.name)}, [{{\n      {body} }}])")
    doc = _wrap(
        f"The fit table: one window per MOS card, from the fit file `{nc(relpath(path))}` "
        f"(sha256 {sha(path)}; corner {nc(str(t['corner']))}, {t['temp_c']} °C, "
        f"model library sha256 {nc(str(t.get('model_sha256', '?')))}). Window: centre "
        "`(g0, d0, b0)` and half-widths `(hg, hd, hb)` in NMOS-normalised `(vgs, vds, vbs)` (V); "
        "polynomial coefficients in µA, µA/V, µA/V² of `u - centre`; bands `epsI` (µA), "
        "`epsGm`, `epsGds`, `epsGmb` (µS). Every value is a multiple of 1e-12, as the checker "
        "requires.")
    return (f"/-- {doc} -/\n"
            "def fits : NetCheck.FitTable := [\n  " + ",\n  ".join(rows) + "]\n")


def _ngspice_version(t) -> str:
    return str(t.get("ngspice", "?")).replace("*", "").split(":")[0].strip()


def fit_evidence(net, path, t) -> str:
    """The evidence paragraph of a fitted theorem's docstring, every figure read from the fit
    file, so no figure is written by hand."""
    q4 = lambda xs: "(" + ", ".join(f"{float(x):.4g}" for x in xs) + ")"
    cards = []
    for e in net.mos:
        F = t["device"][e.name]
        sm = F.get("samples", {})
        cards.append(f"{e.name}: samples fit {sm.get('fit', '?')}, holdout "
                     f"{sm.get('holdout', '?')}, refinement {sm.get('refine', '?')}; holdout "
                     f"maximum {q4(F['holdout_max'])}, refinement maximum {q4(F['refine_max'])}")
    return (f"Evidence, not proof: the fit file `{nc(relpath(path))}` records simulations with "
            f"{nc(_ngspice_version(t))} of the model library `{nc(os.path.basename(str(t['model_lib'])))}` "
            f"(sha256 {nc(str(t['model_sha256']))}) at corner {nc(str(t['corner']))}, "
            f"{t['temp_c']} °C, and sets the bands by the rule `{nc(str(t['band_rule']))}` with "
            f"band_factor {float(t['band_factor']):g}. Maximum absolute errors of the polynomial over the "
            "samples (current µA; gm, gds, gmb µS): " + "; ".join(nc(c) for c in cards) +
            ". That this model meets `FitsAllF` is not proven.")


def fit_gain_statement(n, nx) -> str:
    return (NONEMPTY.format(nx=nx) +
            "(∃ D : Net.DevFam, Net.FitsAllF ranges fits D) ∧\n"
            f"    ∀ D : Net.DevFam, Net.FitsAllF ranges fits D → ∀ p : Net.Params {nx}, "
            "p.In ranges →\n"
            f"      ∃ v : Fin {n} → ℝ,\n"
            "        Net.IsDCSolutionF netlist D p v ∧ Net.MeetsWindowsF netlist spec fits p v ∧\n"
            f"        (∀ v' : Fin {n} → ℝ, Net.IsDCSolutionF netlist D p v' →\n"
            "          (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧\n"
            "        Net.MeetsGainF netlist gainSpec D p v")


def fit_header(rg) -> str:
    path, t = fit_file()
    return (f"device family: fitted (spec §18); fit file {relpath(path)} sha256 {sha(path)};\n"
            "  the theorem quantifies over every device family meeting the fit table's bands\n"
            "  (`Net.FitsAllF`); that a simulator model meets them is evidence, not proven\n")


def lean_fit_gain_body(name, net, rg, claim, text, o) -> str:
    probs = fit_problems(net, rg, claim)
    if probs:
        raise ValueError("fitted module: " + "; ".join(probs))
    n, nx = len(net.nodes), len(rg.sources)
    out = ["\n".join(f"import {m}" for m in FIT_IMPORTS) + "\n", f"namespace {name}\n",
           vectors.lean_inputs(net, rg), vectors.lean_spec("spec", net, rg, claim),
           lean_gain_spec(net, rg), lean_fits(net),
           "/-- The gain certificate (Lean text format `NC2`, docs/net-checker-spec.md §8.4): "
           "one cover\ntree whose every leaf carries the DC leaf data and the gain data. -/\n"
           f"def gcert : String := {vectors.lean_string(vectors.wrap_text(text))}\n",
           "/-- The fit gain check `NetCheck.Dev.Fit.checkGCert` (spec §9 with §18) passes on "
           "this certificate\n(`native_decide`: the checker is interpreted). -/\n"
           "theorem gchecked : NetCheck.Dev.Fit.checkGCert fits netlist ranges spec gainSpec "
           "gcert = true := by\n  native_decide\n"]
    what, bound = gain_words(net, rg)
    path, t = fit_file()
    unread = (f"`spec.margin` ({check.rat_str(rg.margin)} V), `spec.dMin` "
              f"({check.rat_str(rg.d_min)} V) and `spec.triodeByDesign` "
              f"({', '.join(nc(d) for d in rg.triode_by_design) or 'empty'})")
    doc = "\n\n".join(_wrap(s) for s in (
        "The ranges contain a parameter point; the fit hypothesis `FitsAllF ranges fits` is "
        "satisfiable (the fitted polynomials themselves meet it); and for every device family "
        "`D` that meets it and every parameter point in the ranges, the circuit with each MOS's "
        "current given by `D` has a DC solution with every node in its window and every MOS "
        "bias inside its card's fit window, isolated within the claimed radius at every node, "
        "and at that solution the gain of `gainSpec` exists (its small-signal DC equations, "
        "with the loop broken for a loop gain, have an invertible Jacobian) and meets its "
        "bound.",
        f"Gain: {what}.", f"Bound: {bound}.",
        "Device family: `D nm T u` is the drain terminal current (µA) of the card named `nm` "
        "at temperature `T` and NMOS-normalised bias `u = (vgs, vds, vbs)` (mirrored for a "
        "PMOS card), returned through the source; bulk and gate carry no current. `FitsAllF` "
        "asks, on each window of `fits`, that `D` be differentiable at every point of some "
        "neighbourhood of the window, within `epsI` of the fitted polynomial, and each partial derivative within "
        "its band (`Net.LocalFit`).",
        fit_evidence(net, path, t),
        "Not claimed: anything about the simulator model or any other unless it meets "
        "`FitsAllF`; DC states other than the isolated one, in particular any with a bias "
        "outside the fit windows; saturation or headroom of any device; other corners and "
        "temperatures; the junction, GIDL, tunnelling and substrate currents the family "
        "omits.",
        "The process intervals of `ranges` are points and the family does not read them; the "
        f"process enters only through the fit file. Not read by this statement: {unread}."))
    out.append(f"/-- {doc} -/\n"
               f"theorem gain :\n    {fit_gain_statement(n, nx)} :=\n"
               f"  {FIT_GAIN_THEOREM} fits netlist ranges spec gainSpec gcert gchecked\n")
    out.append(f"end {name}\n")
    return "\n".join(out)


# ---------------------------------------------------------------- PVT-box fits (spec §18.8)

PVT_DC_THEOREM = "NetSound.FitPVT.checkCertC_sound"     # (fits N R Sp s) : checkCertC … = true -> …
PVT_GAIN_THEOREM = "NetSound.FitPVT.checkGCertC_sound"  # (fits N R Sp G s) : checkGCertC … -> …
PVT_IMPORTS = {"dc": ["NetCheck", "NetCheck.Dev.FitPVT", "AnalogLean.Net.Dev.FitPVTSound"],
               "gain": ["NetCheck", "NetCheck.Dev.FitPVTGain",
                        "AnalogLean.Net.Dev.FitPVTGainSound"]}


def is_pvt(rg) -> bool:
    return devmodels.get(rg.device_model).NAME == "fitpvt"


def pvt_fit_path():
    from .devmodels import fitpvt as FP
    return FP._T.get("path", "")


def pvt_header(rg) -> str:
    from .devmodels import fitpvt as _fp
    path = pvt_fit_path()
    return (f"device family: PVT-box fitted (spec §18.8); fit file {relpath(path)} sha256 "
            f"{_fp._T['sha256']};\n  the theorem quantifies over every device family meeting the "
            "fit table's bands over the whole\n  box (`Net.FitsAllFP`); that a simulator model "
            "meets them is evidence, not proven\n")


def pvt_statement(n, nx, gain) -> str:
    return (NONEMPTY.format(nx=nx) +
            "(∃ D, Net.FitsAllFP ranges netlist fits D) ∧\n"
            f"    ∀ D : Net.DevFamP, Net.FitsAllFP ranges netlist fits D → ∀ p : Net.Params {nx}, "
            "p.In ranges →\n"
            f"      ∃ v : Fin {n} → ℝ,\n"
            "        Net.IsDCSolutionFP netlist D p v ∧ Net.MeetsWindowsFC netlist spec fits p v ∧\n"
            f"        {'(' if gain else ''}∀ v' : Fin {n} → ℝ, Net.IsDCSolutionFP netlist D p v' →\n"
            "          (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v"
            + (") ∧\n        Net.MeetsGainFP netlist gainSpec D p v" if gain else ""))


def lean_pvt_body(name, net, rg, claim, text, gain) -> str:
    """The DC (`dc`) or gain (`gain`) module of the PVT-box kind: inputs, the fit table (one
    def per `CPoly`), the certificate, `checked`/`gchecked` by `native_decide` on the
    coordinate-fit checker, and the statement from its soundness theorem."""
    from . import prove_fitpvt
    probs = prove_fitpvt.write_problems(net, rg, rg.path, claim)
    if probs:
        raise ValueError("PVT-box module: " + "; ".join(probs))
    n, nx = len(net.nodes), len(rg.sources)
    out = ["\n".join(f"import {m}" for m in PVT_IMPORTS["gain" if gain else "dc"]) + "\n",
           f"namespace {name}\n",
           "-- `netlist.techN`/`techP` and `ranges.nmos`/`pmos` carry the square-law record's\n"
           "-- fields; the PVT-box statement and its checker do not read them (the devices are the\n"
           "-- fit table's).\n",
           vectors.lean_inputs(net, rg),
           vectors.lean_spec("spec", net, rg, claim)]
    if gain:
        out.append(lean_gain_spec(net, rg))
    out.append(prove_fitpvt.lean_fits(net, rg))
    if gain:
        out += ["/-- The gain certificate (Lean text format `NC2`, docs/net-checker-spec.md §8.4): "
                "one cover\ntree whose every leaf carries the DC leaf data and the gain data. -/\n"
                f"def gcert : String := {vectors.lean_string(vectors.wrap_text(text))}\n",
                "/-- The coordinate-fit gain check `NetCheck.Dev.FitPVT.checkGCertC` (spec §9 with "
                "§18.8) passes on this\ncertificate (`native_decide`: the checker is "
                "interpreted). -/\n"
                "theorem gchecked : NetCheck.Dev.FitPVT.checkGCertC fits netlist ranges spec "
                "gainSpec gcert = true := by\n  native_decide\n"]
        lemma, proof = "gain", (f"{PVT_GAIN_THEOREM} fits netlist ranges spec gainSpec gcert "
                                "gchecked")
    else:
        out += ["/-- The certificate (Lean text format, docs/net-checker-spec.md §8.1). -/\n"
                f"def cert : String := {vectors.lean_string(vectors.wrap_text(text))}\n",
                "/-- The coordinate-fit cover check `NetCheck.Dev.FitPVT.checkCertC` (spec "
                "§18.8) passes on this\ncertificate (`native_decide`: the checker is "
                "interpreted). -/\n"
                "theorem checked : NetCheck.Dev.FitPVT.checkCertC fits netlist ranges spec cert "
                "= true := by\n  native_decide\n"]
        lemma, proof = "dc", f"{PVT_DC_THEOREM} fits netlist ranges spec cert checked"
    paras = [
        "The ranges contain a parameter point; the fit hypothesis `FitsAllFP ranges netlist "
        "fits` is satisfiable (the fitted polynomials themselves meet it); and for every device "
        "family `D` that meets it and every parameter point in the ranges (temperature, "
        "sources and process coordinates), the circuit with each MOS's current given by `D` "
        "has a DC solution with every node in its window and every MOS bias inside its card's "
        "fit window at that point, isolated within the claimed radius at every node"
        + (", and at that solution the gain of `gainSpec` exists (its small-signal DC "
           "equations, with the loop broken for a loop gain, have an invertible Jacobian) and "
           "meets its bound." if gain else ".")]
    if gain:
        what, bound = gain_words(net, rg)
        paras += [f"Gain: {what}." + (PVT_LOOP_WORDS if rg.gain.kind == "loop" else ""),
                  f"Bound: {bound}."]
    paras += [
        "Device family: `D nm T q u` is the drain terminal current (µA) of the card named `nm` "
        "at temperature `T`, with `q` the values of its polarity's model parameters at the "
        "point (`Net.procVals`), and NMOS-normalised bias `u`. `FitsAllFP` asks, at every point "
        "of the ranges, each card's function to meet `Net.LocalFitR` on its window evaluated at "
        "that point (`NetCheck.FitDataC.atPt`).",
        f"Ranges: {prove_fitpvt._range_words(net, rg)}, and the box of process coordinates "
        "below.",
        *prove_fitpvt.evidence_words(prove_fitpvt.fit_toml(), rg),
        f"The fit file is `{nc(relpath(pvt_fit_path()))}`; that the simulator model meets "
        "`FitsAllFP` is not proven. Not claimed: anything about the simulator model unless it "
        "meets `FitsAllFP`; the corner cards; mismatch; geometries other than the cards'; "
        "junction, gate and substrate currents; AC, noise, transient; other DC states, in "
        "particular any with a bias outside the windows; silicon. The full list is in "
        "`AnalogLean/Net/Dev/LocalFit.lean`, section `PVT box`.",
        PVT_UNREAD_WORDS.format(
            margin=lean_emit.qs(rg.margin), dmin=lean_emit.qs(rg.d_min),
            tbd=", ".join(nc(d) for d in rg.triode_by_design) or "empty")]
    doc = "\n\n".join(_wrap(x) for x in paras)
    out.append(f"/-- {doc} -/\n"
               f"theorem {lemma} :\n    {pvt_statement(n, nx, gain)} :=\n  {proof}\n")
    out.append(f"end {name}\n")
    body = "\n".join(out)
    probs = prove_fitpvt.second_reader(body, pvt_fit_path(), [e.name for e in net.mos], rg)
    if probs:
        raise ValueError("PVT-box module: " + "; ".join(probs))
    return body


# The PVT-box theorem docstring's copies of two sentences of AnalogLean/Net/Dev/LocalFit.lean
# (`LoopGainFP`, `MeetsWindowsFC`), in that file's words:
PVT_LOOP_WORDS = (" As `LoopGain`: the gate-break return ratio of `gm·v_g`, not Bode's return "
                  "ratio of the parameter `gm` when the device's source is a free node.")
PVT_UNREAD_WORDS = ("The statement's spec predicate (`Net.MeetsWindowsFC`) reads only the spec's "
                    "node windows: `spec.margin` ({margin} V), `spec.dMin` ({dmin} V) and "
                    "`spec.triodeByDesign` ({tbd}) are not read here.")


def _leaf_count(t) -> int:
    return 1 if t[0] != "split" else _leaf_count(t[3]) + _leaf_count(t[4])


def pvt_shard_cut(plain, parts):
    """The paths ("" the root, then "0" lo / "1" hi per split) of at most `parts` subtrees
    that cover the plain gain tree: the root, then repeatedly the part with most leaves split
    into its two children (a leaf is never split)."""
    def at(path):
        t = plain
        for ch in path:
            t = t[3] if ch == "0" else t[4]
        return t
    cut = [""]
    while len(cut) < parts:
        best = max((p for p in cut if at(p)[0] == "split"), key=lambda p: _leaf_count(at(p)),
                   default=None)
        if best is None:
            break
        i = cut.index(best)
        cut[i:i + 1] = [best + "0", best + "1"]
    return cut, at


def _box_expr(plain, path) -> str:
    """The Lean box of the subtree at `path`: `rootBox ranges` refined by the splits above."""
    b, t = "(NetCheck.rootBox ranges)", plain
    for ch in path:
        f = "lowerBox" if ch == "0" else "upperBox"
        b = f"(NetCheck.{f} {b} {t[1]} ({t[2]}))"
        t = t[3] if ch == "0" else t[4]
    return b


def write_pvt_shards(a, name, net, rg, ignored, claim, tree, base, res, t0, t_search) -> int:
    """The PVT-box gain module as a sharded module (the sharded library): `<Name>/Base.lean`
    (inputs and the fit table), one `<Name>/Part<i>.lean` per subtree of the cover (its text,
    its tree and `pchecked_<i>` on its box by `native_decide`), and `<Name>.lean` (the tree
    above the parts, `splitOk` of each split by `native_decide`, the cover conditions, the
    joined check through `NetCheck.JoinFitPVT` and the statement)."""
    try:
        plain = vectors.gain_plain(tree, net, rg, base)
    except (ValueError, vectors.TextError) as e:
        return fail([str(e)])
    out = pathlib.Path(a.out)
    got = pvt_shard_texts(a.netlist, a.ranges, options_string(a), a.shard, name, net, rg,
                          ignored, claim, plain, out)
    if isinstance(got, list):
        return fail(got)
    files, cut, at = got
    (out.parent / name).mkdir(parents=True, exist_ok=True)
    for path, full in files.items():
        path.write_bytes(full.encode("utf-8"))
    pdir = out.parent / name
    print(f"prove: wrote {out} and {pdir}/ (Base, {len(cut)} parts, cert.nc2; {res.leaves} leaves, "
          f"search {t_search:.1f} s, total {time.time() - t0:.1f} s)")
    print(f"  parts (leaves): {', '.join(str(_leaf_count(at(p))) for p in cut)}")
    return 0


def pvt_shard_texts(netlist, ranges_path, opts, shard, name, net, rg, ignored, claim, plain, out):
    """The files of a sharded PVT-box gain module, {path: full text} (Base, the parts, the final
    file at `out`, `cert.nc2`), with the cut and its subtree accessor; or a list of problems.
    Written by `prove --shard K`; `prove --check` regenerates them from the module's own
    `cert.nc2` and compares every file byte for byte."""
    from . import prove_fitpvt
    probs = prove_fitpvt.write_problems(net, rg, rg.path, claim)
    if probs:
        return ["PVT-box module: " + "; ".join(probs)]
    n, nx, m, nmos = len(net.nodes), len(rg.sources), len(rg.param_names), len(net.mos)
    cut, at = pvt_shard_cut(plain, shard)
    out = pathlib.Path(out)
    pdir = out.parent / name
    files = {}
    base_body = "\n".join(
        ["\n".join(f"import {x}" for x in PVT_IMPORTS["gain"] + ["NetCheck.JoinFitPVT"]) + "\n",
         f"namespace {name}\n",
         "-- `netlist.techN`/`techP` and `ranges.nmos`/`pmos` carry the square-law record's\n"
         "-- fields; the PVT-box statement and its checker do not read them (the devices are the\n"
         "-- fit table's).\n",
         vectors.lean_inputs(net, rg),
         vectors.lean_spec("spec", net, rg, claim), lean_gain_spec(net, rg),
         prove_fitpvt.lean_fits(net, rg), f"end {name}\n"])
    probs = prove_fitpvt.second_reader(base_body, pvt_fit_path(), [e.name for e in net.mos], rg)
    if probs:
        return ["PVT-box module (base): " + "; ".join(probs)]
    files[pdir / "Base.lean"] = (base_body, f"role: base of {name} (inputs and fit table)\n")
    empty = "(NetCheck.GTree.leaf ⟨[], [], [], [], []⟩ ⟨[], [], []⟩)"
    for i, path in enumerate(cut):
        sub = at(path)
        text = vectors.encode_gain_plain(sub, n, m, nmos)
        body = (f"import AnalogLeanCerts.{name}.Base\n\nnamespace {name}\n\n"
                f"/-- Part {i}: the subtree at `{path or 'root'}` ({_leaf_count(sub)} leaves) as "
                "a gain certificate text (`NC2`). -/\n"
                f"def part_{i} : String := {vectors.lean_string(vectors.wrap_text(text))}\n\n"
                f"def ptree_{i} : NetCheck.GTree := (NetCheck.parseGCert part_{i}).getD {empty}\n\n"
                f"/-- The coordinate-fit gain tree check passes on part {i} on its box "
                "(`native_decide`: the checker is interpreted). -/\n"
                f"theorem pchecked_{i} : NetCheck.Dev.FitPVT.checkGTree fits netlist spec gainSpec "
                f"(NetCheck.Parse.maxSplits - {len(path)}) ptree_{i} {_box_expr(plain, path)} = "
                "true := by\n  native_decide\n\n"
                f"end {name}\n")
        files[pdir / f"Part{i}.lean"] = (body, f"role: part {i} of {name} (subtree "
                                              f"{path or 'root'}, {_leaf_count(sub)} leaves)\n")
    splits = []

    def term(path):
        if path in cut:
            return f"ptree_{cut.index(path)}"
        t = at(path)
        return f"(NetCheck.GTree.split {t[1]} ({t[2]}) {term(path + '0')} {term(path + '1')})"

    def proof(path):
        if path in cut:
            return f"pchecked_{cut.index(path)}"
        t = at(path)
        j = len(splits)
        splits.append(f"theorem split_{j} : NetCheck.splitOk {_box_expr(plain, path)} {t[1]} "
                      f"({t[2]}) = true := by\n  native_decide\n")
        return (f"(NetCheck.JoinFitPVT.gtree_split split_{j}\n    {proof(path + '0')}\n    "
                f"{proof(path + '1')})")

    tree_def = f"def tree : NetCheck.GTree :=\n  {term('')}\n"
    pf = proof("")
    try:
        final = lean_pvt_body(name, net, rg, claim, "", gain=True)
    except ValueError as e:
        return [str(e)]
    # the statement paragraph and theorem of the unsharded module, on the joined tree
    stmt = final[final.rindex("/-- "):final.rindex(f"end {name}")]
    stmt = stmt.replace(f"{PVT_GAIN_THEOREM} fits netlist ranges spec gainSpec gcert gchecked",
                        "NetSound.FitPVT.checkCoverGain_soundC fits netlist ranges spec gainSpec "
                        "tree joined")
    fbody = "\n".join(
        ["\n".join(f"import AnalogLeanCerts.{name}.Part{i}" for i in range(len(cut))) + "\n",
         f"namespace {name}\n", tree_def, *splits,
         "/-- The cover conditions (§18.2 with §9.8 and §18.8) hold (`native_decide`). -/\n"
         "theorem conds : NetCheck.JoinFitPVT.coverCondsGain fits netlist ranges spec gainSpec "
         "= true := by\n  native_decide\n",
         "/-- The coordinate-fit gain cover check passes on `tree`, joined from the parts. -/\n"
         "theorem joined : NetCheck.Dev.FitPVT.checkCoverGain fits netlist ranges spec gainSpec "
         f"tree = true :=\n  NetCheck.JoinFitPVT.coverGain conds\n    {pf}\n",
         stmt, f"end {name}\n"])
    # the whole certificate beside the module: the audit checks `tree` against its parse
    cert_text = vectors.wrap_text(vectors.encode_gain_plain(plain, n, m, nmos))
    cert_path = pdir / "cert.nc2"
    cert_sha = hashlib.sha256(cert_text.encode("utf-8")).hexdigest()
    files[out] = (fbody, f"role: final of {name} ({len(cut)} parts, {_leaf_count(plain)} leaves)\n"
                         f"certificate: {name}/cert.nc2 sha256 {cert_sha}\n")
    texts = {}
    for path, (body, role) in files.items():
        full = header(netlist, ranges_path, opts, body, ignored, model_header(rg) + role) + body
        why = lean_comments_ok(full)
        if why:
            return [f"generated text: {why}"]
        texts[path] = full
    texts[cert_path] = cert_text
    return texts, cut, at


# ---------------------------------------------------------------- the forced module (spec §12)

FORCED_THEOREM = "NetSound.checkFCert_sound"   # (N R Sp G S s) : checkFCert … = true -> MeetsForced


def lean_solve_spec(net, rg) -> str:
    s = rg.solve
    names = list(rg.sources)
    k, j, o = names.index(s.free), names.index(s.ref), net.nodes.index(s.node)
    unit = "V" if net.element(s.free).kind == "V" else "µA"
    s = dataclasses.replace(s, free=nc(s.free), ref=nc(s.ref), node=nc(s.node))
    return ("/-- The output-forced solve (docs/net-checker-spec.md §12): the value of source "
            f"`{s.free}` is solved for,\nnode `{s.node}` is held at every value of "
            f"[{lean_emit.qs(Fraction(*s.lo))}, {lean_emit.qs(Fraction(*s.hi))}] V, and "
            f"|{s.free} − {s.ref}| ≤ {lean_emit.qs(Fraction(*s.offset_max))} {unit}. -/\n"
            f"def solveSpec : NetCheck.SolveSpec {len(net.nodes)} where\n"
            f"  free := {k}  -- source {s.free} (external parameter {k})\n"
            f"  ref := {j}  -- source {s.ref} (external parameter {j})\n"
            f"  node := {o}  -- node {s.node}\n"
            f"  lo := {vectors.lrat(s.lo)}\n"
            f"  hi := {vectors.lrat(s.hi)}\n"
            f"  offsetMax := {vectors.lrat(s.offset_max)}\n")


FCHECKED = ("/-- The forced cover check passes on this certificate (`native_decide`: the checker "
            "is interpreted).\n-/\n"
            "theorem fchecked : NetCheck.checkFCert netlist ranges spec gainSpec solveSpec fcert "
            "= true := by\n  native_decide\n")


def forced_doc(net, rg) -> str:
    s, g = rg.solve, rg.gain
    unit = "V" if net.element(s.free).kind == "V" else "µA"
    gunit = "V/V" if unit == "V" else "V/µA"
    s = dataclasses.replace(s, free=nc(s.free), ref=nc(s.ref), node=nc(s.node))
    tbd = ", ".join(f"`{nc(d)}`" for d in rg.triode_by_design) or "none"
    lo, hi = lean_emit.qs(Fraction(*s.lo)), lean_emit.qs(Fraction(*s.hi))
    y = lean_emit.qs(Fraction(*s.offset_max))
    q = Fraction(*g.min)
    bound = (f"its negative is at least {lean_emit.qs(q)} {gunit}" if g.inverting
             else f"it is at least {lean_emit.qs(q)} {gunit}")
    paras = (
        f"DC gain without feedback over an output swing (gain form 3). The ranges contain a "
        f"parameter "
        f"point and {lo} ≤ {hi}; for every parameter point in the ranges and every output voltage "
        f"Vo in [{lo}, {hi}] V there is a value u of the input source `{s.free}` with "
        f"|u − {s.ref}| ≤ {y} {unit} (the reference source `{s.ref}` at the same parameter "
        f"point) such that, with `{s.free}` set to u, the circuit has a DC operating point with "
        f"node `{s.node}` at exactly Vo that meets the spec, and at that operating point the DC "
        f"transfer gain from `{s.free}` to `{s.node}` exists and {bound}.",
        f"The gain is from the one solved input `{s.free}`, every other source (`{s.ref}` "
        f"included) held: the single-input gain, not the differential gain (they differ by the "
        f"common-mode term). The offset bound covers u − {s.ref} as solved, which is the "
        f"systematic offset of the mismatch-free model (process values are shared by every "
        f"device of a polarity, so device mismatch is not included) plus the input change that "
        f"moves the output across the swing (about Vo/A at gain A). "
        f"The range of `{s.free}` in the ranges file only needs to be non-empty (u replaces "
        f"its value).",
        f"The output is held at Vo by the statement (u is solved for it); nothing is claimed "
        f"about whether the circuit, having no feedback, settles at that point. The "
        f"operating point is locally unique: no other (u', v') with `{s.node}` at Vo solves the "
        f"circuit within the claimed radius in u and at every other node.",
        "Small-signal at DC with the device model and the "
        f"{'' if rg.lambdas else 'fixed '}channel-length modulation of "
        f"`netlist` and `ranges`. Devices exempt from the saturation requirement (declared "
        f"triode by design): {tbd}.") + ((lambda_words(rg),) if rg.lambdas else ())
    return "\n\n".join(_wrap(x) for x in paras)


def lean_forced_body(name, net, rg, claim, text, o) -> str:
    """The forced module; `claim` keyed by unknown names (radius of index o: the free
    source)."""
    from . import forced
    dm = other_model(rg)
    out = []
    imports = model_imports(dm, "forced") if dm is not None else ["NetCheck", DC_IMPORT]
    out.append("\n".join(f"import {m}" for m in imports) + "\n")
    out.append(f"namespace {name}\n")
    out.append(vectors.lean_inputs(net, rg))
    out.append(vectors.lean_spec("spec", net, rg, forced.claim_by_node(net, rg, claim)))
    out.append(lean_gain_spec(net, rg))
    out.append(lean_solve_spec(net, rg))
    out.append("/-- The forced certificate (Lean text format `NC3`, docs/net-checker-spec.md "
               "§12.10): one cover tree\nwhose every leaf carries the forced DC leaf data and "
               "the gain data. -/\n"
               f"def fcert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
    if dm is not None:
        out.append(model_checked(dm, "fchecked", "checkFCert",
                                 "netlist ranges spec gainSpec solveSpec fcert"))
        doc = forced_doc(net, rg) + "\n\n" + _wrap(model_words(dm))
        out.append(f"/-- {doc} -/\n"
                   f"theorem gain : Net.MeetsForcedM {dm.LEAN_MODEL} netlist ranges spec gainSpec "
                   "solveSpec :=\n"
                   f"  NetSound.checkFCert_soundM {dm.LEAN_CONTRACT} netlist ranges spec gainSpec "
                   "solveSpec fcert fchecked\n")
    else:
        out.append(FCHECKED)
        out.append(f"/-- {forced_doc(net, rg)} -/\n"
                   f"theorem gain : Net.MeetsForced netlist ranges spec gainSpec solveSpec :=\n"
                   f"  {FORCED_THEOREM} netlist ranges spec gainSpec solveSpec fcert fchecked\n")
    out.append(f"end {name}\n")
    return "\n".join(out)


def write_forced(a, name, net, rg, ignored, claim, tree, base, res, t0, t_search) -> int:
    """The forced module (spec §12; ranges file with [solve])."""
    from . import forced
    text = vectors.to_lean_forced_text(tree, net, rg, base)
    body = lean_forced_body(name, net, rg, claim, text, a)
    diffs = lean_emit.round_trip(net, rg, forced.claim_by_node(net, rg, claim), body)
    gm = lean_emit.gain_mismatch(net, rg, body)
    sm = lean_emit.solve_mismatch(net, rg, body)
    if diffs or gm or sm:
        return fail([f"round trip: {d}" for d in diffs[:20]] + [f"round trip: {x}"
                                                               for x in (gm, sm) if x])
    full = header(a.netlist, a.ranges, options_string(a), body, ignored,
                  model_header(rg)) + body
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    why = lean_comments_ok(full)
    if why:
        return fail([f"generated text: {why} (an input name or path breaks a Lean comment)"])
    why = leanexe_gate(full)
    if why:
        return fail([why])
    out.write_bytes(full.encode("utf-8"))
    from .cli import fx
    print(f"prove: wrote {out} ({len(full)} bytes, {res.leaves} leaves, "
          f"search {t_search:.1f} s, total {time.time() - t0:.1f} s)")
    none = "not reported by the Lean gate"
    print(f"  gain bound (minimum over leaves): "
          f"{none if res.gain_bound is None else fx(res.gain_bound, 4)}; "
          f"theorem states >= {check.rat_str(rg.gain.min)}")
    off = (none if res.offset is None else
           f"[{fx(res.offset[0], 4, 1000)}, {fx(res.offset[1], 4, 1000)}] mV")
    print(f"  offset {rg.solve.free} - {rg.solve.ref} in {off}; theorem states |offset| <= "
          f"{check.rat_str(rg.solve.offset_max)}")
    return 0


def regenerate_forced(name, o, body, net, rg, claim_nodes, net_path, rg_path, ignored):
    """regenerate() for a forced module: the NC3 text embedded as `fcert`."""
    from . import forced
    if rg.solve is None:
        return ["the module is a forced module but the ranges file has no [solve]"]
    lit = re.search(r'^def fcert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    if not lit:
        return ["no `def fcert : String` literal"]
    ctext = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
    ft = vectors.parse_forced_text(ctext)
    if ft is None:
        return ["the embedded forced certificate does not parse"]
    claim = derived_claim(net, rg, vectors.gain_plain_to_tree(ft, rg.param_names,
                                                             [e.name for e in net.mos]),
                          claim_nodes, by_node=lambda c: forced.claim_by_node(net, rg, c))
    if isinstance(claim, list):
        return claim
    new_body = lean_forced_body(name, net, rg, claim, ctext, o)
    return header(net_path, rg_path, options_string(o), new_body, ignored,
                  model_header(rg)) + new_body


# ---------------------------------------------------------------- the UGF module (spec §13)

UGF_THEOREM = "NetSound.checkUCert_sound"   # (N R Sp G U dev) (hk : G.kind = .loop dev) s h
UGF_IMPORTS = ("NetCheck", DC_IMPORT, "AnalogLean.Net.Sound.Freq")
UGF2_THEOREM = "NetSound.checkUCert2_sound"  # same arguments; conclusion MeetsUGF2 (S2, §13.10)
UGF2_IMPORTS = ("NetCheck", DC_IMPORT, "AnalogLean.Net.Sound.FreqS2")
UGF2_LIMITS = ("C = explicit capacitors, constant gate overlap capacitance and the intrinsic gate "
               "capacitance of the Meyer model by region (cox·W·L: saturation Cgs = 2/3; triode "
               "Cgs in [1/2, 2/3], Cgd in [0, 1/2]; cutoff Cgs in [0, 2/3], Cgb in [0, 1]); the "
               "theorem holds for every admissible gate-capacitance matrix of the Meyer model "
               "(`Net.CapAdm`: each device's intervals chosen by its region at the DC solution, "
               "with source and drain taken by the channel's orientation); taking the whole "
               "interval within a region is conservative. Not modelled: junction capacitances "
               "(Cdb, Csb), gate-bulk overlap (CGBO) and other bias-dependent capacitances; "
               "relative to a full device model the effect of the omitted capacitances is "
               "unknown in sign. Cgb outside cutoff is zero in the MOS1 Meyer model, not in BSIM-class "
               "models.")
UGF2_ALL_SAT = ("No device is declared triode by design, so the spec puts every device in "
                "saturation, where the Meyer set is a single point (Cgs = 2/3·cox·W·L, Cgd = Cgb "
                "= 0 for the intrinsic part): here \"every admissible gate-capacitance matrix\" "
                "is one matrix.")


def is_s2(rg) -> bool:
    """A UGF module of stage S2 (spec §13.10): cox > 0 on some polarity."""
    from . import freq
    return any(freq.cox_of(rg, pol) for pol in "np")
UGF_LIMITS = ("C = explicit capacitors plus constant gate overlap capacitance; no intrinsic "
              "gate (Meyer), junction or bias-dependent capacitances — relative to a full "
              "device model the effect of the omitted capacitances is unknown in sign.")


def hz_words(f) -> str:
    q = Fraction(*f)
    for unit, sc in (("GHz", 10**9), ("MHz", 10**6), ("kHz", 10**3)):
        if q >= sc:
            return f"{lean_emit.qs(q / sc)} {unit} ({lean_emit.qs(q)} Hz)"
    return f"{lean_emit.qs(q)} Hz"


def lean_ugf_spec(rg) -> str:
    return (f"/-- The unity-gain-frequency spec: f = {hz_words(rg.ugf.f)}. -/\n"
            f"def ugfSpec : NetCheck.UgfSpec := ⟨{vectors.lrat(rg.ugf.f)}⟩\n")


UCHECKED = ("/-- The UGF cover check passes on this certificate (`native_decide`: the checker is "
            "interpreted).\n-/\n"
            "theorem uchecked : NetCheck.checkUCert netlist ranges spec gainSpec ugfSpec ucert = "
            "true := by\n  native_decide\n")
UCHECKED2 = ("/-- The UGF cover check of stage S2 (Meyer capacitances, `checkUCert2`) passes on this "
             "certificate (`native_decide`: the checker is interpreted).\n-/\n"
             "theorem uchecked : NetCheck.checkUCert2 netlist ranges spec gainSpec ugfSpec ucert = "
             "true := by\n  native_decide\n")


def _s2(name, dm) -> str:
    """An S2 spec's name: the reference's, or `Net.<name>M <model> <cap model>`."""
    return f"Net.{name}" if dm is None else f"Net.{name}M {dm.LEAN_MODEL} {dm.LEAN_CAPMODEL}"


def ugf_statement(n, nx, dev, s2=False, dm=None) -> str:
    meets = (_s2("MeetsUGF2", dm) if s2 else "Net.MeetsUGF" if dm is None
             else f"Net.MeetsUGFM {dm.LEAN_MODEL}")
    sol, msp, mg = _sem(dm)
    return (NONEMPTY.format(nx=nx) +
            f"∀ p : Net.Params {nx}, p.In ranges → ∃ v : Fin {n} → ℝ,\n"
            f"      {sol} netlist p v ∧ {msp} netlist spec p v ∧\n"
            f"      (∀ v' : Fin {n} → ℝ, {sol} netlist p v' →\n"
            f"        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧\n"
            f"      {mg} netlist gainSpec p v ∧\n"
            f"      {meets} netlist p v {vectors.lstr(dev)} (ugfSpec.f : ℝ)")


def ugf_doc(net, rg) -> str:
    s2 = is_s2(rg)
    what, bound = gain_words(net, rg)
    dev = nc(rg.ugf.dev)
    tbd = ", ".join(f"`{nc(d)}`" for d in rg.triode_by_design) or "none"
    ov = []
    for pol, nm in (("n", "NMOS"), ("p", "PMOS")):
        so, do = (Fraction(*rg.process[pol].get(k, (0, 1))) for k in ("cgso", "cgdo"))
        ov.append(f"{nm} cgso {lean_emit.qs(so)} F/µm, cgdo {lean_emit.qs(do)} F/µm")
    caps = [e for e in net.elements if e.kind == "C"]
    capw = (", ".join(f"`{nc(e.name)}` {lean_emit.qs(e.value)} F" for e in caps)
            if caps else "none")
    paras = (
        "The ranges contain a parameter point, and for every parameter point in the ranges the "
        "circuit has a DC solution that meets the spec, isolated within the claimed radius at "
        "every node; at that solution the DC gain of `gainSpec` meets its bound, and the loop "
        f"gain T(jω) broken at the gate of `{dev}` has |T(jω)| ≥ 1 at every angular frequency "
        f"ω in [0, 2π·f] with f = {hz_words(rg.ugf.f)}"
        + (", for every admissible gate-capacitance matrix of the Meyer model" if s2 else "")
        + ": the unity-gain frequency is at least f.",
        f"Gain: {what}. Bound: {bound}.",
        f"T(jω) is the return ratio of the gate-voltage-controlled current gm·v_g of `{dev}`: "
        f"the gate of `{dev}` is driven by an independent test voltage and `{dev}` keeps its "
        "dependence on its own source, drain and bulk voltages; every capacitor stays "
        "connected, the gate capacitances of the device included on its original gate node, so "
        "1 + T = det(J + jωC) / det(J' + jωC) (matrix determinant lemma; not proven in Lean, "
        "not used by the proof). This is not Bode's return ratio of the device's gm·v_gs (the "
        "two differ when its source is a free node).",
        f"Capacitances: {UGF2_LIMITS if s2 else UGF_LIMITS} Capacitor cards: {capw}. Overlaps "
        f"(`netlist.ovN`, `netlist.ovP`): {'; '.join(ov)}; per device cgso·W gate to source and "
        "cgdo·W gate to drain, W = wl·l in µm."
        + (f" Gate oxide (`netlist.coxN`, `netlist.coxP`): {cox_words(rg)}; L = l in µm." if s2
           else "")
        + (" " + UGF2_ALL_SAT if s2 and not rg.triode_by_design else ""),
        "Small-signal with the device model and the "
        f"{'' if rg.lambdas else 'fixed '}channel-length modulation of `netlist` and "
        f"`ranges`. Devices exempt from the saturation requirement (declared triode by "
        f"design): {tbd}.") + ((lambda_words(rg),) if rg.lambdas else ())
    return "\n\n".join(_wrap(x) for x in paras)


def cox_words(rg) -> str:
    from . import freq
    return "; ".join(f"{nm} cox {lean_emit.qs(freq.cox_of(rg, pol))} F/µm²"
                     for pol, nm in (("n", "NMOS"), ("p", "PMOS")))


def lean_ugf_body(name, net, rg, claim, text, o) -> str:
    n, nx = len(net.nodes), len(rg.sources)
    s2 = is_s2(rg)
    dm = other_model(rg)
    out = []
    imports = (model_imports(dm, "ugf2" if s2 else "ugf") if dm is not None
               else UGF2_IMPORTS if s2 else UGF_IMPORTS)
    out.append("\n".join(f"import {m}" for m in imports) + "\n")
    out.append(f"namespace {name}\n")
    out.append(vectors.lean_inputs(net, rg))
    out.append(vectors.lean_spec("spec", net, rg, claim))
    out.append(lean_gain_spec(net, rg))
    out.append(lean_ugf_spec(rg))
    out.append("/-- The UGF certificate (Lean text format `NC4`, docs/net-checker-spec.md §13.8): "
               "one cover\ntree whose every leaf carries the DC leaf data, the gain data and its "
               "slice list. -/\n"
               f"def ucert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
    dev = rg.ugf.dev
    if dm is not None:
        out.append(model_checked(dm, "uchecked", "checkUCert2" if s2 else "checkUCert",
                                 "netlist ranges spec gainSpec ugfSpec ucert"))
        doc = (ugf_doc(net, rg) + "\n\n" + _wrap(model_words(dm))
               + ("\n\n" + _wrap(cap_words(dm)) if s2 else ""))
        proof = ((f"NetSound.checkUCert2_soundM {dm.LEAN_CONTRACT} {dm.LEAN_CONTRACTC} "
                  if s2 else f"NetSound.checkUCert_soundM {dm.LEAN_CONTRACT} ")
                 + f"netlist ranges spec gainSpec ugfSpec {vectors.lstr(dev)} rfl ucert uchecked")
    else:
        out.append(UCHECKED2 if s2 else UCHECKED)
        doc = ugf_doc(net, rg)
        proof = (f"{UGF2_THEOREM if s2 else UGF_THEOREM} netlist ranges spec gainSpec ugfSpec "
                 f"{vectors.lstr(dev)} rfl ucert uchecked")
    out.append(f"/-- {doc} -/\n"
               f"theorem ugf :\n    {ugf_statement(n, nx, dev, s2, dm)} :=\n  {proof}\n")
    out.append(f"end {name}\n")
    return "\n".join(out)


def write_ugf(a, name, net, rg, ignored, tree, base, work, t0, t_search) -> int:
    """The UGF module (spec §13; ranges file with [spec.ugf]): slice lists by the producer
    (leaves split where needed), the claim of the final cover, the NC4 text."""
    from . import freq, freq_search
    from .cli import fx
    tree, slices, stats = freq_search.produce(net, rg, tree, base, log=print)
    if stats["failed"]:
        return fail([f"ugf: no slice list for {stats['failed']} leaves (the UGF bound may be "
                     "too high for the cover, or the leaves too wide)"])
    res = cover_for_claim(net, rg, tree)
    if not res.ok:
        return fail([f"check: leaf {p or 'root'}: {why}" for p, why in res.failures[:20]])
    doc = cert.claim_from_cover(net, rg, res)
    if zero_radii(doc):
        return fail(zero_radii(doc))
    cl_path = os.path.join(work, "ugf.claim.json")
    cert.write_claim(cl_path, doc)
    claim = cert.read_claim(cl_path, net, rg)
    text = freq.to_lean_ugf_text(tree, slices, net, rg)
    body = lean_ugf_body(name, net, rg, claim, text, a)
    diffs = lean_emit.round_trip(net, rg, claim, body)
    gm = lean_emit.gain_mismatch(net, rg, body)
    um = lean_emit.ugf_mismatch(net, rg, body)
    if diffs or gm or um:
        return fail([f"round trip: {d}" for d in diffs[:20]] + [f"round trip: {x}"
                                                               for x in (gm, um) if x])
    full = header(a.netlist, a.ranges, options_string(a), body, ignored,
                  model_header(rg)) + body
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    why = lean_comments_ok(full)
    if why:
        return fail([f"generated text: {why} (an input name or path breaks a Lean comment)"])
    why = leanexe_gate(full)
    if why:
        return fail([why])
    out.write_bytes(full.encode("utf-8"))
    print(f"prove: wrote {out} ({len(full)} bytes, {res.leaves} leaves, {stats['slices']} "
          f"slices, search {t_search:.1f} s, total {time.time() - t0:.1f} s)")
    print(f"  gain bound (minimum over leaves): {gain_bound_words(res)}; "
          f"theorem states >= {check.rat_str(rg.gain.min)}; UGF theorem: f >= "
          f"{hz_words(rg.ugf.f)}")
    return 0


def regenerate_ugf(name, o, body, net, rg, claim, net_path, rg_path, ignored):
    """regenerate() for a UGF module: the NC4 text embedded as `ucert`."""
    if not o.ugf:
        return ["the ranges file has [spec.ugf] but the module is not a UGF module"]
    if rg.ugf is None:
        return ["the module is a UGF module but the ranges file has no [spec.ugf]"]
    lit = re.search(r'^def ucert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    if not lit:
        return ["no `def ucert : String` literal"]
    ctext = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
    from . import freq
    ut = freq.parse_ugf_text(ctext)
    if ut is None:
        return ["the embedded UGF certificate does not parse"]
    claim = derived_claim(net, rg, vectors.gain_plain_to_tree(ut[0], rg.param_names,
                                                             [e.name for e in net.mos]), claim)
    if isinstance(claim, list):
        return claim
    new_body = lean_ugf_body(name, net, rg, claim, ctext, o)
    return header(net_path, rg_path, options_string(o), new_body, ignored,
                  model_header(rg)) + new_body


# ---- phase-margin modules (spec §13.11; checker NetCheck/FreqPM.lean)

PM_IMPORTS = ("NetCheck", "NetCheck.FreqPM", DC_IMPORT, "AnalogLean.Net.Sound.FreqS2",
              "AnalogLean.Net.Sound.FreqPM")
PM_THEOREM = "NetSound.checkPMCert2_sound"        # (N R Sp G P dev) (hk : G.kind = .loop dev) s h
PMUGF_THEOREM = "NetSound.checkPMUgfCert2_sound"  # (N R Sp G P f) (hf : P.f = some f) dev hk s h
PM_LIMITS = ("For the phase margin the direction of the omitted capacitances is not fixed: "
             "they add poles (usually less margin) but also lower the crossover frequency (often "
             "more margin); the margin bound is a statement about this capacitance model only.")
PM_WE = 63 * 10**9        # ω_m of the producer (rad/s); not part of the statement
PCHECKED = ("/-- The PM cover check (`checkPMCert2`: gain, {what}phase margin, S2 capacitances) "
            "passes on this certificate (`native_decide`: the checker is interpreted).\n-/\n"
            "theorem pchecked : NetCheck.checkPMCert2 netlist ranges spec gainSpec pmSpec pcert = "
            "true := by\n  native_decide\n")


def deg_words(t) -> str:
    """arctan(t) in degrees, rounded down to 4 decimals (the statement's margin is at least it)."""
    import mpmath
    with mpmath.workdps(40):
        d = mpmath.degrees(mpmath.atan(mpmath.mpf(t[0]) / t[1]))
        k = int(mpmath.floor(d * 10**4))
    return f"{k // 10**4}.{k % 10**4:04d}°"


def deg_q(q) -> str:
    return lean_emit.qs(Fraction(*q))


def lean_pm_spec(rg) -> str:
    f = "none" if rg.ugf is None else "some ugfSpec.f"
    return (f"/-- The phase-margin spec: t = {lean_emit.qs(Fraction(*rg.pm.t))}, arctan t ≥ "
            f"{deg_words(rg.pm.t)} (min_deg {lean_emit.qs(Fraction(*rg.pm.min_deg))}°, t = "
            f"⌈tan·10⁴⌉/10⁴); f "
            + ("none (no UGF test)" if rg.ugf is None else "= ugfSpec.f (the combined check)")
            + ". -/\n"
            f"def pmSpec : NetCheck.PMSpec := ⟨{vectors.lrat(rg.pm.t)}, {f}⟩\n")


def pm_statement(n, nx, dev, ugf, dm=None) -> str:
    sol, msp, mg = _sem(dm)
    return (NONEMPTY.format(nx=nx) +
            f"∀ p : Net.Params {nx}, p.In ranges → ∃ v : Fin {n} → ℝ,\n"
            f"      {sol} netlist p v ∧ {msp} netlist spec p v ∧\n"
            f"      (∀ v' : Fin {n} → ℝ, {sol} netlist p v' →\n"
            f"        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧\n"
            f"      {mg} netlist gainSpec p v ∧\n"
            + (f"      {_s2('MeetsUGF2', dm)} netlist p v {vectors.lstr(dev)} (ugfSpec.f : ℝ) ∧\n"
               if ugf else "")
            + f"      {_s2('MeetsPM2', dm)} netlist p v {vectors.lstr(dev)} pmSpec.t")


def pm_doc(net, rg) -> str:
    ugf = rg.ugf is not None
    what, bound = gain_words(net, rg)
    dev = nc(rg.pm.dev)
    tbd = ", ".join(f"`{nc(d)}`" for d in rg.triode_by_design) or "none"
    ov = []
    for pol, nm in (("n", "NMOS"), ("p", "PMOS")):
        so, do = (Fraction(*rg.process[pol].get(k, (0, 1))) for k in ("cgso", "cgdo"))
        ov.append(f"{nm} cgso {lean_emit.qs(so)} F/µm, cgdo {lean_emit.qs(do)} F/µm")
    caps = [e for e in net.elements if e.kind == "C"]
    capw = (", ".join(f"`{nc(e.name)}` {lean_emit.qs(e.value)} F" for e in caps)
            if caps else "none")
    paras = (
        "The ranges contain a parameter point, and for every parameter point in the ranges the "
        "circuit has a DC solution that meets the spec, isolated within the claimed radius at "
        "every node; at that solution the DC gain of `gainSpec` meets its bound"
        + (f", the loop gain T(jω) broken at the gate of `{dev}` has |T(jω)| ≥ 1 at every angular "
           f"frequency ω in [0, 2π·f] with f = {hz_words(rg.ugf.f)} (the unity-gain frequency "
           "is at least f)" if ugf else "")
        + f", and at every finite ω ≥ 0 where |T(jω)| ≥ 1, |arg(−T(jω))| is at least arctan t "
        f"with t = {rg.pm.t[0]}/{rg.pm.t[1]} (= {lean_emit.qs(Fraction(*rg.pm.t))}). |arg(−T)| is the unsigned angle between "
        "T(jω) and the negative real axis, the angle to −1 on either side: a phase lag beyond "
        "180° counts as a positive angle (a lag of 200° reads as 20°). The theorem states "
        f"arctan({rg.pm.t[0]}/{rg.pm.t[1]}); that this is {deg_words(rg.pm.t)} ≥ "
        f"{deg_q(rg.pm.min_deg)}° is arithmetic outside the theorem. In those words: phase "
        f"margin ≥ {deg_q(rg.pm.min_deg)}° at every crossing of |T| = 1. Each conclusion holds "
        "for every admissible gate-capacitance matrix of the Meyer model. This excludes "
        "T(jω) = −1 and crossings of the negative real axis with |T| > 1.",
        "The phase condition is vacuous wherever |T(jω)| < 1. It binds "
        + ("on [0, 2π·f] because of the unity-gain conjunct (|T| ≥ 1 there), and at ω = 0 also "
           "because of the gain bound" if ugf else
           "at ω = 0 because of the gain bound (|T(0)| ≥ the bound > 1); elsewhere only where "
           "|T| ≥ 1, which the statement does not locate")
        + ".",
        "What it does not say: nothing about closed-loop stability (that needs, in addition, "
        "the broken-loop system J' + sC to have no right-half-plane poles, which is not stated "
        "or checked); nothing at ω = ∞ (the limit of T is not stated); no gain margin (where "
        f"|T| < 1 the locus may come arbitrarily close to −1); only the loop through `{dev}`'s "
        "gm·v_g is examined (another loop shows up only as a pole of the broken system, which "
        "is not checked); no crossover frequency is named.",
        f"Gain: {what}. Bound: {bound}.",
        f"T(jω) is the return ratio of the gate-voltage-controlled current gm·v_g of `{dev}`: "
        f"the gate of `{dev}` is driven by an independent test voltage and `{dev}` keeps its "
        "dependence on its own source, drain and bulk voltages; every capacitor stays "
        "connected, the gate capacitances of the device included on its original gate node, so "
        "1 + T = det(J + jωC) / det(J' + jωC) (matrix determinant lemma; not proven in Lean, "
        "not used by the proof). This is not Bode's return ratio of the device's gm·v_gs (the "
        "two differ when its source is a free node).",
        f"Capacitances: {UGF2_LIMITS} {PM_LIMITS} Capacitor cards: {capw}. Overlaps "
        f"(`netlist.ovN`, `netlist.ovP`): {'; '.join(ov)}; per device cgso·W gate to source and "
        "cgdo·W gate to drain, W = wl·l in µm. Gate oxide (`netlist.coxN`, `netlist.coxP`): "
        f"{cox_words(rg)}; L = l in µm."
        + (" " + UGF2_ALL_SAT if not rg.triode_by_design else ""),
        "Small-signal with the device model and the "
        f"{'' if rg.lambdas else 'fixed '}channel-length modulation of `netlist` and "
        f"`ranges`. Devices exempt from the saturation requirement (declared triode by "
        f"design): {tbd}.") + ((lambda_words(rg),) if rg.lambdas else ())
    return "\n\n".join(_wrap(x) for x in paras)


def lean_pm_body(name, net, rg, claim, text, o) -> str:
    n, nx = len(net.nodes), len(rg.sources)
    ugf = rg.ugf is not None
    dev = rg.pm.dev
    dm = other_model(rg)
    imports = model_imports(dm, "pm") if dm is not None else PM_IMPORTS
    out = ["\n".join(f"import {m}" for m in imports) + "\n", f"namespace {name}\n",
           vectors.lean_inputs(net, rg), vectors.lean_spec("spec", net, rg, claim),
           lean_gain_spec(net, rg)]
    if ugf:
        out.append(lean_ugf_spec(rg))
    out.append(lean_pm_spec(rg))
    out.append("/-- The PM certificate (Lean text format `NC5`, docs/net-checker-spec.md §13.11): "
               "one cover\ntree whose every leaf carries the DC leaf data, the gain data, its ω "
               "slice list and its μ slice list. -/\n"
               f"def pcert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
    doc = pm_doc(net, rg)
    if dm is None:
        out.append(PCHECKED.format(what="unity-gain frequency, " if ugf else ""))
        thm_ugf, thm = PMUGF_THEOREM, PM_THEOREM
    else:
        out.append(model_checked(dm, "pchecked", "checkPMCert2",
                                 "netlist ranges spec gainSpec pmSpec pcert"))
        doc += "\n\n" + _wrap(model_words(dm)) + "\n\n" + _wrap(cap_words(dm))
        thm_ugf = f"{PMUGF_THEOREM}M {dm.LEAN_CONTRACT} {dm.LEAN_CONTRACTC}"
        thm = f"{PM_THEOREM}M {dm.LEAN_CONTRACT} {dm.LEAN_CONTRACTC}"
    proof = (f"{thm_ugf} netlist ranges spec gainSpec pmSpec ugfSpec.f rfl "
             f"{vectors.lstr(dev)} rfl pcert pchecked" if ugf else
             f"{thm} netlist ranges spec gainSpec pmSpec {vectors.lstr(dev)} rfl pcert "
             "pchecked")
    out.append(f"/-- {doc} -/\n"
               f"theorem pm :\n    {pm_statement(n, nx, dev, ugf, dm)} :=\n  {proof}\n")
    out.append(f"end {name}\n")
    return "\n".join(out)


# ---- crossover modules (spec §13.13; checker NetCheck/FreqPMX.lean), kind pmx2

PMX_IMPORTS = ("NetCheck", "NetCheck.FreqPM", "NetCheck.FreqPMX", DC_IMPORT,
               "AnalogLean.Net.Sound.FreqS2", "AnalogLean.Net.Sound.FreqPM",
               "AnalogLean.Net.Sound.FreqPMX")
PMX_THEOREM = "NetSound.checkPMXCert_sound"   # (N R Sp G P X f) (hf : P.f = some f) dev hk s h
XCHECKED = ("/-- The crossover check (`checkPMXCert`: gain, unity-gain frequency, phase margin, "
            "the tail rule above `xSpec.fhi` and `degOk`, S2 capacitances) passes on this "
            "certificate (`native_decide`: the checker is interpreted).\n-/\n"
            "theorem xchecked : NetCheck.checkPMXCert netlist ranges spec gainSpec pmSpec xSpec "
            "pcert = true := by\n  native_decide\n")
PMX_NOT_CLAIMED = (
    "What it does not say: nothing about closed-loop stability (no encirclement count; the "
    "poles of the broken loop, zeros of det(J' + sC) in the right half-plane, are not checked); "
    "no gain margin (where |T| < 1 the locus may come arbitrarily close to −1); the crossing is "
    "not claimed unique (|T| is not shown monotone on the bracket); nothing at ω = ∞ itself; only "
    "the loop through `{dev}`'s gm·v_g is examined (T is that gate-break return ratio, not "
    "Bode's; another loop shows up only as a pole of the broken system, which is not checked); "
    "|arg(−T)| is unsigned (a phase lag beyond 180° counts as a positive angle: a lag of 200° "
    "reads as 20°); how tight the bracket is depends on the chosen fhi; the capacitances are "
    "the Meyer box and overlaps only (no junction capacitance; relative to a full device model "
    "the effect of the omitted capacitances is unknown in sign); the DC model's limits (below) "
    "carry over.")


def lean_x_spec(rg) -> str:
    xo = rg.xover
    us = "[" + ", ".join(vectors.lrat(u) for u in xo.us) + "]"
    return ("/-- The crossover spec (spec §13.13): the bracket's upper end fhi = "
            f"{hz_words(xo.fhi)}, the margin θ = {deg_q(xo.deg)}° (degrees, as `min_deg`), and the "
            "halving witnesses of `degOk` (which proves θ·π/180 < arctan pmSpec.t). -/\n"
            f"def xSpec : NetCheck.XSpec := ⟨{vectors.lrat(xo.fhi)}, {vectors.lrat(xo.deg)}, {us}⟩\n")


def pmx_statement(n, nx, dev, dm=None) -> str:
    d = vectors.lstr(dev)
    sol, msp, mg = _sem(dm)
    return (NONEMPTY.format(nx=nx) +
            f"∀ p : Net.Params {nx}, p.In ranges → ∃ v : Fin {n} → ℝ,\n"
            f"      {sol} netlist p v ∧ {msp} netlist spec p v ∧\n"
            f"      (∀ v' : Fin {n} → ℝ, {sol} netlist p v' →\n"
            f"        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧\n"
            f"      {mg} netlist gainSpec p v ∧\n"
            f"      {_s2('MeetsUGF2', dm)} netlist p v {d} (ugfSpec.f : ℝ) ∧\n"
            f"      {_s2('MeetsXover2', dm)} netlist p v {d} (ugfSpec.f : ℝ) (xSpec.fhi : ℝ) ∧\n"
            f"      {_s2('MeetsPMDeg2', dm)} netlist p v {d} xSpec.deg")


def halvings_words(k: int) -> str:
    """`k` angle halvings, in words (`degOk`'s witness count)."""
    if k == 0:
        return "no angle halving"
    words = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five"}
    return f"{words.get(k, str(k))} angle halving" + ("s" if k != 1 else "")


def pmx_doc(net, rg) -> str:
    """pm_doc's text with the bracket and the degrees in place of its first three paragraphs."""
    dev = nc(rg.pm.dev)
    head = (
        "The ranges contain a parameter point, and for every parameter point in the ranges the "
        "circuit has a DC solution that meets the spec, isolated within the claimed radius at "
        "every node; at that solution the DC gain of `gainSpec` meets its bound, and for the "
        f"loop gain T(jω) broken at the gate of `{dev}` and every admissible gate-capacitance "
        "matrix of the Meyer model: |T(jω)| ≥ 1 at every angular frequency ω in [0, 2π·f] with "
        f"f = {hz_words(rg.ugf.f)}; |T(jω)| < 1 at every ω ≥ 2π·fhi with fhi = "
        f"{hz_words(rg.xover.fhi)}; |T(jω)| = 1 at some ω in [2π·f, 2π·fhi] (so for ω ≥ 0 every "
        "frequency with |T| < 1 is above f and every frequency with |T| ≥ 1 is below fhi: the "
        "first drop of |T| below 1 lies in [f, fhi), and at least one crossing |T| = 1 lies in "
        "[f, fhi]); and at every finite ω ≥ 0 where |T(jω)| ≥ 1, |arg(−T(jω))| ≥ θ·π/180 with "
        f"θ = {deg_q(rg.xover.deg)} degrees: phase margin ≥ {deg_q(rg.xover.deg)}° at every "
        "crossing. The degrees are part of the theorem: `degOk` proves θ·π/180 < arctan t for the "
        f"checker's sector slope t = {rg.pm.t[0]}/{rg.pm.t[1]} (a series lower bound of arctan, "
        f"{halvings_words(len(rg.xover.us))} and π < 3.141593). |arg(−T)| is the unsigned angle between T(jω) "
        "and the negative real axis.")
    rest = pm_doc(net, rg).split("\n\n")
    # drop pm_doc's statement, vacuity and "does not say" paragraphs (the first three)
    return "\n\n".join([_wrap(head), _wrap(PMX_NOT_CLAIMED.format(dev=dev))] + rest[3:])


def lean_pmx_body(name, net, rg, claim, text, o) -> str:
    n, nx = len(net.nodes), len(rg.sources)
    dev = rg.pm.dev
    dm = other_model(rg)
    imports = model_imports(dm, "pmx") if dm is not None else PMX_IMPORTS
    out = ["\n".join(f"import {m}" for m in imports) + "\n", f"namespace {name}\n",
           vectors.lean_inputs(net, rg), vectors.lean_spec("spec", net, rg, claim),
           lean_gain_spec(net, rg), lean_ugf_spec(rg), lean_pm_spec(rg), lean_x_spec(rg)]
    out.append("/-- The PM certificate (Lean text format `NC5`, docs/net-checker-spec.md §13.11): "
               "one cover\ntree whose every leaf carries the DC leaf data, the gain data, its ω "
               "slice list and its μ slice list. -/\n"
               f"def pcert : String := {vectors.lean_string(vectors.wrap_text(text))}\n")
    doc = pmx_doc(net, rg)
    if dm is None:
        out.append(XCHECKED)
        thm = PMX_THEOREM
    else:
        out.append(model_checked(dm, "xchecked", "checkPMXCert",
                                 "netlist ranges spec gainSpec pmSpec xSpec pcert"))
        doc += "\n\n" + _wrap(model_words(dm)) + "\n\n" + _wrap(cap_words(dm))
        thm = f"{PMX_THEOREM}M {dm.LEAN_CONTRACT} {dm.LEAN_CONTRACTC}"
    proof = (f"{thm} netlist ranges spec gainSpec pmSpec xSpec ugfSpec.f rfl "
             f"{vectors.lstr(dev)} rfl pcert xchecked")
    out.append(f"/-- {doc} -/\n"
               f"theorem pmx :\n    {pmx_statement(n, nx, dev, dm)} :=\n  {proof}\n")
    out.append(f"end {name}\n")
    return "\n".join(out)


def write_pm(a, name, net, rg, ignored, tree, base, work, t0, t_search) -> int:
    """The PM module (spec §13.11; ranges file with [spec.pm], optionally [spec.ugf]): ω and μ
    lists by the producer (leaves split where needed), the claim of the final cover, NC5."""
    from . import freq, freq_search
    from .cli import fx
    tree, slices, stats, fails = freq_search.produce_pm(net, rg, tree, rg.pm.t, PM_WE, base=base,
                                                        jobs=a.jobs, time_cap=a.time_cap,
                                                        log=print)
    if fails:
        return fail([f"pm: no slice lists for {len(fails)} leaves (the PM or UGF bound may be "
                     f"too high for the cover); first: {fails[0]}"])
    res = cover_for_claim(net, rg, tree)
    if not res.ok:
        return fail([f"check: leaf {p or 'root'}: {why}" for p, why in res.failures[:20]])
    doc = cert.claim_from_cover(net, rg, res)
    if zero_radii(doc):
        return fail(zero_radii(doc))
    cl_path = os.path.join(work, "pm.claim.json")
    cert.write_claim(cl_path, doc)
    claim = cert.read_claim(cl_path, net, rg)
    text = freq.to_lean_pm_text(tree, slices, net, rg)
    body = (lean_pmx_body if rg.xover is not None else lean_pm_body)(name, net, rg, claim, text, a)
    diffs = lean_emit.round_trip(net, rg, claim, body)
    mm = [x for x in (lean_emit.gain_mismatch(net, rg, body), lean_emit.ugf_mismatch(net, rg, body),
                      lean_emit.pm_mismatch(net, rg, body), lean_emit.xover_mismatch(net, rg, body))
          if x]
    if diffs or mm:
        return fail([f"round trip: {d}" for d in diffs[:20]] + [f"round trip: {x}" for x in mm])
    full = header(a.netlist, a.ranges, options_string(a), body, ignored,
                  model_header(rg)) + body
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    why = lean_comments_ok(full)
    if why:
        return fail([f"generated text: {why} (an input name or path breaks a Lean comment)"])
    why = leanexe_gate(full)
    if why:
        return fail([why])
    out.write_bytes(full.encode("utf-8"))
    print(f"prove: wrote {out} ({len(full)} bytes, {res.leaves} leaves, {stats['omega']} ω + "
          f"{stats['mu']} μ slices, search {t_search:.1f} s, total {time.time() - t0:.1f} s)")
    print(f"  gain bound (minimum over leaves): {gain_bound_words(res)}; "
          f"theorem states >= {check.rat_str(rg.gain.min)}"
          + (f"; UGF >= {hz_words(rg.ugf.f)}" if rg.ugf else "")
          + f"; PM >= arctan t = {deg_words(rg.pm.t)}"
          + (f"; first drop below |T| = 1 in [{hz_words(rg.ugf.f)}, {hz_words(rg.xover.fhi)}), a "
             f"crossing in [{hz_words(rg.ugf.f)}, {hz_words(rg.xover.fhi)}], PM >= "
             f"{deg_q(rg.xover.deg)}° (degOk)" if rg.xover is not None else ""))
    return 0


def regenerate_pm(name, o, body, net, rg, claim, net_path, rg_path, ignored):
    """regenerate() for a PM module: the NC5 text embedded as `pcert`."""
    if not o.pm:
        return ["the ranges file has [spec.pm] but the module is not a PM module"]
    if rg.pm is None:
        return ["the module is a PM module but the ranges file has no [spec.pm]"]
    if bool(getattr(o, "xover", False)) != (rg.xover is not None):
        return ["the module's xover option and the ranges file's [spec.xover] disagree"]
    lit = re.search(r'^def pcert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    if not lit:
        return ["no `def pcert : String` literal"]
    ctext = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
    from . import freq
    pt = freq.parse_pm_text(ctext)
    if pt is None:
        return ["the embedded PM certificate does not parse"]
    claim = derived_claim(net, rg, vectors.gain_plain_to_tree(pt[0], rg.param_names,
                                                             [e.name for e in net.mos]), claim)
    if isinstance(claim, list):
        return claim
    new_body = (lean_pmx_body if rg.xover is not None else lean_pm_body)(name, net, rg, claim,
                                                                         ctext, o)
    return header(net_path, rg_path, options_string(o), new_body, ignored,
                  model_header(rg)) + new_body


def not_covered(rg, sargs) -> list:
    """The failure message of a search that ends with open boxes: coverage, the check that split
    boxes most often, and for a gain or forced spec the usual causes."""
    if getattr(sargs, "claim_problem", None):
        return [sargs.claim_problem]
    st, frac = getattr(sargs, "stats", None), getattr(sargs, "covered", None)
    lines = ["search did not cover the ranges (uncovered boxes remain) within "
             f"{sargs.time_cap:.0f} s; no Lean written"]
    if st is not None:
        counts = {"region guard": st.split_region, "contraction": st.split_contraction,
                  "self-map": st.split_selfmap, "spec (windows, margin, overdrive)": st.split_spec,
                  "no float solution": st.split_nosolve, "gain": st.split_gain,
                  "offset": st.split_offset}
        top = sorted(((v, k) for k, v in counts.items() if v), reverse=True)
        lines.append(f"covered {100 * (frac or 0):.2f} % with {st.leaves} leaves; splits by the "
                     "check that failed: " + (", ".join(f"{k} {v}" for v, k in top) or "none"))
    if rg.solve is not None:
        lines.append("likely causes for a forced spec: the swing is too wide (devices leave "
                     "saturation near its ends), offset_max is too small for the offset over "
                     "PVT x swing, or the gain min is too high; `cli sample` shows the sampled "
                     "offset and gain")
    elif rg.gain is not None:
        lines.append("likely causes for a gain spec: the gain min is too close to the sampled "
                     "minimum; `cli sample` shows it")
    lines.append("--time-cap raises the limit")
    return lines


def sample_leaves(items, k):
    if k <= 0:
        return []
    k = min(k, len(items))
    return [items[i * len(items) // k] for i in range(k)]


# ---------------------------------------------------------------- staleness

TEXT_ONLY_NOTE = ("NOT a Lean verdict: text comparison only (header and certificate pins, every "
                  "file regenerated and compared byte for byte); the Lean verdict is the full "
                  "`prove --check`, or in acceptance the module build and certificate audit "
                  "(steps 11 and 12)")


def check_file(path, write=False, text_only=False, inputs=None) -> int:
    """`prove --check`; with write=True (`prove --regenerate`) the regenerated text is written
    when the inputs are unchanged and the body was not edited (the embedded certificate is
    kept: only the generated Lean around it changes). With text_only (`--check --text-only`,
    PVT-box modules only; acceptance's currency step) the Lean checker's EVAL is skipped and
    the result says it is not a Lean verdict.

    `path` is the module as the caller names it (see `user_path`); messages show it as given.
    The file is read here, once: the header, the body hash, the binding of `inputs`, the
    regeneration and the Lean verdict all work on that one snapshot. `inputs`, when given, is
    the (netlist, ranges file) the caller asks about (`prove NETLIST RANGES --check FILE`):
    the module must be the theorem of those two files (bind_inputs.py), else NOT BOUND."""
    p = user_path(path)
    try:
        text = p.read_bytes().decode("utf-8")       # bytes: no newline translation
    except (OSError, UnicodeDecodeError) as e:
        print(f"{path}: cannot read: {e}")
        return 1
    m = re.match(r"/-\nGenerated by `python -m gen\.net\.cli prove`[^\n]*\n"
                 r"netlist: (\S+) sha256 ([0-9a-f]{64})\nranges: (\S+) sha256 ([0-9a-f]{64})\n"
                 r"models: (\S+) sha256 ([0-9a-f]{64})\n(options: [^\n]*\n)(?:[^\n]*\n)*?"
                 r"body-sha256: ([0-9a-f]{64})\n-/\n", text)
    if not m:
        print(f"{path}: no generator header (not a generated file)")
        return 1
    if inputs:
        from . import bind_inputs
        pins = {k: (header_path.decode(m.group(i)), resolve(m.group(i)), m.group(i + 1))
                for k, i in (("netlist", 1), ("ranges", 3))}
        probs, notes = bind_inputs.problems(pins, *inputs)
        for ln in probs:
            print(f"{path}: NOT BOUND: {ln}")
        if probs:
            return 1
        for ln in notes:
            print(f"{path}: note: {ln}")
    bad = []
    if text_only and not re.search(r"^device family: PVT-box fitted", text[:m.end()], re.M):
        print(f"{path}: --text-only is for PVT-box (fitpvt) modules only; this module is checked "
              "with the Lean verdict (plain --check)")
        return 2
    from .devmodels import fit as _fit            # a fitted module names its fit file
    why = _fit.use_header(text, ROOT)
    if why:
        bad.append(why)
    for label, rel, want in (("netlist", m.group(1), m.group(2)),
                             ("ranges", m.group(3), m.group(4)),
                             ("models", m.group(5), m.group(6))):
        q = resolve(rel)
        if not q.exists():
            bad.append(f"{label} {rel} is missing")
        elif sha(q) != want:
            bad.append(f"{label} {rel} changed (header {want[:12]}, now {sha(q)[:12]})")
    if not bad:                 # every requested requirement concluded (requirements.py)
        from . import requirements
        try:
            rg_ = ranges.load(resolve(m.group(3)))
            net_, _, _ = silk_import.load_with_report(str(resolve(m.group(1))),
                                                      second_reader=SECOND_READER)
            bad += requirements.check_prove(net_, rg_)
        except (ranges.RangesError, NetlistError, OSError, ValueError) as e:
            bad.append(f"inputs: {e}")
    body = text[m.end():]
    if hashlib.sha256(body.encode()).hexdigest() != m.group(8):
        bad.append("the file body was edited (body-sha256 differs)")
    if not bad and re.search(r"^theorem joined : NetCheck\.Dev\.FitPVT\.checkCoverGain\b", body,
                             re.M):
        try:
            bad = check_pvt_shards(p, m, text, write, text_only)   # a sharded PVT-box gain module
        except Exception as e:                          # a clean STALE line, never a traceback
            bad = [f"cannot be regenerated: {type(e).__name__}: {e}"]
        if not bad:
            print(f"{path}: {'regenerated or unchanged' if write else 'current'} "
                  "(Base, parts, final file and cert.nc2)"
                  + (f"; {TEXT_ONLY_NOTE}" if text_only else ""))
            return 0
    if not bad:
        try:
            exp = regenerate(p, m, text)
        except Exception as e:                          # a clean STALE line, never a traceback
            exp = [f"cannot be regenerated: {type(e).__name__}: {e}"]
        if isinstance(exp, str) and lean_comments_ok(exp):
            exp = [f"regenerated text: {lean_comments_ok(exp)}"]
        if isinstance(exp, list):
            bad = exp
        elif write:
            if exp != text:
                p.write_bytes(exp.encode("utf-8"))
                print(f"{path}: regenerated")
            else:
                print(f"{path}: unchanged")
            return 0
        elif exp != text:
            bad = [f"differs from the file regenerated from the inputs, options and the embedded "
                   f"certificate at {first_difference(exp, text)}"]
        elif not text_only:
            why = leanexe_gate(text)      # the verdict: the Lean checker's EVAL of the module
            if why:
                bad = [why]
    if bad:
        for b in bad:
            print(f"{path}: STALE: {b}")
        return 1
    print(f"{path}: current" + (f"; {TEXT_ONLY_NOTE}" if text_only else ""))
    return 0


def check_pvt_shards(p, m, text, write=False, text_only=False) -> list:
    """`prove --check` of a sharded PVT-box gain module (final file `p`): the header's pinned
    `cert.nc2` (its sha256), the claim written in `Base.lean`, and every file of the module
    (Base, the parts, the final file, cert.nc2, nothing else in the directory) regenerated by
    `pvt_shard_texts` from them and compared byte for byte; the verdict is the Lean checker's
    EVAL of the same certificate, inputs and claim as one unsharded gain module. With write
    (`prove --regenerate`) differing files are rewritten instead. Problems, or []."""
    name = module_name(p)
    o = tokens_of(m.group(7))
    net_path, rg_path = resolve(m.group(1)), resolve(m.group(3))
    try:
        net, rg, ignored = load_inputs_full(str(net_path), str(rg_path))
    except NetlistError as e:
        return [f"inputs no longer load: {e}"]
    if not (is_pvt(rg) and rg.gain is not None and o.gain and o.shard > 1):
        return ["a sharded PVT-box gain final file, but the ranges file or the options are not "
                "those of one"]
    head = text[:m.end()]
    pin = re.findall(r"^certificate: (\S+) sha256 ([0-9a-f]{64})$", head, re.M)
    if len(pin) != 1 or pin[0][0] != f"{name}/cert.nc2":
        return [f"the header must pin exactly one certificate {name}/cert.nc2"]
    pdir = p.parent / name
    cpath = pdir / "cert.nc2"
    try:
        ctext_w = cpath.read_bytes()
        base_text = (pdir / "Base.lean").read_text(encoding="utf-8")
    except OSError as e:
        return [f"cannot read the module's directory: {e}"]
    if hashlib.sha256(ctext_w).hexdigest() != pin[0][1]:
        return [f"{name}/cert.nc2 differs from the sha256 pinned in the header"]
    ctext = " ".join(ctext_w.decode("utf-8").split())
    plain = vectors.parse_gain_text(ctext)
    if plain is None:
        return [f"{name}/cert.nc2 does not parse"]
    try:
        claim = lean_emit.read_claim_raw(base_text)
    except lean_emit.LeanReadError as e:
        return [f"{name}/Base.lean: embedded spec unreadable: {e}"]
    why = check.claim_structure(net, claim)
    if why:
        return [f"{name}/Base.lean: embedded claim invalid: {why}"]
    claim = derived_claim(net, rg, vectors.gain_plain_to_tree(plain, rg.param_names,
                                                              [e.name for e in net.mos]), claim)
    if isinstance(claim, list):
        return claim
    got = pvt_shard_texts(net_path, rg_path, options_string(o), o.shard, name, net, rg, ignored,
                          claim, plain, p)
    if isinstance(got, list):
        return got
    files = got[0]
    bad = []
    on_disk = {q for q in pdir.iterdir()} | {p}
    extra = sorted(str(q.relative_to(p.parent)) for q in on_disk - set(files))
    if extra:
        bad.append(f"files the generator does not write: {', '.join(extra)}")
    for q, full in files.items():
        if q == p:
            have = text                 # the final file: check_file's one snapshot of it
        else:
            have = q.read_bytes().decode("utf-8") if q.exists() else None
        if have == full:
            continue
        if write and not extra:
            q.write_bytes(full.encode("utf-8"))
            print(f"{q}: regenerated")
        else:
            bad.append(f"{q.relative_to(p.parent)}: " + ("missing" if have is None else
                       f"differs from the regenerated file at {first_difference(full, have)}"))
    if bad or text_only:
        return bad
    try:
        whole = lean_gain_body(name, net, rg, claim, ctext, o)
    except ValueError as e:
        return [str(e)]
    why = leanexe_gate(header(net_path, rg_path, options_string(o), whole, ignored,
                              model_header(rg)) + whole)
    return [why] if why else []


def tokens_of(options) -> argparse.Namespace:
    kv = dict(t.split("=", 1) for t in options.split()[1:])
    tf = lambda x: x == "true"
    return argparse.Namespace(gain=tf(kv.get("gain", "false")),
                              forced=tf(kv.get("forced", "false")),
                              ugf=tf(kv.get("ugf", "false")), pm=tf(kv.get("pm", "false")),
                              xover=tf(kv.get("xover", "false")),
                              stab=tf(kv.get("stab", "false")),
                              bw=tf(kv.get("bw", "false")),
                              shard=int(kv["shard"]),
                              kernel=tf(kv["kernel"]),
                              kernel_sample=int(kv["kernel_sample"]), with_dc=tf(kv["with_dc"]),
                              rule=kv["rule"], aux=tf(kv["aux"]), quad=tf(kv["quad"]))


def parse_tree_literal(s):
    """The plain tree of `def tree : NetCheck.Tree := ...` (vectors.ltree's output)."""
    toks = re.findall(r"\(\.split|\(\.leaf|⟨|⟩|\(|\)|\[|\]|,|\.\w+|-?\d+", s)
    pos = [0]

    def nxt():
        t = toks[pos[0]]
        pos[0] += 1
        return t

    def expect(x):
        t = nxt()
        if t != x:
            raise ValueError(f"expected {x!r}, got {t!r}")

    def integer():
        t = nxt()
        if t == "(":
            v = int(nxt())
            expect(")")
            return v
        return int(t)

    def ilist():
        expect("[")
        out = []
        while toks[pos[0]] != "]":
            out.append(int(nxt()))
            if toks[pos[0]] == ",":
                nxt()
        expect("]")
        return out

    def rows():
        expect("[")
        out = []
        while toks[pos[0]] != "]":
            out.append(ilist())
            if toks[pos[0]] == ",":
                nxt()
        expect("]")
        return out

    def tree():
        t = nxt()
        if t == "(.split":
            dim = integer()
            cut = integer()
            lo = tree()
            hi = tree()
            expect(")")
            return ("split", dim, cut, lo, hi)
        if t != "(.leaf":
            raise ValueError(f"unexpected {t!r}")
        expect("⟨")
        c0 = ilist(); expect(",")
        S = rows(); expect(",")
        C = rows(); expect(",")
        w = ilist(); expect(",")
        expect("[")
        regs = []
        while toks[pos[0]] != "]":
            regs.append(vectors.REGION_CODE[nxt()[1:]])
            if toks[pos[0]] == ",":
                nxt()
        expect("]")
        expect("⟩")
        expect(")")
        return ("leaf", c0, S, C, w, regs)

    t = tree()
    if pos[0] != len(toks):
        raise ValueError("trailing tokens")
    return t


def leanexe_gate(full) -> str:
    from . import leanexe
    return leanexe.gate_before_write(full)


def lean_gated(a, rg, net) -> bool:
    """The gate of this run's cover and claim is the Lean checker executable: True, or the pair
    has no executable row in routing.py's table (routing.RoutingError: unsupported, exit 6)."""
    from . import routing
    return routing.route(net, rg).prove == "lean"


def zero_radii(doc) -> list:
    """Problems when a claim states an isolation radius of 0: `claim_from_cover`
    rounds radii down to 1 µV, and at radius 0 the isolation clause of the theorem says nothing.
    The generator refuses such a claim; the checker's rule (rad > 0) comes with the NetCheck
    rebuild."""
    zero = [nd for nd, r in doc["isolation"].items() if Fraction(r) <= 0]
    return ([f"isolation radius rounds to 0 at {', '.join(zero)} (below 1 µV): the isolation "
             "clause would be vacuous; no module written (split finer or loosen the spec)"]
            if zero else [])


def cover_for_claim(net, rg, tree, base=None, progress=None):
    """The cover result a claim is built from: every leaf through the Lean checker executable
    (leanexe.lean_cover: its verdicts, windows and radii; the module's EVAL is the verdict that
    counts). leanexe.cover_for_claim (no search or numpy code: `cli check` uses it)."""
    from . import leanexe
    return leanexe.cover_for_claim(net, rg, tree, base, progress)


def gain_bound_words(res) -> str:
    from .cli import fx
    return ("not reported by the Lean gate" if res.gain_bound is None
            else fx(res.gain_bound, 4))


def derived_claim(net, rg, tree, file_claim, by_node=None):
    """The claim (windows and isolation radii) a module's certificate supports, derived as `prove`
    derives it: every leaf of the embedded tree through the gate's cover (`cover_for_claim`: under
    the Lean gate one LEAF per leaf on the Lean checker executable), then `cert.claim_from_cover`.
    Never the values written in the module: the written claim must equal the
    derived one exactly, or the module is stale, the first differing field named. A wider window
    or a smaller radius is a weaker claim the certificate also supports; it is refused all the
    same, so that the module states exactly what its certificate gives. Returns the derived claim
    (`by_node` maps it to the module's node order for the comparison, for a forced module), or a
    list of problems. The Lean checker's EVAL of the module (check_file) then rules on the
    certificate with that claim.

    Not pinned (the line `claim NOT pinned` says so; gen/tests/net/test_claim_pin.py names them):
    a module over a model without an executable LEAF route (level1lin, level1bd), whose written
    claim goes to the EVAL as it stands; a PVT-box fitted module unless --pin-pvt-claim
    (acceptance's step 'claim pin of the process-box modules')."""
    zero = [nd for nd, r in file_claim.isolation.items() if Fraction(*r) <= 0]
    if zero:
        return [f"isolation radius not positive at {', '.join(zero[:6])}: the isolation "
                "clause would be vacuous"]
    if is_pvt(rg) and not PIN_PVT:
        print("  claim NOT pinned: PVT-box fitted module (pinned by --pin-pvt-claim: "
              "acceptance's step 'claim pin of the process-box modules')")
        return _forced_claim(net, rg, file_claim) if by_node else file_claim
    from . import routing
    try:
        routing.route(net, rg)
    except routing.RoutingError as e:
        # no executable LEAF route for this model/kind (level1lin, level1bd): the claim cannot
        # be derived without the Python reference; the written one goes to the EVAL as it
        # stands and the gap is said
        print(f"  claim NOT pinned: {e}")
        return _forced_claim(net, rg, file_claim) if by_node else file_claim
    res = cover_for_claim(net, rg, tree, progress=_pin_progress())
    if not res.ok:
        return [f"the embedded certificate fails the gate's cover: leaf "
                f"{p or 'root'}: {why}" for p, why in res.failures[:5]]
    doc = cert.claim_from_cover(net, rg, res)
    if zero_radii(doc):
        return zero_radii(doc)
    with tempfile.TemporaryDirectory() as d:
        cpath = os.path.join(d, "claim.json")
        cert.write_claim(cpath, doc)
        claim = cert.read_claim(cpath, net, rg)
    want = by_node(claim) if by_node else claim
    why = claim_mismatch(file_claim, want)
    if why:
        return [f"the module's claim is not the one its certificate supports: {why}"]
    return claim


def _pin_progress(every=50):
    """A leaf counter on stderr every `every` leaves of the claim pin's executable pass, so that
    a long pin (the PVT-box gain module: 902 leaves, hours) can be told from a hang."""
    t0 = time.time()

    def show(k):
        if k and k % every == 0:
            print(f"  claim pin: {k} leaves checked ({time.time() - t0:.0f} s)", file=sys.stderr,
                  flush=True)
    return show


def _forced_claim(net, rg, file_claim):
    from . import forced
    return forced.claim_by_unknown(net, rg, file_claim)


def claim_mismatch(have, want) -> str:
    """'' when the claims are equal, else the first differing field: a node's window (lo, hi)
    or isolation radius, as written and as derived."""
    q = lambda t: Fraction(*t)                                          # noqa: E731
    for nd in list(want.windows) + [x for x in have.windows if x not in want.windows]:
        if nd not in have.windows or nd not in want.windows:
            return f"window of {nd}: in one claim only"
        h, w = tuple(map(q, have.windows[nd])), tuple(map(q, want.windows[nd]))
        if h != w:
            k = 0 if h[0] != w[0] else 1
            return (f"window {('lo', 'hi')[k]} of {nd}: written {float(h[k]):.6f} V, the "
                    f"certificate supports {float(w[k]):.6f} V")
    for nd in list(want.isolation) + [x for x in have.isolation if x not in want.isolation]:
        if nd not in have.isolation or nd not in want.isolation:
            return f"isolation radius of {nd}: in one claim only"
        h, w = q(have.isolation[nd]), q(want.isolation[nd])
        if h != w:
            return (f"isolation radius of {nd}: written {float(h):.9g}, the certificate "
                    f"supports {float(w):.9g} (claim units)")
    return ""


def regenerate(path, m, text):
    """The file text that the generator writes for the inputs named in the header, the options
    recorded there, and the certificate and claim embedded in `text`; or a list of problems."""
    name = module_name(path)
    o = tokens_of(m.group(7))
    body = text[m.end():]
    net_path, rg_path = resolve(m.group(1)), resolve(m.group(3))
    try:
        net, rg, ignored = load_inputs_full(str(net_path), str(rg_path))
    except NetlistError as e:
        return [f"inputs no longer load: {e}"]
    try:
        claim = lean_emit.read_claim_raw(body)
    except lean_emit.LeanReadError as e:
        return [f"embedded spec unreadable: {e}"]
    if o.forced or rg.solve is not None:
        if not o.forced:
            return ["the ranges file has [solve] but the module is not a forced module"]
        return regenerate_forced(name, o, body, net, rg, claim, net_path, rg_path, ignored)
    why = check.claim_structure(net, claim)
    if why:
        return [f"embedded claim invalid: {why}"]
    n, nmos, mm = len(net.nodes), len(net.mos), len(rg.param_names)
    if getattr(o, "stab", False) or rg.stab is not None:
        from . import stab_emit
        return stab_emit.regenerate_stab(name, o, body, net, rg, claim, net_path, rg_path,
                                         ignored)
    if o.pm or rg.pm is not None:
        return regenerate_pm(name, o, body, net, rg, claim, net_path, rg_path, ignored)
    if o.ugf or rg.ugf is not None:
        return regenerate_ugf(name, o, body, net, rg, claim, net_path, rg_path, ignored)
    if o.gain or rg.gain is not None:
        return regenerate_gain(name, o, body, net, rg, claim, net_path, rg_path, ignored)
    try:
        if o.kernel:
            lit = re.search(r"^def tree : NetCheck\.Tree := (.*)$", body, re.M)
            if not lit:
                return ["no `def tree` literal"]
            plain = parse_tree_literal(lit.group(1))
            ctext = vectors.encode_plain(plain, n, mm, nmos)
        else:
            lit = re.search(r'^def cert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
            if not lit:
                return ["no `def cert : String` literal"]
            ctext = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
            plain = vectors.parse_lean_text(ctext)
            if plain is None:
                return ["the embedded certificate does not parse"]
    except (ValueError, IndexError) as e:
        return [f"embedded certificate unreadable: {e}"]
    tree = vectors.plain_to_tree(plain, rg.param_names, [e.name for e in net.mos])
    claim = derived_claim(net, rg, tree, claim)
    if isinstance(claim, list):
        return claim
    if is_pvt(rg):                  # the PVT-box DC module, as `prove` writes it
        try:
            new_body = lean_pvt_body(name, net, rg, claim, ctext, gain=False)
        except ValueError as e:
            return [str(e)]
        return header(net_path, rg_path, options_string(o), new_body, ignored,
                      model_header(rg), kernel=False) + new_body
    items = vectors.leaf_items(net, rg, tree, None)
    new_body = lean_body(name, net, rg, claim, ctext, plain, sample_leaves(items, o.kernel_sample),
                         o)
    return header(net_path, rg_path, options_string(o), new_body, ignored,
                  model_header(rg)) + new_body


def regenerate_gain(name, o, body, net, rg, claim, net_path, rg_path, ignored):
    """regenerate() for a gain module: the NC2 text embedded as `gcert`."""
    if not o.gain:
        return ["the ranges file has [spec.gain] but the module is not a gain module"]
    if rg.gain is None:
        return ["the module is a gain module but the ranges file has no [spec.gain]"]
    lit = re.search(r'^def gcert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    if not lit:
        return ["no `def gcert : String` literal"]
    ctext = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
    gt = vectors.parse_gain_text(ctext)
    if gt is None:
        return ["the embedded gain certificate does not parse"]
    claim = derived_claim(net, rg, vectors.gain_plain_to_tree(gt, rg.param_names,
                                                             [e.name for e in net.mos]), claim)
    if isinstance(claim, list):
        return claim
    try:
        new_body = lean_gain_body(name, net, rg, claim, ctext, o)
    except ValueError as e:                 # the PVT-box refusals
        return [str(e)]
    return header(net_path, rg_path, options_string(o), new_body, ignored,
                  model_header(rg), kernel=not is_pvt(rg)) + new_body


def first_difference(a, b) -> str:
    la, lb = a.splitlines(), b.splitlines()
    for i, (x, y) in enumerate(zip(la, lb), 1):
        if x != y:
            return f"line {i}: file has {y[:120]!r}, expected {x[:120]!r}"
    return f"file has {len(lb)} lines, expected {len(la)}" if len(la) != len(lb) else \
        "trailing bytes differ"


# ---------------------------------------------------------------- the run

def fail(lines) -> int:
    for ln in lines:
        print(f"prove: {ln}")
    return 1


def unsupported(lines) -> int:
    """This device model with these properties has no checker: nothing was attempted (not the
    same outcome as NOT PROVEN)."""
    from . import routing
    for ln in lines:
        print(f"prove: {ln}" if ln.startswith("unsupported") else f"prove: unsupported: {ln}")
    return routing.EXIT_UNSUPPORTED


def load_inputs(net_path, rg_path):
    return load_inputs_full(net_path, rg_path)[:2]


SECOND_READER = "auto"   # set by `main` from --second-reader; never recorded in the module
PIN_PVT = False          # set by `main` from --pin-pvt-claim (the PVT-box modules' claim pin: one
                         # Lean pass over every leaf; acceptance runs it as a step of its own)


def load_inputs_full(net_path, rg_path):
    """(net, rg, ignored): ignored = (element, parameter) pairs the front end dropped. Prints
    one line saying whether silk cross-checked the deck."""
    try:
        rg = ranges.load(rg_path)
    except (ranges.RangesError, OSError, ValueError) as e:
        raise NetlistError("ranges", str(e))
    try:
        why = netlist.checker_support(netlist.load(net_path, models=rg.models), rg,
                                      diodes=dcx_ok(rg), xvals=dcx_ok(rg) or gainx_ok(rg))
    except (OSError, UnicodeDecodeError):
        why = None                       # reported by the reader below
    except NetlistError:
        why = None
    if why:
        raise NetlistError("netlist", why)
    try:
        net, ignored, note = silk_import.load_with_report(net_path,
                                                          second_reader=SECOND_READER)
        print(f"prove: {note}")
    except (OSError, UnicodeDecodeError) as e:
        raise NetlistError("netlist", str(e))
    for e in net.mos:
        want = rg.models.get(e.model)
        if want != e.pol:
            raise NetlistError(e.name, f"model {e.model!r} is {e.pol!r} in models.toml but "
                                       f"{want!r} in the ranges file's [models]")
    netlist.validate_ranges(net, rg)
    netlist.spec_signs(net, rg)
    if getattr(rg, "mismatch", None) is not None:   # generated ranges: recompute and compare
        from . import pelgrom
        try:
            pelgrom.audit(net, rg)
        except pelgrom.PelgromError as e:
            raise NetlistError("mismatch", str(e))
    if unread_params(rg):
        raise NetlistError("params", f"variables no device reads: {', '.join(unread_params(rg))}")
    for nm in rg.deck_sources():          # a ranged lambda0 is no deck element
        lo, hi = rg.sources[nm]
        v = Fraction(*net.element(nm).value)
        if not Fraction(*lo) <= v <= Fraction(*hi):
            unit = "uA" if net.element(nm).kind == "I" else "V"
            raise NetlistError(nm, f"nominal value {lean_emit.qs(v)} {unit} in the deck lies "
                                   f"outside its range [{lean_emit.qs(lo)}, {lean_emit.qs(hi)}] "
                                   "in the ranges file")
    return net, rg, ignored


def gainx_ok(rg) -> bool:
    """Offsets ([devices], [params]) are taken for a gain module (spec §16.9: kind gainx,
    `NetCheck.Dev.checkGCertX`, sound by `NetSound.checkGCertX_soundM_nonvacuous`) over the
    reference device model, with no [solve], UGF, PM, crossover or [states] section."""
    return (rg.gain is not None and rg.solve is None and rg.ugf is None and rg.pm is None
            and getattr(rg, "xover", None) is None and rg.states is None
            and rg.device_model == devmodels.DEFAULT)


def writer_kind(rg) -> str:
    """Which module this run writes: routing.base_kind (forced, stab, bw, pm, xover, ugf, gain
    or dc). The route and the requirement check read the same function."""
    from . import routing
    return routing.base_kind(rg)


def gain_x(rg) -> bool:
    """A gain module states the semantics with offsets (kind gainx) when the ranges carry
    per-device offsets or [params] variables."""
    return bool(getattr(rg, "dev_off", None) or getattr(rg, "vars", None))


def dcx_ok(rg) -> bool:
    """A deck with diodes is taken only for a plain DC module (spec §17.6a: the DC check with
    extra branches, `NetCheck.Dev.checkCertX`, sound by `NetSound.checkCertX_soundM`) over the
    reference device model: no gain, [solve], UGF, PM, crossover, [states] or [spec.stab]
    section (a stability module states the plain semantics, which reads no offsets)."""
    return (rg.gain is None and rg.solve is None and rg.ugf is None and rg.pm is None
            and getattr(rg, "xover", None) is None and rg.states is None
            and getattr(rg, "stab", None) is None
            and rg.device_model == devmodels.DEFAULT)


def run(a) -> int:
    if a.shard < 1:
        return fail([f"--shard {a.shard}: at least 1"])
    try:
        name = module_name(a.out)
        net, rg, ignored = load_inputs_full(a.netlist, a.ranges)
    except (NetlistError, ValueError) as e:
        return fail([str(e)])
    if a.shard != 1 and not (is_pvt(rg) and rg.gain is not None):
        return fail([f"--shard {a.shard}: only the PVT-box gain module is sharded. {SHARD_NEEDS}"])
    from . import requirements
    why = requirements.check_prove(net, rg)
    if why:
        return fail(why)
    a.gain = rg.gain is not None
    a.forced = rg.solve is not None
    a.ugf = rg.ugf is not None
    a.pm = rg.pm is not None
    a.xover = getattr(rg, "xover", None) is not None
    if is_fit(rg):
        from .devmodels import fit as _fitm
        why = _fitm.bind_ranges(rg, ROOT)
        if why:
            return fail([f"device model fit: {why}"])
    if is_fit(rg) and (not a.gain or a.forced or a.ugf or a.pm or a.xover or not a.with_dc
                       or rg.states is not None or rg.confine is not None
                       or rg.stab is not None):
        return unsupported(["device model fit: only the gain module (a ranges file with "
                            "[spec.gain] and nothing else) is generated for fitted devices "
                            "(spec §18.7)"])
    a.stab = rg.stab is not None
    if a.stab:
        from . import stab_emit
        why = stab_emit.stab_structure(net, rg)
        if why:
            return fail([why])
        if a.kernel or a.kernel_sample:
            return fail(["--kernel and --kernel-sample are not available for a stability "
                         "module"])
    if rg.device_model != devmodels.DEFAULT and (rg.states is not None or a.kernel
                                                 or a.kernel_sample):
        return unsupported([
            f"device model {rg.device_model}: the DC, gain, [solve], UGF (S1, S2), PM "
            "and crossover modules are generated for a model other than level1t; not "
            "states, --kernel or --kernel-sample (their Lean paths are not generic "
            "yet)"])
    if a.pm:
        from . import freq
        why = freq.pm_structure(net, rg)
        if why:
            return fail([why])
    elif a.ugf:
        from . import freq
        why = freq.structure(net, rg)
        if why:
            return fail([why])
    if a.forced:
        from . import forced
        why = forced.structure(net, rg) or forced.front_end(net, rg)
        if why:
            return fail([why])
    if a.gain:
        from . import gain as gain_mod
        why = gain_mod.spec_structure(net, rg)
        if why:
            return fail([why])
        if a.kernel or a.kernel_sample:
            return fail(["--kernel and --kernel-sample are not available for a gain module"])
    from . import routing
    try:
        routing.route(net, rg)       # no row, or no executable row: nothing is attempted (exit 6)
    except routing.RoutingError as e:
        return unsupported([str(e)])
    if a.falsify and a.cert is None:
        from . import falsify
        try:
            v = falsify.falsify(net, rg, n=QUICK_SAMPLES, starts=0, spice=True)
        except Exception as e:                                   # noqa: BLE001
            if not is_fit(rg):
                raise
            return fail([f"fitted deck: the Sky130 ngspice cross-check could not run: {e}"])
        if v.violated:
            fail(v.lines() + ["the spec does not hold on the float model at that point; no "
                              "search run, no Lean written"])
            return falsify.EXIT_VIOLATED
    t0 = time.time()
    work_ctx = tempfile.TemporaryDirectory() if not a.work else None
    work = a.work or work_ctx.name
    os.makedirs(work, exist_ok=True)
    try:
        cpath = a.cert
        if cpath is None:
            cpath = os.path.join(work, "cert.json")
            sargs = argparse.Namespace(out=cpath, log=None, rule=a.rule, aux=a.aux, quad=a.quad,
                                       target_extra_mv=1.0, no_theta_column=False,
                                       time_cap=a.time_cap, max_depth=40, jobs=a.jobs,
                                       t_cuts=a.t_cuts)
            rc = search.main(net, rg, sargs)
            if rc != 0 or not os.path.exists(cpath):
                fail(not_covered(rg, sargs))
                if not a.falsify:
                    return 1
                from . import falsify
                v = falsify.falsify(net, rg)
                fail(v.lines())
                return falsify.EXIT_VIOLATED if v.violated else 1
        t_search = time.time() - t0
        try:
            tree, st, base = cert.read(cpath, net, rg)
        except cert.CertError as e:
            return fail([f"certificate rejected: {e}"])
        if (st.rule, st.aux, st.quad) != (a.rule, a.aux, a.quad) or \
                not cert.is_normative(st.rule, st.aux, st.quad):
            return fail([f"certificate variant rule={st.rule} aux={st.aux} quad={st.quad} is "
                         "not the normative check the Lean checker implements"])
        lean = lean_gated(a, rg, net)
        from . import leanexe
        given = (a.cert + ".claim.json") if a.cert else None
        if lean and given and os.path.exists(given):
            # a supplied certificate with its claim: one Lean pass, CERT with that claim (below)
            try:
                cert.read_claim(given, net, rg)
            except cert.CertError as e:
                return fail([f"supplied claim {given}: {e}"])
            res = check.CoverResult(ok=True)
            res.leaves = sum(1 for _ in cert.iter_leaves(rg, tree, check.root_box(net, rg), "",
                                                          base))
            print(f"prove: claim from {given}; the Lean checker rules once, on the whole "
                  "certificate with it")
        elif lean:
            try:
                with leanexe.LeanChecker(net, rg) as g:
                    res = leanexe.lean_cover(g, net, rg, tree, base)
            except leanexe.LeanExeError as e:
                return fail([f"Lean checker: {e}"])
        if not res.ok:
            return fail([f"check: leaf {p or 'root'}: {why}" for p, why in res.failures[:20]]
                        + [f"check: {len(res.failures)} failures"])
        doc = (cert.load_file(given) if lean and given and os.path.exists(given)
               else cert.claim_from_cover(net, rg, res))
        if zero_radii(doc):
            return fail(zero_radii(doc))
        cl_path = os.path.join(work, "claim.json")
        cert.write_claim(cl_path, doc)
        claim = cert.read_claim(cl_path, net, rg)
        if lean:
            kind, ctext = leanexe.cert_text(tree, net, rg, base)
            try:
                with leanexe.LeanChecker(net, rg, claim=claim) as g:
                    if not g.check_cert(ctext, kind):
                        return fail([f"Lean checker: the certificate ({kind}) with its claim "
                                     "is rejected"])
            except leanexe.LeanExeError as e:
                return fail([f"Lean checker: {e}"])
            print(f"prove: gate: Lean checker accepts the certificate ({kind}, "
                  f"{res.leaves} leaves) with the claim")
        wk = writer_kind(rg)            # the one dispatch order: routing.base_kind
        if wk == "forced":
            return spec_line(rg, write_forced(a, name, net, rg, ignored, claim, tree, base, res,
                                              t0, t_search))
        if wk in ("stab", "bw"):
            from . import stab_emit
            if wk == "bw":
                return spec_line(rg, stab_emit.write_bw(a, name, net, rg, ignored, tree, base,
                                                        work, t0, t_search))
            return spec_line(rg, stab_emit.write_stab(a, name, net, rg, ignored, tree, base,
                                                      work, t0, t_search))
        if wk in ("pm", "xover"):
            return spec_line(rg, write_pm(a, name, net, rg, ignored, tree, base, work, t0,
                                          t_search))
        if wk == "ugf":
            return spec_line(rg, write_ugf(a, name, net, rg, ignored, tree, base, work, t0,
                                           t_search))
        if wk == "gain":
            return spec_line(rg, write_gain(a, name, net, rg, ignored, claim, tree, base, res,
                                            doc, t0, t_search))
        text = vectors.to_lean_text(tree, net, rg, base)
        plain = vectors.parse_lean_text(text)
        items = vectors.leaf_items(net, rg, tree, base)
        leaves = sample_leaves(items, a.kernel_sample)
        if is_pvt(rg):
            if a.kernel or leaves or not a.with_dc:
                return fail(["PVT-box module: no --kernel / --kernel-sample / --no-dc"])
            try:
                body = lean_pvt_body(name, net, rg, claim, text, gain=False)
            except ValueError as e:
                return fail([str(e)])
        else:
            body = lean_body(name, net, rg, claim, text, plain, leaves, a)
        diffs = lean_emit.round_trip(net, rg, claim, body)
        if diffs:
            return fail([f"round trip: {d}" for d in diffs[:20]])
        full = header(a.netlist, a.ranges, options_string(a), body, ignored,
                      model_header(rg), kernel=not is_pvt(rg)) + body
        out = pathlib.Path(a.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        why = lean_comments_ok(full)
        if why:
            return fail([f"generated text: {why} (an input name or path breaks a Lean comment)"])
        why = leanexe_gate(full)
        if why:
            return fail([why])
        out.write_bytes(full.encode("utf-8"))
        if ignored:
            print("prove: ignored device parameters (no effect on the DC model): "
                  + ", ".join(f"{n}.{k}" for n, k in ignored))
        print(f"prove: wrote {out} ({len(full)} bytes, {res.leaves} leaves, "
              f"search {t_search:.1f} s, total {time.time() - t0:.1f} s)")
        for nd in net.nodes:
            lo, hi = doc["windows"][nd]
            print(f"  {nd:6s} window [{lo}, {hi}] V  isolation radius {doc['isolation'][nd]} V")
        return spec_line(rg, 0)
    finally:
        if work_ctx:
            work_ctx.cleanup()


def spec_line(rg, rc):
    """After a module is written (rc 0): the spec values the theorem states for every device
    so a weak margin or exemption list is visible in the output."""
    if rc == 0:
        tbd = ", ".join(rg.triode_by_design) or "none"
        q = lambda x: lean_emit.qs(Fraction(*x))
        if is_pvt(rg):
            print("  spec: node windows; every MOS bias inside its fit window at every point of "
                  "the box (margin, d_min and triode_by_design are not read)")
            print(f"  device family: PVT-box fitted, {relpath(pvt_fit_path())}; the bands are "
                  "sampled evidence for the simulator model, not proven")
            return rc
        if is_fit(rg):
            path, t = fit_file()
            print(f"  spec: node windows; every MOS bias inside its fit window (margin, d_min "
                  f"and triode_by_design are not read)")
            print(f"  device family: fitted, {relpath(path)} (corner {t['corner']}, "
                  f"{t['temp_c']} C); the bands are sampled evidence for the simulator model, not proven")
            return rc
        print(f"  spec: every MOS not exempt has vds - vdsat >= {q(rg.margin)} V and "
              f"vgs - vt >= {q(rg.d_min)} V; exempt (triode_by_design): {tbd}")
        from . import devmodels
        print(f"  {devmodels.about(rg)}")
    return rc


def write_gain(a, name, net, rg, ignored, claim, tree, base, res, doc, t0, t_search) -> int:
    """The gain module (spec §9; ranges file with [spec.gain])."""
    text = vectors.to_lean_gain_text(tree, net, rg, base)
    if is_fit(rg):
        probs = fit_problems(net, rg, claim)
        if probs:
            return fail([f"fitted module: {x}" for x in probs])
    if is_pvt(rg) and a.shard > 1:
        return write_pvt_shards(a, name, net, rg, ignored, claim, tree, base, res, t0, t_search)
    try:
        body = lean_gain_body(name, net, rg, claim, text, a)
    except ValueError as e:                 # the PVT-box refusals (prove_fitpvt.write_problems)
        return fail([str(e)])
    if is_fit(rg):
        from . import fit_reader2
        fpath, _ = fit_file()
        probs = fit_reader2.problems(fpath, net.path, rg.models, body)
        if probs:
            return fail([f"fit file second reader: {x}" for x in probs])
        print(f"prove: fit file second reader: agrees ({len(net.mos)} windows, deck binding)")
    diffs = lean_emit.round_trip(net, rg, claim, body)
    gm = lean_emit.gain_mismatch(net, rg, body)
    if diffs or gm:
        return fail([f"round trip: {d}" for d in diffs[:20]] + ([f"round trip: {gm}"] if gm
                                                                  else []))
    full = header(a.netlist, a.ranges, options_string(a), body, ignored,
                  model_header(rg), kernel=not is_pvt(rg)) + body
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    why = lean_comments_ok(full)
    if why:
        return fail([f"generated text: {why} (an input name or path breaks a Lean comment)"])
    why = leanexe_gate(full)
    if why:
        return fail([why])
    out.write_bytes(full.encode("utf-8"))
    from .cli import fx
    print(f"prove: wrote {out} ({len(full)} bytes, {res.leaves} leaves, "
          f"search {t_search:.1f} s, total {time.time() - t0:.1f} s)")
    gb = ("not reported by the Lean gate" if res.gain_bound is None
          else f"{fx(res.gain_bound, 4)}")
    print(f"  gain bound (minimum over leaves): {gb}; "
          f"theorem states >= {check.rat_str(rg.gain.min)}")
    if is_fit(rg):
        print("  isolation radii (rads, one per node): " + ", ".join(
            f"{nd} {check.rat_str(claim.isolation[nd])} V" for nd in net.nodes))
    return 0


def _celsius(text):
    """A plain decimal in °C (no exponent), read exactly."""
    import re
    if not re.fullmatch(r"[+-]?(\d+(\.\d*)?|\.\d+)", text):
        raise argparse.ArgumentTypeError(f"--t-cuts takes plain decimals in °C, got {text!r}")
    return Fraction(text)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m gen.net.cli prove")
    ap.add_argument("netlist", nargs="?")
    ap.add_argument("ranges", nargs="?")
    ap.add_argument("-o", "--out")
    ap.add_argument("--check", metavar="FILE", help="report whether a generated file is stale")
    ap.add_argument("--text-only", action="store_true",
                    help="with --check, PVT-box (fitpvt) modules only: compare the regenerated "
                         "text without the Lean checker's EVAL (NOT a Lean verdict; acceptance's "
                         "currency step); with --regenerate of such a module: write the files "
                         "without that EVAL (the module build is then the Lean verdict)")
    ap.add_argument("--regenerate", metavar="FILE",
                    help="rewrite a generated file from its inputs and embedded certificate "
                         "(after a generator change; refused if an input or the body changed)")
    ap.add_argument("--shard", type=int, default=1,
                    help="number of String modules (only 1 is implemented)")
    ap.add_argument("--kernel", action="store_true",
                    help="whole cover as a structured Tree checked by `decide +kernel` (hours)")
    ap.add_argument("--kernel-sample", type=int, default=0, metavar="K",
                    help="also K leaves, evenly spaced, as `decide +kernel` theorems")
    ap.add_argument("--dc", "--with-dc", dest="with_dc", action=argparse.BooleanOptionalAction,
                    default=True,
                    help="emit theorem `dc`, the circuit theorem (default; --no-dc leaves it out)")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--cert", help="reuse this certificate JSON instead of searching")
    ap.add_argument("--stab-cover", help="with [spec.stab]: take the stability cover (NC6 text: "
                    "DC tree and Y data) from this file instead of refining; checked as usual")
    ap.add_argument("--work", help="directory for the search's files (default: temporary)")
    ap.add_argument("--t-cuts", nargs="+", type=_celsius, metavar="T_C", default=None,
                    help="forced top-level temperature cuts in °C: the search's first splits "
                         "(PVT box; untrusted, the check sees an ordinary tree)")
    ap.add_argument("--time-cap", type=float, default=TIME_CAP,
                    help=f"search time limit in seconds (default {TIME_CAP:.0f})")
    ap.add_argument("--falsify", action=argparse.BooleanOptionalAction, default=True,
                    help="look for a counterexample on the float model before the search and "
                         "when it fails (default; exit 3 on a violation)")
    ap.add_argument("--pin-pvt-claim", action="store_true",
                    help="--check: also pin the claim of a PVT-box fitted module (one Lean pass "
                         "over every leaf; slow)")
    ap.add_argument("--second-reader", choices=silk_import.SECOND_READER, default="auto",
                    help="silk cross-check of the deck: auto (when silk is available; default), "
                         "require, off. Not recorded in the module")
    ap.add_argument("--rule", default=check.DEFAULT_RULE)
    ap.add_argument("--aux", action=argparse.BooleanOptionalAction, default=check.NORMATIVE[1])
    ap.add_argument("--quad", action=argparse.BooleanOptionalAction, default=check.NORMATIVE[2])
    ap.add_argument("--tighten", action="store_true",
                    help="raise one bound ([spec.pm] min_deg, else [spec.ugf] min_hz, else "
                         "[spec.gain] min) by bisection towards the float model's sampled worst "
                         "case; keeps the highest bound whose integer check closes within "
                         "--budget and writes it to a ranges copy (--write-ranges) that the "
                         "module's header names (gen/net/tighten.py)")
    ap.add_argument("--budget", type=float, default=None, metavar="SECONDS",
                    help="--tighten: wall-clock budget for the probes (default 120)")
    ap.add_argument("--write-ranges", metavar="FILE",
                    help="--tighten: the ranges copy to write (default <ranges stem>.tight.toml "
                         "beside the ranges file)")
    ap.add_argument("--tighten-item", choices=("gain", "ugf", "pm"),
                    help="--tighten: the bound to raise (default: pm, else ugf, else gain)")
    ap.add_argument("--verbose", action="store_true", help="--tighten: show each probe's log")
    a = ap.parse_args(argv)
    if (a.budget is not None or a.write_ranges or a.tighten_item) and not a.tighten:
        ap.error("--budget, --write-ranges and --tighten-item need --tighten")
    if a.tighten and (a.check or a.regenerate or a.cert or a.kernel or a.kernel_sample
                      or a.shard != 1):
        ap.error("--tighten cannot be combined with --check, --regenerate, --cert, --kernel, "
                 "--kernel-sample or --shard")
    if not (a.check or a.regenerate or (a.netlist and a.ranges and a.out)):
        ap.error("prove needs NETLIST RANGES -o OUT (or --check FILE)")
    if a.check and bool(a.netlist) != bool(a.ranges):
        ap.error("--check FILE takes both the netlist and the ranges file, or neither (with "
                 "both, FILE must be the theorem of exactly those two files)")
    if a.regenerate and (a.netlist or a.ranges):
        ap.error("--regenerate FILE takes no netlist or ranges file: it reads the files the "
                 "module's header names")
    from . import outguard
    if outguard.prove_problem(a):
        return fail([outguard.prove_problem(a)])
    global SECOND_READER, PIN_PVT
    saved, SECOND_READER = SECOND_READER, a.second_reader
    saved_pin, PIN_PVT = PIN_PVT, a.pin_pvt_claim
    try:
        if a.text_only and not (a.check or a.regenerate):
            return fail(["--text-only goes with --check or --regenerate only"])
        if a.check:
            # with a netlist and a ranges file the caller asks about THOSE inputs. Every path
            # typed here is resolved once, from the caller's directory (user_path)
            return check_file(a.check, text_only=a.text_only,
                              inputs=((user_path(a.netlist), user_path(a.ranges))
                                      if a.netlist and a.ranges else None))
        if a.regenerate:
            return check_file(a.regenerate, write=True, text_only=a.text_only)
        if a.tighten:
            from . import tighten
            return tighten.run(a)
        return run(a)
    finally:
        SECOND_READER = saved
        PIN_PVT = saved_pin


if __name__ == "__main__":
    sys.exit(main())
