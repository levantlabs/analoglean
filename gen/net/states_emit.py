"""Lean module for all DC states (spec §14): `cli states … --lean FILE`.

The module has `netlist`, `ranges`, `box`, `windows` (rational intervals, the statement
values), `scert : String` (NS1), `schecked` (`native_decide` of `NetCheck.checkSCert`), the
theorem `states : Net.AllStates …` and the corollary `count` (the number of DC solutions in the
box at every parameter point). Every theorem has no binders.

The soundness theorems (v1 `NetSound.States.checkSCert_sound`, v2 `checkSCert2_sound`, both
compiled), their argument order and the `boxF`/`winF` bridge are the constants below, in one place.
"""
import hashlib
from fractions import Fraction

from . import prove, vectors
from .fixed import D

GENERATOR = "gen/net/states_emit.py 3"

IMPORTS = ("NetCheck", "NetCheck.States", "AnalogLean.Net.Sound", "AnalogLean.Net.States",
           "AnalogLean.Net.Sound.States")
# the statement's view of the list values (AnalogLean/Net/Sound/States.lean)
BOX_F = "NetSound.States.boxF"
WIN_F = "NetSound.States.winF"
WIN_F_LENGTH = "NetSound.States.winF_length"
# checkSCert N R B W s = true → Net.AllStates N R (boxF n B) (winF n W)
# (AnalogLean/Net/Sound/States.lean)
SOUND = "NetSound.States.checkSCert_sound"
NCARD = "Net.AllStates.ncard"

# states v2 (spec §14.14): checker NetCheck.checkSCert2 (NetCheck/States.lean); soundness
# NetSound.States.checkSCert2_sound N R B W s h in AnalogLean.Net.Sound.States2; adjust here only.
V2 = dict(generator="gen/net/states_emit.py 3 v2",
          imports=("NetCheck", "NetCheck.States", "AnalogLean.Net.Sound",
                   "AnalogLean.Net.States", "AnalogLean.Net.Sound.States",
                   "AnalogLean.Net.Sound.States2"),
          check="NetCheck.checkSCert2", sound="NetSound.States.checkSCert2_sound",
          fmt="NS2", sec="§14.14",
          what="a parameter\ntree whose every leaf carries one record (centre, preconditioner, "
               "half-widths) per window\nand a node tree over the search box")


def v2_model(rg):
    """V2 over the ranges file's device model: the reference names for Level1T; for a model with
    states v2 hooks (its module's `STATES_V2` and `LEAN_STATES_*`) the generic check
    `NetCheck.Dev.checkSCert2G <record>`, `NetSound.States.checkSCert2G_soundM <contract>` and the
    statement over `Net.AllStatesM <model>` / `Net.IsDCSolutionM <model>` (spec §14.14.9)."""
    from . import devmodels
    dm = devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT))
    if dm.NAME == devmodels.DEFAULT:
        return dict(V2, allstates="Net.AllStates", sol="Net.IsDCSolution", ncard=NCARD,
                    model_doc="Level1T")
    return dict(V2, imports=V2["imports"] + tuple(dm.LEAN_STATES_IMPORTS),
                check=f"NetCheck.Dev.checkSCert2G {dm.LEAN_STATES_RECORD}",
                sound=f"NetSound.States.checkSCert2G_soundM {dm.LEAN_STATES_CONTRACT}",
                allstates=f"Net.AllStatesM {dm.LEAN_MODEL}",
                sol=f"Net.IsDCSolutionM {dm.LEAN_MODEL}", ncard="Net.AllStatesM.ncard",
                model_doc=f"{dm.LEAN_MODEL}")


V1 = dict(generator=GENERATOR, imports=IMPORTS, check="NetCheck.checkSCert", sound=SOUND,
          fmt="NS1", sec="§14.11",
          what="a parameter\ntree whose every leaf carries one DC record per window and a node "
               "tree over the search box")


def _interval(lo, hi):
    return (f"⟨{vectors.lrat((lo.numerator, lo.denominator))}, "
            f"{vectors.lrat((hi.numerator, hi.denominator))}⟩")


def _intervals(ps):
    return "[" + ", ".join(_interval(Fraction(a, D), Fraction(b, D)) for a, b in ps) + "]"


def _volts(x):
    s = f"{Fraction(x, D):.6f}".rstrip("0").rstrip(".")
    return s if s not in ("-0", "") else "0"


def _box_words(net, ps):
    return ", ".join(f"{nd} in [{_volts(lo)}, {_volts(hi)}] V" for nd, (lo, hi) in zip(net.nodes, ps))


def states_doc(net, rg, B, W, model_doc="Level1T"):
    k = len(W)
    wins = "; ".join(f"({i + 1}) {_box_words(net, w)}" for i, w in enumerate(W))
    paras = (
        "The circuit has exactly the listed DC states over the whole range `ranges`: the windows "
        "are pairwise apart and inside the search box, the ranges contain a parameter point, and "
        "at every parameter point in the ranges every DC solution with its node voltages in the "
        f"search box lies in one of the {k} windows, and each window contains exactly one DC "
        f"solution. This is for the DC model as defined ({model_doc}: no subthreshold, leakage "
        "or junction currents).",
        f"Search box: {_box_words(net, B)}. Windows: {wins}.",
        "Nothing is claimed about node voltages outside the search box, nor about dynamics: a "
        "metastable equilibrium is a DC solution and counts as a state.")
    return "\n\n".join(prove._wrap(x) for x in paras)


def body(name, net, rg, B, W, text, v2=False):
    K = v2_model(rg) if v2 else dict(V1, allstates="Net.AllStates", sol="Net.IsDCSolution",
                                       ncard=NCARD, model_doc="Level1T")
    n, nx = len(net.nodes), len(rg.sources)
    out = ["\n".join(f"import {m}" for m in K["imports"]) + "\n", f"namespace {name}\n",
           vectors.lean_inputs(net, rg),
           "/-- The search box (one interval per free node, volts). -/\n"
           f"def box : List NetCheck.Interval := {_intervals(B)}\n",
           "/-- The windows, one box per DC state. -/\n"
           "def windows : List (List NetCheck.Interval) :=\n  ["
           + ",\n   ".join(_intervals(w) for w in W) + "]\n",
           f"/-- The states certificate (Lean text format `{K['fmt']}`, docs/net-checker-spec.md "
           f"{K['sec']}): {K['what']}. -/\n"
           f"def scert : String := {vectors.lean_string(vectors.wrap_text(text))}\n",
           "/-- The states check passes on this certificate (`native_decide`: the checker is "
           "interpreted). -/\n"
           f"theorem schecked : {K['check']} netlist ranges box windows scert = true := by\n"
           "  native_decide\n",
           f"/-- {states_doc(net, rg, B, W, K['model_doc'])} -/\n"
           f"theorem states :\n    {K['allstates']} netlist ranges ({BOX_F} {n} box) ({WIN_F} {n} windows) :=\n"
           f"  {K['sound']} netlist ranges box windows scert schecked\n",
           f"/-- At every parameter point in the ranges the DC solutions with node voltages in the "
           f"search box\nare finitely many, exactly {len(W)}. -/\n"
           f"theorem count :\n    ∀ p : Net.Params {nx}, p.In ranges →\n"
           f"      {{v : Fin {n} → ℝ | Net.InBox ({BOX_F} {n} box) v ∧ {K['sol']} netlist p v}}"
           ".Finite ∧\n"
           f"      {{v : Fin {n} → ℝ | Net.InBox ({BOX_F} {n} box) v ∧ {K['sol']} netlist p v}}"
           f".ncard = {len(W)} := by\n"
           "  intro p hp\n"
           f"  have h := {K['ncard']} states hp\n"
           f"  rw [{WIN_F_LENGTH}] at h\n"
           "  exact h\n",
           f"end {name}\n"]
    return "\n".join(out)


def module(name, deck_path, rg_path, net, rg, B, W, text, v2=False):
    b = body(name, net, rg, B, W, text, v2)
    cmd = "states --v2 --lean" if v2 else "states --lean"
    head = ("/-\n"
            f"Generated by `python -m gen.net.cli {cmd}` ({(V2 if v2 else V1)['generator']}). "
            "Do not edit; regenerate.\n"
            f"netlist: {prove.relpath(deck_path)} sha256 {prove.sha(deck_path)}\n"
            f"ranges: {prove.relpath(rg_path)} sha256 {prove.sha(rg_path)}\n"
            + prove.model_header(rg)
            + (f"spec: docs/net-checker-spec.md §14.14 (states v2); soundness: "
               f"{v2_model(rg)['sound'].split()[0]} (AnalogLean/Net/Sound/States2.lean)\n" if v2 else
               "spec: docs/net-checker-spec.md §14 (states v1); soundness: "
               "NetSound.States.checkSCert_sound (AnalogLean/Net/Sound/States.lean)\n") +
            "evaluation: `native_decide` with the checker interpreted (NetCheck is not "
            "precompiled)\n"
            f"body-sha256: {hashlib.sha256(b.encode()).hexdigest()}\n"
            "-/\n")
    return head + b


BANNED = ("sorry", "axiom", "open", "notation", "instance", "set_option", "macro", "elab",
          "attribute", "unsafe", "implemented_by", "extern", "opaque", "run_cmd", "#eval",
          "syntax", "macro_rules", "elab_rules")


def audit(text):
    """Problems under the acceptance rules for generated modules (banned words as whole words,
    theorems without binders); [] if none."""
    import re
    bad = [w for w in BANNED if re.search(r"(?<![\w#])" + re.escape(w) + r"(?!\w)", text)]
    for m in re.finditer(r"^theorem (\S+)(.*)$", text, re.M):
        if m.group(2).strip() not in (":", "") and not m.group(2).lstrip().startswith(":"):
            bad.append(f"theorem {m.group(1)} has binders")
    return bad
