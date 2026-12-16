"""The stability module (spec §19): ranges file with [spec.stab]; called by `prove`.

Module (audit kind `stab2`): `netlist`, `ranges`, `spec`, `stabSpec`, `scert : String` (text
`NC6`), `stchecked` (`native_decide` of `NetCheck.Dev.checkStabCert NetCheck.Dev.level1t`) and
`stab`:

  (∃ p, p.In ranges) ∧ ∀ p, p.In ranges → ∃ v,
    IsDCSolution netlist p v ∧ MeetsSpec netlist spec p v ∧
    (∀ v', IsDCSolution netlist p v' → (∀ i, |v' i − v i| ≤ spec.rad i) → v' = v) ∧
    Net.StableAt2 netlist p v stabSpec.sigma

Lean side: checker `NetCheck.Dev.checkStabCert` and `NetCheck.StabSpec`
(module `NetCheck.Dev.Stab`), soundness `NetSound.checkStabCert_sound` (module
`AnalogLean.Net.Dev.StabSound`). This emitter writes reference-model modules; the generic
`checkStabCert_soundM` takes another model's record and contracts.
"""
import os
import pathlib
import re
import time
from fractions import Fraction

from . import cert, check, lean_emit, stab, vectors

STAB_IMPORTS = ("NetCheck", "NetCheck.Dev.Stab", "AnalogLean.Net.Dev.StabSound")
STAB_THEOREM = "NetSound.checkStabCert_sound"     # (N R Sp sg s) (h : checkStabCert … = true)
STCHECKED = ("/-- The stability cover check (spec §19) passes on this certificate "
             "(`native_decide`: the checker is\ninterpreted). -/\n"
             "theorem stchecked : NetCheck.Dev.checkStabCert NetCheck.Dev.level1t netlist ranges "
             "spec stabSpec.sigma scert = true := by\n  native_decide\n")


def sigma_words(sigma) -> str:
    """σ in rad/s and as the time constant 1/σ."""
    s = Fraction(*sigma)
    if s == 0:
        return "σ = 0 rad/s (no margin: every natural frequency has Re s < 0)"
    tau = 1 / s
    return (f"σ = {lean_emit.qs(s)} rad/s (every mode decays at least as fast as e^(−σt), time "
            f"constant 1/σ = {float(tau) * 1e9:.6g} ns)")


def lean_stab_spec(rg) -> str:
    return (f"/-- The stability spec: {sigma_words(rg.stab.sigma)}. -/\n"
            f"def stabSpec : NetCheck.StabSpec := ⟨{vectors.lrat(rg.stab.sigma)}⟩\n")


def stab_statement(n, nx) -> str:
    from .prove import NONEMPTY
    return (NONEMPTY.format(nx=nx) +
            f"∀ p : Net.Params {nx}, p.In ranges → ∃ v : Fin {n} → ℝ,\n"
            f"      Net.IsDCSolution netlist p v ∧ Net.MeetsSpec netlist spec p v ∧\n"
            f"      (∀ v' : Fin {n} → ℝ, Net.IsDCSolution netlist p v' →\n"
            f"        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧\n"
            f"      Net.StableAt2 netlist p v stabSpec.sigma")


STAB_LIMITS = (
    "Linearised stability only (`Net.StableAt2`): the natural frequencies s of C·ẋ = −J·x at "
    "the DC solution, J = DF(v), for every admissible capacitance matrix C (stage S2: capacitor "
    "cards, gate overlaps and the Meyer gate capacitances in their region's box); asymptotic "
    "stability of the operating point of the nonlinear circuit (small perturbations decay; "
    "Lyapunov's indirect method), a region of attraction, slewing, other DC states and start-up "
    "are not claimed. C is invertible at "
    "every admissible choice (no algebraic modes). Meyer's model is not charge-conserving.")

# Which values are fixed rather than ranged, and what is not modelled (stated in every
# stability module, so the reader sees the limits of the statement).
STAB_FIXED = (
    "Robust over capacitance only in the Meyer boxes of devices in triode or cutoff; in "
    "saturation each Meyer value is a point; CL, Cc, cox and cgso/cgdo are the deck's fixed "
    "values, not ranges. {sources} Junction capacitances, gate–bulk overlap, wiring and supply "
    "impedance are not modelled; their effect is unknown in sign.")
# the sources sentence: stability modules, bandwidth modules
SOURCES_STAB = ("Sources ideal: the rails and the input are AC ground, the current source has "
                "no impedance.")
SOURCES_BW = ("Sources ideal: the supply rails are AC ground and the named input source is the "
              "only AC drive (zero source impedance); the bias current source has no impedance "
              "or capacitance.")


def stab_doc(net, rg, bw=False) -> str:
    from .prove import _wrap, cox_words, nc
    tbd = ", ".join(f"`{nc(d)}`" for d in rg.triode_by_design) or "none"
    caps = [e for e in net.elements if e.kind == "C"]
    capw = (", ".join(f"`{nc(e.name)}` {lean_emit.qs(e.value)} F" for e in caps)
            if caps else "none")
    paras = (
        "The ranges contain a parameter point, and for every parameter point in the ranges the "
        "circuit has a DC solution that meets the spec, isolated within the claimed radius at "
        "every node; at that solution every natural frequency s of the linearised circuit has "
        f"Re s < −σ, {sigma_words(rg.stab.sigma)}.",
        STAB_LIMITS,
        STAB_FIXED.format(sources=SOURCES_BW if bw else SOURCES_STAB),
        f"Capacitor cards: {capw}. Gate oxide (`netlist.coxN`, `netlist.coxP`): "
        f"{cox_words(rg)}. Devices exempt from the saturation requirement (declared triode by "
        f"design): {tbd}.")
    return "\n\n".join(_wrap(x) for x in paras)


def lean_stab_body(name, net, rg, claim, text, o) -> str:
    n, nx = len(net.nodes), len(rg.sources)
    out = ["\n".join(f"import {m}" for m in STAB_IMPORTS) + "\n", f"namespace {name}\n",
           vectors.lean_inputs(net, rg), vectors.lean_spec("spec", net, rg, claim),
           lean_stab_spec(rg),
           "/-- The stability certificate (Lean text format `NC6`, docs/net-checker-spec.md "
           "§19.5): one DC cover\ntree whose every leaf carries the DC leaf data and its "
           "Lyapunov certificate `Y`. -/\n"
           f"def scert : String := {vectors.lean_string(vectors.wrap_text(text))}\n",
           STCHECKED,
           f"/-- {stab_doc(net, rg)} -/\n"
           f"theorem stab :\n    {stab_statement(n, nx)} :=\n"
           f"  {STAB_THEOREM} netlist ranges spec stabSpec.sigma scert stchecked\n",
           f"end {name}\n"]
    return "\n".join(out)


# ---------------------------------------------------------------- the bandwidth module (§20)

BW_IMPORTS = ("NetCheck", "NetCheck.Dev.BW", "AnalogLean.Net.Dev.BWSound")
BW_THEOREM = "NetSound.checkBWCert_sound"          # (N R Sp sg W s) (h : checkBWCert … = true)
BCHECKED = ("/-- The bandwidth cover check (spec §20) passes on this certificate "
            "(`native_decide`: the checker is\ninterpreted). -/\n"
            "theorem bchecked : NetCheck.Dev.checkBWCert NetCheck.Dev.level1t netlist ranges "
            "spec stabSpec.sigma bwSpec bcert = true := by\n  native_decide\n")


def _db(q: Fraction, up: bool) -> str:
    """20·log10(q) in dB to 3 decimals, rounded up (up) or down, as text."""
    import math
    v = 20 * math.log10(q)
    k = math.ceil(v * 1000 - 1e-9) if up else math.floor(v * 1000 + 1e-9)
    if up and k / 1000 < v:
        k += 1
    if not up and k / 1000 > v:
        k -= 1
    return f"{k / 1000:.3f}"


def bw_words(net, rg) -> str:
    w = rg.bw
    a, b = Fraction(*w.a), Fraction(*w.b)
    f = Fraction(*w.f)
    return (f"Bandwidth and peaking of the small-signal transfer function H(jω) from the "
            f"source `{w.source}` to node `{w.out}` at the DC solution: H(0) = z₀ ≠ 0, "
            f"|H(jω)| ≥ a·|z₀| for 0 ≤ ω ≤ 2π·f and "
            f"|H(jω)| ≤ b·|z₀| for every ω ≥ 0, with f = {lean_emit.qs(f)} Hz, a = "
            f"{lean_emit.qs(a)} ({_db(a, False)} dB, from droop_db = {w.droop_db}), b = "
            f"{lean_emit.qs(b)} ({_db(b, True)} dB, from peak_db = {w.peak_db}); z₀ is the DC "
            "transfer (ω = 0) at the same operating point, so the peaking bound is relative to "
            "the DC gain at that operating point. This holds for every admissible capacitance "
            "matrix and every admissible source-coupling vector (the capacitance from the "
            "source's terminal into each node), in the same S2 capacitance box as the "
            "stability statement.")


def lean_bw_spec(net, rg) -> str:
    w = rg.bw
    k, o = list(rg.sources).index(w.source), net.nodes.index(w.out)
    return (f"/-- The bandwidth spec: source `{w.source}` (external parameter {k}) to node "
            f"`{w.out}` (node {o}). -/\n"
            f"def bwSpec : NetCheck.BWSpec {len(net.nodes)} {len(rg.sources)} where\n"
            f"  src := {k}\n  out := {o}\n  f := {vectors.lrat(w.f)}\n"
            f"  a := {vectors.lrat(w.a)}\n  b := {vectors.lrat(w.b)}\n")


def bw_statement(n, nx) -> str:
    return (stab_statement(n, nx) + " ∧\n      Net.MeetsBW2 netlist p v bwSpec.src bwSpec.out "
            "(bwSpec.f : ℝ) bwSpec.a bwSpec.b")


def lean_bw_body(name, net, rg, claim, text, o) -> str:
    from .prove import _wrap
    n, nx = len(net.nodes), len(rg.sources)
    doc = stab_doc(net, rg, bw=True) + "\n\n" + _wrap(bw_words(net, rg))
    out = ["\n".join(f"import {m}" for m in BW_IMPORTS) + "\n", f"namespace {name}\n",
           vectors.lean_inputs(net, rg), vectors.lean_spec("spec", net, rg, claim),
           lean_stab_spec(rg), lean_bw_spec(net, rg),
           "/-- The bandwidth certificate (Lean text format `NC7`, docs/net-checker-spec.md "
           "§20.5): one DC cover\ntree whose every leaf carries the DC leaf data, its Lyapunov "
           "certificate `Y` and its ω and μ slices. -/\n"
           f"def bcert : String := {vectors.lean_string(vectors.wrap_text(text))}\n",
           BCHECKED,
           f"/-- {doc} -/\n"
           f"theorem bw :\n    {bw_statement(n, nx)} :=\n"
           f"  {BW_THEOREM} netlist ranges spec stabSpec.sigma bwSpec bcert bchecked\n",
           f"end {name}\n"]
    return "\n".join(out)


def write_bw(a, name, net, rg, ignored, tree, base, work, t0, t_search) -> int:
    """The bandwidth module: from an NC7 cover (--stab-cover) or produced here (Ys and slices by
    bw.make_bw_cover, leaves split where needed); the claim, the NC7 text, the module."""
    from . import bw
    from .prove import (fail, header, lean_comments_ok, model_header, options_string, zero_radii,
                        cover_for_claim)
    a.bw = True                 # the options line says which stability module this is
    why = bw.structure(net, rg)
    if why:
        return fail([f"bw: {why}"])
    if getattr(a, "stab_cover", None):
        with open(a.stab_cover, encoding="utf-8") as f:
            pt = bw.parse_bw_text(f.read())
        if pt is None:
            return fail([f"{a.stab_cover}: not an NC7 text"])
        tree2 = vectors.plain_to_tree(pt[0], rg.param_names, [e.name for e in net.mos])
        ys, sl, fails = pt[1], pt[2], []
    else:
        plain = vectors.parse_lean_text(vectors.to_lean_text(tree, net, rg, base))
        mem = vectors.plain_to_tree(plain, rg.param_names, [e.name for e in net.mos])
        tree2, ys, sl, fails = bw.make_bw_cover(net, rg, mem,
                                                ckpt=os.path.join(work, "bw.refine.ckpt"))
    if fails:
        return fail([f"bw: no certificate for {len(fails)} leaves (first {fails[:5]})"])
    res = cover_for_claim(net, rg, tree2)
    if not res.ok:
        return fail([f"check: leaf {p or 'root'}: {why}" for p, why in res.failures[:20]])
    doc = cert.claim_from_cover(net, rg, res)
    if zero_radii(doc):
        return fail(zero_radii(doc))
    cl_path = os.path.join(work, "bw.claim.json")
    cert.write_claim(cl_path, doc)
    claim = cert.read_claim(cl_path, net, rg)
    text = bw.to_lean_bw_text(tree2, ys, sl, net, rg)
    body = lean_bw_body(name, net, rg, claim, text, a)
    diffs = lean_emit.round_trip(net, rg, claim, body)
    if diffs:
        return fail([f"round trip: {d}" for d in diffs[:20]])
    full = header(a.netlist, a.ranges, options_string(a), body, ignored,
                  model_header(rg)) + body
    why = lean_comments_ok(full)
    if why:
        return fail([f"generated text: {why} (an input name or path breaks a Lean comment)"])
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    from . import leanexe
    why = leanexe.gate_before_write(full)
    if why:
        return fail([why])
    out.write_bytes(full.encode("utf-8"))
    print(f"prove: wrote {out} ({len(full)} bytes, {res.leaves} leaves, search "
          f"{t_search:.1f} s, total {time.time() - t0:.1f} s)")
    print(f"  bandwidth theorem: {bw_words(net, rg)}")
    return 0


def stab_structure(net, rg) -> str:
    """'' or the reason a stability module cannot be generated."""
    if rg.stab is None:
        return "no [spec.stab]"
    if rg.device_model != "level1t":
        return "[spec.stab]: the reference device model only for now"
    if not net.nodes:
        return "[spec.stab]: no free node"
    if net.diodes:
        return "[spec.stab]: not with diodes"
    return ""


def write_stab(a, name, net, rg, ignored, tree, base, work, t0, t_search) -> int:
    """Y certificates by the producer (leaves split where needed), the claim of the final cover,
    the NC6 text, the module."""
    from .prove import (fail, header, lean_comments_ok, model_header, options_string,
                        zero_radii, cover_for_claim)
    if getattr(a, "stab_cover", None):
        # a cover made earlier (NC6, e.g. by a checkpointed refine): its own DC tree and Ys,
        # checked below exactly as a fresh one (cover check, claim, NC6 verdict)
        with open(a.stab_cover, encoding="utf-8") as f:
            pt = stab.parse_stab_text(f.read())
        if pt is None:
            return fail([f"{a.stab_cover}: not an NC6 text"])
        tree2 = vectors.plain_to_tree(pt[0], rg.param_names, [e.name for e in net.mos])
        ys, fails = pt[1], []
    else:
        plain = vectors.parse_lean_text(vectors.to_lean_text(tree, net, rg, base))
        mem = vectors.plain_to_tree(plain, rg.param_names, [e.name for e in net.mos])
        tree2, ys, fails = stab.refine(net, rg, mem, ckpt=os.path.join(work, "stab.refine.ckpt"))
    if fails:
        return fail([f"stab: no Lyapunov certificate for {len(fails)} leaves (first "
                     f"{fails[:5]}); sigma may be too large for the circuit"]
                    + singular_lines(net, rg, tree2, fails))
    res = cover_for_claim(net, rg, tree2)
    if not res.ok:
        return fail([f"check: leaf {p or 'root'}: {why}" for p, why in res.failures[:20]])
    doc = cert.claim_from_cover(net, rg, res)
    if zero_radii(doc):
        return fail(zero_radii(doc))
    cl_path = os.path.join(work, "stab.claim.json")
    cert.write_claim(cl_path, doc)
    claim = cert.read_claim(cl_path, net, rg)
    text = stab.to_lean_stab_text(tree2, ys, net, rg)
    body = lean_stab_body(name, net, rg, claim, text, a)
    diffs = lean_emit.round_trip(net, rg, claim, body)
    if diffs:
        return fail([f"round trip: {d}" for d in diffs[:20]])
    full = header(a.netlist, a.ranges, options_string(a), body, ignored,
                  model_header(rg)) + body
    why = lean_comments_ok(full)
    if why:
        return fail([f"generated text: {why} (an input name or path breaks a Lean comment)"])
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    from . import leanexe
    why = leanexe.gate_before_write(full)
    if why:
        return fail([why])
    out.write_bytes(full.encode("utf-8"))
    print(f"prove: wrote {out} ({len(full)} bytes, {res.leaves} leaves, search "
          f"{t_search:.1f} s, total {time.time() - t0:.1f} s)")
    print(f"  stability theorem: {sigma_words(rg.stab.sigma)}")
    return 0


def singular_lines(net, rg, tree, paths):
    """For leaves whose capacitance box contains a singular C at its centre: the node sets
    (the kernel's support) that carry no capacitance to ground or a rail."""
    import numpy as np
    out = []
    for path, box, lf in cert.iter_leaves(rg, tree, check.root_box(net, rg)):
        if path not in paths:
            continue
        Cc, _Cr = stab.freq.leaf_caps(net, rg, lf)
        C = stab._flt(Cc)
        u, s, vt = np.linalg.svd(C)
        if s[-1] <= 1e-9 * s[0]:
            k = vt[-1]
            nodes = [nd for nd, x in zip(net.nodes, k) if abs(x) > 1e-6]
            out.append(f"stab: leaf {path or 'root'}: no capacitive path to ground or a rail "
                       f"for the node set {{{', '.join(nodes)}}} (C singular at the box centre)")
    return out


def regenerate_stab(name, o, body, net, rg, claim, net_path, rg_path, ignored):
    """regenerate() for a stability module: the NC6 text embedded as `scert`."""
    from .prove import derived_claim, header, model_header, options_string
    if not getattr(o, "stab", False):
        return ["the ranges file has [spec.stab] but the module is not a stability module"]
    if rg.stab is None:
        return ["the module is a stability module but the ranges file has no [spec.stab]"]
    if rg.bw is not None:
        return regenerate_bw(name, o, body, net, rg, claim, net_path, rg_path, ignored)
    lit = re.search(r'^def scert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    if not lit:
        return ["no `def scert : String` literal"]
    ctext = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
    pt = stab.parse_stab_text(ctext)
    if pt is None:
        return ["the embedded stability certificate does not parse"]
    tree = vectors.plain_to_tree(pt[0], rg.param_names, [e.name for e in net.mos])
    claim = derived_claim(net, rg, tree, claim)
    if isinstance(claim, list):
        return claim
    new_body = lean_stab_body(name, net, rg, claim, ctext, o)
    return header(net_path, rg_path, options_string(o), new_body, ignored,
                  model_header(rg)) + new_body


def regenerate_bw(name, o, body, net, rg, claim, net_path, rg_path, ignored):
    """regenerate() for a bandwidth module: the NC7 text embedded as `bcert`."""
    from . import bw
    from .prove import derived_claim, header, model_header, options_string
    o.bw = True
    lit = re.search(r'^def bcert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    if not lit:
        return ["no `def bcert : String` literal"]
    ctext = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
    pt = bw.parse_bw_text(ctext)
    if pt is None:
        return ["the embedded bandwidth certificate does not parse"]
    tree = vectors.plain_to_tree(pt[0], rg.param_names, [e.name for e in net.mos])
    claim = derived_claim(net, rg, tree, claim)
    if isinstance(claim, list):
        return claim
    new_body = lean_bw_body(name, net, rg, claim, ctext, o)
    return header(net_path, rg_path, options_string(o), new_body, ignored,
                  model_header(rg)) + new_body
