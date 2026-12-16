"""DEPRECATED generator of the Python integer checker's vectors (gen/net/pyref_gen/__init__.py).

Conformance vectors for the crossover checker (spec §13.13; `NetCheck/FreqPMX.lean`):
`vectors.py freqpmx`. Every value is the Python reference's (`gen/net/freq.py`); the cover comes
from the reference gain search and the PM producer with the tail rule, run here (the fixture of
`pm_vectors.py`, a 1 °C slice)."""
import dataclasses
from fractions import Fraction

from .. import cert, check, freq as _freq
from ..fixed import D
from . import pm_vectors as PV
from .. import vectors as V

XCIRCUIT = ("Miller", "miller2_unity", "miller2_unity_xover_cox", (25, 26))


def lx(name, rg) -> str:
    xo = rg.xover
    us = "[" + ", ".join(V.lrat(u) for u in xo.us) + "]"
    return f"def {name} : NetCheck.XSpec := ⟨{V.lrat(xo.fhi)}, {V.lrat(xo.deg)}, {us}⟩\n"


def _slice(net, rg, kind, a, b, M, r, sigma, o, Cc, n, Lt, Cr, tail):
    if kind == "omega":
        return _freq.pm_omega_slice(M, r, sigma, o, Cc, n, Lt, a, b, rg.pm.t,
                                    _freq._in_ugf_prefix(rg, a), Cr, tail).ok
    return _freq.pm_slice_check(M, r, sigma, o, Cc, n, Lt, a, b, "mu", rg.pm.t, Cr, tail).ok


def _below(kind, a, b, M, r, sigma, o, Cc, n, Lt, Cr):
    sysf = _freq.slice_system if kind == "omega" else _freq.mu_slice_system
    A, bb, Nt = sysf(M, r, Cc, n, Lt, a, b, Cr)
    res = _freq.enclose(A, bb, Nt, 2 * n)
    return None if res.failed else _freq.below_ok(A, bb, Nt, n, sigma, o, res)


def section(work) -> str:
    ns, deck, rgname, t_slice = XCIRCUIT
    net, rg, tree, slices, claim = PV.load_pm_certified(deck, rgname, t_slice, work)
    n = len(net.nodes)
    text = _freq.to_lean_pm_text(tree, slices, net, rg)
    ok, why = V.py_pm_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"the reference rejects its NC5 text with the tail rule: {why}")
    items = [(p, dataclasses.replace(l, box=b))
             for p, b, l in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", None)]
    q = f"NetCheckTests.FreqPMX.{ns}"
    xo = rg.xover
    out = [f"\n/-! ## {deck} with {rgname}.toml, temperature slice {t_slice[0]}–{t_slice[1]} °C: "
           f"{len(items)} leaves; t = {rg.pm.t[0]}/{rg.pm.t[1]}, f = {rg.ugf.f[0]}/{rg.ugf.f[1]} "
           f"Hz, fhi = {xo.fhi[0]}/{xo.fhi[1]} Hz, θ = {xo.deg[0]}/{xo.deg[1]}° -/\n\n"
           f"namespace {q}\n\n",
           V.lean_inputs(net, rg), "\n", V.lean_spec("spec", net, rg, claim), "\n",
           V.lean_gain("gain", net, rg), "\n", PV.lpm("pm", rg), lx("xs", rg),
           PV.lpm("pmOnly", dataclasses.replace(rg, ugf=None)), "\n",
           "example : NetCheck.pmxStructureOk netlist gain pm xs = true := by native_decide\n",
           "/-- no UGF frequency: the bracket has no lower end -/\n"
           "example : NetCheck.pmxStructureOk netlist gain pmOnly xs = false := by native_decide\n"]
    if _freq.pm_structure(net, rg):
        raise ValueError("structure fails in the reference")
    tampers_x = [("xsLow", dataclasses.replace(xo, fhi=(rg.ugf.f[0] - rg.ugf.f[1], rg.ugf.f[1])),
                  "fhi below f"),
                 ("xsDeg", dataclasses.replace(xo, deg=(31, 1)), "θ = 31° (degOk fails)"),
                 ("xsNoW", dataclasses.replace(xo, us=[]), "no witnesses (P(t) alone)")]
    for nm, x2, desc in tampers_x:
        rg2 = dataclasses.replace(rg, xover=x2)
        v = _freq.pm_structure(net, rg2) == ""
        out.append(f"\n/-- {desc} -/\n" + lx(nm, rg2) +
                   f"example : NetCheck.pmxStructureOk netlist gain pm {nm} = {PV.lb(v)} := "
                   "by native_decide\n")
    # the tail boundary: wb·10⁴·fhi_d > 2·31415·fhi_n
    s = _freq.tail_stop(rg)
    for wb in (s, s + 1):
        out.append(f"example : NetCheck.inTail {V.lrat(xo.fhi)} {wb} = "
                   f"{PV.lb(_freq.in_tail(rg, wb))} := by native_decide\n")
    if _freq.in_tail(rg, s) or not _freq.in_tail(rg, s + 1):
        raise ValueError("tail boundary")
    # leaf 0: per slice pmxSliceOk with and without the tail test, belowOk
    path, leaf = items[0]
    ws, mus = slices[path]
    M, r, sigma, o, Lt = _freq.leaf_system(net, rg, leaf)
    Cc, Cr = _freq.leaf_caps(net, rg, leaf)
    mos = [e.name for e in net.mos]
    out.append(f"\n/-! Leaf 0 (path `{path or 'root'}`, {len(ws)} ω and {len(mus)} μ slices) -/\n\n"
               f"def box0 : NetCheck.Box := {V.lbox(leaf.box)}\n\n"
               f"def leaf0 : NetCheck.LeafData := {V.lleaf(leaf, mos)}\n\n"
               f"def gdata0 : NetCheck.GainData := {V.lgain(leaf.gain)}\n\n"
               f"def ws0 : List Nat := {V.llist(ws)}\n"
               f"def mus0 : List Nat := {V.llist(mus)}\n\n"
               "def sysM : List (Nat × Nat × NetCheck.Form) := "
               "NetCheck.gainM netlist gain box0 leaf0\n"
               "def sysR : List (Nat × NetCheck.Form) := NetCheck.gainR netlist gain box0 leaf0\n"
               "def capCc : List (List Rat) := (NetCheck.capCR netlist leaf0.regions).1\n"
               "def capCr : List (List Rat) := (NetCheck.capCR netlist leaf0.regions).2\n\n")
    ends = list(zip([0] + ws, ws))
    first_tail = next(k for k, (a, b) in enumerate(ends) if _freq.in_tail(rg, b))
    picks = [("the first ω slice (UGF prefix, |T| ≥ 1)", "omega") + ends[0],
             ("the last non-tail ω slice", "omega") + ends[first_tail - 1],
             ("the first tail ω slice", "omega") + ends[first_tail],
             ("the last ω slice", "omega") + ends[-1],
             ("the first μ slice", "mu", 0, mus[0]),
             ("the last μ slice", "mu", ([0] + mus)[-2], mus[-1])]
    fn, fd = rg.ugf.f
    for desc, kind, a, b in picks:
        bel = _below(kind, a, b, M, r, sigma, o, Cc, n, Lt, Cr)
        if kind == "omega":
            sysA = f"(NetCheck.sliceA2 {n} {Lt} sysM capCc capCr {a} {b}) (NetCheck.sliceB {Lt} sysR)"
            ugf = f"(NetCheck.inUgfPrefix {V.lrat(rg.ugf.f)} {a})"
        else:
            sysA = (f"(NetCheck.muA2 {n} {Lt} sysM capCc capCr {a} {b}) "
                    f"(NetCheck.muB {n} {Lt} sysR {a} {b})")
            ugf = "false"
        for tail in (False, True):
            v = _slice(net, rg, kind, a, b, M, r, sigma, o, Cc, n, Lt, Cr, tail)
            out.append(f"/-- {desc} [{a}, {b}], tail test {'on' if tail else 'off'} (below 1: "
                       f"{bel}) -/\nexample : NetCheck.pmxSliceOk {n} {Lt} {o} {V.lint(sigma)} "
                       f"{V.lrat(rg.pm.t)} {ugf} {PV.lb(tail)} {sysA} = {PV.lb(v)} := "
                       "by native_decide\n")
        if kind == "omega":
            v0 = _slice(net, rg, kind, a, b, M, r, sigma, o, Cc, n, Lt, Cr, False)
            out.append(f"/-- the same slice by §13.11's pmSliceOk -/\nexample : NetCheck.pmSliceOk "
                       f"{n} {Lt} {o} {V.lint(sigma)} {V.lrat(rg.pm.t)} {ugf} {sysA} = "
                       f"{PV.lb(v0)} := by native_decide\n")
    v = _freq.check_pm_leaf(net, rg, leaf, ws, mus, claim=claim).ok
    out.append(f"\nexample : NetCheck.pmxLeafOk netlist gain pm xs box0 leaf0 ws0 mus0 = {PV.lb(v)}"
               " := by native_decide\n")
    # whole certificate
    chk = lambda X, P="pm": f"NetCheck.checkPMXCert netlist ranges spec gain {P} {X} cert"
    out.append(f"\ndef cert : String := {V.lean_string(V.wrap_text(text))}\n\n"
               f"/-- Accepted (the reference accepts it). -/\n"
               f"example : {chk('xs')} = true := by native_decide\n")
    # fhi = f: the tail starts at the UGF band's end, where |T| ≥ 1
    rgf = dataclasses.replace(rg, xover=dataclasses.replace(xo, fhi=rg.ugf.f))
    okf, whyf = V.py_pm_verdict(net, rgf, text, claim)
    if okf:
        raise ValueError("fhi = f accepted by the reference")
    out.append(f"\n/-- fhi = f. Reference: {whyf} -/\n" + lx("xsF", rgf) +
               f"example : {chk('xsF')} = false := by native_decide\n")
    for nm, _, desc in tampers_x:
        out.append(f"/-- {desc} -/\nexample : {chk(nm)} = false := by native_decide\n")
    out.append(f"/-- no UGF frequency -/\nexample : {chk('xs', 'pmOnly')} = false := "
               "by native_decide\n")
    out.append(f"\nend {q}\n")
    return "".join(out)


HEADER = """/-
Generated by `gen/net/vectors.py freqpmx` (`gen/net/xover_vectors.py`) from the Python reference
(`gen/net/freq.py`; the gain cover by `gen/net/search.py`, the ω and μ lists by
`gen/net/freq_search.py` `produce_pm` with the tail rule, run in this process). Do not edit;
regenerate with
  .venv/bin/python gen/net/vectors.py freqpmx -o NetCheckTests/FreqPMX.lean
Crossover bracket and phase margin in degrees (docs/net-checker-spec.md §13.13) against
`NetCheck/FreqPMX.lean`: `pmxStructureOk` (accepted; rejected without f, with fhi below f, with
θ = 31°, without witnesses), the tail boundary `inTail`, `pmxSliceOk` on six slices of one leaf
with the tail test off and on (and §13.11's `pmSliceOk` on the ω slices), `pmxLeafOk`, and the
whole `NC5` certificate accepted by `checkPMXCert` and rejected for fhi = f, the structure
tampers and a missing f. Evaluated with `native_decide`.
-/
import NetCheck.FreqPMX
"""


def freqpmx_file(work) -> str:
    return HEADER + section(work)
