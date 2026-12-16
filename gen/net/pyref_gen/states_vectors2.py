"""DEPRECATED generator of the Python integer checker's vectors (gen/net/pyref_gen/__init__.py).

Conformance vectors for states v2 (spec §14.14) from `gen/net/states_v2.py`.

  .venv/bin/python gen/net/vectors.py states2 -o NetCheckTests/States2.lean

Lean names are those in NAMES (the v2 chain in `NetCheck/States.lean`;
change them only there). Shared v1 stages (rowIv, the mvt slopes, slopeBoundsAt, mMat, contractOk, the node
tree) keep their v1 names and v1 vectors; v2 vectors restate them on v2 records where a v2 stage
reads them.

Circuits: the resistor latch and the CMOS latch (ranges narrowed to 20–35 °C and vdd 1.79–1.81 V)
and the one-state diode, with whole certificates and one tamper per failure name; the hand deck
(PMOS, ranged λ0, constant and ranged current sources, ranged rail) for the residual bound and
the self-map test. Every example states a value the reference computed in this process; every
rejection is first asserted by the reference.
"""
import copy
import pathlib
import tempfile

from .. import check, states, states_v2
from ..fixed import D
from .states_vectors import (HAND_DECK, SPECS, diode_inputs, hand_ranges, lb, lfixed_intervals,
                             livs, lmat, lmativ, load, lntree, lstring, lvec)

S1 = "NetCheck.States."
NAMES = dict(                               # the v2 chain of NetCheck/States.lean
    ns="NetCheck.States.",
    rec="NetCheck.SRec2",                   # ⟨c0, C, wide⟩
    residualAt="residualAt",                # N pbox rc : Option (List Int)  (R, scale D²)
    mAt="mAt2",                             # N pbox rc : Option (List (List Int))
    selfmapOk="selfmapOk",                  # n C S R w : Bool  (S = slope matrix on H)
    stateAt="stateAt2",                     # N pbox rc win : Bool
    checkSLeaf="checkSLeaf2",               # N Wfix Bfix pbox recs x : Bool
    checkStates="NetCheck.checkStates2",
    parse="NetCheck.parseSCert2",
    checkCert="NetCheck.checkSCert2",
)


def N(k):
    return NAMES["ns"] + NAMES[k]


def lrec(rec):
    return f"(⟨{lvec(rec['c0'])}, {lmat(rec['C'])}, {lvec(rec['wide'])}⟩ : {NAMES['rec']})"


def narrow(name):
    t = (SPECS / f"{name}.toml").read_text()
    return t.replace("lo_c = -40\nhi_c = 125", "lo_c = 20\nhi_c = 35").replace(
        "value = [1.75, 1.85]", "value = [1.79, 1.81]")


def first_leaf_box(net, rg, tree):
    box = check.root_box(net, rg)
    t = tree
    while "split" in t:
        j = rg.param_names.index(t["split"]["param"])
        box[j] = (box[j][0], t["split"]["at"])
        t = t["lo"]
    return box, t["leaf"]


def header(ns, net, rg, B, W):
    from ..vectors import lean_inputs
    return [f"\nnamespace NetCheckTests.States2.{ns}\n\n", lean_inputs(net, rg), "\n",
            f"def box : List NetCheck.Interval := {lfixed_intervals(B)}\n\n",
            "def windows : List (List NetCheck.Interval) := ["
            + ", ".join(lfixed_intervals(w) for w in W) + "]\n\n"]


def leaf_section(net, rg, box, leaf, W):
    from ..vectors import lbox
    n = len(net.nodes)
    ln = states.LeafNums(net, rg, box)
    out = ["/-! First parameter leaf -/\n\n", f"def pbox : NetCheck.Box := {lbox(box)}\n\n"]
    for k, (rec, win) in enumerate(zip(leaf["states"], W)):
        R = f"rec{k}"
        c0, w, C = rec["c0"], rec["wide"], rec["C"]
        out.append(f"def {R} := {lrec(rec)}\n\n")
        F = [states.row_interval(ln, j, c0, c0) for j in range(n)]
        thin = livs([(v, v) for v in c0])
        for j in range(n):
            out.append(f"example : {S1}rowAt netlist pbox {thin} {j} = ({F[j][0]}, {F[j][1]}) := "
                       "by native_decide\n")
        Rb = states_v2.residual_bound(ln, C, c0)
        out.append(f"example : {N('residualAt')} netlist pbox {R} = some {lvec(Rb)} := "
                   "by native_decide\n")
        small = [max(1, v // 1000) for v in w]
        for wv, label in ((w, "wide"), (small, "wide / 1000")):
            H = [(c0[i] - wv[i], c0[i] + wv[i]) for i in range(n)]
            Slo, Shi = states.slope_bounds(ln, [a for a, _ in H], [b for _, b in H])
            Sm = lmativ([[(Slo[i][j], Shi[i][j]) for j in range(n)] for i in range(n)])
            out.append(f"example : {S1}slopeBoundsAt netlist pbox {livs(H)} = some {Sm} := "
                       f"by native_decide  -- {label}\n")
            M = states_v2.m_matrix(C, Slo, Shi, n)
            if wv is w:
                out.append(f"example : {N('mAt')} netlist pbox {R} = some {lmat(M)} := "
                           "by native_decide\n")
            ok_s = all(2 * D * Rb[i] + sum(M[i][kk] * wv[kk] for kk in range(n))
                       <= 2 * D * D * wv[i] for i in range(n))
            assert ok_s == (wv is w)
            out.append(f"example : {N('selfmapOk')} {n} {lmat(C)} {Sm} {lvec(Rb)} {lvec(wv)} = "
                       f"{lb(ok_s)} := by native_decide  -- {label}\n")
        f = states_v2.state_check(ln, rec, win)
        assert f == ""
        out.append(f"example : {N('stateAt')} netlist pbox {R} {livs(win)} = true := "
                   "by native_decide\n")
        cases = [("region-exist", dict(rec, wide=[0] * n)),
                 ("region-window", dict(rec, wide=[10**13] * n)),
                 ("region-contract", dict(rec, C=[[0] * n for _ in range(n)])),
                 ("region-selfmap", dict(rec, wide=small))]
        for name, rc in cases:
            got = states_v2.state_check(ln, rc, win)
            assert got == name, (name, got)
            out.append(f"example : {N('stateAt')} netlist pbox {lrec(rc)} {livs(win)} = false "
                       f":= by native_decide  -- {name}\n")
    recs = "[" + ", ".join(f"rec{k}" for k in range(len(W))) + "]"
    out.append(f"\ndef x0 : NetCheck.NTree := {lntree(leaf['xtree'], net)}\n\n"
               f"example : {N('checkSLeaf')} netlist (windows.map fun w => w.map {S1}ivFix) "
               f"(box.map {S1}ivFix) pbox {recs} x0 = true := by native_decide\n")
    return out


def cert_section(net, rg, tree, W):
    text = states_v2.to_text(tree, net, rg)
    out = ["\n/-! Whole certificate -/\n\n", f"def cert : String := {lstring(text)}\n\n",
           f"example : ({NAMES['parse']} cert).isSome = true := by native_decide\n",
           f"example : {NAMES['checkCert']} netlist ranges box windows cert = true := "
           "by native_decide\n"]

    def first(t):
        while "split" in t:
            t = t["lo"]
        return t["leaf"]

    n = len(net.nodes)
    tampers = [
        ("tCount", "structure", lambda t: first(t)["states"].pop()),
        ("tExist", "region-exist", lambda t: first(t)["states"][0].update(wide=[0] * n)),
        ("tWindow", "region-window", lambda t: first(t)["states"][0].update(wide=[10**13] * n)),
        ("tC", "region-contract", lambda t: first(t)["states"][0].update(
            C=[[0] * n for _ in range(n)])),
        ("tSelfmap", "region-selfmap", lambda t: first(t)["states"][-1].update(
            wide=[max(1, v // 1000) for v in first(t)["states"][-1]["wide"]])),
        ("tExcl", "excl", lambda t: first(t).update(xtree={"excl": net.nodes[0]})),
        ("tInside", "inside", lambda t: first(t).update(xtree={"inside": len(W)})),
        ("tXCut", "xsplit", lambda t: first(t).update(xtree={
            "split": {"node": net.nodes[0], "at": 10**14}, "lo": {"excl": net.nodes[0]},
            "hi": {"excl": net.nodes[0]}})),
    ]
    if "split" in tree:
        tampers.append(("tPCut", "split", lambda t: t["split"].update(
            at=check.root_box(net, rg)[rg.param_names.index(t["split"]["param"])][0])))
    for nm, want, f in tampers:
        t = copy.deepcopy(tree)
        f(t)
        r = states_v2.check_states(net, rg, t)
        assert not r.ok and r.failed == want, (nm, r.failed, r.reason)
        K = len(W) - 1 if nm == "tCount" else None
        if nm == "tCount":
            def pop_all(t_):
                if "split" in t_:
                    pop_all(t_["lo"]); pop_all(t_["hi"])
                elif len(t_["leaf"]["states"]) == len(W):
                    t_["leaf"]["states"].pop()
            pop_all(t)
        out.append(f"\n/-- {want}. Reference: {r.failed}: {r.reason} -/\n"
                   f"def {nm} : String := {lstring(states_v2.to_text(t, net, rg, K))}\n\n"
                   f"example : {NAMES['checkCert']} netlist ranges box windows {nm} = false := "
                   "by native_decide\n")
    bad = {"pMagic": "NS1" + text[3:], "pTrailing": text.rstrip() + " 0\n",
           "pTruncated": text[: len(text) // 2]}
    toks = text.split()
    hdr = f"NS2 {toks[1]} {toks[2]} 0 P "
    bad["pDeep"] = hdr + "S 0 0 " * 201 + "E 0 " * 202
    for nm, s in bad.items():
        assert states_v2.from_text(s, net, rg) is None, nm
        out.append(f"def {nm} : String := {lstring(s)}\n\n"
                   f"example : ({NAMES['parse']} {nm}).isSome = false := by native_decide\n")
    good = hdr + "S 0 0 " * 200 + "E 0 " * 201
    assert states_v2.from_text(good, net, rg) is not None
    out.append(f"def pDeep200 : String := {lstring(good)}\n\n"
               f"example : ({NAMES['parse']} pDeep200).isSome = true := by native_decide\n")
    return out


def hand_section(d):
    """residualAt and the row intervals at a thin box on the hand deck (PMOS, ranged λ0,
    current sources, ranged rail); the centre is a chosen point (no solution needed), C the
    inverse float Jacobian there."""
    import numpy as np
    from ..vectors import lbox, lean_inputs
    from .. import numeric, states_num
    p = d / "hand.sp"
    p.write_text(HAND_DECK)
    net, rg = load(hand_ranges(), p)
    n = len(net.nodes)
    box = check.root_box(net, rg)
    ln = states.LeafNums(net, rg, box)
    model = numeric.Model(net, rg)
    p0 = np.array([(lo + hi) // 2 for lo, hi in box], float) / D
    # a stage vector needs no solution: the centre of v1's hand node box (PMOS with both
    # orientations nearby) and C from the float Jacobian there
    yv = {"A": 1.8, "B": 0.9, "G": 0.7}
    x = np.array([yv[nd] for nd in net.nodes])
    Ji = np.linalg.inv(states_num._jac(model, x, p0))
    c0 = [int(round(v * D)) for v in x]
    C = [[int(round(Ji[i, j] * D)) for j in range(n)] for i in range(n)]
    Rb = states_v2.residual_bound(ln, C, c0)
    out = ["\nnamespace NetCheckTests.States2.Hand\n\n", lean_inputs(net, rg), "\n",
           f"def pbox : NetCheck.Box := {lbox(box)}\n\n",
           f"def recH := {lrec(dict(c0=c0, C=C, wide=[D // 10] * n))}\n\n",
           f"example : {N('residualAt')} netlist pbox recH = some {lvec(Rb)} := "
           "by native_decide\n"]
    for j in range(n):
        F = states.row_interval(ln, j, c0, c0)
        out.append(f"example : {S1}rowAt netlist pbox {livs([(v, v) for v in c0])} {j} = "
                   f"({F[0]}, {F[1]}) := by native_decide\n")
    out.append("\nend NetCheckTests.States2.Hand\n")
    return out


HEADER = """/-
Generated by `gen/net/vectors.py states2` from the Python reference (`gen/net/states_v2.py`,
certificates produced in this process). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py states2 -o NetCheckTests/States2.lean
States v2 (docs/net-checker-spec.md §14.14): residual bound, self-map test, state test
(pass and each failure), leaf check, whole `NS2` certificates of the resistor latch, the CMOS
latch and a one-state diode with one tamper per failure name, parser cases, and the residual
bound on a hand deck. Lean names: `gen/net/states_vectors2.py` NAMES. Evaluated with
`native_decide`.
-/
import NetCheck.States
"""


def states2_file():
    out = [HEADER]
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        circuits = [("Latch", narrow("latch"), SPECS / "latch.sp"),
                    ("CmosLatch", narrow("cmos_latch"), SPECS / "cmos_latch.sp")]
        dt, deck = diode_inputs()
        (d / "diode.sp").write_text(deck)
        circuits.append(("Diode", dt, d / "diode.sp"))
        for ns, text, sp in circuits:
            net, rg = load(text, sp)
            tree, _ = states_v2.produce(net, rg, time_cap=120)
            r = states_v2.check_states(net, rg, tree)
            assert r.ok, (ns, r.failed, r.reason)
            B, W = states.statement(net, rg)
            out += header(ns, net, rg, B, W)
            box, leaf = first_leaf_box(net, rg, tree)
            out += leaf_section(net, rg, box, leaf, W)
            out += cert_section(net, rg, tree, W)
            out.append(f"\nend NetCheckTests.States2.{ns}\n")
        out += hand_section(d)
    return "".join(out)
