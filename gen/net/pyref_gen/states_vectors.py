"""DEPRECATED generator of the Python integer checker's vectors (gen/net/pyref_gen/__init__.py).

Conformance vectors for the Lean all-DC-states checker (`NetCheck/States.lean`) from the Python
reference `gen/net/states.py` (spec §14).

  .venv/bin/python gen/net/vectors.py states -o NetCheckTests/States.lean

Circuits: the latch (`specs/net/latch.sp`, `specs/net/latch.toml` narrowed to 20–35 °C and vdd
1.79–1.81 V so the certificate is small) and a one-state circuit (an NMOS diode fed by a resistor,
`diode_inputs`). Function names are those of `NetCheck/States.lean`
(namespace `NetCheck.States`; `NetCheck.checkSCert`, `NetCheck.parseSCert`).

Every Lean example states a value the reference computed in this process; every rejected case
is first asserted to be rejected by the reference (or, where the reference rejects it in a
loader, by that loader).
"""
import copy
import pathlib
import tempfile
from fractions import Fraction

from .. import check, netlist, ranges, states, states_search
from ..fixed import D

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
S = "NetCheck.States."


def narrow_text():
    t = (SPECS / "latch.toml").read_text()
    return t.replace("lo_c = -40\nhi_c = 125", "lo_c = 20\nhi_c = 35").replace(
        "value = [1.75, 1.85]", "value = [1.79, 1.81]")


def diode_inputs():
    """(ranges text, deck text) of a one-state circuit: an NMOS diode fed by a resistor."""
    deck = ("* diode: one NMOS diode fed by a resistor from vdd (one DC state; spec §14 vectors)\n"
            "M1  A  A  0  0  nfet_01v8 W=4 L=1\nR1  vdd A 20k\nvdd vdd 0 1.8\n.end\n")
    t = narrow_text()
    t = t.replace('triode_by_design = ["M1", "M2"]', "triode_by_design = []")
    i = t.index("windows = [")
    j = t.index("]\n\n[models]")
    t = t[:i] + "windows = [\n  { A = [0.3, 1.2] },\n" + t[j:]
    return t, deck


HAND_DECK = """* hand deck for the stage vectors: PMOS, ranged lambda0_n, constant and ranged current sources,
* a ranged rail (spec §14 vectors; not a circuit with a meaningful operating point)
M1  A  G  0   0   nfet_01v8 W=4 L=1
M2  A  B  vdd vdd pfet_01v8 W=8 L=2
R1  A  B  10k
I1  vdd B 10u
I2  G  0  10u
R2  G  0  50k
vdd vdd 0 1.8
.end
"""


def hand_ranges():
    t = narrow_text()
    t = t.replace("lambda0 = 0.08            # µm/V; lambda = lambda0 / L",
                  "lambda0 = [0.06, 0.10]")
    t = t.replace("value = [1.79, 1.81]      # V", "value = [1.75, 1.85]      # V\n\n"
                  "[sources.I2]\nvalue = [9, 11]           # µA")
    t = t.replace('triode_by_design = ["M1", "M2"]', "triode_by_design = []")
    i = t.index("# Search box")
    j = t.index("[models]")
    return t[:i] + t[j:]


def load(text, deck_path):
    rg = ranges.parse(text)
    net = netlist.load(deck_path, models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


# ------------------------------------------------------------------ Lean literals

def li(x):
    return f"({x})" if x < 0 else str(x)


def lb(x):
    return "true" if x else "false"


def liv(p):
    return f"({p[0]}, {p[1]})"


def livs(ps):
    return "[" + ", ".join(liv(p) for p in ps) + "]"


def lvec(v):
    return "[" + ", ".join(str(x) for x in v) + "]"


def lmat(M):
    return "[" + ", ".join(lvec(r) for r in M) + "]"


def lmativ(M):
    return "[" + ", ".join(livs(r) for r in M) + "]"


def ltriple(t):
    return f"({liv(t[0])}, {liv(t[1])}, {liv(t[2])})"


def lrat(q):
    q = Fraction(q)
    return f"({q.numerator} / {q.denominator} : Rat)"


def linterval(lo, hi):
    return f"(⟨{lrat(lo)}, {lrat(hi)}⟩ : NetCheck.Interval)"


def lfixed_intervals(ps):
    return "[" + ", ".join(linterval(Fraction(a, D), Fraction(b, D)) for a, b in ps) + "]"


def lsrec(rec, mos):
    from ..vectors import lleaf
    lf = check.Leaf(box=None, c0=rec["c0"], S=rec["S"], C=rec["C"], w=rec["w"],
                    regions=rec["regions"])
    return f"(⟨{lleaf(lf, mos)}, {lvec(rec['wide'])}⟩ : NetCheck.SRec)"


def lntree(xt, net):
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    if "split" in xt:
        return (f"(.split {idx[xt['split']['node']]} {li(xt['split']['at'])} "
                f"{lntree(xt['lo'], net)} {lntree(xt['hi'], net)})")
    if "excl" in xt:
        return f"(.excl {idx[xt['excl']]})"
    return f"(.inside {xt['inside']})"


def lstring(s):
    from ..vectors import lean_string, wrap_text
    return lean_string(wrap_text(s))


# ------------------------------------------------------------------ helpers

def param_leaves(rg, t, box, acc):
    if "split" in t:
        j = rg.param_names.index(t["split"]["param"])
        at = t["split"]["at"]
        b1 = list(box); b1[j] = (box[j][0], at)
        b2 = list(box); b2[j] = (at, box[j][1])
        param_leaves(rg, t["lo"], b1, acc)
        param_leaves(rg, t["hi"], b2, acc)
    else:
        acc.append((box, t["leaf"]))
    return acc


def xleaves(xt, YL, YH, net, acc, node=None):
    """(tag node dict, ylo, yhi) of every node-tree leaf."""
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    if "split" in xt:
        j, at = idx[xt["split"]["node"]], xt["split"]["at"]
        h1 = list(YH); h1[j] = at
        l2 = list(YL); l2[j] = at
        xleaves(xt["lo"], YL, h1, net, acc)
        xleaves(xt["hi"], l2, YH, net, acc)
    else:
        acc.append((xt, list(YL), list(YH)))
    return acc


def first_leaf(t):
    while "split" in t:
        t = t["lo"]
    return t["leaf"]


def minspec_agrees(net, rg, tree, B):
    """The reference checks the DC records with S_min (`states.min_spec`, Lean `States.minSpec`).
    Assert that every record of `tree` gets the same verdict as under the ranges file's spec with
    no claim (so the certificates do not depend on the switch)."""
    rg0, claim = states.min_spec(net, rg, B)
    for box, leaf in param_leaves(rg, tree, check.root_box(net, rg), []):
        for rec in leaf["states"]:
            lf = check.Leaf(box=list(box), c0=rec["c0"], S=rec["S"], C=rec["C"], w=rec["w"],
                            regions=rec["regions"])
            a = check.check_leaf(net, rg, lf).ok
            b = check.check_leaf(net, rg0, lf, claim=claim).ok
            if a != b:
                raise ValueError("a DC record's verdict differs under minSpec")


def m_matrix(C, Slo, Shi, n):
    return [[abs((2 * states.D2 if i == k else 0)
                 - sum(C[i][j] * (Slo[j][k] + Shi[j][k]) for j in range(n)))
             + sum(abs(C[i][j]) * (Shi[j][k] - Slo[j][k]) for j in range(n))
             for k in range(n)] for i in range(n)]


def contract_ok(C, Slo, Shi, w):
    n = len(w)
    M = m_matrix(C, Slo, Shi, n)
    return all(sum(M[i][k] * w[k] for k in range(n)) < 2 * states.D2 * w[i] for i in range(n))


# ------------------------------------------------------------------ sections

def circuit_header(ns, net, rg, B, W):
    from ..vectors import lean_inputs
    n, r = len(net.nodes), sum(1 for e in net.elements if e.kind == "V")
    return [f"\nnamespace NetCheckTests.States.{ns}\n\n", lean_inputs(net, rg), "\n",
            f"def box : List NetCheck.Interval := {lfixed_intervals(B)}\n\n",
            "def windows : List (List NetCheck.Interval) := ["
            + ", ".join(lfixed_intervals(w) for w in W) + "]\n\n",
            f"example : {S}structOk netlist ranges box windows = true := by native_decide\n"], n, r


def leaf_section(net, rg, n, r, pbox, leaf, W, tag, full):
    """Stage values on one parameter leaf."""
    from ..vectors import lbox
    ln = states.LeafNums(net, rg, pbox)
    mos = [e.name for e in net.mos]
    out = [f"\n/-! Parameter leaf {tag} -/\n\n",
           f"def pbox{tag} : NetCheck.Box := {lbox(pbox)}\n\n",
           f"def th{tag} : Int × Int := NetCheck.leafTheta netlist pbox{tag}\n\n",
           f"def es{tag} := {S}prep netlist pbox{tag} th{tag}\n\n",
           f"def dvs{tag} : List ({S}Dev {n} {r}) := es{tag}.filterMap fun e =>\n"
           f"  match e with\n  | .mos dv => some dv\n  | _ => none\n\n",
           f"example : th{tag} = ({ln.thL}, {ln.thH}) := by native_decide\n",
           f"example : {S}leafPre netlist pbox{tag} = true := by native_decide\n"]
    for fld in ("k", "lam", "vt", "eta", "K"):
        out.append(f"example : dvs{tag}.map (·.{fld}) = {livs([dv[fld] for dv in ln.dev])} := "
                   "by native_decide\n")
    out.append(f"example : {S}devConsts netlist pbox{tag} = ["
               + ", ".join(f"({dv['k'][0]}, {dv['k'][1]}, {dv['lam'][0]}, {dv['lam'][1]})"
                           for dv in ln.dev) + "] := by native_decide\n")
    hulls = []
    for k, rec in enumerate(leaf["states"]):
        cmin, cmax = ln.centre_hull(rec)
        hulls.append((cmin, cmax))
        w = rec["wide"]
        HL = [cmin[i] - w[i] for i in range(n)]
        HH = [cmax[i] + w[i] for i in range(n)]
        H = list(zip(HL, HH))
        R = f"rec{tag}_{k}"
        out.append(f"\n/-! Leaf {tag}, state {k} -/\n\ndef {R} := {lsrec(rec, mos)}\n\n")
        out.append(f"example : {S}centreHull pbox{tag} th{tag} {R}.d = ({lvec(cmin)}, {lvec(cmax)}) "
                   ":= by native_decide\n")
        out.append(f"example : {S}hullOf netlist pbox{tag} {R}.d = ({lvec(cmin)}, {lvec(cmax)}) "
                   ":= by native_decide\n")
        out.append(f"example : {S}regionBox {lvec(cmin)} {lvec(cmax)} {lvec(w)} = {livs(H)} := "
                   "by native_decide\n")
        norms = [ln.norm(dv, HL, HH) for dv in ln.dev]
        out.append(f"example : dvs{tag}.map ({S}norm netlist pbox{tag} {livs(H)}) = ["
                   + ", ".join("(" + ", ".join(liv(x) for x in nm) + ")" for nm in norms)
                   + "] := by native_decide\n")
        parts = [states.mvt_slopes(dv, *nm) for dv, nm in zip(ln.dev, norms)]
        for j, (dv, nm, pt) in enumerate(zip(ln.dev, norms, parts)):
            d, g, s_, b = nm
            out.append(f"example : (dvs{tag}.map fun dv => {S}mvt dv {liv(d)} {liv(g)} {liv(s_)} "
                       f"{liv(b)})[{j}]? = some (some {ltriple(pt)}) := by native_decide\n")
        for j, pt in enumerate(parts):
            out.append(f"example : {S}slopesAt netlist pbox{tag} {livs(H)} {j} = {livs(pt)} := "
                       "by native_decide\n")
        Slo, Shi = states.slope_bounds(ln, HL, HH)
        S_iv = [[(Slo[i][j], Shi[i][j]) for j in range(n)] for i in range(n)]
        out.append(f"def S{tag}_{k} : List (List (Int × Int)) := {lmativ(S_iv)}\n\n")
        out.append(f"example : {S}slopeBoundsAt netlist pbox{tag} {livs(H)} = some S{tag}_{k} := "
                   "by native_decide\n")
        out.append(f"example : {S}mAt netlist pbox{tag} {R} = some {lmat(m_matrix(rec['C'], Slo, Shi, n))} "
                   ":= by native_decide\n")
        out.append(f"example : ({S}slopeElems netlist pbox{tag} ({S}regionBox "
                   f"{lvec(cmin)} {lvec(cmax)} {lvec(w)}) es{tag}).map {S}slopeMat = some S{tag}_{k} "
                   ":= by native_decide\n")
        ok_c = contract_ok(rec["C"], Slo, Shi, w)
        out.append(f"example : {S}contractOk {n} {R}.d.C S{tag}_{k} {R}.wide = {lb(ok_c)} := "
                   "by native_decide\n")
        zeroC = [[0] * n for _ in range(n)]
        if contract_ok(zeroC, Slo, Shi, w):
            raise ValueError("C = 0 contracts")
        out.append(f"example : {S}contractOk {n} {lmat(zeroC)} S{tag}_{k} {R}.wide = false := "
                   "by native_decide\n")
        ex = all(w[i] > 0 and rec["w"][i] <= w[i] for i in range(n))
        out.append(f"example : {S}existOk {R}.wide {R}.d.w = {lb(ex)} := by native_decide\n")
        out.append(f"example : {S}existOk {lvec([max(1, v // 2) for v in rec['w']])} {R}.d.w = "
                   f"{lb(all(max(1, v // 2) >= v for v in rec['w']))} := by native_decide\n")
        wo = all(W[k][i][0] <= cmin[i] - w[i] and cmax[i] + w[i] <= W[k][i][1] for i in range(n))
        out.append(f"example : {S}windowOk {livs(W[k])} {lvec(cmin)} {lvec(cmax)} {R}.wide = "
                   f"{lb(wo)} := by native_decide\n")
        w4 = [v * 4 for v in w]
        wo4 = all(W[k][i][0] <= cmin[i] - w4[i] and cmax[i] + w4[i] <= W[k][i][1] for i in range(n))
        out.append(f"example : {S}windowOk {livs(W[k])} {lvec(cmin)} {lvec(cmax)} {lvec(w4)} = "
                   f"{lb(wo4)} := by native_decide\n")
        # regionOk: pass, region-exist, region-window, region-contract
        cases = [("", rec), ("wide below the tube", dict(rec, wide=[max(1, v // 2) for v in rec["w"]])),
                 ("wide x4", dict(rec, wide=w4)), ("C = 0", dict(rec, C=zeroC))]
        for desc, rc in cases:
            f = states.region_check(ln, rc, W[k], cmin, cmax)
            if desc and not f:
                raise ValueError(f"region case {desc} passes")
            lit = R if not desc else lsrec(rc, mos)
            out.append(f"example : {S}regionOk netlist pbox{tag} es{tag} {lit} {livs(W[k])} "
                       f"{lvec(cmin)} {lvec(cmax)} = {lb(not f)} := by native_decide"
                       + (f"  -- {desc}: {f}" if desc else "") + "\n")
            out.append(f"example : {S}regionAt netlist pbox{tag} {lit} {livs(W[k])} = {lb(not f)} "
                       ":= by native_decide\n")
        if k == 0:
            out += orient_cases(ln, rec, W[k], cmin, cmax, tag, R, n)
    if not full:
        return out, ln, hulls
    # per-device stages on node boxes: one fwd-only, one rev-only, one with both orientations
    # (for devices whose source is ground: drain node above 0 / below 0 / straddling 0)
    # node 0 sweeps the orientation of the device whose drain it is; the other nodes sit high
    # so that gates driven from them conduct
    mk = lambda lo, hi: [(int(lo * D), int(hi * D))] + [(D, 11 * D // 10)] * (n - 1)
    out.append(f"\n/-! Leaf {tag}: device stages on synthetic node boxes -/\n\n")
    for nmY, Y in (("fwd", mk(0.5, 0.6)), ("rev", mk(-0.1, -0.05)), ("both", mk(-0.05, 0.05))):
        YL = [a for a, _ in Y]
        YH = [b for _, b in Y]
        for j, dv in enumerate(ln.dev):
            d, g, s_, b = ln.norm(dv, YL, YH)
            pre = f"(dvs{tag}.map fun dv => "
            out.append(f"example : {pre}{S}etaU dv {li(s_[0])} {liv(b)})[{j}]? = some "
                       f"{liv(states.eta_u(dv, s_[0], b))} := by native_decide\n")
            out.append(f"example : {pre}{S}ovUp dv {liv(g)} {li(s_[0])} {liv(b)})[{j}]? = some "
                       f"{li(states.ov_up(dv, g, s_[0], b))} := by native_decide\n")
            out.append(f"example : {pre}{S}ovDn dv {liv(g)} {li(s_[1])} {liv(b)})[{j}]? = some "
                       f"{li(states.ov_dn(dv, g, s_[1], b))} := by native_decide\n")
            kH, lH = dv["k"][1], dv["lam"][1]
            a = states.ov_up(dv, g, s_[0], b)
            x = max(0, d[1] - s_[0])
            out.append(f"example : {S}coreUp {kH} {li(a)} {x} {lH} = {li(states.core_up(kH, a, x, lH))} "
                       ":= by native_decide\n")
            out.append(f"example : {S}coreDn {kH} {li(a)} {x} {lH} = {li(states.core_dn(kH, a, x, lH))} "
                       ":= by native_decide\n")
            out.append(f"example : {pre}{S}corner dv {liv(d)} {liv(g)} {liv(s_)} {liv(b)})[{j}]? = "
                       f"some {liv(states.corner_nmos(dv, d, g, s_, b))} := by native_decide\n")
            out.append(f"example : {pre}{S}drainCur netlist pbox{tag} {livs(Y)} dv)[{j}]? = some "
                       f"{liv(states.drain_current(ln, dv, YL, YH))} := by native_decide\n")
            out.append(f"example : {pre}{S}mvt dv {liv(d)} {liv(g)} {liv(s_)} {liv(b)})[{j}]? = some "
                       f"(some {ltriple(states.mvt_slopes(dv, d, g, s_, b))}) := by native_decide  -- {nmY}\n")
            if s_[0] <= d[1]:
                out.append(f"example : {pre}{S}mvtFwd dv {liv(d)} {liv(g)} {liv(s_)} {liv(b)})[{j}]? "
                           f"= some {ltriple(states.mvt_fwd(dv, d, g, s_, b))} := by native_decide\n")
            if d[0] <= s_[1]:
                out.append(f"example : {pre}{S}mvtRev dv {liv(d)} {liv(g)} {liv(s_)} {liv(b)})[{j}]? "
                           f"= some {ltriple(states.mvt_rev(dv, d, g, s_, b))} := by native_decide\n")
        for i in range(n):
            out.append(f"example : {S}rowIv netlist pbox{tag} es{tag} {livs(Y)} {i} = "
                       f"{liv(states.row_interval(ln, i, YL, YH))} := by native_decide\n")
    return out, ln, hulls


ORIENT_EMITTED = []


def malformed_hull(win, w):
    """(cmin, cmax) with H = [cmin − w, cmax + w] = [t + 1, t − 1] per node (t = 0 where the
    window contains 0, else its midpoint): existence and the window test pass, while a MOS from
    a node with t = 0 to ground has no orientation (sL > dH and dL > sH)."""
    t = [0 if lo < 0 < hi else (lo + hi) // 2 for lo, hi in win]
    return [t[i] + 1 + w[i] for i in range(len(w))], [t[i] - 1 - w[i] for i in range(len(w))]


def orient_cases(ln, rec, win, cmin, cmax, tag, R, n):
    """Fail closed when no orientation is possible (spec §14.8.3): `mvt = none` on a malformed
    box, `slopeElems = none`, `slopeBoundsAt = none`, and `regionOk = false` (reference
    `region-orient`) with cmin > cmax + 2w, which passes existence and the window."""
    out = [f"\n/-! Leaf {tag}: no orientation possible (fail closed) -/\n\n"]
    d, s_ = (D, -D), (D, -D)                    # sL > dH and dL > sH
    dv = ln.dev[0]
    g, b = (0, D), (0, 0)
    if states.mvt_slopes(dv, d, g, s_, b) is not None:
        raise ValueError("mvt has an orientation on the malformed box")
    out.append(f"example : (dvs{tag}.map fun dv => {S}mvt dv {liv(d)} {liv(g)} {liv(s_)} "
               f"{liv(b)})[0]? = some none := by native_decide\n")
    out.append(f"example : {S}slopesAt netlist pbox{tag} {livs([d] * n)} 0 = [] := "
               "by native_decide\n")
    Hbad = [(D, -D)] * n
    if states.slope_bounds(ln, [a for a, _ in Hbad], [b_ for _, b_ in Hbad]) is not None:
        raise ValueError("slope bounds exist on the malformed box")
    out.append(f"example : ({S}slopeElems netlist pbox{tag} {livs(Hbad)} es{tag}).isNone = true "
               ":= by native_decide\n")
    out.append(f"example : ({S}slopeBoundsAt netlist pbox{tag} {livs(Hbad)}).isNone = true := "
               "by native_decide\n")
    # cmin above cmax: the window and existence tests pass, H is malformed
    w = rec["wide"]
    cmin2, cmax2 = malformed_hull(win, w)
    f = states.region_check(ln, rec, win, cmin2, cmax2)
    if f != "region-orient":            # no node of this window straddles 0 with a MOS to ground
        return out
    ORIENT_EMITTED.append(tag)
    out.append(f"example : {S}regionOk netlist pbox{tag} es{tag} {R} {livs(win)} {lvec(cmin2)} "
               f"{lvec(cmax2)} = false := by native_decide  -- {f}\n")
    return out


def tree_leaf_section(net, n, tag, ln, hulls, leaf, Bfix):
    out = [f"\n/-! Leaf {tag}: node-tree leaves -/\n\n"]
    xl = xleaves(leaf["xtree"], [b[0] for b in Bfix], [b[1] for b in Bfix], net, [])
    ex = [x for x in xl if "excl" in x[0]]
    ins = [x for x in xl if "inside" in x[0]]
    picks = ex[:3] + ins[:2]
    for xt, YL, YH in picks:
        Y = list(zip(YL, YH))
        for j, dv in enumerate(ln.dev):
            out.append(f"example : {S}drainAt netlist pbox{tag} {livs(Y)} {j} = "
                       f"{liv(states.drain_current(ln, dv, YL, YH))} := by native_decide\n")
        for i in range(n):
            out.append(f"example : {S}rowIv netlist pbox{tag} es{tag} {livs(Y)} {i} = "
                       f"{liv(states.row_interval(ln, i, YL, YH))} := by native_decide\n")
            out.append(f"example : {S}rowAt netlist pbox{tag} {livs(Y)} {i} = "
                       f"{liv(states.row_interval(ln, i, YL, YH))} := by native_decide\n")
            out.append(f"example : {S}exclOk netlist pbox{tag} es{tag} {livs(Y)} {i} = "
                       f"{lb(states.excl_ok(ln, i, YL, YH))} := by native_decide\n")
        out.append(f"example : {S}exclOk netlist pbox{tag} es{tag} {livs(Y)} {n} = false := "
                   "by native_decide  -- i = n\n")
        for k, (cmin, cmax) in enumerate(hulls):
            w = leaf["states"][k]["wide"]
            ok = states.inside_ok(leaf["states"][k], cmin, cmax, YL, YH)
            out.append(f"example : {S}insideOk {lvec(cmin)} {lvec(cmax)} {lvec(w)} {livs(Y)} = "
                       f"{lb(ok)} := by native_decide\n")
            out.append(f"example : {S}insideAt netlist pbox{tag} rec{tag}_{k} {livs(Y)} = "
                       f"{lb(ok)} := by native_decide\n")
    return out


def devsok_cases(net, rg, n, r):
    """§14.3 item 6 (`States.devsOk es`): true on the root box, false with eta_lo < 0."""
    from ..vectors import lbox
    out = ["\n/-! devsOk (§14.3 item 6) -/\n\n"]
    root = check.root_box(net, rg)
    bad = list(root)
    j = rg.param_names.index("n.eta")
    bad[j] = (-D // 100, root[j][1])
    for nm, box in (("pboxRoot", root), ("pboxEtaNeg", bad)):
        ln = states.LeafNums(net, rg, box)
        ok = all(dv["k"][0] >= 0 and dv["lam"][0] >= 0 and dv["eta"][0] >= 0 for dv in ln.dev)
        out.append(f"def {nm} : NetCheck.Box := {lbox(box)}\n\n"
                   f"example : {S}devsOk ({S}prepOf netlist {nm}) = {lb(ok)} := by native_decide\n\n")
    return out


def hand_section(d):
    """Stage functions on a hand deck with a PMOS, a ranged λ0_n (`.ext`), a constant and a ranged
    current source and a ranged rail, on a node box where the PMOS has both orientations."""
    from ..vectors import lbox, lean_inputs
    p = d / "hand.sp"
    p.write_text(HAND_DECK)
    net, rg = load(hand_ranges(), p)
    n, r = len(net.nodes), sum(1 for e in net.elements if e.kind == "V")
    box = check.root_box(net, rg)
    ln = states.LeafNums(net, rg, box)
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    yv = {"A": (17 * D // 10, 19 * D // 10), "B": (8 * D // 10, D), "G": (6 * D // 10, 8 * D // 10)}
    Y = [yv[nd] for nd in net.nodes]
    YL = [a for a, _ in Y]
    YH = [b for _, b in Y]
    out = ["\nnamespace NetCheckTests.States.Hand\n\n", lean_inputs(net, rg), "\n",
           f"def pbox : NetCheck.Box := {lbox(box)}\n\n",
           "def th : Int × Int := NetCheck.leafTheta netlist pbox\n\n",
           f"def es := {S}prep netlist pbox th\n\n",
           f"def dvs : List ({S}Dev {n} {r}) := es.filterMap fun e =>\n"
           "  match e with\n  | .mos dv => some dv\n  | _ => none\n\n",
           f"def Y : List (Int × Int) := {livs(Y)}\n\n",
           f"example : th = ({ln.thL}, {ln.thH}) := by native_decide\n"]
    for fld in ("k", "lam", "vt", "eta", "K"):
        out.append(f"example : dvs.map (·.{fld}) = {livs([dv[fld] for dv in ln.dev])} := "
                   "by native_decide\n")
    both = 0
    for j, dv in enumerate(ln.dev):
        d_, g, s_, b = ln.norm(dv, YL, YH)
        out.append(f"example : (dvs.map ({S}norm netlist pbox Y))[{j}]? = some ({liv(d_)}, {liv(g)}, "
                   f"{liv(s_)}, {liv(b)}) := by native_decide\n")
        out.append(f"example : (dvs.map ({S}drainCur netlist pbox Y))[{j}]? = some "
                   f"{liv(states.drain_current(ln, dv, YL, YH))} := by native_decide\n")
        out.append(f"example : {S}drainAt netlist pbox Y {j} = "
                   f"{liv(states.drain_current(ln, dv, YL, YH))} := by native_decide\n")
        out.append(f"example : {S}slopesAt netlist pbox Y {j} = "
                   f"{livs(states.mvt_slopes(dv, d_, g, s_, b))} := by native_decide\n")
        fw, rv = s_[0] <= d_[1], d_[0] <= s_[1]
        both += fw and rv
        out.append(f"example : (dvs.map fun dv => {S}mvt dv {liv(d_)} {liv(g)} {liv(s_)} {liv(b)})"
                   f"[{j}]? = some (some {ltriple(states.mvt_slopes(dv, d_, g, s_, b))}) := by native_decide"
                   f"  -- {dv['e'].name} ({dv['e'].pol}): forward {fw}, reverse {rv}\n")
    if not both:
        raise ValueError("hand deck: no device with both orientations on Y")
    for i in range(n):
        out.append(f"example : {S}rowIv netlist pbox es Y {i} = "
                   f"{liv(states.row_interval(ln, i, YL, YH))} := by native_decide  -- row "
                   f"{net.nodes[i]}\n")
        out.append(f"example : {S}rowAt netlist pbox Y {i} = "
                   f"{liv(states.row_interval(ln, i, YL, YH))} := by native_decide\n")
    Slo, Shi = states.slope_bounds(ln, YL, YH)
    S_iv = [[(Slo[i][j], Shi[i][j]) for j in range(n)] for i in range(n)]
    out.append(f"example : ({S}slopeElems netlist pbox Y es).map {S}slopeMat = some {lmativ(S_iv)} "
               ":= by native_decide\n")
    out.append(f"example : {S}slopeBoundsAt netlist pbox Y = some {lmativ(S_iv)} := "
               "by native_decide\n")
    out.append("\nend NetCheckTests.States.Hand\n")
    return out


def struct_cases(net, rg, text, deck):
    """§14.3 failures for structOk (box/windows as rationals)."""
    from ..vectors import lean_ranges
    out = ["\n/-! Structure (§14.3) -/\n\n"]
    B, W = states.statement(net, rg)
    q = lambda v: Fraction(v, D)
    Bq = [(q(a), q(b)) for a, b in B]
    Wq = [[(q(a), q(b)) for a, b in w] for w in W]
    lq = lambda ps: "[" + ", ".join(linterval(a, b) for a, b in ps) + "]"
    lw = lambda ws: "[" + ", ".join(lq(w) for w in ws) + "]"

    def case(desc, Bx, Wx, Rname="ranges", why=""):
        out.append(f"example : {S}structOk netlist {Rname} {lq(Bx)} {lw(Wx)} = false := "
                   f"by native_decide  -- {desc}{(': ' + why) if why else ''}\n")

    def py_rejects(new_text):
        try:
            net2, rg2 = load(new_text, deck)
            states.statement(net2, rg2)
            return ""
        except (ranges.RangesError, states.StatesError) as ex:
            return str(ex)

    def py_rejects_values(Bx, Wx, net2=net, rg2=rg):
        try:
            states.statement(net2, rg2, Bx, Wx)
            return ""
        except states.StatesError as ex:
            return str(ex)

    # box empty (the loader reads the pairs; states.statement rejects)
    t = text.replace("box = [-0.1, 1.95]", "box = { X = [0.5, 0.4], Y = [-0.1, 1.95] }")
    why = py_rejects(t)
    assert why
    case("box empty", [(Fraction(1, 2), Fraction(2, 5))] + Bq[1:], Wq, why=why)
    t = text.replace("box = [-0.1, 1.95]", "box = [-0.1, 1.9]")
    why = py_rejects(t)
    assert why
    case("window outside the box", [(Fraction(-1, 10), Fraction(19, 10))] * len(Bq), Wq, why=why)
    t = text.replace("{ X = [0.46, 0.99], Y = [0.46, 0.99] }", "{ X = [0.30, 1.2], Y = [0.30, 1.2] }")
    why = py_rejects(t)
    assert why
    W2 = Wq[:2] + [[(Fraction(3, 10), Fraction(6, 5))] * len(Bq)]
    case("windows not apart", Bq, W2, why=why)
    t = text.replace("box = [-0.1, 1.95]", "box = [-0.1, 1.9500000000001]")
    why = py_rejects(t)
    assert why
    case("an end not exact at D", [(Fraction(-1, 10), Fraction(39000000000002, 20000000000000))]
         * len(Bq), Wq, why=why)
    why = py_rejects_values(Bq[:1], Wq)
    assert why
    case("box of the wrong length", Bq[:1], Wq, why=why)
    W3 = [Wq[0][:1]] + Wq[1:]
    why = py_rejects_values(Bq, W3)
    assert why
    case("window of the wrong length", Bq, W3, why=why)
    t = text.replace("eta = [0.15, 0.25]\nkappa", "eta = [-0.01, 0.25]\nkappa", 1)
    why = py_rejects(t)
    assert why
    _, rg2 = load(t, deck)
    out.append(lean_ranges("rangesEtaNeg", rg2) + "\n")
    case("eta_lo < 0", Bq, Wq, Rname="rangesEtaNeg", why=why)
    out += input_cases(net, rg, Bq, Wq, case, py_rejects_values)
    return out


def input_cases(net, rg, Bq, Wq, case, py_rejects_values):
    """§14.3 items 1-6 on netlist/ranges values the loaders would reject (built directly, so
    that the reference's own check is what rejects them)."""
    import dataclasses
    from ..vectors import lean_netlist_as, lean_ranges
    out = []

    def add(desc, net2, rg2, Nname=None, Rname=None):
        why = py_rejects_values(Bq, Wq, net2, rg2)
        assert why, desc
        if Nname:
            out.append(lean_netlist_as(Nname, net2, rg2))
        if Rname:
            out.append(lean_ranges(Rname, rg2) + "\n")
        out.append(f"example : {S}structOk {Nname or 'netlist'} {Rname or 'ranges'} "
                   f"{'box'} {'windows'} = false := by native_decide  -- {desc}: {why}\n")

    def with_elem(name, **kw):
        els = [dataclasses.replace(e, **kw) if e.name == name else e for e in net.elements]
        return dataclasses.replace(net, elements=els)

    def with_proc(pol, key, val):
        pr = dict(rg.process)
        pr[pol] = dict(pr[pol], **{key: val})
        return dataclasses.replace(rg, process=pr)

    # 1. rangesOk: a source range with lo > hi
    s0 = next(iter(rg.sources))
    lo, hi = rg.sources[s0]
    src = dict(rg.sources, **{s0: (hi, lo)}) if lo != hi else None
    if src is not None:
        add(f"range of {s0} reversed", net, dataclasses.replace(rg, sources=src),
            Rname="rangesSwapped")
    # 2. mosOk
    m0 = net.mos[0]
    add(f"{m0.name}: l = 0", with_elem(m0.name, l=(0, 1)), rg, Nname="netlistL0")
    add(f"{m0.name}: W/L = 0", with_elem(m0.name, wl=(0, 1)), rg, Nname="netlistWL0")
    add(f"{m0.name}: bulk on a free node",
        with_elem(m0.name, terminals=m0.terminals[:3] + (net.nodes[0],)), rg, Nname="netlistBulkFree")
    # 3. t0Ok: T0 not exact at D
    t0 = Fraction(*rg.t0) + Fraction(1, 10**13)
    add("T0 not exact at D", net, dataclasses.replace(rg, t0=(t0.numerator, t0.denominator)),
        Nname="netlistT0")
    # 4. rails: Lean `rails.length = r` (a rail table one short); the reference's form of item 4
    # (a V source that is not a rail) is checked on a netlist with a V source to a free node
    v0 = next(e for e in net.elements if e.kind == "V")
    net4 = with_elem(v0.name, terminals=(v0.terminals[0], net.nodes[0]))
    why = py_rejects_values(Bq, Wq, net4, rg)
    assert why
    lit = lean_netlist_as("netlistRails", net, rg)
    i0 = lit.index("  rails := [")
    i1 = lit.index("\n", i0)
    out.append(lit[:i0] + "  rails := []" + lit[i1:])
    out.append(f"example : {S}structOk netlistRails ranges box windows = false := by native_decide"
               f"  -- rail table shorter than r; reference, on a V source to a free node: {why}\n")
    # 5. a resistor with g = 0
    r0 = next((e for e in net.elements if e.kind == "R"), None)
    if r0 is not None:
        add(f"{r0.name}: g = 0", with_elem(r0.name, value=(0, 1)), rg, Nname="netlistG0")
    # 6. mucox_lo < 0 (ranges), lambda0 < 0 (netlist tech)
    mu = rg.process["n"]["mucox"]
    add("mucox_lo < 0", net, with_proc("n", "mucox", ((-mu[1][0], mu[1][1]), mu[1])),
        Rname="rangesMuNeg")
    if rg.process["n"]["lambda0"] is not None:
        add("lambda0 < 0", net, with_proc("n", "lambda0", (-1, 100)), Nname="netlistLamNeg")
    return out


def cert_section(net, rg, tree, res, deck, text):
    B, W = states.statement(net, rg)
    nx = len(rg.sources)
    out = [f"\n/-! Whole certificate ({res.leaves} parameter leaves, {res.xnodes} node-tree "
           f"nodes) -/\n\ndef cert : String := {lstring(states.to_text(tree, net, rg))}\n\n",
           "example : (NetCheck.parseSCert cert).isSome = true := by native_decide\n",
           "example : NetCheck.checkSCert netlist ranges box windows cert = true := "
           "by native_decide\n"]

    def tamper(nm, desc, f, K=None):
        t = copy.deepcopy(tree)
        f(t)
        if K is None:
            r = states.check_states(net, rg, t)
            if r.ok:
                raise ValueError(f"tamper {nm} accepted by the reference")
            why = f"{r.failed}: {r.reason}"
        else:
            why = "records one short (the reference reads K from the windows)"
        out.append(f"\n/-- {desc}. Reference: {why} -/\n"
                   f"def {nm} : String := {lstring(states.to_text(t, net, rg, K))}\n\n"
                   f"example : NetCheck.checkSCert netlist ranges box windows {nm} = false := "
                   "by native_decide\n")

    def wide_entry(t):
        r0 = first_leaf(t)["states"][0]
        r0["wide"] = [r0["wide"][0] * 4] + r0["wide"][1:]

    def c_entry(t):
        r0 = first_leaf(t)["states"][0]
        r0["C"] = [[0] + r0["C"][0][1:]] + r0["C"][1:]

    def e_node(t):
        lf = first_leaf(t)
        ln = None
        for xt, YL, YH in xleaves(lf["xtree"], [b[0] for b in B], [b[1] for b in B], net, []):
            if "excl" in xt:
                for other in net.nodes:
                    if other != xt["excl"]:
                        if ln is None:
                            ln = states.LeafNums(net, rg, param_leaves(rg, tree, check.root_box(net, rg), [])[0][0])
                        if not states.excl_ok(ln, net.nodes.index(other), YL, YH):
                            xt["excl"] = other
                            return
        raise ValueError("no excl leaf whose other row fails")

    def i_range(t):
        lf = first_leaf(t)
        node = lf["xtree"]
        while "split" in node:
            node = node["hi"]
        node.clear()
        node["inside"] = len(W)

    def x_cut(t):
        lf = first_leaf(t)
        x = lf["xtree"]
        assert "split" in x
        j = net.nodes.index(x["split"]["node"])
        x["split"]["at"] = B[j][1] + 1

    def p_cut(t):
        assert "split" in t
        j = rg.param_names.index(t["split"]["param"])
        t["split"]["at"] = check.root_box(net, rg)[j][0]

    def k_short(t):
        def go(n_):
            if "split" in n_:
                go(n_["lo"]); go(n_["hi"])
            else:
                n_["leaf"]["states"].pop()
        go(t)

    tamper("tWide", "leaf 0, state 0: one wide entry times 4", wide_entry)
    tamper("tC", "leaf 0, state 0: C entry (0, 0) set to 0", c_entry)
    tamper("tExclNode", "leaf 0: an E leaf's node changed to a node whose row does not exclude", e_node)
    tamper("tInsideK", f"leaf 0: the last node-tree leaf is I {len(W)} (no such state)", i_range)
    tamper("tXCut", "leaf 0: the node-tree root cut moved above the box", x_cut)
    tamper("tPCut", "root parameter cut moved to the lower end of the box (not strictly inside)", p_cut)
    tamper("tKShort", "every leaf one record short, header K = windows − 1", k_short, K=len(W) - 1)
    # node-tree split on node index n (no such free node): text edited after writing
    t = copy.deepcopy(tree)
    x = first_leaf(t)["xtree"]
    assert "split" in x
    sentinel = 987654321987654321
    orig = dict(x["split"])
    x["split"]["at"] = sentinel
    tx = states.to_text(t, net, rg)
    old_tok = f"S {net.nodes.index(orig['node'])} {sentinel} "
    assert tx.count(old_tok) == 1
    tx = tx.replace(old_tok, f"S {len(net.nodes)} {orig['at']} ")
    x["split"] = {"node": "<node n>", "at": orig["at"]}
    r = states.check_states(net, rg, t)
    assert not r.ok
    out.append(f"\n/-- leaf 0: the node-tree root split names node index n = {len(net.nodes)}. "
               f"Reference (unknown node name): {r.failed}: {r.reason} -/\n"
               f"def tXNodeN : String := {lstring(tx)}\n\n"
               "example : NetCheck.checkSCert netlist ranges box windows tXNodeN = false := "
               "by native_decide\n")
    # parser
    text = states.to_text(tree, net, rg)
    bad = {"pMagic": text.replace("NS1", "NS2", 1), "pTrailing": text.rstrip() + " 0\n",
           "pTruncated": text[: len(text) // 2]}
    toks = text.split()
    n, m, nmos, K = (int(x) for x in toks[1:5])
    hdr = f"NS1 {n} {m} {nmos} 0 P "
    bad["pDeep"] = hdr + "S 0 0 " * 201 + "E 0 " * 202
    good_deep = hdr + "S 0 0 " * 200 + "E 0 " * 201
    for nm, s in bad.items():
        if states.parse_text(s) is not None:
            raise ValueError(f"parser case {nm} accepted by the reference decoder")
    if states.parse_text(good_deep) is None:
        raise ValueError("200 node-tree splits rejected by the reference decoder")
    out.append("\n/-! Parser (`NS1`) -/\n\n")
    for nm, s in bad.items():
        out.append(f"def {nm} : String := {lstring(s)}\n\n"
                   f"example : (NetCheck.parseSCert {nm}).isSome = false := by native_decide\n\n")
    out.append(f"def pDeep200 : String := {lstring(good_deep)}\n\n"
               "example : (NetCheck.parseSCert pDeep200).isSome = true := by native_decide\n")
    return out


HEADER = """/-
Generated by `gen/net/vectors.py states` from the Python reference (`gen/net/states.py`;
certificates by `gen/net/states_search.py`, run in this process). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py states -o NetCheckTests/States.lean
All DC states (docs/net-checker-spec.md §14) against `NetCheck/States.lean`: per-leaf
numbers, centre hulls, slope intervals (`mvt`, §14.8.3), slope matrices, contraction, existence,
window and region verdicts, corner currents and rows, inside tags, structure (§14.3) cases, whole
`NS1` certificates of the latch (3 states) and a one-state diode circuit with tampered variants,
parser cases, `devsOk`, and the stage functions on a hand deck (PMOS, ranged λ0, constant and
ranged current sources, ranged rail, both orientations). Evaluated with `native_decide`.
-/
import NetCheck.States
"""


def states_file(work=None) -> str:
    ORIENT_EMITTED.clear()
    out = [HEADER]
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        # latch
        lt = narrow_text()
        net, rg = load(lt, SPECS / "latch.sp")
        tree, _ = states_search.produce(net, rg, time_cap=120)
        res = states.check_states(net, rg, tree)
        if not res.ok:
            raise ValueError(f"reference rejects its own latch certificate: {res.reason}")
        B, W = states.statement(net, rg)
        minspec_agrees(net, rg, tree, B)
        hdr, n, r = circuit_header("Latch", net, rg, B, W)
        out += hdr
        pls = param_leaves(rg, tree, check.root_box(net, rg), [])
        for t_, (pbox, leaf) in enumerate(pls[:2]):
            sec, ln, hulls = leaf_section(net, rg, n, r, pbox, leaf, W, str(t_), full=(t_ == 0))
            out += sec
            out += tree_leaf_section(net, n, str(t_), ln, hulls, leaf, B)
            if t_ == 0:
                recs = "[" + ", ".join(f"rec0_{k}" for k in range(len(leaf["states"]))) + "]"
                out.append(f"\ndef x0 : NetCheck.NTree := {lntree(leaf['xtree'], net)}\n\n"
                           f"example : {S}checkSLeaf netlist ({S}minSpec netlist box) (windows.map fun w => "
                           f"w.map {S}ivFix) (box.map {S}ivFix) pbox0 {recs} x0 = true := "
                           "by native_decide\n")
                from ..vectors import lbox
                jT = rg.param_names.index("T")
                pz = list(pbox)
                pz[jT] = (0, pbox[jT][1])
                f = states.check_param_leaf(net, rg, pz, leaf, B, W, "leaf 0", states.StatesResult(False))
                assert f and f[0] == "structure", f
                out.append(f"\n/-- T_lo = 0 on the leaf (§14.3 item 11). Reference: {f[0]}: {f[1]} -/\n"
                           f"example : {S}checkSLeaf netlist ({S}minSpec netlist box) (windows.map "
                           f"fun w => w.map {S}ivFix) (box.map {S}ivFix) {lbox(pz)} {recs} x0 = false "
                           ":= by native_decide\n")
        if not ORIENT_EMITTED:
            raise ValueError("no regionOk vector for region-orient")
        out += devsok_cases(net, rg, n, r)
        out += struct_cases(net, rg, lt, SPECS / "latch.sp")
        out += cert_section(net, rg, tree, res, SPECS / "latch.sp", lt)
        out.append("\nend NetCheckTests.States.Latch\n")
        # diode (one state)
        dt, deck = diode_inputs()
        p = d / "diode.sp"
        p.write_text(deck)
        net, rg = load(dt, p)
        tree, _ = states_search.produce(net, rg, time_cap=60)
        res = states.check_states(net, rg, tree)
        if not res.ok:
            raise ValueError(f"reference rejects its own diode certificate: {res.reason}")
        B, W = states.statement(net, rg)
        minspec_agrees(net, rg, tree, B)
        hdr, n, r = circuit_header("Diode", net, rg, B, W)
        out += hdr
        pbox, leaf = param_leaves(rg, tree, check.root_box(net, rg), [])[0]
        sec, ln, hulls = leaf_section(net, rg, n, r, pbox, leaf, W, "0", full=False)
        out += sec
        out += tree_leaf_section(net, n, "0", ln, hulls, leaf, B)
        out.append(f"\ndef cert : String := {lstring(states.to_text(tree, net, rg))}\n\n"
                   "example : NetCheck.checkSCert netlist ranges box windows cert = true := "
                   "by native_decide\n")
        out.append("\nend NetCheckTests.States.Diode\n")
        out += hand_section(d)
    return "".join(out)
