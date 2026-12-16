"""All DC states, v3 (spec §14.15): producer and NS3 text; its integer check is part of the
DEPRECATED Python integer checker (decides nothing; the Lean checker executable is the gate).

Per parameter leaf and state k: the §6 DC leaf L_k (§6.2–§6.6: guards, B, ρ, contraction,
self-map; no spec or claim stage) is the state's uniqueness region (the whole tube), and its
tube around the centre hull must lie in window k. Other solutions in the search box are excluded
by two kinds of node trees:
- a tracked tree T_k per state, in y = x − c_k(p), root ±(w + cmax − cmin): leaves `I` (inside
  the tube), `E j` (§14.7 row on the absolute superset), `F j tg` / `K i tg` (form exclusion
  on c0 + mid + S·ε ± rB, tags tg, guards on the box);
- one absolute tree A over B: leaves `D k` (delegated to T_k: box inside cmin − w … cmax + w),
  `E j`, `F j tg` / `K k i tg` (form exclusion with S = 0).
Form exclusion (§14.15.3) runs the tube-pass arithmetic (affine, δ symbols, one aux symbol per
device) on the box, checks the §6.3 guards there and passes a row u when its whole range excludes
0 (u = D·e_j for F, a row of L_k.C for K).

Order (the Lean checker's, NetCheck/Dev/States3.lean): §14.3 structure, the parameter
tree; per leaf: for k = 0..K−1 the tube leaf, its window, then T_k; after the last state A; each
tree depth-first, lo before hi. Floats appear only in the producer (untrusted).

Exclusion leaves also take `U u tg` (an explicit row u of n integers), and `FQ`/`KQ`/`UQ`: the
same leaves with the row test in the quadratic arithmetic (all L0 symbols, δ included, as product
symbols; fexclQOk); the producer writes them where the affine rows fail. Exclusion tags are 0–2 (one
region) or 3–5 (union: 3 = triode|sat, 4 = cutoff|sat, 5 = any; every combination must pass);
records keep 0–2. Tag 7 is row-local (§14.15.8): the device is evaluated as cutoff with no guards,
and the leaf's row must be 0 at its free drain and source nodes. Each record carries `extLo`,
`extHi` (n integers, any sign): T_k's root is [−(w + extLo + cmax − cmin), w + extHi + cmax − cmin]
and `D k` covers [cmin − w − extLo, cmax + w + extHi]. An absolute leaf `X` carries a shift record
(c0, S: a centre with no tube) and a shift tree over the leaf's box (leaves O, D k through the
difference centre, E, F/U/FQ/UQ on the shift record, K/KQ [k, i]).

Tree JSON (names): ttree := {"split": {"node", "at"}, "lo", "hi"} | {"I": 1} | {"E": node} |
{"F": node, "tags": [...]} | {"K": i, "tags": [...]} | {"U": [...], "tags": [...]}; atree:
{"D": k} | {"E": node} | {"F": node, "tags"} | {"K": [k, i], "tags"} | {"U": [...], "tags"};
leaf := {"states": [rec…], "ttrees": [...], "atree": ...}, rec := {"c0", "S", "C", "w",
"regions", "extLo", "extHi"}; atree also {"X": {"c0", "S"}, "stree": stree}, stree := split |
{"O": 1} | {"D": k} | {"E": node} | {"F"/"FQ": node, "tags"} | {"K"/"KQ": [k, i], "tags"} |
{"U"/"UQ": [...], "tags"}.
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import time

import numpy as np

from . import check as chk
from . import numeric, search, states
from .fixed import D, ceil_div, floor_div
from . import affine

MAGIC = "NS3"
FAILURES = ("structure", "split", "dc", "region-window", "xsplit", "excl", "inside",
            "fexcl-structure", "fexcl-region", "fexcl", "deleg")


# ------------------------------------------------------------------ form exclusion (§14.15.3)

def box_forms_all(net, rg0, box, cB, SB, rB, tags, st):
    """(reason, [F per tag combination]): the box pass's residual forms for every combination of
    the union devices' regions (first MOS outermost; region lists `UNION`), after the guards:
    per MOS in netlist order, a single tag's §6.3 guards or a union tag's guards (`UNION`),
    all on the device forms of the box pass, which do not depend on the tags; checked once,
    before any combination (`xGuards`, `fexclOk`)."""
    import itertools
    rowl = {nm for nm, v in tags.items() if v == ROWLOCAL}
    tags = plain_tags(tags)
    uni = [e.name for e in net.mos if tags[e.name] in UNAME]
    combos = list(itertools.product(*[UNAME[tags[nm]][1] for nm in uni]))
    first = dict(tags); first.update(zip(uni, combos[0]))
    why, F, ar = box_forms(net, rg0, box, cB, SB, rB, first, st, guards=False)
    if why:
        return why, F
    single = {}
    for name, tag, gname, gform in chk.region_guards(ar, net, ar.dev_last, first):
        single.setdefault(name, []).append((tag, gname, gform))
    for e in list(net.mos) + list(net.diodes):
        if e.name in rowl:
            continue
        if e.name in uni:
            d = ar.dev_last[e.name]
            for g in UNAME[tags[e.name]][2]:
                form = d[g] if g != "vds-d" else ar.sub(d["vds"], d["d"])
                if ar.lo(form) <= 0:
                    return "fexcl-region", f"{e.name}: {tags[e.name]} guard {g} > 0"
        else:
            for tag, gname, gform in single.get(e.name, ()):
                if ar.lo(gform) <= 0:
                    return "fexcl-region", f"{e.name}: {tag} guard {gname}"
    Fs = [F]
    for combo in combos[1:]:
        t2 = dict(tags); t2.update(zip(uni, combo))
        why, F2, _ = box_forms(net, rg0, box, cB, SB, rB, t2, st, guards=False)
        if why:
            return why, F2
        Fs.append(F2)
    return "", Fs


def box_forms(net, rg0, box, cB, SB, rB, tags, st, skip=(), guards=True):
    """(reason, F, ar): the tube-pass arithmetic's residual forms on the box c(p) + [−rB, rB]
    with region tags `tags` (MOS name → tag); reason '' on success, 'fexcl-structure' or
    'fexcl-region' (with the device and guard) otherwise."""
    n, m = len(net.nodes), len(rg0.param_names)
    lf = chk.Leaf(box=box, c0=cB, S=SB, C=[[0] * n for _ in range(n)], w=rB, regions=tags)
    why, syms = chk.leaf_structure(net, rg0, lf, st, eta=False)
    if why:
        return "fexcl-structure", why, None
    N, pr, th = syms
    nM = len(net.mos) + len(net.diodes)
    ar = chk.IntAr(N, st.rule, nM if st.aux else 0)
    P, TH, X = chk.make_inputs(ar, net, rg0, box, cB, SB, rB, pr, th)
    F, _, dev = chk.circuit_forms(ar, net, rg0, X, P, TH, tags, "F")
    ar.dev_last = dev
    for name, tag, gname, gform in (chk.region_guards(ar, net, dev, tags) if guards else ()):
        if name in skip:
            continue
        if ar.lo(gform) <= 0:
            return "fexcl-region", f"{name}: {tag} guard {gname}", None
    return "", F, ar


def box_forms_q(net, rg0, box, cB, SB, rB, tags, st):
    """The F pass of FQ/KQ/UQ (§14.15.3, quadratic row test): the residual forms on the box in
    the residual pass's quadratic arithmetic with all L0 symbols (δ included) as product symbols,
    `QIntAr(L0, nM)`, inputs with the tube terms (m + 1 + i, rB_i, D); MOS current j on aux
    symbol L0 + j. The structure items and guards are F/K/U's (box_forms_all), checked before."""
    n = len(net.nodes)
    lf = chk.Leaf(box=box, c0=cB, S=SB, C=[[0] * n for _ in range(n)], w=rB, regions=tags)
    why, syms = chk.leaf_structure(net, rg0, lf, st, eta=False)
    if why:
        return None, why
    N, pr, th = syms
    nM = len(net.mos) + len(net.diodes)
    ar = chk.QIntAr(N, nM if st.aux else 0)
    P, TH, X = chk.make_inputs(ar, net, rg0, box, cB, SB, rB, pr, th)
    F, _, _ = chk.circuit_forms(ar, net, rg0, X, P, TH, tags, "F")
    return ar, [ar.lift(f) for f in F]


def row_excludes_q(ar, F, u):
    """rowSumQ then rowExclQ: exact sums c, a, b, r = Σ|u_l|·r_l (scale D²), then
    lo = c + P− − E, hi = c + P+ + E (diagonal sign split, as rhoOf); passes iff lo > 0 or hi < 0."""
    c, a, b, r = 0, [0] * ar.Nt, [0] * ar.nb, 0
    for ul, f in zip(u, F):
        if ul:
            c += ul * f.c
            for s_, v in enumerate(f.a):
                if v:
                    a[s_] += ul * v
            for s_, v in enumerate(f.b):
                if v:
                    b[s_] += ul * v
            r += abs(ul) * f.r
    lo, hi = affine.q_bounds(affine.QF(c, a, b, r), ar.K)
    return lo > 0 or hi < 0


def row_excludes(F, u):
    """§14.15.3 item 4 on affine forms (no quadratic part in this arithmetic): the combination
    Σ_l u_l·F_l (scale D²) has its whole range above or below 0."""
    c, r = 0, 0
    a = [0] * len(F[0].a)
    for ul, f in zip(u, F):
        if ul:
            c += ul * f.c
            for s, v in enumerate(f.a):
                if v:
                    a[s] += ul * v
            r += abs(ul) * f.r
    e = sum(abs(v) for v in a) + r
    return c - e > 0 or c + e < 0


def unit_row(n, j):
    return [D if i == j else 0 for i in range(n)]


def mid_rad(yL, yH):
    mid = [(a + b) // 2 for a, b in zip(yL, yH)]
    return mid, [max(1, b - c) for b, c in zip(yH, mid)]


ALLOW_UNION = True     # fail closed for a model without the union fact (allowU)


def tags_of(net, tg):
    """Tag list (§8.1 numbering, MOS order) → dict, or None if malformed (or a union tag 3–5 while
    ALLOW_UNION is off). Tags: 0–2 a region, 3–5 a union, 7 row-local (6 is not a tag)."""
    if type(tg) is list and not ALLOW_UNION and any(type(t) is int and 3 <= t <= 5 for t in tg):
        return None
    if (type(tg) is not list or len(tg) != len(net.mos)
            or any(type(t) is not int or not (0 <= t < 6 or t == 7) for t in tg)):
        return None
    return {e.name: (chk.REGIONS[t] if t < 3 else ROWLOCAL if t == 7 else UNION[t][0])
            for e, t in zip(net.mos, tg)}


ROWLOCAL = "row-local"     # tag 7 (§14.15.8): evaluated as cutoff, no guards, row 0 at its d and s


def free_row_ok(net, u, tags):
    """Tag 7's row condition (freeRowOk): u is 0 at the free drain and source nodes of
    every row-local MOS (u read as getD: an index past its end is 0; rails and ground unchecked)."""
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    for e in net.mos:
        if tags[e.name] != ROWLOCAL:
            continue
        for nd in (e.terminals[0], e.terminals[2]):
            q = idx.get(nd)
            if q is not None and q < len(u) and u[q] != 0:
                return False
    return True


def plain_tags(tags):
    """The tags as evaluated: a row-local device as cutoff."""
    return {k: ("cutoff" if v == ROWLOCAL else v) for k, v in tags.items()}


# exclusion-only union tags: (name, tags evaluated, guards as (form name, sign)); the device's
# true region at every point of the box is one of the listed tags when the guards hold (with
# vds > 0: cutoff iff d <= 0, triode iff 0 < d and vds < d, sat iff d > 0 and vds >= d; the
# current is continuous at the boundaries, so a boundary point matches either formula)
UNION = {3: ("triode|sat", ("triode", "sat"), ("d", "vds")),
         4: ("cutoff|sat", ("cutoff", "sat"), ("vds", "vds-d")),
         5: ("any", ("cutoff", "triode", "sat"), ("vds",))}
UNAME = {v[0]: v for v in UNION.values()}
TWO = "triode|sat"


# ------------------------------------------------------------------ the check

class Leaf3:
    """Per parameter leaf: numbers shared by the trees."""

    def __init__(self, net, rg, rg0, box, B, recs, st):
        self.net, self.rg, self.rg0, self.box, self.B, self.recs, self.st = net, rg, rg0, box, B, recs, st
        self.ln = states.LeafNums(net, rg, box)
        self.hulls = [self.ln.centre_hull(r) for r in recs]


def state_check(L, k, win):
    """§14.15.2 for state k: '' or (failure, reason)."""
    rec = L.recs[k]
    lf = chk.Leaf(box=L.box, c0=rec["c0"], S=rec["S"], C=rec["C"], w=rec["w"], regions=rec["regions"])
    r = chk.check_leaf(L.net, L.rg0, lf, L.st)
    if not r.ok:
        return "dc", f"state {k}: {r.failed}: {r.reason}"
    cmin, cmax = L.hulls[k]
    w = rec["w"]
    if any(win[i][0] > cmin[i] - w[i] or cmax[i] + w[i] > win[i][1] for i in range(len(w))):
        return "region-window", f"state {k}"
    return ""


def fexcl_check(L, cB, SB, rB, tg, u, quad=False):
    """F/K/U (quad False) or FQ/KQ/UQ (quad True): same union check, structure and guards; the
    row test per combination in the affine or the quadratic arithmetic."""
    tags = tags_of(L.net, tg)
    if tags is None:
        return "fexcl-structure", "tags"
    if not free_row_ok(L.net, u, tags):
        return "fexcl-row-local", "row not 0 at a row-local device's drain or source"
    f, Fs = box_forms_all(L.net, L.rg0, L.box, cB, SB, rB, tags, L.st)
    if f:
        return f, Fs
    if not quad:
        return "" if all(row_excludes(F, u) for F in Fs) else ("fexcl", "row does not exclude 0")
    import itertools
    tags = plain_tags(tags)
    uni = [e.name for e in L.net.mos if tags[e.name] in UNAME]
    for combo in itertools.product(*[UNAME[tags[nm]][1] for nm in uni]):
        t2 = dict(tags); t2.update(zip(uni, combo))
        ar, F = box_forms_q(L.net, L.rg0, L.box, cB, SB, rB, t2, L.st)
        if ar is None:
            return "fexcl-structure", F
        if not row_excludes_q(ar, F, u):
            return "fexcl", "row does not exclude 0 (quadratic)"
    return ""


QKEYS = {"F": "F", "K": "K", "U": "U", "FQ": "F", "KQ": "K", "UQ": "U"}


def _xkey(t):
    """(base key F/K/U, key in t, quad) of an exclusion leaf, or None."""
    for k in ("FQ", "KQ", "UQ", "F", "K", "U"):
        if k in t:
            return QKEYS[k], k, k.endswith("Q")
    return None


def ttree_check(L, k, t, yL, yH, depth, path):
    n = len(L.net.nodes)
    rec = L.recs[k]
    cmin, cmax = L.hulls[k]
    w = rec["w"]
    if depth > states.MAX_DEPTH:
        return "xsplit", f"{path}: too deep"
    if type(t) is not dict:
        return "structure", f"{path}: node"
    if "split" in t:
        i, c = t["split"].get("node"), t["split"].get("at")
        if type(i) is not int or not 0 <= i < n or type(c) is not int or not yL[i] <= c <= yH[i]:
            return "xsplit", path
        h1 = list(yH); h1[i] = c
        l2 = list(yL); l2[i] = c
        return (ttree_check(L, k, t["lo"], yL, h1, depth + 1, path + "0")
                or ttree_check(L, k, t["hi"], l2, yH, depth + 1, path + "1"))
    if "I" in t:
        ok = all(-w[i] <= yL[i] and yH[i] <= w[i] for i in range(n))
        return "" if ok else ("inside", path)
    if "E" in t:
        j = t["E"]
        if type(j) is not int or not 0 <= j < n:
            return "structure", path
        ZL = [max(L.B[i][0], cmin[i] + yL[i]) for i in range(n)]
        ZH = [min(L.B[i][1], cmax[i] + yH[i]) for i in range(n)]
        if any(ZL[i] > ZH[i] for i in range(n)) or states.excl_ok(L.ln, j, ZL, ZH):
            return ""
        return "excl", path
    xk = _xkey(t)
    if xk:
        base, key, quad = xk
        mid, rB = mid_rad(yL, yH)
        cB = [rec["c0"][i] + mid[i] for i in range(n)]
        if base == "U":
            u = t[key]
            if type(u) is not list or len(u) != n or any(type(x) is not int for x in u):
                return "structure", path
        elif base == "F":
            j = t[key]
            if type(j) is not int or not 0 <= j < n:
                return "structure", path
            u = unit_row(n, j)
        else:
            i = t[key]
            if type(i) is not int or not 0 <= i < n:
                return "structure", path
            u = rec["C"][i]
        f = fexcl_check(L, cB, rec["S"], rB, t.get("tags"), u, quad)
        return (f[0], f"{path}: {f[1]}") if f else ""
    return "structure", f"{path}: unknown tag"


def shift_leaf(n, m, nmos, c0, S):
    """A shift record as leaf data (shiftLb): centre c0, slope S, C = 0, w = 1, regions
    cutoff (read by no pass but the structure items)."""
    return {"c0": c0, "S": S, "C": [[0] * n for _ in range(n)], "w": [1] * n,
            "regions": None}


def _shift_struct(L, c0, S):
    """§4.3's shape, w > 0, θ and netlist items on a shift record (shapeOk, wPosOk,
    thetaOk, netOk; no etaOk, as fexclOk's box passes): '' or a reason."""
    n, m = len(L.net.nodes), len(L.rg.param_names)
    if (type(c0) is not list or len(c0) != n or any(type(v) is not int for v in c0)
            or type(S) is not list or len(S) != n
            or any(type(r) is not list or len(r) != m + 1 or any(type(v) is not int for v in r) for r in S)):
        return "shape"
    lf = chk.Leaf(box=L.box, c0=c0, S=S, C=[[0] * n for _ in range(n)], w=[1] * n,
                  regions={e.name: "cutoff" for e in L.net.mos})
    why, _ = chk.leaf_structure(L.net, L.rg0, lf, L.st, eta=False)
    return why or ""


def stree_check(L, Z, sh, hull, t, yL, yH, depth, path):
    """A shift tree (§14.15.5 `X`): Z the A-leaf box, sh = {"c0", "S"} the shift record, hull its
    centre hull; leaves O, E, F/FQ/U/UQ on the shift record, K/KQ [k, i], D k."""
    n = len(L.net.nodes)
    cmin, cmax = hull
    if depth > states.MAX_DEPTH:
        return "xsplit", f"{path}: too deep"
    if type(t) is not dict:
        return "structure", f"{path}: node"
    if "split" in t:
        i, c = t["split"].get("node"), t["split"].get("at")
        if type(i) is not int or not 0 <= i < n or type(c) is not int or not yL[i] <= c <= yH[i]:
            return "xsplit", path
        h1 = list(yH); h1[i] = c
        l2 = list(yL); l2[i] = c
        return (stree_check(L, Z, sh, hull, t["lo"], yL, h1, depth + 1, path + "0")
                or stree_check(L, Z, sh, hull, t["hi"], l2, yH, depth + 1, path + "1"))
    ZL = [max(Z[i][0], cmin[i] + yL[i]) for i in range(n)]
    ZH = [min(Z[i][1], cmax[i] + yH[i]) for i in range(n)]
    empty = any(ZL[i] > ZH[i] for i in range(n))
    if "O" in t:
        return "" if empty else ("excl", f"{path}: O on a non-empty box")
    if "E" in t:
        j = t["E"]
        if type(j) is not int or not 0 <= j < n:
            return "structure", path
        return "" if empty or states.excl_ok(L.ln, j, ZL, ZH) else ("excl", path)
    if "D" in t:
        k = t["D"]
        if type(k) is not int or not 0 <= k < len(L.recs):
            return "structure", path
        rk = L.recs[k]
        d0 = [a - b for a, b in zip(sh["c0"], rk["c0"])]
        dS = [[a - b for a, b in zip(r1, r2)] for r1, r2 in zip(sh["S"], rk["S"])]
        if _shift_struct(L, d0, dS):
            return "structure", f"{path}: difference record"
        dmin, dmax = L.ln.centre_hull({"c0": d0, "S": dS})
        RL, RH = root_y(L, k)
        ok = all(RL[i] <= yL[i] + dmin[i] and yH[i] + dmax[i] <= RH[i] for i in range(n))
        return "" if ok else ("deleg", path)
    xk = _xkey(t)
    if xk:
        base, key, quad = xk
        mid, rB = mid_rad(yL, yH)
        cB = [sh["c0"][i] + mid[i] for i in range(n)]
        if base == "U":
            u = t[key]
            if type(u) is not list or len(u) != n or any(type(x) is not int for x in u):
                return "structure", path
        elif base == "F":
            j = t[key]
            if type(j) is not int or not 0 <= j < n:
                return "structure", path
            u = unit_row(n, j)
        else:
            ki = t[key]
            if (type(ki) is not list or len(ki) != 2 or type(ki[0]) is not int or type(ki[1]) is not int
                    or not 0 <= ki[0] < len(L.recs) or not 0 <= ki[1] < n):
                return "structure", path
            u = L.recs[ki[0]]["C"][ki[1]]
        f = fexcl_check(L, cB, sh["S"], rB, t.get("tags"), u, quad)
        return (f[0], f"{path}: {f[1]}") if f else ""
    return "structure", f"{path}: unknown tag"


def atree_check(L, t, YL, YH, depth, path):
    n, m = len(L.net.nodes), len(L.rg.param_names)
    if depth > states.MAX_DEPTH:
        return "xsplit", f"{path}: too deep"
    if type(t) is not dict:
        return "structure", f"{path}: node"
    if "X" in t:
        sh = t["X"]
        if type(sh) is not dict or _shift_struct(L, sh.get("c0"), sh.get("S")):
            return "fexcl-structure", f"{path}: shift record"
        hull = L.ln.centre_hull(sh)
        Z = list(zip(YL, YH))
        return stree_check(L, Z, sh, hull, t.get("stree"), [YL[i] - hull[1][i] for i in range(n)],
                           [YH[i] - hull[0][i] for i in range(n)], 0, path + "x")
    if "split" in t:
        i, c = t["split"].get("node"), t["split"].get("at")
        if type(i) is not int or not 0 <= i < n or type(c) is not int or not YL[i] <= c <= YH[i]:
            return "xsplit", path
        h1 = list(YH); h1[i] = c
        l2 = list(YL); l2[i] = c
        return (atree_check(L, t["lo"], YL, h1, depth + 1, path + "0")
                or atree_check(L, t["hi"], l2, YH, depth + 1, path + "1"))
    if "D" in t:
        k = t["D"]
        if type(k) is not int or not 0 <= k < len(L.recs):
            return "structure", path
        cmin, cmax = L.hulls[k]
        w, el, eh = L.recs[k]["w"], L.recs[k]["extLo"], L.recs[k]["extHi"]
        ok = all(cmin[i] - w[i] - el[i] <= YL[i] and YH[i] <= cmax[i] + w[i] + eh[i] for i in range(n))
        return "" if ok else ("deleg", path)
    if "E" in t:
        j = t["E"]
        if type(j) is not int or not 0 <= j < n:
            return "structure", path
        return "" if states.excl_ok(L.ln, j, YL, YH) else ("excl", path)
    xk = _xkey(t)
    if xk:
        base, key, quad = xk
        mid, rB = mid_rad(YL, YH)
        S0 = [[0] * (m + 1) for _ in range(n)]
        if base == "U":
            u = t[key]
            if type(u) is not list or len(u) != n or any(type(x) is not int for x in u):
                return "structure", path
        elif base == "F":
            j = t[key]
            if type(j) is not int or not 0 <= j < n:
                return "structure", path
            u = unit_row(n, j)
        else:
            ki = t[key]
            if (type(ki) is not list or len(ki) != 2 or type(ki[0]) is not int or type(ki[1]) is not int
                    or not 0 <= ki[0] < len(L.recs) or not 0 <= ki[1] < n):
                return "structure", path
            u = L.recs[ki[0]]["C"][ki[1]]
        f = fexcl_check(L, mid, S0, rB, t.get("tags"), u, quad)
        return (f[0], f"{path}: {f[1]}") if f else ""
    return "structure", f"{path}: unknown tag"


def root_y(L, k):
    """T_k's root: [−(w + extLo + cmax − cmin), w + extHi + cmax − cmin] (rootY)."""
    rec = L.recs[k]
    cmin, cmax = L.hulls[k]
    w, el, eh = rec["w"], rec["extLo"], rec["extHi"]
    n = len(w)
    return ([-(w[i] + el[i] + (cmax[i] - cmin[i])) for i in range(n)],
            [w[i] + eh[i] + (cmax[i] - cmin[i]) for i in range(n)])


@_pyref_entry
def check_param_leaf(net, rg, rg0, box, leaf, B, W, path, st):
    n = len(net.nodes)
    if type(leaf) is not dict:
        return "structure", f"{path}: leaf"
    recs, tts = leaf.get("states"), leaf.get("ttrees")
    if type(recs) is not list or len(recs) != len(W) or type(tts) is not list or len(tts) != len(W):
        return "structure", f"{path}: expected {len(W)} records and tracked trees"
    for k, r in enumerate(recs):            # margins: n integers each, any sign (no sign test)
        for key in ("extLo", "extHi"):
            e = r.get(key) if type(r) is dict else None
            if type(e) is not list or len(e) != n or any(type(v) is not int for v in e):
                return "structure", f"{path}: state {k}: {key}"
    L = Leaf3(net, rg, rg0, box, B, recs, st)
    for k, win in enumerate(W):          # interleaved, as the Lean fold: record k, window k, T_k
        f = state_check(L, k, win)
        if f:
            return f[0], f"{path}: {f[1]}"
        RL, RH = root_y(L, k)
        f = ttree_check(L, k, tts[k], RL, RH, 0, f"{path}/t{k}/")
        if f:
            return f
    return atree_check(L, leaf.get("atree"), [b[0] for b in B], [b[1] for b in B], 0, f"{path}/a/")


@_pyref_entry
def check_states(net, rg, tree, st=None):
    """The v3 check of a parsed tree; never raises (fail closed)."""
    try:
        return _check(net, rg, tree, st or chk.Settings())
    except Exception as ex:
        return states.StatesResult(ok=False, failed="structure",
                                   reason=f"input the check cannot evaluate: {type(ex).__name__}: {ex}")


def _pre(net, rg):
    """The pre-tree checks: (B, W, rg0) or (None, reason)."""
    why = chk.plain_vals(net, rg)
    if why:
        return None, why
    try:
        B, W = states.statement(net, rg)
    except states.StatesError as ex:
        return None, str(ex)
    rg0, _ = states.min_spec(net, rg, B)
    return (B, W, rg0), ""


def _check(net, rg, tree, st, box0=None):
    res = states.StatesResult(ok=False)
    pre, why = _pre(net, rg)
    if pre is None:
        res.failed, res.reason = "structure", why
        return res
    B, W, rg0 = pre
    return _check_tree(net, rg, tree, st, B, W, rg0, box0 if box0 is not None else chk.root_box(net, rg), res)


def _check_tree(net, rg, tree, st, B, W, rg0, box0, res):
    stack = [(tree, box0, "", 0)]
    while stack:
        t, box, path, depth = stack.pop()
        if depth > states.MAX_DEPTH:
            res.failed, res.reason, res.path = "split", f"{path}: too deep", path
            return res
        if "split" in t:
            sp = t["split"]
            if sp.get("param") not in rg.param_names:
                res.failed, res.reason, res.path = "split", f"{path}: unknown parameter", path
                return res
            j = rg.param_names.index(sp["param"])
            at, (lo, hi) = sp["at"], box[j]
            if not (type(at) is int and lo < at < hi):
                res.failed, res.reason, res.path = "split", f"{path}: cut not inside", path
                return res
            b1 = list(box); b1[j] = (lo, at)
            b2 = list(box); b2[j] = (at, hi)
            stack += [(t["hi"], b2, path + "1", depth + 1), (t["lo"], b1, path + "0", depth + 1)]
            continue
        f = check_param_leaf(net, rg, rg0, box, t.get("leaf"), B, W, path, st)
        res.leaves += 1
        if f:
            res.failed, res.reason, res.path = f[0], f[1], path
            return res
    res.ok = True
    return res


# ------------------------------------------------------------------ sharded check (§14.15.8)

SKEL_MAGIC = "NSS"


def skel_boxes(rg, sk, box, depth=0):
    """The shards' boxes in prefix order (skelBoxes), or None on a bad split.
    sk := {"split": {"param", "at"}, "lo", "hi"} | {"shard": 1}."""
    if type(sk) is not dict:
        return None
    if "shard" in sk:
        return [box]
    if depth >= states.MAX_DEPTH or "split" not in sk:
        return None
    sp = sk["split"]
    if sp.get("param") not in rg.param_names:
        return None
    j = rg.param_names.index(sp["param"])
    at, (lo, hi) = sp["at"], box[j]
    if not (type(at) is int and lo < at < hi):
        return None
    b1 = list(box); b1[j] = (lo, at)
    b2 = list(box); b2[j] = (at, hi)
    a = skel_boxes(rg, sk["lo"], b1, depth + 1)
    b = skel_boxes(rg, sk["hi"], b2, depth + 1)
    return a + b if a is not None and b is not None else None


def skel_to_text(sk, rg):
    out = [SKEL_MAGIC]

    def go(t):
        if "shard" in t:
            out.append("Z")
        else:
            out.extend(["S", str(rg.param_names.index(t["split"]["param"])), str(t["split"]["at"])])
            go(t["lo"]); go(t["hi"])
    go(sk)
    return " ".join(out) + "\n"


def skel_from_text(s, rg):
    toks = s.split()
    pos = [0]
    params = list(rg.param_names)

    def tok():
        if pos[0] >= len(toks):
            raise ValueError
        pos[0] += 1
        return toks[pos[0] - 1]

    def num(nat=False):
        t = tok()
        body = t[1:] if t.startswith("-") and not nat else t
        if not body or len(body) > 40 or not body.isdigit() or (body[0] == "0" and len(body) > 1):
            raise ValueError
        return int(t)

    def go(depth):
        if depth > states.MAX_DEPTH:
            raise ValueError
        t = tok()
        if t == "Z":
            return {"shard": 1}
        if t != "S":
            raise ValueError
        d, at = num(True), num()
        return {"split": {"param": params[d] if d < len(params) else f"<param {d}>", "at": at},
                "lo": go(depth + 1), "hi": go(depth + 1)}
    try:
        if tok() != SKEL_MAGIC:
            return None
        out = go(0)
        return out if pos[0] == len(toks) else None
    except ValueError:
        return None


@_pyref_entry
def check_skeleton(net, rg, skel_text, pbs):
    """checkSSkel3: the pre-tree checks, then the skeleton's boxes equal `pbs`: '' or a reason."""
    pre, why = _pre(net, rg)
    if pre is None:
        return why
    sk = skel_from_text(skel_text, rg)
    if sk is None:
        return "skeleton does not parse"
    bx = skel_boxes(rg, sk, chk.root_box(net, rg))
    if bx is None or [list(map(tuple, b)) for b in bx] != [list(map(tuple, b)) for b in pbs]:
        return "skeleton boxes differ"
    return ""


@_pyref_entry
def check_shard(net, rg, pbs, k, text, st=None):
    """checkSShardAt3: shard k's NS3 text parses and its parameter tree passes on pbs[k]."""
    res = states.StatesResult(ok=False)
    try:
        t = from_text(text, net, rg)
        if t is None:
            res.failed, res.reason = "structure", "shard does not parse"
            return res
        pre, why = _pre(net, rg)
        if pre is None:
            res.failed, res.reason = "structure", why
            return res
        B, W, rg0 = pre
        if not 0 <= k < len(pbs):
            res.failed, res.reason = "structure", "no box for this shard"
            return res
        return _check_tree(net, rg, t, st or chk.Settings(), B, W, rg0, [tuple(b) for b in pbs[k]], res)
    except Exception as ex:
        res.failed, res.reason = "structure", f"input the check cannot evaluate: {type(ex).__name__}: {ex}"
        return res


@_pyref_entry
def check_shards(net, rg, skel_text, pbs, shards, st=None):
    """checkSShards3: the skeleton, as many shards as boxes, every shard in order."""
    why = check_skeleton(net, rg, skel_text, pbs)
    if why:
        return states.StatesResult(ok=False, failed="structure", reason=why)
    if len(shards) != len(pbs):
        return states.StatesResult(ok=False, failed="structure", reason="shard count")
    leaves = 0
    for k, s in enumerate(shards):
        r = check_shard(net, rg, pbs, k, s, st)
        if not r.ok:
            r.path = f"shard {k}: {r.path or ''}"
            return r
        leaves += r.leaves
    return states.StatesResult(ok=True, leaves=leaves)


# ------------------------------------------------------------------ NS3 text

def to_text(tree, net, rg):
    n, m, nm = len(net.nodes), len(rg.param_names), len(net.mos)
    K = len(rg.states.windows)
    nodes = {nd: i for i, nd in enumerate(net.nodes)}
    out = [MAGIC, str(n), str(m), str(nm), str(K)]
    idx = {r: i for i, r in enumerate(chk.REGIONS)}

    def tt(t, absolute):
        if "split" in t:
            out.extend(["S", str(t["split"]["node"]), str(t["split"]["at"])])
            tt(t["lo"], absolute); tt(t["hi"], absolute)
        elif "I" in t:
            out.append("I")
        elif "O" in t:
            out.append("O")
        elif "X" in t:
            out.append("X")
            out.extend(str(v) for v in t["X"]["c0"])
            out.extend(str(v) for row in t["X"]["S"] for v in row)
            tt(t["stree"], True)
        elif "D" in t:
            out.extend(["D", str(t["D"])])
        elif "E" in t:
            out.extend(["E", str(t["E"])])
        else:
            base, key, _ = _xkey(t)
            if base == "F":
                out.extend([key, str(t[key])])
            elif base == "U":
                out.extend([key] + [str(x) for x in t[key]])
            else:
                k = t[key]
                out.extend([key] + ([str(k[0]), str(k[1])] if absolute else [str(k)]))
            out.extend(str(x) for x in t["tags"])

    def pt(t):
        if "split" in t:
            out.extend(["S", str(rg.param_names.index(t["split"]["param"])), str(t["split"]["at"])])
            pt(t["lo"]); pt(t["hi"])
            return
        out.append("P")
        lf = t["leaf"]
        for r in lf["states"]:
            out.extend(str(v) for v in r["c0"])
            out.extend(str(v) for row in r["S"] for v in row)
            out.extend(str(v) for row in r["C"] for v in row)
            out.extend(str(v) for v in r["w"])
            out.extend(str(idx[r["regions"][e.name]]) for e in net.mos)
            out.extend(str(v) for v in r["extLo"])
            out.extend(str(v) for v in r["extHi"])
        for t2 in lf["ttrees"]:
            tt(t2, False)
        tt(lf["atree"], True)

    pt(tree)
    return " ".join(out) + "\n"


def from_text(s, net, rg):
    """NS3 text → tree, or None if malformed (token rules of §8.1)."""
    toks = s.split()
    pos = [0]
    params = list(rg.param_names)

    def tok():
        if pos[0] >= len(toks):
            raise ValueError
        pos[0] += 1
        return toks[pos[0] - 1]

    def num(nat=False):
        t = tok()
        body = t[1:] if t.startswith("-") and not nat else t
        if not body or len(body) > 40 or not body.isdigit() or (body[0] == "0" and len(body) > 1):
            raise ValueError
        return int(t)

    try:
        if tok() != MAGIC:
            return None
        n, m, nm, K = num(True), num(True), num(True), num(True)

        def xtags():
            tg = [num(True) for _ in range(nm)]
            if any(x == 6 or x > 7 for x in tg):
                raise ValueError
            return tg

        def tree(depth, absolute, shift=False):
            """absolute: the A tree or a shift tree (shift=True: O, no X)."""
            if depth > states.MAX_DEPTH:
                raise ValueError
            t = tok()
            if t == "S":
                nd, at = num(True), num()
                return {"split": {"node": nd, "at": at}, "lo": tree(depth + 1, absolute, shift),
                        "hi": tree(depth + 1, absolute, shift)}
            if t == "I" and not absolute:
                return {"I": 1}
            if t == "O" and shift:
                return {"O": 1}
            if t == "X" and absolute and not shift:
                c0 = [num() for _ in range(n)]
                Sx = [[num() for _ in range(m + 1)] for _ in range(n)]
                return {"X": {"c0": c0, "S": Sx}, "stree": tree(0, True, True)}
            if t == "D" and absolute:
                return {"D": num(True)}
            if t == "E":
                return {"E": num(True)}
            if t in ("F", "FQ"):
                j = num(True)
                return {t: j, "tags": xtags()}
            if t in ("U", "UQ"):
                u = [num() for _ in range(n)]
                return {t: u, "tags": xtags()}
            if t in ("K", "KQ"):
                k = [num(True), num(True)] if absolute else num(True)
                return {t: k, "tags": xtags()}
            raise ValueError

        def pt(depth):
            if depth > states.MAX_DEPTH:
                raise ValueError
            t = tok()
            if t == "S":
                d, at = num(True), num()
                return {"split": {"param": params[d] if d < len(params) else f"<param {d}>", "at": at},
                        "lo": pt(depth + 1), "hi": pt(depth + 1)}
            if t != "P":
                raise ValueError
            recs = []
            for _ in range(K):
                c0 = [num() for _ in range(n)]
                S = [[num() for _ in range(m + 1)] for _ in range(n)]
                C = [[num() for _ in range(n)] for _ in range(n)]
                w = [num() for _ in range(n)]
                tg = [num(True) for _ in range(nm)]
                if any(x > 2 for x in tg):
                    raise ValueError
                el = [num() for _ in range(n)]
                eh = [num() for _ in range(n)]
                recs.append({"c0": c0, "S": S, "C": C, "w": w,
                             "regions": {e.name: chk.REGIONS[x] for e, x in zip(net.mos, tg)},
                             "extLo": el, "extHi": eh})
            tts = [tree(0, False) for _ in range(K)]
            return {"leaf": {"states": recs, "ttrees": tts, "atree": tree(0, True)}}

        out = pt(0)
        return out if pos[0] == len(toks) else None
    except ValueError:
        return None


# ------------------------------------------------------------------ producer (untrusted, floats)

FAIL_BOX = []
EXT = 0.02
TUBE_W = (0.03, 0.02, 0.015, 0.01, 0.007, 0.005, 0.003, 0.002, 0.001)


def _tags_at(model, net, x, p):
    try:
        _, _, reg, _ = model.eval(np.array(x, float) / D, p)
    except Exception:
        return None
    return [chk.REGIONS.index(reg[e.name]) for e in net.mos]


def make_records(net, rg0, box, W, st):
    """Per window: the §6 DC leaf with the widest tube from TUBE_W that passes; None if any fails."""
    recs = []
    for win in W:
        lf, _ = search.make_leaf(net, rg0, box, xguess=np.array([(a + b) / 2 / D for a, b in win]))
        if lf is None:
            return None
        good = None
        for h in TUBE_W:
            w = [max(int(min(h, 0.6 * abs(c) / D) * D) if abs(c) < h * D else int(h * D), v)
                 for c, v in zip(lf.c0, lf.w)]
            lf2 = chk.Leaf(box=box, c0=lf.c0, S=lf.S, C=lf.C, w=w, regions=lf.regions)
            if chk.check_leaf(net, rg0, lf2, st).ok:
                good = lf2
                break
        if good is None:
            return None
        recs.append({"c0": good.c0, "S": good.S, "C": good.C, "w": good.w, "regions": dict(good.regions),
                     "extLo": [int(EXT * D)] * len(good.w), "extHi": [int(EXT * D)] * len(good.w)})
    return recs


def _try_fexcl(L, model, p0, cB, SB, rB, K_rows, xc):
    tg = _tags_at(model, L.net, xc, p0)
    if tg is None:
        return None
    tags = tags_of(L.net, tg)
    f, Fs = box_forms_all(L.net, L.rg0, L.box, cB, SB, rB, tags, L.st)
    if f == "fexcl-region" and TWO_TAGS:
        nm = Fs.split(":")[0]
        k = [e.name for e in L.net.mos].index(nm)
        esc = ESC
        tg = list(tg)
        for _ in range(3 * len(tg)):
            if tg[k] not in esc:
                break
            tg[k] = esc[tg[k]]
            f, Fs = box_forms_all(L.net, L.rg0, L.box, cB, SB, rB, tags_of(L.net, tg), L.st)
            if f != "fexcl-region":
                break
            nm = Fs.split(":")[0]; k = [e.name for e in L.net.mos].index(nm)
    if f:
        return None
    n = len(cB)
    tags = tags_of(L.net, tg)
    ex = lambda u: free_row_ok(L.net, u, tags) and all(row_excludes(F, u) for F in Fs)
    for j in range(n):
        if ex(unit_row(n, j)):
            return ("F", j, tg)
    for key, u in K_rows:
        if ex(u):
            return ("K", key, tg)
    if LOCAL_ROWS:
        from . import states_num
        try:
            Ji = np.linalg.inv(states_num._jac(model, np.array(xc, float) / D, p0))
        except Exception:
            Ji = None
        for i in range(n if Ji is not None else 0):
            u = [int(round(v * D)) for v in Ji[i]]
            if any(u) and ex(u):
                return ("U", u, tg)
    else:
        Ji = None
    if not QUAD_ROWS:
        return None
    exq = lambda u: fexcl_check(L, cB, SB, rB, tg, u, True) == ""
    for j in range(n):
        if exq(unit_row(n, j)):
            return ("FQ", j, tg)
    for key, u in K_rows:
        if exq(u):
            return ("KQ", key, tg)
    if Ji is not None:
        for i in range(n):
            u = [int(round(v * D)) for v in Ji[i]]
            if any(u) and exq(u):
                return ("UQ", u, tg)
    return None


QUAD_ROWS = False     # True: after the affine rows fail, try FQ, KQ, UQ (the quadratic row test; slower)


LOCAL_ROWS = True
TWO_TAGS = True
# tag escalation on a failing guard: region → union → any → row-local (7, last resort: measured on
# BetaMultStartupPd leaf 1, row-local first grinds the trees; last, it closes the P ≈ vdd cells)
ESC = {1: 3, 2: 3, 0: 4, 3: 5, 4: 5, 5: 7}


def _own_row(L, model, p0, cB, SB, rB, i, xc):
    """Row i alone (F i) on the box, single tags first, then union escalation: (tag, i, tags) or None."""
    tg = _tags_at(model, L.net, xc, p0)
    if tg is None:
        return None
    f, Fs = box_forms_all(L.net, L.rg0, L.box, cB, SB, rB, tags_of(L.net, tg), L.st)
    k_esc = 0
    while f == "fexcl-region" and TWO_TAGS and k_esc < 3 * len(tg):
        k = [e.name for e in L.net.mos].index(Fs.split(":")[0])
        esc = ESC
        if tg[k] not in esc:
            break
        tg = list(tg); tg[k] = esc[tg[k]]
        f, Fs = box_forms_all(L.net, L.rg0, L.box, cB, SB, rB, tags_of(L.net, tg), L.st)
        k_esc += 1
    if f:
        return None
    u = unit_row(len(cB), i)
    ok = free_row_ok(L.net, u, tags_of(L.net, tg)) and all(row_excludes(F, u) for F in Fs)
    return ("F", i, tg) if ok else None


def shift_tree(L, Z, sh, model, p0, budget=200000, hmin=1e-6, pri=None, count=None, cuts=()):
    """Producer of a shift tree (§14.15.5 `X`) over the absolute box Z (list of (lo, hi)) with the
    shift record sh = {"c0", "S"}: leaves O, D k, E, then F/K/U/FQ/KQ/UQ (tags escalated, ESC);
    split the widest side relative to the root, weighted by `pri` (node index → weight), after the
    y-cuts `cuts` ((node, y) pairs, each made where it lies strictly inside the box).
    Returns the tree; RuntimeError("budget" | "shift tree: box below hmin")."""
    n = len(L.net.nodes)
    cmin, cmax = L.ln.centre_hull(sh)
    RL = [Z[i][0] - cmax[i] for i in range(n)]
    RH = [Z[i][1] - cmin[i] for i in range(n)]
    Wd = [max(1, b - a) for a, b in zip(RL, RH)]
    pri = pri or [1.0] * n
    count = count if count is not None else [0]
    roots = [root_y(L, k) for k in range(len(L.recs))]
    diffs = []
    for rk in L.recs:
        d0 = [a - b for a, b in zip(sh["c0"], rk["c0"])]
        dS = [[a - b for a, b in zip(r1, r2)] for r1, r2 in zip(sh["S"], rk["S"])]
        diffs.append(L.ln.centre_hull({"c0": d0, "S": dS}))
    Krows = [([k, i], L.recs[k]["C"][i]) for k in range(len(L.recs)) for i in range(n)]

    def go(yL, yH):
        count[0] += 1
        if count[0] > budget:
            raise RuntimeError("budget")
        ZL = [max(Z[i][0], cmin[i] + yL[i]) for i in range(n)]
        ZH = [min(Z[i][1], cmax[i] + yH[i]) for i in range(n)]
        if any(ZL[i] > ZH[i] for i in range(n)):
            return {"O": 1}
        for k, ((RLk, RHk), (dmin, dmax)) in enumerate(zip(roots, diffs)):
            if all(RLk[i] <= yL[i] + dmin[i] and yH[i] + dmax[i] <= RHk[i] for i in range(n)):
                return {"D": k}
        for j in range(n):
            if states.excl_ok(L.ln, j, ZL, ZH):
                return {"E": j}
        mid, rB = mid_rad(yL, yH)
        cB = [sh["c0"][i] + mid[i] for i in range(n)]
        r = _try_fexcl(L, model, p0, cB, sh["S"], rB, Krows, cB)
        if r:
            return {r[0]: r[1], "tags": r[2]}
        cut = next(((q, y) for q, y in cuts if yL[q] < y < yH[q]), None)
        if cut is not None:
            j, c = cut
        else:
            wn = [(yH[i] - yL[i]) / Wd[i] for i in range(n)]
            j = max(range(n), key=lambda i: (wn[i] * pri[i], -i))
            if wn[j] < hmin:
                FAIL_BOX[:] = ["x", yL, yH]
                raise RuntimeError("shift tree: box below hmin")
            c = (yL[j] + yH[j]) // 2
        h1 = list(yH); h1[j] = c
        l2 = list(yL); l2[j] = c
        return {"split": {"node": j, "at": c}, "lo": go(yL, h1), "hi": go(l2, yH)}

    return go(RL, RH)


SLICE_MIN = 1e-4           # below this fraction of the root's G width a slice goes to bisection
SLICE_NODE = "G"            # the slice order: slice this node, pin the others by their own rows
PIN_ORDER = ("X", "S", "P")
PIN_ROUNDS = 2
PIN_BITS = 12               # resolution of a cut search: (hi − lo) / 2^PIN_BITS


def build_leaf(net, rg, rg0, box, B, W, st, model, hmin=1e-6, budget=200000, recs=None, order="bisect"):
    """(leaf, stats) or (None, reason). `recs`: given records (e.g. the leaves of a DC cover)
    instead of searching them. `order`: "bisect" (widest normalised node first) or "slice"
    (slices of SLICE_NODE; in each slice every other node is narrowed by cutting off the slabs its
    own row excludes, in PIN_ORDER, PIN_ROUNDS times; the rest is excluded by any row, else the
    slice is halved; below hmin the bisection order takes over)."""
    if recs is None:
        recs = make_records(net, rg0, box, W, st)
    if recs is None:
        return None, "dc"
    for k, win in enumerate(W):
        if state_check(Leaf3(net, rg, rg0, box, B, recs, st), k, win):
            return None, "window"
    L = Leaf3(net, rg, rg0, box, B, recs, st)
    n, m = len(net.nodes), len(rg.param_names)
    p0 = np.array([(lo + hi) // 2 for lo, hi in box], float) / D
    count = [0]

    def split_of(lo, hi, Wd, faces):
        for jj, fs in faces:
            for f in fs:
                if lo[jj] < f < hi[jj]:
                    return jj, f
        wn = [(hi[i] - lo[i]) / Wd[i] if Wd[i] else 0.0 for i in range(n)]
        j = max(range(n), key=lambda i: wn[i])
        if wn[j] < hmin:
            return None, None
        return j, (lo[j] + hi[j]) // 2

    names = list(net.nodes)
    gi = names.index(SLICE_NODE) if order == "slice" else None
    pins = [names.index(x) for x in PIN_ORDER if x in names and order == "slice"]

    def narrow(lo, hi, own):
        """Cut off own-row slabs: (wrap, lo', hi') or (leaf, None, None) if a slab covers the box.
        `own(lo, hi, i)` is a leaf dict excluding the box by row i, or None."""
        lo, hi = list(lo), list(hi)
        cuts = []                            # (i, at, side, leaf): side 0 = lower slab
        for _ in range(PIN_ROUNDS):
            for i in pins:
                for side in (0, 1):
                    if hi[i] <= lo[i]:
                        continue
                    def test(c):
                        a, b = list(lo), list(hi)
                        if side == 0:
                            b[i] = c
                        else:
                            a[i] = c
                        return own(a, b, i)
                    full = test(hi[i] if side == 0 else lo[i])
                    if full:
                        return full, None, None, cuts
                    good, bad = (lo[i], hi[i]) if side == 0 else (hi[i], lo[i])
                    leaf_good = None
                    step = abs(bad - good) >> PIN_BITS
                    while abs(bad - good) > max(1, step):
                        c = (good + bad) // 2
                        r = test(c)
                        count[0] += 1
                        if r:
                            good, leaf_good = c, r
                        else:
                            bad = c
                    if leaf_good is None:
                        continue
                    cuts.append((i, good, side, leaf_good))
                    if side == 0:
                        lo[i] = good
                    else:
                        hi[i] = good
        return None, lo, hi, cuts

    def wrap(cuts, rest):
        for i, at, side, leaf in reversed(cuts):
            rest = ({"split": {"node": i, "at": at}, "lo": leaf, "hi": rest} if side == 0 else
                    {"split": {"node": i, "at": at}, "lo": rest, "hi": leaf})
        return rest

    def sliced(lo, hi, own, settle, faces_g, fallback, Wd):
        """The slice order on box [lo, hi]: settle(lo, hi) is a closing leaf or None."""
        count[0] += 1
        if count[0] > budget:
            raise RuntimeError("budget")
        r = settle(lo, hi)
        if r:
            return r
        full, nlo, nhi, cuts = narrow(lo, hi, own)
        if full:
            return wrap(cuts, full)
        r = settle(nlo, nhi)
        if r:
            return wrap(cuts, r)
        c = next((f for f in faces_g if nlo[gi] < f < nhi[gi]), None)
        if c is None:
            if (nhi[gi] - nlo[gi]) / Wd[gi] < SLICE_MIN:
                return wrap(cuts, fallback(nlo, nhi))
            c = (nlo[gi] + nhi[gi]) // 2
        h1 = list(nhi); h1[gi] = c
        l2 = list(nlo); l2[gi] = c
        return wrap(cuts, {"split": {"node": gi, "at": c},
                           "lo": sliced(nlo, h1, own, settle, faces_g, fallback, Wd),
                           "hi": sliced(l2, nhi, own, settle, faces_g, fallback, Wd)})

    def ttree(k):
        rec = recs[k]
        cmin, cmax = L.hulls[k]
        w = rec["w"]
        RL, RH = root_y(L, k)
        Wd = [b - a for a, b in zip(RL, RH)]

        def go(yL, yH):
            count[0] += 1
            if count[0] > budget:
                raise RuntimeError("budget")
            if all(-w[i] <= yL[i] and yH[i] <= w[i] for i in range(n)):
                return {"I": 1}
            ZL = [max(B[i][0], cmin[i] + yL[i]) for i in range(n)]
            ZH = [min(B[i][1], cmax[i] + yH[i]) for i in range(n)]
            if any(ZL[i] > ZH[i] for i in range(n)):
                return {"E": 0}
            for j in range(n):
                if states.excl_ok(L.ln, j, ZL, ZH):
                    return {"E": j}
            mid, rB = mid_rad(yL, yH)
            cB = [rec["c0"][i] + mid[i] for i in range(n)]
            r = _try_fexcl(L, model, p0, cB, rec["S"], rB, [(i, rec["C"][i]) for i in range(n)], cB)
            if r:
                return {r[0]: r[1], "tags": r[2]}
            j, c = split_of(yL, yH, Wd, [(i, (-w[i], w[i])) for i in range(n)])
            if j is None:
                FAIL_BOX[:] = ["t", yL, yH, cmin, cmax]
                raise RuntimeError("tracked tree: box below hmin")
            h1 = list(yH); h1[j] = c
            l2 = list(yL); l2[j] = c
            return {"split": {"node": j, "at": c}, "lo": go(yL, h1), "hi": go(l2, yH)}

        if order != "slice":
            return go(RL, RH)

        def own(yL, yH, i):
            ZL = [max(B[q][0], cmin[q] + yL[q]) for q in range(n)]
            ZH = [min(B[q][1], cmax[q] + yH[q]) for q in range(n)]
            if any(ZL[q] > ZH[q] for q in range(n)):
                return {"E": i}
            if states.excl_ok(L.ln, i, ZL, ZH):
                return {"E": i}
            mid, rB = mid_rad(yL, yH)
            cB = [rec["c0"][q] + mid[q] for q in range(n)]
            r = _own_row(L, model, p0, cB, rec["S"], rB, i, cB)
            return {r[0]: r[1], "tags": r[2]} if r else None

        def settle(yL, yH):
            if all(-w[q] <= yL[q] and yH[q] <= w[q] for q in range(n)):
                return {"I": 1}
            ZL = [max(B[q][0], cmin[q] + yL[q]) for q in range(n)]
            ZH = [min(B[q][1], cmax[q] + yH[q]) for q in range(n)]
            if any(ZL[q] > ZH[q] for q in range(n)):
                return {"E": 0}
            for j in range(n):
                if states.excl_ok(L.ln, j, ZL, ZH):
                    return {"E": j}
            mid, rB = mid_rad(yL, yH)
            cB = [rec["c0"][q] + mid[q] for q in range(n)]
            r = _try_fexcl(L, model, p0, cB, rec["S"], rB, [(q, rec["C"][q]) for q in range(n)], cB)
            return {r[0]: r[1], "tags": r[2]} if r else None

        return sliced(RL, RH, own, settle, (-w[gi], w[gi]), go, Wd)

    def atree():
        Wd = [b - a for a, b in B]
        NL = [[L.hulls[k][0][i] - recs[k]["w"][i] - recs[k]["extLo"][i] for i in range(n)] for k in range(len(recs))]
        NH = [[L.hulls[k][1][i] + recs[k]["w"][i] + recs[k]["extHi"][i] for i in range(n)] for k in range(len(recs))]
        S0 = [[0] * (m + 1) for _ in range(n)]
        Krows = [([k, i], recs[k]["C"][i]) for k in range(len(recs)) for i in range(n)]

        def go(YL, YH):
            count[0] += 1
            if count[0] > budget:
                raise RuntimeError("budget")
            for k in range(len(recs)):
                if all(NL[k][i] <= YL[i] and YH[i] <= NH[k][i] for i in range(n)):
                    return {"D": k}
            for j in range(n):
                if states.excl_ok(L.ln, j, YL, YH):
                    return {"E": j}
            mid, rB = mid_rad(YL, YH)
            r = _try_fexcl(L, model, p0, mid, S0, rB, Krows, mid)
            if r:
                return {r[0]: r[1], "tags": r[2]}
            faces = [(i, tuple(NL[k][i] for k in range(len(recs))) + tuple(NH[k][i] for k in range(len(recs))))
                     for i in range(n)]
            j, c = split_of(YL, YH, Wd, faces)
            if j is None:
                FAIL_BOX[:] = ["a", YL, YH]
                raise RuntimeError("absolute tree: box below hmin")
            h1 = list(YH); h1[j] = c
            l2 = list(YL); l2[j] = c
            return {"split": {"node": j, "at": c}, "lo": go(YL, h1), "hi": go(l2, YH)}

        if order != "slice":
            return go([b[0] for b in B], [b[1] for b in B])

        def own(YL, YH, i):
            if states.excl_ok(L.ln, i, YL, YH):
                return {"E": i}
            mid, rB = mid_rad(YL, YH)
            r = _own_row(L, model, p0, mid, S0, rB, i, mid)
            return {r[0]: r[1], "tags": r[2]} if r else None

        def settle(YL, YH):
            for k in range(len(recs)):
                if all(NL[k][q] <= YL[q] and YH[q] <= NH[k][q] for q in range(n)):
                    return {"D": k}
            for j in range(n):
                if states.excl_ok(L.ln, j, YL, YH):
                    return {"E": j}
            mid, rB = mid_rad(YL, YH)
            r = _try_fexcl(L, model, p0, mid, S0, rB, Krows, mid)
            return {r[0]: r[1], "tags": r[2]} if r else None

        fg = tuple(NL[k][gi] for k in range(len(recs))) + tuple(NH[k][gi] for k in range(len(recs)))
        return sliced([b[0] for b in B], [b[1] for b in B], own, settle, fg, go, Wd)

    try:
        tts = [ttree(k) for k in range(len(recs))]
        at = atree()
    except RuntimeError as ex:
        return None, str(ex)
    return {"states": recs, "ttrees": tts, "atree": at}, count[0]


def produce(net, rg, time_cap=480.0, budget=200000, log=None):
    """Breadth-first parameter splitting (widest drift share first); RuntimeError/TimeoutError if
    it cannot finish. Returns (tree, stats)."""
    from . import states_search
    st = chk.Settings()
    B, W = states.statement(net, rg)
    rg0, _ = states.min_spec(net, rg, B)
    root = chk.root_box(net, rg)
    model = numeric.Model(net, rg0)
    t0 = time.time()
    stats = dict(leaves=0, nodes=0, fails={})

    def build(box, depth):
        if time.time() - t0 > time_cap:
            raise TimeoutError
        if depth > states.MAX_DEPTH:
            raise RuntimeError("deeper than the split limit")
        leaf, info = build_leaf(net, rg, rg0, box, B, W, st, model, budget=budget)
        if leaf is not None:
            stats["leaves"] += 1
            stats["nodes"] += info
            if log:
                log(f"leaf {stats['leaves']} at depth {depth}")
            return {"leaf": leaf}
        stats["fails"][info] = stats["fails"].get(info, 0) + 1
        lf, _ = search.make_leaf(net, rg0, box, xguess=np.array([(a + b) / 2 / D for a, b in W[0]])) if W else (None, None)
        ok = [j for j, (lo, hi) in enumerate(box) if hi - lo >= 2]
        if not ok:
            raise RuntimeError("cannot split any parameter further")
        if lf is not None:
            per = states_search.motion(rg, box, lf).max(0)
        else:
            per = [(hi - lo) / max(r[1] - r[0], 1) for (lo, hi), r in zip(box, root)]
        j = max(ok, key=lambda j: (per[j], -j))
        lo, hi = box[j]
        mid = (lo + hi) // 2
        b1 = list(box); b1[j] = (lo, mid)
        b2 = list(box); b2[j] = (mid, hi)
        return {"split": {"param": rg.param_names[j], "at": mid},
                "lo": build(b1, depth + 1), "hi": build(b2, depth + 1)}

    tree = build(root, 0)
    stats["wall"] = time.time() - t0
    return tree, stats


def shard_ref():
    """The Python reference check of one shard on its box, `(ok, reason)`: `check_shard`
    (checkSShardAt3) with the box alone at index 0 (states3_cli.check_all's `ref`; DEPRECATED,
    its unit tests only)."""

    def ref(net, rg, B, W, pb, text):
        r = check_shard(net, rg, [pb], 0, text)
        if r.ok:
            return True, ""
        where = f" at {r.path}" if getattr(r, "path", None) else ""
        return False, f"{r.failed}: {r.reason}{where}"
    return ref
