"""Confinement of DC solutions (`NetCheck/Dev/Confine.lean`): producer and `NCF` text; its integer
check is part of the DEPRECATED Python integer checker (decides nothing; the Lean checker
executable is the gate, pyref.py).

Statement: for every parameter point of the ranges, every DC solution in the search box B lies in
the region Rg ⊆ B (Rg differs from B at some node). Certificate: a parameter tree (§7 splits) whose
leaves each carry one node tree over B with leaves
- `R`: the box lies in Rg (RgL_i ≤ YL_i and YH_i ≤ RgH_i at every node);
- the v3 absolute-tree exclusion leaves `E j`, `F j tg`, `U u tg`, `FQ j tg`, `UQ u tg`
  (`states_v3`: absLb box data, union tags 3–5 under ALLOW_UNION, affine or quadratic row).
No state records, so no `D`, `K`, `KQ` (rejected at parse).

Order (the Lean checker's): layout and structure (B, Rg exact, Rg ⊆ B: the caller's `statement`),
confRgOk (lo ≤ hi at every node, Rg ≠ B at some node), then the parameter tree; per leaf the
§14.7 leaf numbers and device rows, then the node tree depth-first, lo before hi.

Tree JSON: ptree := {"split": {"param", "at"}, "lo", "hi"} | {"leaf": ntree};
ntree := {"split": {"node", "at"}, "lo", "hi"} | {"R": 1} | {"E": j} | {"F": j, "tags"} |
{"U": u, "tags"} | {"FQ": j, "tags"} | {"UQ": u, "tags"}.

Producer (untrusted floats): node splits at the region's faces first, then the widest node
weighted by NODE_PRI (the output node's neighbours first: for beta_mult_startup_pd X, then P);
rows E, F, U (local float J⁻¹), and FQ/UQ on boxes narrower than QMAX of B; on failure (or past
the node budget) the parameter leaf is split, breadth-first, the widest relative range weighted by
PARAM_WT.
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import time

import numpy as np

from . import check as chk
from . import numeric, states, states_v3
from .fixed import D

MAGIC = "NCF"
NODE_PRI = {"X": 8.0, "P": 4.0}
PARAM_WT = {"T": 8.0}       # temperature first: θ(T) and vt(T) move every device current together
QMAX = 0.02


class ConfineResult:
    def __init__(self):
        self.ok, self.failed, self.reason, self.path, self.leaves, self.xnodes = False, "", "", "", 0, 0


def conf_rg_ok(B, Rg):
    """confRgOk on fixed-point pairs: lo ≤ hi at every node and Rg ≠ B at some node; plus the
    structure items the caller's statement already enforces (lengths, Rg ⊆ B)."""
    if len(B) != len(Rg):
        return False
    if any(lo > hi for lo, hi in Rg):
        return False
    if any(r[0] < b[0] or r[1] > b[1] for r, b in zip(Rg, B)):
        return False
    return any(tuple(r) != tuple(b) for r, b in zip(Rg, B))


# ------------------------------------------------------------------ check

def _leaf_check(L, t, YL, YH, Rg, depth, path, cnt):
    n = len(L.net.nodes)
    m = len(L.rg.param_names)
    cnt[0] += 1
    if depth > states.MAX_DEPTH:
        return "xsplit", f"{path}: too deep"
    if type(t) is not dict:
        return "structure", f"{path}: node"
    if "split" in t:
        i, c = t["split"].get("node"), t["split"].get("at")
        if type(i) is not int or not 0 <= i < n or type(c) is not int or not YL[i] <= c <= YH[i]:
            return "xsplit", path
        h1 = list(YH); h1[i] = c
        l2 = list(YL); l2[i] = c
        return (_leaf_check(L, t["lo"], YL, h1, Rg, depth + 1, path + "0", cnt)
                or _leaf_check(L, t["hi"], l2, YH, Rg, depth + 1, path + "1", cnt))
    if "R" in t:
        ok = all(Rg[i][0] <= YL[i] and YH[i] <= Rg[i][1] for i in range(n))
        return "" if ok else ("region", path)
    if "E" in t:
        j = t["E"]
        if type(j) is not int or not 0 <= j < n:
            return "structure", path
        return "" if states.excl_ok(L.ln, j, YL, YH) else ("excl", path)
    xk = states_v3._xkey(t)
    if xk and xk[0] in ("F", "U"):
        base, key, quad = xk
        mid, rB = states_v3.mid_rad(YL, YH)
        S0 = [[0] * (m + 1) for _ in range(n)]
        if base == "U":
            u = t[key]
            if type(u) is not list or len(u) != n or any(type(x) is not int for x in u):
                return "structure", path
        else:
            j = t[key]
            if type(j) is not int or not 0 <= j < n:
                return "structure", path
            u = states_v3.unit_row(n, j)
        f = states_v3.fexcl_check(L, mid, S0, rB, t.get("tags"), u, quad)
        return (f[0], f"{path}: {f[1]}") if f else ""
    return "structure", f"{path}: unknown leaf"


@_pyref_entry
def check(net, rg, tree, B, Rg, st=None):
    """The confinement check of a parsed tree; never raises (fail closed). B, Rg: fixed-point
    pairs in node order (the caller's `statement`)."""
    res = ConfineResult()
    st = st or chk.Settings()
    try:
        why = chk.plain_vals(net, rg)
        if why:
            res.failed, res.reason = "structure", why
            return res
        if not conf_rg_ok(B, Rg):
            res.failed, res.reason = "structure", "region (confRgOk)"
            return res
        rg0, _ = states.min_spec(net, rg, B)
        stack = [(tree, chk.root_box(net, rg), "", 0)]
        cnt = [0]
        while stack:
            t, box, path, depth = stack.pop()
            if depth > states.MAX_DEPTH:
                res.failed, res.reason, res.path = "split", f"{path}: too deep", path
                return res
            if type(t) is dict and "split" in t:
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
            if type(t) is not dict or "leaf" not in t:
                res.failed, res.reason, res.path = "structure", f"{path}: parameter leaf", path
                return res
            L = states_v3.Leaf3(net, rg, rg0, box, B, [], st)
            f = _leaf_check(L, t["leaf"], [b[0] for b in B], [b[1] for b in B], Rg, 0, path + "/", cnt)
            res.leaves += 1
            if f:
                res.failed, res.reason, res.path = f[0], f[1], path
                return res
        res.xnodes = cnt[0]
        res.ok = True
        return res
    except Exception as ex:
        res.failed, res.reason = "structure", f"input the check cannot evaluate: {type(ex).__name__}: {ex}"
        return res


# ------------------------------------------------------------------ NCF text

def to_text(tree, net, rg):
    out = [MAGIC, str(len(net.nodes)), str(len(net.mos))]

    def nt(t):
        if "split" in t:
            out.extend(["S", str(t["split"]["node"]), str(t["split"]["at"])])
            nt(t["lo"]); nt(t["hi"])
        elif "R" in t:
            out.append("R")
        elif "E" in t:
            out.extend(["E", str(t["E"])])
        else:
            base, key, _ = states_v3._xkey(t)
            out.extend([key] + ([str(t[key])] if base == "F" else [str(x) for x in t[key]]))
            out.extend(str(x) for x in t["tags"])

    def pt(t):
        if "split" in t:
            out.extend(["S", str(rg.param_names.index(t["split"]["param"])), str(t["split"]["at"])])
            pt(t["lo"]); pt(t["hi"])
        else:
            out.append("P")
            nt(t["leaf"])

    pt(tree)
    return " ".join(out) + "\n"


def from_text(s, net, rg):
    """NCF text → tree, or None if malformed (token rules of §8.1; D, K, KQ rejected)."""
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
        n, nm = num(True), num(True)

        def xtags():
            tg = [num(True) for _ in range(nm)]
            if any(x == 6 or x > 7 for x in tg):     # 0–5, and 7 row-local (§14.15.8)
                raise ValueError
            return tg

        def nt(depth):
            if depth > states.MAX_DEPTH:
                raise ValueError
            t = tok()
            if t == "S":
                nd, at = num(True), num()
                return {"split": {"node": nd, "at": at}, "lo": nt(depth + 1), "hi": nt(depth + 1)}
            if t == "R":
                return {"R": 1}
            if t == "E":
                return {"E": num(True)}
            if t in ("F", "FQ"):
                return {t: num(True), "tags": xtags()}
            if t in ("U", "UQ"):
                return {t: [num() for _ in range(n)], "tags": xtags()}
            raise ValueError          # D, K, KQ and anything else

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
            return {"leaf": nt(0)}

        out = pt(0)
        return out if pos[0] == len(toks) else None
    except ValueError:
        return None


# ------------------------------------------------------------------ producer (untrusted, floats)

def node_tree(net, rg, rg0, box, B, Rg, st, model, budget=200000, hmin=1e-6, fail=None):
    """(ntree, nodes) or (None, reason)."""
    n = len(net.nodes)
    L = states_v3.Leaf3(net, rg, rg0, box, B, [], st)
    p0 = np.array([(lo + hi) // 2 for lo, hi in box], float) / D
    S0 = [[0] * (len(rg.param_names) + 1) for _ in range(n)]
    Wd = [max(1, hi - lo) for lo, hi in B]
    pri = [NODE_PRI.get(nd, 1.0) for nd in net.nodes]
    cnt = [0]

    def go(YL, YH):
        cnt[0] += 1
        if cnt[0] > budget:
            raise RuntimeError("budget")
        if all(Rg[i][0] <= YL[i] and YH[i] <= Rg[i][1] for i in range(n)):
            return {"R": 1}
        for j in range(n):
            if states.excl_ok(L.ln, j, YL, YH):
                return {"E": j}
        for i in range(n):                        # a region face inside the box: split there
            for c in Rg[i]:
                if YL[i] < c < YH[i] and Rg[i] != tuple(B[i]):
                    h1 = list(YH); h1[i] = c
                    l2 = list(YL); l2[i] = c
                    return {"split": {"node": i, "at": c}, "lo": go(YL, h1), "hi": go(l2, YH)}
        mid, rB = states_v3.mid_rad(YL, YH)
        old = states_v3.QUAD_ROWS
        states_v3.QUAD_ROWS = max((YH[i] - YL[i]) / Wd[i] for i in range(n)) < QMAX
        try:
            r = states_v3._try_fexcl(L, model, p0, mid, S0, rB, [], mid)
        finally:
            states_v3.QUAD_ROWS = old
        if r:
            return {r[0]: r[1], "tags": r[2]}
        wn = [(YH[i] - YL[i]) / Wd[i] for i in range(n)]
        j = max(range(n), key=lambda i: (wn[i] * pri[i], -i))
        if wn[j] < hmin:
            if fail is not None:
                fail[:] = [list(YL), list(YH)]
            raise RuntimeError("box below hmin")
        c = (YL[j] + YH[j]) // 2
        h1 = list(YH); h1[j] = c
        l2 = list(YL); l2[j] = c
        return {"split": {"node": j, "at": c}, "lo": go(YL, h1), "hi": go(l2, YH)}

    try:
        return go([q[0] for q in B], [q[1] for q in B]), cnt[0]
    except RuntimeError as ex:
        return None, str(ex)


def produce(net, rg, B, Rg, time_cap=900.0, budget=16000, log=None):
    """Breadth-first parameter splitting until every leaf's node tree closes. Returns (tree, stats);
    TimeoutError past time_cap, RuntimeError if a parameter cannot be split further."""
    st = chk.Settings()
    rg0, _ = states.min_spec(net, rg, B)
    model = numeric.Model(net, rg0)
    root = chk.root_box(net, rg)
    t0 = time.time()
    stats = dict(leaves=0, nodes=0, fails={})
    tree = {"box": root}
    queue = [tree]
    while queue:
        if time.time() - t0 > time_cap:
            raise TimeoutError(f"time cap: {stats['leaves']} leaves closed, {len(queue)} open")
        node = queue.pop(0)
        box = node.pop("box")
        nt, info = node_tree(net, rg, rg0, box, B, Rg, st, model, budget)
        if nt is not None:
            node["leaf"] = nt
            stats["leaves"] += 1
            stats["nodes"] += info
            if log:
                log(f"leaf {stats['leaves']}: {info} nodes")
            continue
        stats["fails"][info] = stats["fails"].get(info, 0) + 1
        ok = [j for j, (lo, hi) in enumerate(box) if hi - lo >= 2]
        if not ok:
            raise RuntimeError("cannot split any parameter further")
        j = max(ok, key=lambda j: (PARAM_WT.get(rg.param_names[j], 1.0) * (box[j][1] - box[j][0])
                                   / max(root[j][1] - root[j][0], 1), -j))
        lo, hi = box[j]
        mid = (lo + hi) // 2
        b1 = list(box); b1[j] = (lo, mid)
        b2 = list(box); b2[j] = (mid, hi)
        lo_n, hi_n = {"box": b1}, {"box": b2}
        node["split"] = {"param": rg.param_names[j], "at": mid}
        node["lo"], node["hi"] = lo_n, hi_n
        queue += [lo_n, hi_n]
    stats["wall"] = time.time() - t0
    return _ordered(tree), stats


def _ordered(t):
    """Key order split/lo/hi (the dict was filled in place)."""
    if "split" in t:
        return {"split": t["split"], "lo": _ordered(t["lo"]), "hi": _ordered(t["hi"])}
    return {"leaf": t["leaf"]}
