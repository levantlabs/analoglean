"""All DC states, v2 (spec §14.14): DEPRECATED Python integer check (decides nothing; the Lean
checker executable is the gate, pyref.py).

v2 replaces the §6 DC record of each state by slope existence: per parameter leaf and state k a
record (c0, C, wide) with a constant centre c0, checked by the window test, the mvt contraction
test on H = [c0 − wide, c0 + wide] and the self-map test with the §14.7 row intervals at c0
(no region tags, no minimal spec). The statement (§14.2–§14.3), the per-leaf numbers (§14.5),
the corner rule (§14.6), excl (§14.7), mvt slopes (§14.8.3–4), inside (§14.9) and the node
tree are v1's (`states.py`). v2 has its own soundness theorem
(`NetSound.States.checkSCert2_sound`); a module names the version it was checked with.

Certificate JSON (`format = "states-2"`): as states-1 with rec := {"c0", "C", "wide"}.
Text (`NS2`):
  cert  := "NS2" n m K ptree
  ptree := "S" dim cut ptree ptree | "P" rec[K] xtree
  rec   := c0[n] C[n·n] wide[n]
  xtree := "S" node cut xtree xtree | "E" node | "I" k
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import time

import numpy as np

from . import check as chk
from . import numeric, states, states_num
from .fixed import D

D2 = D * D
FORMAT = "states-2"
MAGIC = "NS2"
FAILURES = ("structure", "split", "region-exist", "region-window", "region-orient",
            "region-contract", "region-selfmap", "xsplit", "excl", "inside")


def m_matrix(C, Slo, Shi, n):
    """§14.8.5: M = 2·D²·B (exact)."""
    M = []
    for i in range(n):
        row = []
        for k in range(n):
            mid = sum(C[i][j] * (Slo[j][k] + Shi[j][k]) for j in range(n))
            rad = sum(abs(C[i][j]) * (Shi[j][k] - Slo[j][k]) for j in range(n))
            row.append(abs((2 * D2 if i == k else 0) - mid) + rad)
        M.append(row)
    return M


def residual_bound(ln, C, c0):
    """§14.14.4: R_i ≥ |(C·F(c0, p))_i| over the leaf (scale D²), from the §14.7 row intervals
    on the thin node box [c0, c0]."""
    n = len(c0)
    F = [states.row_interval(ln, j, c0, c0) for j in range(n)]
    R = []
    for i in range(n):
        u = sum(max(C[i][j] * F[j][0], C[i][j] * F[j][1]) for j in range(n))
        lo = sum(min(C[i][j] * F[j][0], C[i][j] * F[j][1]) for j in range(n))
        R.append(max(abs(u), abs(lo)))
    return R


def state_check(ln, rec, win):
    """§14.14.3 for one state: '' or the failure name."""
    n = len(ln.net.nodes)
    c0, w, C = rec["c0"], rec["wide"], rec["C"]
    if any(v <= 0 for v in w):
        return "region-exist"
    if any(win[i][0] > c0[i] - w[i] or c0[i] + w[i] > win[i][1] for i in range(n)):
        return "region-window"
    sb = states.slope_bounds(ln, [c0[i] - w[i] for i in range(n)], [c0[i] + w[i] for i in range(n)])
    if sb is None:
        return "region-orient"
    M = m_matrix(C, *sb, n)
    Mw = [sum(M[i][k] * w[k] for k in range(n)) for i in range(n)]
    if any(not Mw[i] < 2 * D2 * w[i] for i in range(n)):
        return "region-contract"
    R = residual_bound(ln, C, c0)
    if any(2 * D * R[i] + Mw[i] > 2 * D2 * w[i] for i in range(n)):
        return "region-selfmap"
    return ""


def _shape_ok(rec, n):
    ints = lambda v: type(v) is list and len(v) == n and all(type(x) is int for x in v)
    return (type(rec) is dict and set(rec) == {"c0", "C", "wide"} and ints(rec["c0"])
            and ints(rec["wide"]) and type(rec["C"]) is list and len(rec["C"]) == n
            and all(ints(r) for r in rec["C"]))


@_pyref_entry
def check_param_leaf(net, rg, box, leaf, B, W, path, res):
    """§14.14.5 for one parameter leaf: (failed, reason) or None."""
    n = len(net.nodes)
    tlo, thi = box[rg.param_names.index("T")]
    if not tlo > 0:
        return "structure", f"{path}: the leaf's lowest temperature must be > 0"
    try:
        ln = states.LeafNums(net, rg, box)
    except (states.StatesError, ValueError) as ex:
        return "structure", f"{path}: theta certificate: {ex}"
    if not chk.theta_cert_ok(ln.thL, ln.thH, tlo, thi, chk.from_ratio_dn(*rg.t0)):
        return "structure", f"{path}: theta certificate fails"
    recs = leaf.get("states") if type(leaf) is dict else None
    if type(recs) is not list or len(recs) != len(W):
        return "structure", f"{path}: expected {len(W)} state records"
    if not all(states.dev_ok(dv) for dv in ln.dev):
        return "structure", (f"{path}: a MOS fails §14.3 item 6 (kL, lL, eL >= 0, and the "
                             "device model's own conditions, its STATES_V2.ok)")
    hulls = []
    for k, (rec, win) in enumerate(zip(recs, W)):
        if not _shape_ok(rec, n):
            return "structure", f"{path}: state {k}: record of the wrong shape"
        f = state_check(ln, rec, win)
        if f:
            return f, f"{path}: state {k}"
        hulls.append((rec["c0"], rec["c0"]))
    return states.check_xtree(ln, recs, hulls, leaf.get("xtree"), [b[0] for b in B],
                              [b[1] for b in B], path + "/x", 0, res)


@_pyref_entry
def check_states(net, rg, tree):
    """The v2 check of a parsed tree; never raises (fail closed)."""
    try:
        return _check(net, rg, tree)
    except Exception as ex:
        return states.StatesResult(ok=False, failed="structure",
                                   reason=f"input the check cannot evaluate: {type(ex).__name__}: {ex}")


def _check(net, rg, tree):
    res = states.StatesResult(ok=False)
    from .check import plain_vals
    if plain_vals(net, rg):                  # spec §16.6
        res.failed, res.reason = "structure", plain_vals(net, rg)
        return res
    try:
        B, W = states.statement(net, rg)
    except states.StatesError as ex:
        res.failed, res.reason = "structure", str(ex)
        return res
    stack = [(tree, chk.root_box(net, rg), "", 0)]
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
        f = check_param_leaf(net, rg, box, t.get("leaf"), B, W, path, res)
        res.leaves += 1
        if f:
            res.failed, res.reason, res.path = f[0], f[1], path
            return res
    res.ok = True
    return res


# ------------------------------------------------------------------ NS2 text

def to_text(tree, net, rg, K=None):
    n, m = len(net.nodes), len(rg.param_names)
    nodes = {nd: i for i, nd in enumerate(net.nodes)}
    K = len(rg.states.windows) if K is None else K
    out = [MAGIC, str(n), str(m), str(K)]

    def xt(t):
        if "split" in t:
            out.extend(["S", str(nodes[t["split"]["node"]]), str(t["split"]["at"])])
            xt(t["lo"]); xt(t["hi"])
        elif "excl" in t:
            out.extend(["E", str(nodes[t["excl"]])])
        else:
            out.extend(["I", str(t["inside"])])

    def pt(t):
        if "split" in t:
            out.extend(["S", str(rg.param_names.index(t["split"]["param"])), str(t["split"]["at"])])
            pt(t["lo"]); pt(t["hi"])
            return
        out.append("P")
        for r in t["leaf"]["states"]:
            out.extend(str(v) for v in r["c0"])
            out.extend(str(v) for row in r["C"] for v in row)
            out.extend(str(v) for v in r["wide"])
        xt(t["leaf"]["xtree"])

    pt(tree)
    return " ".join(out) + "\n"


def from_text(s, net, rg):
    """NS2 text → tree (names), or None if malformed (the same token rules as NS1)."""
    toks = s.split()
    pos = [0]
    nodes, params = list(net.nodes), list(rg.param_names)
    name = lambda xs, i, what: xs[i] if i < len(xs) else f"<{what} {i}>"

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
        n, m, K = num(True), num(True), num(True)

        def xt(depth):
            if depth > states.MAX_DEPTH:
                raise ValueError
            t = tok()
            if t == "S":
                nd, at = num(True), num()
                return {"split": {"node": name(nodes, nd, "node"), "at": at},
                        "lo": xt(depth + 1), "hi": xt(depth + 1)}
            if t == "E":
                return {"excl": name(nodes, num(True), "node")}
            if t == "I":
                return {"inside": num(True)}
            raise ValueError

        def pt(depth):
            if depth > states.MAX_DEPTH:
                raise ValueError
            t = tok()
            if t == "S":
                d, at = num(True), num()
                return {"split": {"param": name(params, d, "param"), "at": at},
                        "lo": pt(depth + 1), "hi": pt(depth + 1)}
            if t != "P":
                raise ValueError
            recs = []
            for _ in range(K):
                c0 = [num() for _ in range(n)]
                C = [[num() for _ in range(n)] for _ in range(n)]
                wide = [num() for _ in range(n)]
                recs.append({"c0": c0, "C": C, "wide": wide})
            return {"leaf": {"states": recs, "xtree": xt(0)}}

        tree = pt(0)
        if pos[0] != len(toks):
            return None
        return tree
    except ValueError:
        return None


def count_x(xt):
    return 1 + (count_x(xt["lo"]) + count_x(xt["hi"]) if "split" in xt else 0)


def xnodes(tree):
    if "split" in tree:
        return xnodes(tree["lo"]) + xnodes(tree["hi"])
    return count_x(tree["leaf"]["xtree"])


# ------------------------------------------------------------------ producer (untrusted, floats)

def _float_state(model, p, x0):
    x = states_num.newton(model, x0, p)
    if x is None:
        return None, None
    try:
        return x, np.linalg.inv(states_num._jac(model, x, p))
    except np.linalg.LinAlgError:
        return None, None


def _ratio(ln, rec, win):
    """Untrusted score: max_i (M·wide + 2·D·R)_i / (2·D²·wide_i); inf if window/orientation fail."""
    n = len(ln.net.nodes)
    c0, w = rec["c0"], rec["wide"]
    if any(win[i][0] > c0[i] - w[i] or c0[i] + w[i] > win[i][1] for i in range(n)):
        return float("inf")
    sb = states.slope_bounds(ln, [c0[i] - w[i] for i in range(n)], [c0[i] + w[i] for i in range(n)])
    if sb is None:
        return float("inf")
    M = m_matrix(rec["C"], *sb, n)
    R = residual_bound(ln, rec["C"], c0)
    return max((sum(M[i][k] * w[k] for k in range(n)) + 2 * D * R[i]) / (2 * D2 * w[i])
               for i in range(n))


def make_record(ln, model, box, win, best=False):
    from .states_search import WIDE
    n = model.n
    p0 = np.array([(lo + hi) // 2 for lo, hi in box], float) / D
    x, Ji = _float_state(model, p0, np.array([(a + b) / 2 for a, b in win]) / D)
    if x is None or not all(a / D <= xi <= b / D for xi, (a, b) in zip(x, win)):
        return (None, float("inf")) if best else None
    rec = {"c0": [int(round(v * D)) for v in x],
           "C": [[int(round(Ji[i, j] * D)) for j in range(n)] for i in range(n)]}
    if best:
        sc = float("inf")
        for r in WIDE:
            rec["wide"] = [int(r * D)] * n
            sc = min(sc, _ratio(ln, rec, win))
        return None, sc
    for r in WIDE:
        rec["wide"] = [int(r * D)] * n
        if not state_check(ln, rec, win):
            return dict(rec)
    return None


def _box_score(net, rg, model, box, W):
    ln = states.LeafNums(net, rg, box)
    return max(make_record(ln, model, box, win, best=True)[1] for win in W) if W else 0.0


def _split_choice(net, rg, model, box, W, root):
    best = None
    for j, (lo, hi) in enumerate(box):
        if hi - lo < 2:
            continue
        mid = (lo + hi) // 2
        b1 = list(box); b1[j] = (lo, mid)
        b2 = list(box); b2[j] = (mid, hi)
        sc = max(_box_score(net, rg, model, b1, W), _box_score(net, rg, model, b2, W))
        key = (sc, -(hi - lo) / max(root[j][1] - root[j][0], 1))
        if best is None or key < best[0]:
            best = (key, j)
    if best is None:
        raise RuntimeError("cannot split any parameter further")
    return best[1]


def produce(net, rg, time_cap=480.0, hmin=1e-6, budget=200000, log=None):
    from .states_search import node_tree
    B, W = states.statement(net, rg)
    root = chk.root_box(net, rg)
    model = numeric.Model(net, rg)
    t0 = time.time()
    stats = dict(leaves=0, splits=0, rec_fail=0, tree_fail=0)

    def build(box, depth):
        if time.time() - t0 > time_cap:
            raise TimeoutError
        if depth > states.MAX_DEPTH:
            raise RuntimeError("deeper than the split limit")
        ln = states.LeafNums(net, rg, box)
        recs = []
        for win in W:
            rec = make_record(ln, model, box, win)
            if rec is None:
                break
            recs.append(rec)
        if len(recs) == len(W):
            xt = node_tree(ln, recs, [(r["c0"], r["c0"]) for r in recs], B, hmin, budget)
            if xt is not None:
                stats["leaves"] += 1
                if log:
                    log(f"leaf {stats['leaves']} at depth {depth}")
                return {"leaf": {"states": recs, "xtree": xt}}
            stats["tree_fail"] += 1
        else:
            stats["rec_fail"] += 1
        j = _split_choice(net, rg, model, box, W, root)
        lo, hi = box[j]
        mid = (lo + hi) // 2
        b1 = list(box); b1[j] = (lo, mid)
        b2 = list(box); b2[j] = (mid, hi)
        stats["splits"] += 1
        return {"split": {"param": rg.param_names[j], "at": mid},
                "lo": build(b1, depth + 1), "hi": build(b2, depth + 1)}

    tree = build(root, 0)
    stats["wall"] = time.time() - t0
    return tree, stats
