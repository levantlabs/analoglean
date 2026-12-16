"""Measurement only (no spec, no Lean contract): a "slope-existence" variant of the states
check, kept for comparison. Not used by `check_states`, the producer or the CLI.

Per parameter leaf (box P, θ bounds as §14.5) and per state k a record (c0, S, C, wide), no §6
DC record, no region tags, no minimal spec:
- centre c(p) = LeafCert.centre: c0 + Σ_j S_ij·(p_j − p0_j)/D + Sθ_i·(θ − θm)/D (§14.5), hull
  [cmin, cmax] by `LeafNums.centre_hull` (exact, floor/ceil); S = 0 gives a constant centre;
- region box H = [cmin − wide, cmax + wide] (§14.8), per-terminal slope bounds [Slo, Shi] on H by
  the mvt rule (§14.8.3–4; no orientation on H is a rejection);
- B = |I − C·(Slo+Shi)/2| + |C|·(Shi−Slo)/2 entrywise, as the exact integers M = 2·D²·B (§14.8.5);
- residual at the centre: F(x, p) for x ∈ [cmin, cmax], p ∈ P, enclosed row by row by the §14.7
  row interval [Flo_i, Fhi_i] on the node box [cmin, cmax] (corner rule §14.6: both orientations,
  no region guard at all, outward rounded); then (C·F)_i ∈ [l_i, u_i] with
  u_i = Σ_j max(C_ij·Flo_j, C_ij·Fhi_j), l_i = Σ_j min(...) (exact, scale D²), R_i = max(|l_i|, |u_i|);
- tests (exact integers): window (§14.8.2); contraction Σ_k M_ik·wide_k < 2·D²·wide_i
  (contractOk, §14.8.5); self-map 2·D·R_i + Σ_k M_ik·wide_k ≤ 2·D²·wide_i.

Meaning (to be proved; sketch): for p ∈ P let Bp = c(p) ± wide ⊆ H and T_p(x) = x − C·F(x, p).
For x, y ∈ H, F(x) − F(y) = S_xy·(x − y) with S_xy ∈ [Slo, Shi] (the mvt enclosure), so
|T_p(x) − T_p(y)| ≤ B·|x − y| componentwise; in the norm max_i |v_i|/wide_i this is a contraction
with q = max_i (B·wide)_i / wide_i < 1. For x ∈ Bp: |T_p(x) − c(p)| ≤ |C·F(c(p), p)| + B·wide
≤ wide (self-map; c(p) ∈ [cmin, cmax], so the row intervals enclose F(c(p), p)). Banach on the
closed box Bp: a unique fixed point, and C is non-singular (‖I − C·S‖ < 1), so a unique zero of
F(·, p) in Bp; uniqueness in all of H by `unique_of_netlist2` as today. The node tree (§14.7,
§14.9) is unchanged.
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import time

import numpy as np

from . import numeric, states, states_num
from .fixed import D

D2 = D * D


def m_matrix(C, Slo, Shi, n):
    M = []
    for i in range(n):
        row = []
        for k in range(n):
            mid = sum(C[i][j] * (Slo[j][k] + Shi[j][k]) for j in range(n))
            rad = sum(abs(C[i][j]) * (Shi[j][k] - Slo[j][k]) for j in range(n))
            row.append(abs((2 * D2 if i == k else 0) - mid) + rad)
        M.append(row)
    return M


def residual_bound(ln, C, cmin, cmax):
    """R_i ≥ |(C·F(x, p))_i| for x ∈ [cmin, cmax], p in the leaf (scale D²)."""
    n = len(cmin)
    F = [states.row_interval(ln, j, cmin, cmax) for j in range(n)]
    R = []
    for i in range(n):
        u = sum(max(C[i][j] * F[j][0], C[i][j] * F[j][1]) for j in range(n))
        l = sum(min(C[i][j] * F[j][0], C[i][j] * F[j][1]) for j in range(n))
        R.append(max(abs(u), abs(l)))
    return R


def ratio(ln, rec, win):
    """Untrusted score for the producer: max_i (M·wide + 2·D·R)_i / (2·D²·wide_i) (≤ 1 and the
    window test: the state passes); inf when the window or orientation test fails."""
    n = len(ln.net.nodes)
    w = rec["wide"]
    cmin, cmax = ln.centre_hull(rec)
    if any(win[i][0] > cmin[i] - w[i] or cmax[i] + w[i] > win[i][1] for i in range(n)):
        return float("inf")
    sb = states.slope_bounds(ln, [cmin[i] - w[i] for i in range(n)],
                             [cmax[i] + w[i] for i in range(n)])
    if sb is None:
        return float("inf")
    M = m_matrix(rec["C"], *sb, n)
    R = residual_bound(ln, rec["C"], cmin, cmax)
    return max((sum(M[i][k] * w[k] for k in range(n)) + 2 * D * R[i]) / (2 * D2 * w[i])
               for i in range(n))


def state_check(ln, rec, win):
    """'' or the failure: region-window, region-orient, region-contract, selfmap."""
    n = len(ln.net.nodes)
    w = rec["wide"]
    if any(v <= 0 for v in w):
        return "region-exist"
    cmin, cmax = ln.centre_hull(rec)
    if any(win[i][0] > cmin[i] - w[i] or cmax[i] + w[i] > win[i][1] for i in range(n)):
        return "region-window"
    sb = states.slope_bounds(ln, [cmin[i] - w[i] for i in range(n)],
                             [cmax[i] + w[i] for i in range(n)])
    if sb is None:
        return "region-orient"
    M = m_matrix(rec["C"], *sb, n)
    Mw = [sum(M[i][k] * w[k] for k in range(n)) for i in range(n)]
    if any(not Mw[i] < 2 * D2 * w[i] for i in range(n)):
        return "region-contract"
    R = residual_bound(ln, rec["C"], cmin, cmax)
    if any(2 * D * R[i] + Mw[i] > 2 * D2 * w[i] for i in range(n)):
        return "selfmap"
    return ""


@_pyref_entry
def check_leaf(net, rg, box, leaf, B, W):
    """(failed, reason) or None; the §14.3 statement checks are `states.statement`'s."""
    ln = states.LeafNums(net, rg, box)
    recs = leaf["states"]
    if len(recs) != len(W):
        return "structure", "record count"
    hulls = []
    for k, (rec, win) in enumerate(zip(recs, W)):
        f = state_check(ln, rec, win)
        if f:
            return f, f"state {k}"
        hulls.append(ln.centre_hull(rec))
    res = states.StatesResult(ok=False)
    return states.check_xtree(ln, recs, hulls, leaf["xtree"], [b[0] for b in B],
                              [b[1] for b in B], "x", 0, res)


@_pyref_entry
def check(net, rg, tree):
    """(ok, failed, reason, leaves, xnodes) of a whole tree (parameter splits as §7)."""
    B, W = states.statement(net, rg)
    from . import check as chk
    stack = [(tree, chk.root_box(net, rg))]
    leaves = xnodes = 0
    while stack:
        t, box = stack.pop()
        if "split" in t:
            j = rg.param_names.index(t["split"]["param"])
            at, (lo, hi) = t["split"]["at"], box[j]
            if not lo < at < hi:
                return False, "split", "cut not inside", leaves, xnodes
            b1 = list(box); b1[j] = (lo, at)
            b2 = list(box); b2[j] = (at, hi)
            stack += [(t["hi"], b2), (t["lo"], b1)]
            continue
        f = check_leaf(net, rg, box, t["leaf"], B, W)
        leaves += 1
        xnodes += count_x(t["leaf"]["xtree"])
        if f:
            return False, f[0], f[1], leaves, xnodes
    return True, "", "", leaves, xnodes


def count_x(xt):
    return 1 + (count_x(xt["lo"]) + count_x(xt["hi"]) if "split" in xt else 0)


def size_tokens(tree, n, m):
    """NS1-like token count of the variant (rec = c0, S, C, wide; no w, no tags)."""
    if "split" in tree:
        return 3 + size_tokens(tree["lo"], n, m) + size_tokens(tree["hi"], n, m)
    k = len(tree["leaf"]["states"])
    return 1 + k * (n + n * (m + 1) + n * n + n) + _xtok(tree["leaf"]["xtree"])


def _xtok(xt):
    return 3 + _xtok(xt["lo"]) + _xtok(xt["hi"]) if "split" in xt else 2


def size_bytes(tree, n, m):
    """Exact byte count of the variant's text (same token grammar as NS1 minus w and tags)."""
    out = []

    def xt(t):
        if "split" in t:
            out.extend(["S", "0", str(t["split"]["at"])]); xt(t["lo"]); xt(t["hi"])
        else:
            out.extend(["E" if "excl" in t else "I", "0"])

    def pt(t):
        if "split" in t:
            out.extend(["S", "0", str(t["split"]["at"])]); pt(t["lo"]); pt(t["hi"]); return
        out.append("P")
        for r in t["leaf"]["states"]:
            out.extend(str(v) for v in r["c0"])
            out.extend(str(v) for row in r["S"] for v in row)
            out.extend(str(v) for row in r["C"] for v in row)
            out.extend(str(v) for v in r["wide"])
        xt(t["leaf"]["xtree"])

    pt(tree)
    return len(" ".join(out)) + 1


# ------------------------------------------------------------------ producer (untrusted, floats)

def _float_state(model, p, x0):
    x = states_num.newton(model, x0, p)
    if x is None:
        return None, None, None
    J = states_num._jac(model, x, p)
    m = len(p)
    Fp = np.zeros((model.n, m))
    for j in range(m):
        h = 1e-6 * max(1.0, abs(p[j]))
        pp, pm = p.copy(), p.copy()
        pp[j] += h
        pm[j] -= h
        Fp[:, j] = (states_num.residual(model, x, pp) - states_num.residual(model, x, pm)) / (2 * h)
    try:
        Ji = np.linalg.inv(J)
    except np.linalg.LinAlgError:
        return None, None, None
    return x, Ji, -Ji @ Fp                     # solution, J^-1, dx/dp


def make_record(ln, model, box, win, centre_mode, best=False):
    """A record for the window's state on the parameter box, or (None, dxdp); with best=True
    (rec with the lowest `ratio` over WIDE, that ratio) for split scoring."""
    n, m = model.n, len(box)
    p0i = [(lo + hi) // 2 for lo, hi in box]
    p0 = np.array(p0i, float) / D
    x0 = np.array([(a + b) / 2 for a, b in win]) / D
    x, Ji, dxdp = _float_state(model, p0, x0)
    if x is None or not all(a / D <= xi <= b / D for xi, (a, b) in zip(x, win)):
        return None, None
    S = [[0] * (m + 1) for _ in range(n)]
    if centre_mode == "affine":
        for i in range(n):
            for j in range(m):
                S[i][j] = int(round(dxdp[i, j] * D))
    rec = {"c0": [int(round(v * D)) for v in x], "S": S,
           "C": [[int(round(Ji[i, j] * D)) for j in range(n)] for i in range(n)]}
    from .states_search import WIDE
    if best:
        sc = []
        for r in WIDE:
            rec["wide"] = [int(r * D)] * n
            sc.append((ratio(ln, rec, win), r))
        return None, min(sc)[0]
    for r in WIDE:
        rec["wide"] = [int(r * D)] * n
        if not state_check(ln, rec, win):
            return rec, dxdp
    return None, dxdp


def box_score(net, rg, model, box, W, centre_mode):
    ln = states.LeafNums(net, rg, box)
    worst = 0.0
    for win in W:
        _, sc = make_record(ln, model, box, win, centre_mode, best=True)
        worst = max(worst, sc if sc is not None else float("inf"))
    return worst


def split_choice(net, rg, model, box, W, centre_mode, root):
    """The parameter whose halving lowers the worse half's score most (ties: widest relative)."""
    best = None
    for j, (lo, hi) in enumerate(box):
        if hi - lo < 2:
            continue
        mid = (lo + hi) // 2
        b1 = list(box); b1[j] = (lo, mid)
        b2 = list(box); b2[j] = (mid, hi)
        sc = max(box_score(net, rg, model, b1, W, centre_mode),
                 box_score(net, rg, model, b2, W, centre_mode))
        rel = (hi - lo) / max(root[j][1] - root[j][0], 1)
        key = (sc, -rel)
        if best is None or key < best[0]:
            best = (key, j)
    return best[1] if best else 0


def produce(net, rg, centre_mode="zero", time_cap=480.0, hmin=1e-6, budget=200000):
    from . import check as chk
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
        recs, sens = [], np.zeros(len(box))
        rad = np.array([(hi - lo) / 2 / D for lo, hi in box])
        for win in W:
            rec, dxdp = make_record(ln, model, box, win, centre_mode)
            if dxdp is not None:
                sens = np.maximum(sens, (np.abs(dxdp) * rad).max(0))
            if rec is None:
                break
            recs.append(rec)
        if len(recs) == len(W):
            hulls = [ln.centre_hull(r) for r in recs]
            xt = node_tree(ln, recs, hulls, B, hmin, budget)
            if xt is not None:
                stats["leaves"] += 1
                return {"leaf": {"states": recs, "xtree": xt}}
            stats["tree_fail"] += 1
        else:
            stats["rec_fail"] += 1
        j = split_choice(net, rg, model, box, W, centre_mode, root)
        lo, hi = box[j]
        if hi - lo < 2:
            raise RuntimeError(f"cannot split parameter {rg.param_names[j]} further")
        mid = (lo + hi) // 2
        b1 = list(box); b1[j] = (lo, mid)
        b2 = list(box); b2[j] = (mid, hi)
        stats["splits"] += 1
        return {"split": {"param": rg.param_names[j], "at": mid},
                "lo": build(b1, depth + 1), "hi": build(b2, depth + 1)}

    tree = build(root, 0)
    stats["wall"] = time.time() - t0
    return tree, stats
