"""Slice producer for the UGF check (docs/net-checker-spec.md §13): untrusted, floats.

For each leaf of a gain cover (search.build with [spec.gain]) it chooses the slice list
0 = ω_0 < … < ω_m (integers, rad/s, ω_m ≥ 2·3.1416·f) greedily from left to right with a float
method A that aims at the integer tube of §13.6 (contraction q·64/65, |T|² ≥ 1 + margin), then
confirms every slice with the integer check (freq.slice_check); a slice the integers reject is
halved. A leaf with no slice list (a slice would have to shrink below ratio 1 + 1e-6) is split
at the middle of its widest relative coordinate, each half gets a DC leaf (search.try_box) and
gain data (gain_search.make_gain), and the halves are processed in turn.
"""
import dataclasses
import math
from fractions import Fraction

import numpy as np

from . import check, freq, gain_search, search
from .fixed import D

MARGIN = 1.02                  # float |T|² target
QF = freq.QN / freq.QD * freq.INFL[1] / freq.INFL[0]
MAX_DEPTH = 12


class FloatSys:
    """Float view of the leaf's (M, r) forms (centre, coefficients, remainder), µS."""

    def __init__(self, M, r, n, Lt):
        self.n = n
        self.Mc = np.zeros((n, n)); self.Ma = np.zeros((Lt, n, n)); self.Mr = np.zeros((n, n))
        for (i, k), f in M.items():
            self.Mc[i, k] = f.c / D
            self.Ma[:len(f.a), i, k] = np.array(f.a, float) / D
            self.Mr[i, k] = f.r / D
        self.rc = np.array([f.c / D for f in r])
        self.ra = np.zeros((Lt, n))
        for i, f in enumerate(r):
            self.ra[:len(f.a), i] = np.array(f.a, float) / D
        self.rr = np.array([f.r / D for f in r])


def float_t2lo(fs, C, sigma, o, wa, wb, Cr=None):
    """Lower bound of |T|² over the slice by float method A (None if it fails); Cr (S2) the
    radius of C, entering as wb·Cr in the remainder of the ωC blocks."""
    n = fs.n
    w0, dw = (wa + wb) / 2, (wb - wa) / 2
    Z = np.zeros((n, n))
    Ac = np.block([[fs.Mc, -w0 * C], [w0 * C, fs.Mc]])
    Lt = fs.Ma.shape[0]
    Aa = np.zeros((Lt + 1, 2 * n, 2 * n))
    Aa[:Lt, :n, :n] = fs.Ma; Aa[:Lt, n:, n:] = fs.Ma
    Aa[Lt] = dw * np.block([[Z, -C], [C, Z]])
    Ar = np.block([[fs.Mr, Z], [Z, fs.Mr]])
    if Cr is not None:
        Ar[n:, :n] += wb * Cr
        Ar[:n, n:] += wb * Cr
    bc = np.concatenate([fs.rc, np.zeros(n)])
    ba = np.zeros((Lt + 1, 2 * n)); ba[:Lt, :n] = fs.ra
    br = np.concatenate([fs.rr, np.zeros(n)])
    try:
        K = np.linalg.inv(Ac)
    except np.linalg.LinAlgError:
        return None
    xt = K @ bc
    B = np.abs(np.eye(2 * n) - K @ Ac) + np.abs(np.einsum("ij,kjl->kil", K, Aa)).sum(0) \
        + np.abs(K) @ Ar
    R = np.abs(K @ (Ac @ xt - bc)) + np.abs(np.einsum("ij,kj->ki", K, Aa @ xt - ba)).sum(0) \
        + np.abs(K) @ (Ar @ np.abs(xt) + br)
    try:
        w = np.linalg.solve(QF * np.eye(2 * n) - B, R + 1e-9 * R.max() + 1e-300)
    except np.linalg.LinAlgError:
        return None
    if np.any(w <= 0) or np.any(B @ w > QF * w) or np.any(B @ w + R > w):
        return None

    def dist(c, r_):
        return 0.0 if c - r_ <= 0 <= c + r_ else min(abs(c - r_), abs(c + r_))
    return dist(sigma * xt[o], w[o]) ** 2 + dist(sigma * xt[n + o], w[n + o]) ** 2


def w_end(f):
    """Smallest integer ω_m with ω_m·10000·fd ≥ 2·31416·fn (§13.3)."""
    fn, fd = f
    return -((-2 * freq.PI_HI[0] * fn) // (freq.PI_HI[1] * fd))


def leaf_slices(net, rg, leaf, Cq=None, Cf=None, stats=None):
    """The slice list of one leaf ([ω_1, …]) or None. Capacitances per leaf (its region tags,
    §13.10); `Cq`, `Cf` are ignored (kept for callers)."""
    Cq, Cqr = freq.leaf_caps(net, rg, leaf)
    Cf = np.array([[float(c) for c in row] for row in Cq])
    Crf = np.array([[float(c) for c in row] for row in Cqr])
    if not Crf.any():
        Crf = None
    sysd = freq.leaf_system(net, rg, leaf)
    if isinstance(sysd, str):
        return None
    M, r, sigma, o, Lt = sysd
    n = len(net.nodes)
    fs = FloatSys(M, r, n, Lt)
    top = w_end(rg.ugf.f)
    out, lo, ratio, h = [], 0, 2.0, max(1, top // 10**4)
    while lo < top:
        hi = min(top, max(lo + 1, int(lo * ratio)) if lo > 0 else h)
        while True:
            t2 = float_t2lo(fs, Cf, sigma, o, lo, hi, Crf)
            ok = t2 is not None and t2 >= MARGIN
            if ok:
                sr = freq.slice_check(M, r, sigma, o, Cq, n, Lt, lo, hi, Cqr)
                if stats is not None:
                    stats["int"] = stats.get("int", 0) + 1
                ok = sr.ok
            if ok:
                break
            if lo == 0:
                h = max(1, h // 4)
                if hi == 1:
                    return None
                hi = h
            else:
                ratio = math.sqrt(ratio)
                nh = min(top, int(lo * ratio))
                if ratio < 1 + 1e-6 or nh <= lo:
                    return None
                hi = nh
        out.append(hi)
        lo = hi
        ratio = min(ratio ** 1.5, 4.0) if ratio > 1 + 1e-6 else 2.0
    return out


def gate_leaf(ctx, box, lf) -> bool:
    """The verdict on a DC+gain leaf made when a leaf is split for its slices: the Lean checker
    executable's LEAF of the route's kind (`search.lean_gate`); only inside the deprecated
    vector generators' reference search (search._VECTOR_REFERENCE) the Python reference's."""
    if ctx.gate != "lean":
        return search._VECTOR_REFERENCE.split_leaf_ok(ctx.net, ctx.rg, lf)
    return search.lean_gate(ctx).check_leaf(box, lf)[0]


def produce(net, rg, tree, base=None, log=print, depth_cap=MAX_DEPTH):
    """(tree, slices by leaf path, stats): every leaf of the gain cover `tree` (part nodes read
    relative to `base`, as cert.read returns them) with a slice list, leaves split where needed
    (the tree is rebuilt in memory, without parts)."""
    import os
    from . import cert
    Cq = freq.cap_matrix(net, rg)
    Cf = np.array([[float(c) for c in row] for row in Cq])
    ctx = search.Ctx(net, rg, "tight")
    root = check.root_box(net, rg)
    slices, stats = {}, {"leaves": 0, "splits": 0, "slices": 0, "failed": 0}

    def make_leaf(box):
        lf, _ = search.try_box(ctx, box, None)
        if lf is None:
            return None
        lf = check.Leaf(box=box, c0=lf.c0, S=lf.S, C=lf.C, w=lf.w, regions=lf.regions)
        gd, _ = gain_search.make_gain(ctx, lf)
        if gd is None:
            return None
        lf = dataclasses.replace(lf, gain=gd)
        return lf if gate_leaf(ctx, box, lf) else None

    def walk(node, box, path, depth):
        if "part" in node:
            sub = cert.tree_from_json(cert.load_file(os.path.join(base, node["part"])))
            return walk(sub, box, path, depth)
        if "split" in node:
            j = rg.param_names.index(node["split"]["param"])
            at = node["split"]["at"]
            b1 = list(box); b1[j] = (box[j][0], at)
            b2 = list(box); b2[j] = (at, box[j][1])
            return {"split": node["split"], "lo": walk(node["lo"], b1, path + "0", depth + 1),
                    "hi": walk(node["hi"], b2, path + "1", depth + 1)}
        lf = dataclasses.replace(node["leaf"], box=box)
        s = leaf_slices(net, rg, lf, Cq, Cf, stats)
        if s is not None:
            slices[path] = s
            stats["leaves"] += 1
            stats["slices"] += len(s)
            return {"leaf": dataclasses.replace(lf, box=None)}
        if depth >= depth_cap:
            stats["failed"] += 1
            slices[path] = []
            return {"leaf": dataclasses.replace(lf, box=None)}
        rel = [(b[1] - b[0]) / max(1, r_[1] - r_[0]) for b, r_ in zip(box, root)]
        j = int(np.argmax(rel))
        at = (box[j][0] + box[j][1]) // 2
        halves = []
        for half in ((box[j][0], at), (at, box[j][1])):
            b2 = list(box); b2[j] = half
            l2 = make_leaf(b2)
            if l2 is None:
                stats["failed"] += 1
                slices[path] = []
                return {"leaf": dataclasses.replace(lf, box=None)}
            halves.append((b2, l2))
        stats["splits"] += 1
        sp = {"param": rg.param_names[j], "at": at}
        return {"split": sp,
                "lo": walk({"leaf": halves[0][1]}, halves[0][0], path + "0", depth + 1),
                "hi": walk({"leaf": halves[1][1]}, halves[1][0], path + "1", depth + 1)}

    try:
        new = walk(tree, root, "", 0)
    finally:
        search.close_gates()            # the checker processes of make_leaf (about 500 MB each)
    log(f"ugf slices: {stats['leaves']} leaves ({stats['splits']} splits), {stats['slices']} "
        f"slices, {stats.get('int', 0)} integer slice checks, {stats['failed']} leaves failed")
    return new, slices, stats


# ---------------------------------------------------------------- S3: phase margin (§13.11)

PM_BUDGET = 3000               # slices per list per leaf; beyond that the leaf is split
PM_REL = 1e-5                  # a slice narrower than this relative width fails the leaf


def mu_end(we):
    """Smallest integer μ_k with μ_k·ω_m ≥ 1e15 (§13.11 list check)."""
    return -(-freq.MU_SCALE // we)


def _pm_greedy(chk, top, first, stats, stop=None):
    """Integer-confirmed greedy list [e_1, …, top] or (None, (lo, hi, failure)); with `stop` (a
    value or a list), a slice starting below a stop ends at or below it (the UGF prefix ends
    exactly there; §13.13's tail starts after ⌊2·3.1415·fhi⌋)."""
    stops = [] if stop is None else sorted(stop) if isinstance(stop, list) else [stop]
    out, lo, step = [], 0, first
    while lo < top:
        hi = min(top, lo + step)
        for s_ in stops:
            if lo < s_ < hi:
                hi = s_
        while True:
            stats["int"] = stats.get("int", 0) + 1
            sr = chk(lo, hi)
            if sr.ok:
                break
            if hi - lo <= max(1, int(lo * PM_REL)) or len(out) >= PM_BUDGET:
                return None, (lo, hi, sr.failed)
            hi = lo + (hi - lo) // 2
        out.append(hi)
        step = 2 * (hi - lo)
        lo = hi
    return out, None


def pm_leaf_slices(net, rg, leaf, t, we, stats=None):
    """((ω list, μ list), None) of one leaf for PM target t = (tn, td) with ω_m = we, or
    (None, (kind, lo, hi, failure)). Integers only (every slice by freq.pm_slice_check)."""
    stats = {} if stats is None else stats
    sysd = freq.leaf_system(net, rg, leaf)
    if isinstance(sysd, str):
        return None, ("structure", 0, 0, sysd)
    M, r, sigma, o, Lt = sysd
    Cc, Cr = freq.leaf_caps(net, rg, leaf)
    n = len(net.nodes)
    stop = w_end(rg.ugf.f) if rg.ugf is not None else None
    if stop is not None:
        we = max(we, stop)
    xo = getattr(rg, "xover", None) is not None
    stops = [s_ for s_ in (stop, freq.tail_stop(rg) if xo else None) if s_ is not None]
    if xo:
        we = max(we, freq.tail_stop(rg) + 1)

    def chk(kind, a, b):
        if kind == "omega":
            return freq.pm_omega_slice(M, r, sigma, o, Cc, n, Lt, a, b, t,
                                       freq._in_ugf_prefix(rg, a), Cr, freq.in_tail(rg, b))
        return freq.pm_slice_check(M, r, sigma, o, Cc, n, Lt, a, b, "mu", t, Cr, xo)
    out = []
    for kind, top, first in (("omega", we, max(1, we // 10**7)),
                             ("mu", mu_end(we), max(1, mu_end(we) // 1000))):
        s, why = _pm_greedy(lambda a, b: chk(kind, a, b), top, first, stats,
                            stops if kind == "omega" else None)
        if s is None:
            return None, (kind,) + why
        out.append(s)
    assert freq.pm_slices_ok(*out) == ""
    assert rg.ugf is None or freq.slices_ok(out[0], rg.ugf.f) == ""
    return tuple(out), None


PM_SPLIT = "tube"             # "tube" (default): _wtrial_param; "sens": float sensitivity of T at
                               # the failing slice (the earlier rule); "rel": widest coordinate


def _pm_split_param(net, rg, model, b, root, why):
    """Index of the parameter to bisect (the "sens" rule, also the "tube" fallback): the one whose range in the box
    moves the float loop gain most at the failing slice (others at the box centre); else (or
    if the float solve fails) the widest relative coordinate."""
    rel = [(x[1] - x[0]) / max(1, r_[1] - r_[0]) for x, r_ in zip(b, root)]
    jr = int(np.argmax(rel))
    kind, lo, hi = why[0], why[1], why[2]
    if PM_SPLIT == "rel" or kind not in ("omega", "mu"):
        return jr
    from . import numeric, numfreq
    w = (lo + hi) / 2 if kind == "omega" else freq.MU_SCALE / max((lo + hi) / 2, 1e-9)
    pc = np.array([(x[0] + x[1]) / 2 / D for x in b])
    xc = numeric.solve(net, rg, pc, model=model)
    if xc is None:
        return jr
    dev = rg.gain.dev

    def T(p, x0):
        x = numeric.solve(net, rg, p, x0=x0, model=model)
        if x is None:
            return None
        Jp, bb, ig = numfreq.loop_system(model, x, p, dev)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        return complex(numfreq.loop_gain_at(Jp, bb, ig, C, np.array([w]))[0])
    best, jb = -1.0, jr
    for j, x in enumerate(b):
        if x[1] <= x[0]:
            continue
        pl, ph = pc.copy(), pc.copy()
        pl[j], ph[j] = x[0] / D, x[1] / D
        tl, th = T(pl, xc), T(ph, xc)
        if tl is None or th is None:
            return jr
        d = abs(th - tl)
        if d > best:
            best, jb = d, j
    return jb


def _wtrial_param(net, rg, ctx, lf, b, why, t):
    """The bisection that most shrinks the DC tube on the node whose tube symbol widens the PM
    enclosure most at the failing slice: the dominant node by ablation (that node's tube
    symbol given zero width), then every parameter bisected with the DC search alone
    (search.try_box), scored by the larger half's w on that node. None if nothing works."""
    from .affine import AF
    kind, lo, hi = why[0], why[1], why[2]
    n, m = len(net.nodes), len(rg.param_names)
    leaf = dataclasses.replace(lf, box=b)
    M, r, sigma, o, Lt = freq.leaf_system(net, rg, leaf)
    Cc, Cr = freq.leaf_caps(net, rg, leaf)
    sysf = freq.slice_system if kind == "omega" else freq.mu_slice_system
    A, bb, Nt = sysf(M, r, Cc, n, Lt, lo, hi, Cr)
    base = freq.enclose(A, bb, Nt, 2 * n)
    if base.u is None:
        return None
    wid = lambda res: max(res.u[o], res.u[n + o]) if res.u else 10**30
    w0 = wid(base)

    def zero(f, s_):
        a = list(f.a)
        if s_ < len(a):
            a[s_] = 0
        return AF(f.c, a, f.r)
    best_i, best_w = None, w0
    for i in range(n):
        s_ = m + 1 + i
        res = freq.enclose({k: zero(f, s_) for k, f in A.items()}, [zero(f, s_) for f in bb],
                           Nt, 2 * n)
        if wid(res) < best_w:
            best_i, best_w = i, wid(res)
    if best_i is None:
        return None
    best = None
    for j, x in enumerate(b):
        if x[1] - x[0] < 2:
            continue
        at = (x[0] + x[1]) // 2
        sc = 0
        for half in ((x[0], at), (at, x[1])):
            b2 = list(b); b2[j] = half
            l2, _ = search.try_box(ctx, b2, None)
            if l2 is None:
                sc = None
                break
            sc = max(sc, l2.w[best_i])
        if sc is not None and (best is None or sc < best[0]):
            best = (sc, j)
    return None if best is None else best[1]


def _pm_subtree(args):
    """Worker: one gain-cover leaf, split until every piece has PM slices (or depth_cap)."""
    net, rg, leaf, box, root, t, we, depth_cap, deadline = args
    import time
    from . import numeric
    ctx = search.Ctx(net, rg, "tight")
    model = numeric.Model(net, rg)
    stats = {"leaves": 0, "splits": 0, "omega": 0, "mu": 0, "failed": 0, "int": 0}
    slices, fails = {}, []

    def make_leaf(b):
        lf, _ = search.try_box(ctx, b, None)
        if lf is None:
            return None
        lf = check.Leaf(box=b, c0=lf.c0, S=lf.S, C=lf.C, w=lf.w, regions=lf.regions)
        gd, _ = gain_search.make_gain(ctx, lf)
        if gd is None:
            return None
        lf = dataclasses.replace(lf, gain=gd)
        return lf if gate_leaf(ctx, b, lf) else None

    def walk(lf, b, path, depth):
        s, why = pm_leaf_slices(net, rg, dataclasses.replace(lf, box=b), t, we, stats)
        if s is not None:
            slices[path] = s
            stats["leaves"] += 1
            stats["omega"] += len(s[0])
            stats["mu"] += len(s[1])
            return {"leaf": dataclasses.replace(lf, box=None)}
        if depth >= depth_cap or time.time() > deadline:
            stats["failed"] += 1
            fails.append((path, why))
            return {"leaf": dataclasses.replace(lf, box=None)}
        halves = None
        if PM_SPLIT == "tube" and why[0] in ("omega", "mu"):
            j = _wtrial_param(net, rg, ctx, lf, b, why, t)
            if j is not None:
                at = (b[j][0] + b[j][1]) // 2
                halves = []
                for half in ((b[j][0], at), (at, b[j][1])):
                    b2 = list(b); b2[j] = half
                    l2 = make_leaf(b2)
                    if l2 is None:
                        halves = None
                        break
                    halves.append((b2, l2))
        if halves is None:
            j = _pm_split_param(net, rg, model, b, root, why)
        at = (b[j][0] + b[j][1]) // 2
        if halves is None:
            halves = []
            for half in ((b[j][0], at), (at, b[j][1])):
                b2 = list(b); b2[j] = half
                l2 = make_leaf(b2)
                if l2 is None:
                    stats["failed"] += 1
                    fails.append((path, ("split", 0, 0, "no DC/gain leaf for a half")))
                    return {"leaf": dataclasses.replace(lf, box=None)}
                halves.append((b2, l2))
        stats["splits"] += 1
        return {"split": {"param": rg.param_names[j], "at": at},
                "lo": walk(halves[0][1], halves[0][0], path + "0", depth + 1),
                "hi": walk(halves[1][1], halves[1][0], path + "1", depth + 1)}

    try:
        return walk(leaf, box, "", 0), slices, stats, fails
    finally:
        search.close_gates()            # this worker's checker process (make_leaf)


def produce_pm(net, rg, tree, t, we, base=None, jobs=1, depth_cap=MAX_DEPTH, time_cap=None,
               log=print):
    """(tree, (ω, μ) lists by leaf path, stats, failures) for PM target t: every leaf of the
    gain cover `tree` with integer-confirmed slices, split where needed (parts read relative
    to `base`; the result has no parts). Leaves are processed in parallel (`jobs`, fork)."""
    import multiprocessing as mp
    import time
    from . import cert
    root = check.root_box(net, rg)
    deadline = time.time() + (time_cap if time_cap else 10**9)
    items = list(cert.iter_leaves(rg, tree, root, "", base))
    args = [(net, rg, dataclasses.replace(lf, box=b), b, root, t, we, depth_cap, deadline)
            for _, b, lf in items]
    if jobs > 1:
        with mp.get_context("fork").Pool(jobs) as pool:
            res = pool.map(_pm_subtree, args, chunksize=1)
    else:
        res = [_pm_subtree(a) for a in args]
    by_path = {p: r_ for (p, _, _), r_ in zip(items, res)}
    slices, fails = {}, []
    stats = {"leaves": 0, "splits": 0, "omega": 0, "mu": 0, "failed": 0, "int": 0}
    for p, (_, s, st, f) in by_path.items():
        slices.update({p + q: v for q, v in s.items()})
        fails += [(p + q, w) for q, w in f]
        for k in stats:
            stats[k] += st[k]

    def rebuild(node, path):
        if "part" in node:
            import os
            return rebuild(cert.tree_from_json(cert.load_file(os.path.join(base, node["part"]))),
                           path)
        if "split" in node:
            return {"split": node["split"], "lo": rebuild(node["lo"], path + "0"),
                    "hi": rebuild(node["hi"], path + "1")}
        return by_path[path][0]

    new = rebuild(tree, "")
    log(f"pm slices: {stats['leaves']} leaves ({stats['splits']} splits), {stats['omega']} omega + "
        f"{stats['mu']} mu slices, {stats['int']} integer slice checks, {stats['failed']} failed")
    return new, slices, stats, fails
