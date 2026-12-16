"""Search side of the gain stage (untrusted; floats allowed). See docs/net-checker-spec.md §9.

For a DC leaf: build the gain system (gain.gain_system) on the float twin of the tube pass,
take Cg = M0⁻¹ (M at the centre of every symbol), xg = M0⁻¹·r0, bound Bg and Rg as the check
does, and choose the smallest weights wg that meet both comparisons with a little slack:
y = (I − B)⁻¹·R' (the least solution of B·w + R' ≤ w) plus, where the contraction
B·w ≤ q'·w would fail, a multiple of z = (q'·I − B)⁻¹·1. The integer check decides.

Split rule when the gain fails (spec §9 says nothing about it; this is search heuristics): the
leaf's gain bound loses against the true minimum through second-order terms (tube width,
device remainders, B·w). Halving a parameter shrinks those, and the parameter that helps
most is found by a cheap look-ahead: for each parameter, both halves are evaluated with the
parent's centre data (c0 shifted along S, the same C), the DC tube re-estimated by one
fixed-point step from the halves' residual, and a fresh Cg, xg, wg; the score is the worse
half's predicted bound. No Newton solve and no tube fit per candidate (the prototype's greedy
rule did both: 2·m make_leaf calls per split). Fallback: the widest relative range.
"""
import numpy as np

from . import check, gain, search
from .fixed import D

Q_SLACK = 0.89       # contraction aimed at (the check needs ≤ 0.9)
# relative inflation of Rg against float error and the rounding of wg (PVT box, spec §18.8: 1e-7 let
# float-accepted leaves fail the integer check by a hair, (Bg·wg+Rg)_i/wg_i = 1.000 > 1)
R_INFL = float(__import__("os").environ.get("GAIN_R_INFL", "1e-4"))


def twin_system(ctx, box, c0, S, w, regions):
    """Dense float arrays of the gain system on the twin of the tube pass (natural units):
    (M0, Ma, MR, r0, ra, rR, sigma, o), or None if a region guard fails."""
    net, rg, n = ctx.net, ctx.rg, ctx.n
    m, N, pr, th = check.leaf_symbols(net, rg, box)
    ar = search.FloatAr(N, ctx.rule, 3 * len(net.mos) if ctx.aux else 0)
    P, TH, X = check.leaf_inputs(ar, net, rg, box, c0, S, w, pr, th)
    _, J, dev = check.circuit_forms(ar, net, rg, X, P, TH, regions, "J")
    if search.guard_fail(ar, net, dev, regions):
        return None
    M, r, sigma, o = gain.gain_system(ar, net, rg, X, P, TH, regions, J, dev)
    sigma *= gain.sign(rg)
    Nt = ar.Nt
    M0 = np.zeros((n, n)); Ma = np.zeros((n, n, Nt)); MR = np.zeros((n, n))
    for (i, k), f in M.items():
        M0[i, k] = f.c / D
        Ma[i, k] = np.array(f.a, float) / D
        MR[i, k] = f.r / D
    r0 = np.array([f.c for f in r], float) / D
    ra = np.array([f.a for f in r], float).reshape(n, Nt) / D
    rR = np.array([f.r for f in r], float) / D
    return M0, Ma, MR, r0, ra, rR, sigma, o


def bounds(sysd, Cq, xq):
    """Float B and R of spec §9.4 for quantized Cg, xg (natural units)."""
    M0, Ma, MR, r0, ra, rR, sigma, o = sysd
    n = len(r0)
    CMs = np.einsum("il,lks->iks", Cq, Ma)
    B = np.abs(np.eye(n) - Cq @ M0) + np.abs(CMs).sum(2) + np.abs(Cq) @ MR
    E0 = M0 @ xq - r0
    Ea = np.einsum("lks,k->ls", Ma, xq) - ra
    ER = MR @ np.abs(xq) + rR
    R = np.abs(Cq @ E0) + np.abs(Cq @ Ea).sum(1) + np.abs(Cq) @ ER
    return B, R


def choose(sysd):
    """(Cg ints, xg ints, wg ints, predicted bound) or None when no weights exist (ρ(B) ≥ q')."""
    M0, Ma, MR, r0, ra, rR, sigma, o = sysd
    n = len(r0)
    try:
        C = np.linalg.inv(M0)
        x = np.linalg.solve(M0, r0)
    except np.linalg.LinAlgError:
        return None
    if not (np.all(np.isfinite(C)) and np.all(np.isfinite(x))):
        return None
    Ci = [[int(round(v * D)) for v in row] for row in C]
    xi = [int(round(v * D)) for v in x]
    Cq, xq = np.array(Ci, float) / D, np.array(xi, float) / D
    B, R = bounds(sysd, Cq, xq)
    if max(abs(np.linalg.eigvals(B))) >= Q_SLACK:
        return None
    Rp = R * (1 + R_INFL) + 1e-15
    try:
        y = np.linalg.solve(np.eye(n) - B, Rp)
        z = np.linalg.solve(Q_SLACK * np.eye(n) - B, np.ones(n))
    except np.linalg.LinAlgError:
        return None
    t = max(0.0, float(np.max((1 - Q_SLACK) * y - Rp)))
    wv = (y + t * z) * (1 + R_INFL)
    if not (np.all(np.isfinite(wv)) and np.all(wv > 0)):
        return None
    wi = [max(1, int(np.ceil(v * D)) + 1) for v in wv]
    pred = (sigma * xi[o] - wi[o]) / D
    return Ci, xi, wi, pred


def target(ctx):
    mn = ctx.rg.gain.min
    return mn[0] / mn[1]


def make_gain(ctx, leaf):
    """(GainData or None, predicted bound) for a DC leaf found by the search."""
    sysd = twin_system(ctx, leaf.box, leaf.c0, leaf.S, leaf.w, leaf.regions)
    if sysd is None:
        return None, -np.inf
    ch = choose(sysd)
    if ch is None:
        return None, -np.inf
    Ci, xi, wi, pred = ch
    return gain.GainData(C=Ci, x=xi, w=wi), pred


def shifted_centre(ctx, box, child, c0, S):
    """c0 of the parent's affine centre c(p) = c0 + S·(p − p0) + s_θ·(θ − θm) at the child box's
    centre (so the child uses the same centre function)."""
    m = ctx.m
    pp = np.array([check.centre(lo, hi)[0] for lo, hi in box], float)
    pc = np.array([check.centre(lo, hi)[0] for lo, hi in child], float)
    Sf = np.array(S, float) / D
    dc = Sf[:, :m] @ (pc - pp)
    jT = ctx.rg.param_names.index("T")
    if child[jT] != box[jT]:
        t0 = check.from_ratio_dn(*ctx.rg.t0)
        th_p = check.centre(*check.theta_bounds(box[jT][0], box[jT][1], t0))[0]
        th_c = check.centre(*check.theta_bounds(child[jT][0], child[jT][1], t0))[0]
        dc = dc + Sf[:, m] * (th_c - th_p)
    return [int(v) for v in np.round(np.array(c0, float) + dc)]


def lookahead(ctx, leaf, child, B_parent):
    """Predicted gain bound of a half box with the parent's centre data and a re-estimated
    tube; -inf if the twin says the half would fail."""
    c0 = shifted_centre(ctx, leaf.box, child, leaf.c0, leaf.S)
    rho, _, _ = search.twin_F(ctx, child, c0, leaf.S, leaf.C, leaf.regions)
    wp = np.array(leaf.w, float) / D
    try:
        wn = np.linalg.solve(search.TUBE_TARGET * np.eye(ctx.n) - B_parent, rho)
    except np.linalg.LinAlgError:
        wn = wp
    if not np.all(np.isfinite(wn)) or np.any(wn <= 0):
        wn = wp
    wn = np.minimum(np.maximum(wn, search.W_FLOOR), wp)
    wi = [max(1, int(np.ceil(v * D))) for v in wn]
    sysd = twin_system(ctx, child, c0, leaf.S, wi, leaf.regions)
    if sysd is None:
        return -np.inf
    ch = choose(sysd)
    return -np.inf if ch is None else ch[3]


def split_scores(ctx, leaf, info):
    """Score per parameter for a leaf that passes DC but fails the gain: the worse half's
    predicted bound (look-ahead); parameters that cannot be halved get -inf. If no parameter
    improves on the parent's prediction, the widest relative range wins."""
    box = leaf.box
    tw = info.get("tw")
    Bp = tw.B if tw is not None else np.zeros((ctx.n, ctx.n))
    base = info.get("gain_pred", -np.inf)
    scores = np.full(ctx.m, -np.inf)
    for j, (lo, hi) in enumerate(box):
        if hi - lo < 4:
            continue
        mid = (lo + hi) // 2
        worst = np.inf
        for half in ((lo, mid), (mid, hi)):
            child = list(box)
            child[j] = half
            worst = min(worst, lookahead(ctx, leaf, child, Bp))
        scores[j] = worst
    if not np.any(np.isfinite(scores)) or np.max(scores) <= base:
        root = ctx.root
        rel = np.array([(hi - lo) / max(1, rhi - rlo) for (lo, hi), (rlo, rhi) in zip(box, root)])
        rel[[hi - lo < 4 for lo, hi in box]] = -np.inf
        return rel
    return scores
