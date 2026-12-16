"""Float cross-check of a states theorem (spec §14): `cli states --lean-sample`.

At sample parameter points (numeric.sample_points: corners if they fit, then uniform), every DC
solution found inside the search box must lie in one of the windows, and every window must hold
exactly one of them. Solutions are sought by damped Newton from the window centres, a 5^n grid
and 16 random points over the box, and by a continuation variant (F(x) + g·(x − x0) = 0 with g
stepped down to 0, from a 3^n grid). Reported: the solution count and the minimum distance of a
solution to its window's edge. The residual is the theorem's: the
channel current of `Semantics.chanCur` is symmetric in drain and source (numeric.Model's
current is forward-only, so the MOS term is computed here). Floats, not a proof: a missed
solution is possible; the check fails when it finds a contradiction or no solution in a window.
"""
import itertools

import numpy as np

from . import devmodels, numeric
from .fixed import D


def _chan(model, dv, x, p, th):
    """NMOS-normalised channel current of `dv` (drain to source), symmetric (chanCur)."""
    vgs, vds, vsb = model.bias(dv, x, p)
    k0 = model.k0(dv, p)
    T = p[model.jT]
    args = (k0, model.vt0(dv, p), p[dv["jeta"]], model.lam(dv, p), dv["kappa"], model.T0, th, T)
    cur = lambda a, b_, c: model.dm.current(*args, a, b_, c, mp=model.mp(dv, p))   # the model's law
    if vds >= 0:
        return cur(vgs, vds, vsb)
    return -cur(vgs - vds, -vds, vsb + vds)


def residual(model, x, p):
    th = model.theta(p)
    F = np.zeros(model.n)
    col = model.col
    for dv in model.devs:
        d_, _, s_, _ = dv["term"]
        sI = dv["sg"] * _chan(model, dv, x, p, th)
        if col.get(d_) is not None:
            F[col[d_]] += sI
        if col.get(s_) is not None:
            F[col[s_]] -= sI
    for a, b, G, ge in model.res:
        if ge is not None:
            G = model.expr(ge, p)
        cur = G * (model.volt(x, p, a) - model.volt(x, p, b))
        if col.get(a) is not None:
            F[col[a]] += cur
        if col.get(b) is not None:
            F[col[b]] -= cur
    for o1, o2, c1, c2, G in model.vccs:
        cur = G * (model.volt(x, p, c1) - model.volt(x, p, c2))
        if col.get(o1) is not None:
            F[col[o1]] += cur
        if col.get(o2) is not None:
            F[col[o2]] -= cur
    for a, b, j, v in model.isrc:
        cur = p[j] if j is not None else v
        if col.get(a) is not None:
            F[col[a]] += cur
        if col.get(b) is not None:
            F[col[b]] -= cur
    return F


def _jac(model, x, p, h=1e-7):
    J = np.zeros((model.n, model.n))
    for k in range(model.n):
        e = np.zeros(model.n)
        e[k] = h
        J[:, k] = (residual(model, x + e, p) - residual(model, x - e, p)) / (2 * h)
    return J


def newton(model, x0, p, it=60, tol=1e-9):
    x = np.array(x0, float)
    F = residual(model, x, p)
    for _ in range(it):
        nf = np.max(np.abs(F))
        if nf < tol:
            return x
        try:
            dx = np.linalg.solve(_jac(model, x, p), -F)
        except np.linalg.LinAlgError:
            return None
        if not np.all(np.isfinite(dx)):
            return None
        dx = np.clip(dx, -0.3, 0.3)
        lam = 1.0
        while lam > 1e-5:
            xn = x + lam * dx
            Fn = residual(model, xn, p)
            if np.max(np.abs(Fn)) < nf:
                break
            lam /= 2
        x, F = xn, Fn
    return x if np.max(np.abs(F)) < tol else None


def homotopy(model, x0, p, gs=(1e3, 1e2, 30, 10, 3, 1, 0.3, 0.1, 0.03, 0.01, 0.0)):
    """Continuation variant: solve F(x) + g·(x − x0) = 0 for g decreasing to 0 (each stage
    damped Newton from the last), then plain Newton; None if it does not settle."""
    x = np.array(x0, float)
    for g in gs:
        for _ in range(40):
            F = residual(model, x, p) + g * (x - x0)
            nf = np.max(np.abs(F))
            if nf < 1e-10:
                break
            try:
                dx = np.linalg.solve(_jac(model, x, p) + g * np.eye(model.n), -F)
            except np.linalg.LinAlgError:
                return None
            dx = np.clip(dx, -0.2, 0.2)
            lam = 1.0
            while lam > 1e-4:
                xn = x + lam * dx
                if np.max(np.abs(residual(model, xn, p) + g * (xn - x0))) < nf:
                    break
                lam /= 2
            x = xn
    return newton(model, x, p)


def starts(B, W, levels=5, cap=64, extra=16, seed=0):
    """Window centres, a `levels`^n grid over the box (random points if it exceeds cap), and
    `extra` uniform random points."""
    lo = np.array([a for a, _ in B]) / D
    hi = np.array([b for _, b in B]) / D
    out = [np.array([(a + b) / 2 for a, b in w]) / D for w in W]
    n = len(B)
    if levels ** n <= cap:
        for t in itertools.product(*[np.linspace(0, 1, levels)] * n):
            out.append(lo + np.array(t) * (hi - lo))
    else:
        rng = np.random.default_rng(seed)
        out += [lo + rng.random(n) * (hi - lo) for _ in range(cap)]
    rng = np.random.default_rng(seed + 1)
    out += [lo + rng.random(n) * (hi - lo) for _ in range(extra)]
    return out


def solutions(model, p, B, W, tol_box=1e-9, tol_same=1e-6):
    """Distinct float solutions inside the box (floats in V)."""
    lo = np.array([a for a, _ in B]) / D
    hi = np.array([b for _, b in B]) / D
    sols = []

    def add(x):
        if x is None or np.any(x < lo - tol_box) or np.any(x > hi + tol_box):
            return
        if all(np.max(np.abs(x - y)) > tol_same for y in sols):
            sols.append(x)

    for x0 in starts(B, W):
        add(newton(model, x0, p))
    for x0 in starts(B, [], levels=3, cap=9, extra=0):          # continuation variant
        add(homotopy(model, x0, p))
    return sols


def check(net, rg, B, W, n=2000, seed=1, log=None):
    """(ok, lines): one line per failing parameter point (at most 10 listed) and a summary."""
    dm = devmodels.get(rg.device_model)
    if dm.NAME != devmodels.DEFAULT and getattr(dm, "STATES_V2", None) is None:
        devmodels.require_default(rg, "the states cross-check (states_num)")
    model = numeric.Model(net, rg)
    P = numeric.sample_points(rg, n, seed)
    Wf = [[(a / D, b / D) for a, b in w] for w in W]
    inw = lambda x, w: all(a - 1e-9 <= xi <= b + 1e-9 for xi, (a, b) in zip(x, w))
    bad, lines, total, dmin = 0, [], 0, float("inf")
    for p in P:
        sols = solutions(model, p, B, W)
        total += len(sols)
        for x in sols:
            for w in Wf:
                if inw(x, w):
                    dmin = min(dmin, min(min(xi - a, b - xi) for xi, (a, b) in zip(x, w)))
        why = []
        for x in sols:
            if not any(inw(x, w) for w in Wf):
                why.append(f"solution {np.round(x, 6).tolist()} in no window")
        for k, w in enumerate(Wf):
            c = sum(inw(x, w) for x in sols)
            if c != 1:
                why.append(f"window {k} holds {c} solutions found")
        if why:
            bad += 1
            if len(lines) < 10:
                lines.append(f"p = {np.round(p, 6).tolist()}: " + "; ".join(why))
    lines.append(f"{len(P)} parameter points, {total} solutions found in the box "
                 f"({len(W)} windows), {bad} points failing; minimum distance of a solution to "
                 f"its window's edge {dmin * 1e3:.3f} mV")
    return bad == 0, lines
