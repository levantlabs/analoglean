"""Float model of a netlist: KCL residual, Jacobian, Newton solve and sampling.

The device current is the netlist's device model's `partials` (gen/net/devmodels/; full
piecewise: cutoff, triode for vds < d, saturation; no source/drain swap), with
θ = (T/T0)^(−3/2) unless θ is given separately (the checker treats θ as its own symbol; a model
may ignore it). Units µA, V, µS, K.

Float-model-only elements (not in the checker, `netlist.checker_support`): G cards (VCCS),
floating V sources (a dependent terminal: its voltage is its root's plus the source values on
the way, `netlist.resolve`; current into it counts in the root's KCL row), ranged resistor
conductances (`rg.elem_g`) and per-device vt0 offsets (`rg.dev_off`), both `pexpr`
expressions over the parameter vector.
"""
import itertools
import math

import numpy as np

from . import devmodels, netlist as _netlist, pexpr
from .ranges import to_float


# The reference model's float current and partials (level1t; the netlist's own model is
# `Model.dm`, selected by the ranges file's `device_model`).
mos_current = devmodels.level1t.current
mos_partials = devmodels.level1t.partials


class Model:
    def __init__(self, net, rg):
        self.net, self.rg = net, rg
        self.n = len(net.nodes)
        self.m = len(rg.param_names)
        self.idx = {nd: i for i, nd in enumerate(net.nodes)}
        self.pidx = {nm: j for j, nm in enumerate(rg.param_names)}
        self.T0 = to_float(rg.t0)
        self.jT = self.pidx["T"]
        self.dm = devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT))
        self.devs = []
        for e in net.mos:
            pr = rg.process[e.pol]
            self.devs.append(dict(
                name=e.name, sg=1.0 if e.pol == "n" else -1.0, term=e.terminals,
                wl=e.wl[0] / e.wl[1],
                lam=(to_float(pr["lambda0"]) / (e.l[0] / e.l[1]) if pr["lambda0"] is not None
                     else None),
                jlam=(self.pidx[rg.lambda_name(e.pol)] if pr["lambda0"] is None else None),
                linv=e.l[1] / e.l[0],
                kappa=to_float(pr["kappa"]), jmu=self.pidx[f"{e.pol}.mucox"],
                jvt=self.pidx[f"{e.pol}.vt0"], jeta=self.pidx[f"{e.pol}.eta"],
                dvt0=getattr(rg, "dev_off", {}).get((e.name, "dvt0")),
                dbeta=getattr(rg, "dev_off", {}).get((e.name, "dbeta")),
                mp=[(lambda q: (None, to_float(q[1])) if q[0] == "q"
                     else (self.pidx[q[1]], 0.0))(rg.model_param(e.pol, i))
                    for i in range(len(self.dm.PARAMS))]))
        self.res = [(e.terminals[0], e.terminals[1], e.value[0] / e.value[1],
                     getattr(rg, "elem_g", {}).get(e.name))
                    for e in net.elements if e.kind == "R"]
        self.vccs = [(*e.terminals, e.value[0] / e.value[1])
                     for e in net.elements if e.kind == "G"]
        self.vf = {e.name: (self.pidx.get(e.name), e.value[0] / e.value[1])
                   for e in net.elements if e.kind == "VF"}
        # column (= KCL row) of each terminal: a free node its own, a dependent node its root's
        self.col = {nd: self.idx.get(_netlist.resolve(net, nd)[0]) for nd in net.deps}
        self.col.update(self.idx)
        self.isrc = [(e.terminals[0], e.terminals[1], self.pidx.get(e.name), e.value[0] / e.value[1])
                     for e in net.elements if e.kind == "I"]
        self.vsrc = {e.terminals[0]: (self.pidx.get(e.name), e.value[0] / e.value[1])
                     for e in net.elements if e.kind == "V"}
        from .check import diode_constants          # spec §17.1 (exact), used here as floats
        self.dio = [(e.terminals[0], e.terminals[1], float(xn), float(c), float(ceg),
                     float(lnA), (None, float(ln)) if not isinstance(ln, str)
                     else (self.pidx[ln], 0.0))
                    for e, xn, c, ceg, lnA, ln in diode_constants(net, rg)]

    def diode(self, dio, v, p):
        """(I, dI/dV) of a diode at anode-to-cathode voltage v (spec §17.2: the trusted law with
        its clamps; dI/dV = 0 where the exponent is clamped)."""
        _, _, xn, c, ceg, lnA, (j, ln) = dio
        T = p[self.jT]
        rt = 1.0 / max(T, 1e-12)
        psi = (xn * math.log(max(T / self.T0, 1e-12)) + ceg * (T - self.T0) * rt
               + (p[j] if j is not None else ln) + lnA)
        phi = psi + c * v * rt
        ep = math.exp(min(phi, 128.0))
        return ep - math.exp(min(psi, 128.0)), (c * rt * ep if phi < 128.0 else 0.0)

    def mp(self, dv, p):
        """The device model's parameters of device dv at parameter point p (spec §5.4)."""
        return tuple(v if j is None else p[j] for j, v in dv["mp"])

    def lam(self, dv, p):
        """λ = λ0/L of device dv at parameter point p (spec §5.4: constant or ranged λ0)."""
        return dv["lam"] if dv["jlam"] is None else p[dv["jlam"]] * dv["linv"]

    def expr(self, e, p):
        """A `pexpr` expression at parameter point p."""
        return float(pexpr.evaluate(e, lambda nm: p[self.pidx[nm]]))

    def vt0(self, dv, p):
        """vt0 of device dv: its polarity's, plus its [devices] offset if any."""
        v = p[dv["jvt"]]
        return v if dv["dvt0"] is None else v + self.expr(dv["dvt0"], p)

    def k0(self, dv, p):
        """µCox·W/L of device dv (before θ): its polarity's µCox times (1 + δβ) of its
        [devices] gain factor, if any, times W/L."""
        k = p[dv["jmu"]] * dv["wl"]
        return k if dv.get("dbeta") is None else k * (1.0 + self.expr(dv["dbeta"], p))

    def theta(self, p):
        return (p[self.jT] / self.T0) ** -1.5

    def volt(self, x, p, nd):
        if nd == "0":
            return 0.0
        if nd in self.idx:
            return x[self.idx[nd]]
        if nd in self.net.deps:
            root, chain = _netlist.resolve(self.net, nd)
            v = self.volt(x, p, root)
            for name, sign in chain:
                j, val = self.vf[name]
                v += sign * (p[j] if j is not None else val)
            return v
        j, v = self.vsrc[nd]
        return p[j] if j is not None else v

    def bias(self, dv, x, p):
        d_, g_, s_, b_ = dv["term"]
        V = lambda nd: self.volt(x, p, nd)
        sg = dv["sg"]
        return sg * (V(g_) - V(s_)), sg * (V(d_) - V(s_)), sg * (V(s_) - V(b_))

    def eval(self, x, p, th=None, jac=True):
        """(F, J, regions, per-device (vgs, vds, vsb, d))."""
        th = self.theta(p) if th is None else th
        T = p[self.jT]
        F = np.zeros(self.n)
        J = np.zeros((self.n, self.n)) if jac else None
        regions, biases = {}, {}
        for dv in self.devs:
            vgs, vds, vsb = self.bias(dv, x, p)
            k0 = self.k0(dv, p)
            if hasattr(self.dm, "set_device"):
                self.dm.set_device(dv["name"])
            if hasattr(self.dm, "set_point"):              # fitpvt: coordinates read the point
                self.dm.set_point(self.rg.param_names, p)
            I, gm, gds, gsb, reg = self.dm.partials(k0, self.vt0(dv, p), p[dv["jeta"]], self.lam(dv, p),
                                                dv["kappa"], self.T0, th, T, vgs, vds, vsb,
                                                self.mp(dv, p))
            regions[dv["name"]] = reg
            biases[dv["name"]] = (vgs, vds, vsb, self.dm.overdrive(
                self.vt0(dv, p), p[dv["jeta"]], dv["kappa"], self.T0, T, vgs, vsb, vds=vds,
                mp=self.mp(dv, p)))
            d_, g_, s_, _ = dv["term"]
            sI = dv["sg"] * I
            i_d, i_s, i_g = self.col.get(d_), self.col.get(s_), self.col.get(g_)
            if i_d is not None:
                F[i_d] += sI
            if i_s is not None:
                F[i_s] -= sI
            if jac:
                js = gsb - gm - gds
                for i, sign in ((i_d, 1.0), (i_s, -1.0)):
                    if i is None:
                        continue
                    for k, g in ((i_g, gm), (i_d, gds), (i_s, js)):
                        if k is not None:
                            J[i, k] += sign * g
        col = self.col
        for a, b, G, ge in self.res:
            if ge is not None:
                G = self.expr(ge, p)
            cur = G * (self.volt(x, p, a) - self.volt(x, p, b))
            for nd, sign in ((a, 1.0), (b, -1.0)):
                if col.get(nd) is not None:
                    F[col[nd]] += sign * cur
                    if jac:
                        for nd2, s2 in ((a, 1.0), (b, -1.0)):
                            if col.get(nd2) is not None:
                                J[col[nd], col[nd2]] += sign * s2 * G
        for o1, o2, c1, c2, G in self.vccs:
            cur = G * (self.volt(x, p, c1) - self.volt(x, p, c2))
            for nd, sign in ((o1, 1.0), (o2, -1.0)):
                if col.get(nd) is not None:
                    F[col[nd]] += sign * cur
                    if jac:
                        for nd2, s2 in ((c1, 1.0), (c2, -1.0)):
                            if col.get(nd2) is not None:
                                J[col[nd], col[nd2]] += sign * s2 * G
        for a, b, j, v in self.isrc:
            cur = p[j] if j is not None else v
            if col.get(a) is not None:
                F[col[a]] += cur
            if col.get(b) is not None:
                F[col[b]] -= cur
        for dio in self.dio:                        # spec §17.2, after every element
            a, b = dio[0], dio[1]
            cur, G = self.diode(dio, self.volt(x, p, a) - self.volt(x, p, b), p)
            for nd, sign in ((a, 1.0), (b, -1.0)):
                if col.get(nd) is not None:
                    F[col[nd]] += sign * cur
                    if jac:
                        for nd2, s2 in ((a, 1.0), (b, -1.0)):
                            if col.get(nd2) is not None:
                                J[col[nd], col[nd2]] += sign * s2 * G
        return F, J, regions, biases

    def F(self, x, p, th=None):
        return self.eval(x, p, th, jac=False)[0]

    def J(self, x, p, th=None):
        return self.eval(x, p, th)[1]

    def sens(self, x, p, th):
        """(∂F/∂p at fixed θ (n×m), ∂F/∂θ (n)) by central differences."""
        Fp = np.zeros((self.n, self.m))
        for j in range(self.m):
            h = 1e-6 * max(1.0, abs(p[j]))
            pp, pm = p.copy(), p.copy()
            pp[j] += h
            pm[j] -= h
            Fp[:, j] = (self.F(x, pp, th) - self.F(x, pm, th)) / (2 * h)
        h = 1e-6
        Fth = (self.F(x, p, th + h) - self.F(x, p, th - h)) / (2 * h)
        return Fp, Fth

    def supply(self, p):
        vals = [self.volt(None, p, nd) for nd in self.vsrc]
        return max(vals) if vals else 1.0


def newton(model, x0, p, th=None, tol=1e-12, it=80):
    x = np.array(x0, float)
    for _ in range(it):
        F, J, _, _ = model.eval(x, p, th)
        nf = np.max(np.abs(F))
        if nf < tol:
            return x
        try:
            dx = np.linalg.solve(J, -F)
        except np.linalg.LinAlgError:
            return None
        if not np.all(np.isfinite(dx)):
            return None
        lam = 1.0
        while lam > 1e-6:
            xn = x + lam * dx
            if np.max(np.abs(model.F(xn, p, th))) < nf:
                break
            lam /= 2
        x = xn
    return x if np.max(np.abs(model.F(x, p, th))) < 1e-8 else None


def gmin_solve(model, p, th=None):
    """Solve from scratch: every node tied to vsupply/2 by a conductance g, g → 0."""
    vs = model.supply(p)
    x = np.full(model.n, vs / 2)
    for g in [1e4, 3e3, 1e3, 3e2, 1e2, 30, 10, 3, 1, 0.3, 0.1, 0.03, 0.01, 0.0]:
        xg = x.copy()
        for _ in range(200):
            F, J, _, _ = model.eval(xg, p, th)
            F = F + g * (xg - vs / 2)
            J = J + g * np.eye(model.n)
            nf = np.max(np.abs(F))
            if nf < 1e-11:
                break
            try:
                dx = np.linalg.solve(J, -F)
            except np.linalg.LinAlgError:
                return None
            step = np.clip(dx, -0.2, 0.2)
            lam = 1.0
            while lam > 1e-4:
                xn = xg + lam * step
                Fn = model.F(xn, p, th) + g * (xn - vs / 2)
                if np.max(np.abs(Fn)) < nf:
                    break
                lam /= 2
            xg = xn
        x = xg
    return newton(model, x, p, th)


def nominal_params(net, rg):
    return np.array([sum(to_float(v) for v in rg.param_range(nm)) / 2 for nm in rg.param_names])


def nominal_solution(model):
    """Cached on the model object (an id()-keyed cache would hand a later model the stale
    solution of a garbage-collected one with the same id)."""
    if getattr(model, "_nominal", None) is None:
        p = nominal_params(model.net, model.rg)
        st = getattr(model.rg, "start", {})
        x = None
        if st:                      # [start]: a self-biased circuit's on-state seed (untrusted)
            x = newton(model, [float(st.get(nd, 0)) for nd in model.net.nodes], p, it=400)
        if x is None:
            x = gmin_solve(model, p)
        if x is None:
            raise RuntimeError("no nominal operating point found")
        model._nominal = (p, x)
    return model._nominal


def continuation(model, p, p_from, x_from, th=None, th_from=None, steps=10):
    x = np.array(x_from)
    th_from = model.theta(p_from) if th_from is None else th_from
    th_to = model.theta(p) if th is None else th
    for t in np.linspace(0, 1, steps + 1)[1:]:
        x = newton(model, x, p_from + t * (p - p_from), th_from + t * (th_to - th_from))
        if x is None:
            return None
    return x


def solve(net, rg, params, x0=None, theta=None, model=None):
    """Operating point at `params` on the branch of the nominal solution."""
    model = model or Model(net, rg)
    p = np.asarray(params, float)
    seeded = bool(getattr(model.rg, "start", None))
    if seeded:     # self-biased: stay on the seeded branch (a Newton step from another point's
        pn, xn = nominal_solution(model)      # solution can fall into the dead state)
        x = continuation(model, p, pn, xn, theta, steps=20)
        if x is not None:
            return x
    if x0 is not None:
        x = newton(model, x0, p, theta)
        if x is not None:
            return x
    pn, xn = nominal_solution(model)
    x = newton(model, xn, p, theta)
    if x is None or not within_rails(model, x, p):
        x = continuation(model, p, pn, xn, theta)
    return x


def newton_window(model, x0, p, lo, hi, th=None, tol=1e-12, it=100):
    """Damped Newton with every iterate clipped into the box [lo, hi]; the root if it converges
    there (residual < 1e-8), else None."""
    x = np.clip(np.array(x0, float), lo, hi)
    for _ in range(it):
        F, J, _, _ = model.eval(x, p, th)
        nf = np.max(np.abs(F))
        if nf < tol:
            break
        try:
            dx = np.linalg.solve(J, -F)
        except np.linalg.LinAlgError:
            return None
        if not np.all(np.isfinite(dx)):
            return None
        lam = 1.0
        while lam > 1e-6:
            xn = np.clip(x + lam * dx, lo, hi)
            if np.max(np.abs(model.F(xn, p, th))) < nf:
                break
            lam /= 2
        x = xn
    return x if np.max(np.abs(model.F(x, p, th))) < 1e-8 else None


def solve_in_window(net, rg, params, lo, hi, model=None, plain=False):
    """(x, other): x a float solution inside the box [lo, hi] (a dc theorem's proven windows,
    node order) or None; other a solution the plain `solve` found OUTSIDE the box, else None.
    The plain solve is tried first (on the nominal branch; for a circuit whose solution there
    lies in the windows nothing changes); if its root is outside or missing, Newton is restarted
    from the nominal solution (when it is in the box), the window centre and the clipped root,
then by continuation from the nominal point, with the iterate kept in the box. A
    self-biased circuit has dead states, and the nominal branch may be one of them.
    With `plain`, returns (x, other, x_plain): x_plain the plain solve's root (no window
    knowledge; inside the box or not, or None)."""
    model = model or Model(net, rg)
    lo, hi = np.asarray(lo, float), np.asarray(hi, float)
    p = np.asarray(params, float)
    inside = lambda x: x is not None and bool(np.all(x >= lo) and np.all(x <= hi))
    x = solve(net, rg, p, model=model)
    x_plain = x
    out = (lambda y, o: (y, o, x_plain)) if plain else (lambda y, o: (y, o))
    if inside(x):
        return out(x, None)
    other = x
    pn, xn = nominal_solution(model)
    starts = ([xn] if inside(xn) else []) + [(lo + hi) / 2] + (
        [np.clip(x, lo, hi)] if x is not None else [])
    for x0 in starts:
        y = newton_window(model, x0, p, lo, hi)
        if inside(y):
            return out(y, other)
    if inside(xn):                  # continuation from the nominal point, kept in the box
        y, thn, th = xn, model.theta(pn), model.theta(p)
        for t in np.linspace(0, 1, 21)[1:]:
            y = newton_window(model, y, pn + t * (p - pn), lo, hi, thn + t * (th - thn))
            if y is None:
                break
        if inside(y):
            return out(y, other)
    return out(None, other)


def window_bounds(claim, nodes):
    """(lo, hi) float arrays of a claim's windows in netlist node order."""
    lo = np.array([float(claim.windows[nd][0]) for nd in nodes])
    hi = np.array([float(claim.windows[nd][1]) for nd in nodes])
    return lo, hi


def within_rails(model, x, p, slack=0.1):
    """True if every node lies between the lowest and highest fixed voltage (ground and the
    V sources at p) within `slack` V: a Newton step from the nominal point can land on a
    spurious root far outside the supplies (seen once in 10,000 samples with a ranged λ0), and
    such a point is not on the nominal branch."""
    fixed = [0.0] + [p[j] if j is not None else v for j, v in model.vsrc.values()]
    return bool(np.all(x >= min(fixed) - slack) and np.all(x <= max(fixed) + slack))


def _corner_groups(rg):
    """Parameter indices per corner bit."""
    # corner bits: one per parameter, except that ranged lambda0_n and lambda0_p share one
    # (they move together), placed where the first of them is
    lams = set(getattr(rg, "lambdas", {}).values())
    group = []
    for j, nm in enumerate(rg.param_names):
        if nm in lams and any(rg.param_names[g[0]] in lams for g in group):
            next(g for g in group if rg.param_names[g[0]] in lams).append(j)
        else:
            group.append([j])
    return group


def corner_count(rg, n):
    """How many corners `sample_points(rg, n, ...)` includes: all 2^bits if they fit in n,
    else none."""
    k = 2 ** len(_corner_groups(rg))
    return k if k <= n else 0


def sample_points(rg, n, seed):
    """All corners of the parameter box (if they fit in n; `corner_count`) plus uniform random
    points."""
    lo = np.array([to_float(rg.param_range(nm)[0]) for nm in rg.param_names])
    hi = np.array([to_float(rg.param_range(nm)[1]) for nm in rg.param_names])
    m = len(lo)
    rng = np.random.default_rng(seed)
    pts = []
    group = _corner_groups(rg)
    if corner_count(rg, n):
        for bits in itertools.product([0, 1], repeat=len(group)):
            up = np.zeros(m, bool)
            for b, g in zip(bits, group):
                up[g] = bool(b)
            pts.append(np.where(up, hi, lo))
    while len(pts) < n:
        pts.append(lo + rng.random(m) * (hi - lo))
    return np.array(pts)


def sample(net, rg, n=4000, seed=1, windows=None):
    """Solve at n sample points. Returns dict with P, X, headroom (dev -> array),
    overdrive, regions (dev -> list), unsolved count. With `windows` ((lo, hi) node arrays, a
    dc theorem's proven windows), two steps per point:
    1. the plain solve, with no knowledge of the windows (`X_plain`; `plain_inside`,
       `plain_outside`, `plain_none` count its roots inside the windows, outside them, and
       points with no root): the independent containment statistic;
    2. the windowed solve (`solve_in_window`: a solution inside the windows, by construction)
       for the spec items; `outside` counts the points where step 1 found a solution outside
       the windows, `only_outside` those of them where step 2 found none inside."""
    model = Model(net, rg)
    P = sample_points(rg, n, seed)
    pn, xn = nominal_solution(model)
    X = np.full((len(P), model.n), np.nan)
    H = {dv["name"]: np.full(len(P), np.nan) for dv in model.devs}
    Dd = {dv["name"]: np.full(len(P), np.nan) for dv in model.devs}
    R = {dv["name"]: [None] * len(P) for dv in model.devs}
    unsolved = outside = only_outside = plain_in = plain_out = plain_none = 0
    Xp = np.full((len(P), model.n), np.nan)
    wlo, whi = (np.asarray(w, float) for w in windows) if windows is not None else (None, None)
    for k, p in enumerate(P):
        if windows is None:
            x = solve(net, rg, p, model=model)
        else:
            x, other, xp = solve_in_window(net, rg, p, wlo, whi, model=model, plain=True)
            outside += other is not None
            only_outside += x is None and other is not None
            if xp is None:
                plain_none += 1
            else:
                Xp[k] = xp
                if np.all(xp >= wlo) and np.all(xp <= whi):
                    plain_in += 1
                else:
                    plain_out += 1
        if x is None:
            unsolved += 1
            continue
        X[k] = x
        _, _, regions, biases = model.eval(x, p)
        for nm, (vgs, vds, vsb, d) in biases.items():
            Dd[nm][k], H[nm][k] = model.dm.float_spec(d, vds)   # overdrive, vds − vdsat
            R[nm][k] = regions[nm]
    return dict(P=P, X=X, headroom=H, overdrive=Dd, regions=R, unsolved=unsolved,
                nominal=(pn, xn), corners=corner_count(rg, n), outside=outside,
                only_outside=only_outside, X_plain=Xp, plain_inside=plain_in,
                plain_outside=plain_out, plain_none=plain_none)
