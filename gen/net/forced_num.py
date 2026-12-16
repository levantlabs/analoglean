"""Float model of the output-forced problem (docs/net-checker-spec.md §12; untrusted, for the
search and the cross-checks).

`ForcedModel` has the interface of `numeric.Model` that the search uses (n, m, net, rg, idx,
theta, eval, F, J, sens, supply) in the forced coordinates: unknowns y = the node voltages with
v_o replaced by u (the value of the free source k); the parameter vector p has Vo in the slot
of k. G(y, p) = F(x, q) with x = y with x_o := p_k and q = p with q_k := y_o: the same KCL
equations, at every original unknown node including o. Its Jacobian is J with column o replaced
by ∂F/∂u_k.
"""
import dataclasses

import numpy as np

from . import numeric


def box_ranges(rg):
    """The ranges with the free source's slot carrying the forced swing (spec §12.3)."""
    s = rg.solve
    src = dict(rg.sources)
    src[s.free] = (s.lo, s.hi)
    return dataclasses.replace(rg, sources=src, solve=None)


class ForcedModel:
    def __init__(self, net, rg):
        self.net, self.rg_orig = net, rg
        self.rg = box_ranges(rg)
        self.base = numeric.Model(net, rg)
        s = rg.solve
        self.n, self.m = self.base.n, self.base.m
        self.idx, self.pidx = self.base.idx, self.base.pidx
        self.T0, self.jT = self.base.T0, self.base.jT
        self.io = self.base.idx[s.node]
        self.jk = self.base.pidx[s.free]
        self.jref = self.base.pidx[s.ref]
        self._nominal = None

    # coordinates
    def split(self, y, p):
        x = np.array(y, float)
        x[self.io] = p[self.jk]
        q = np.array(p, float)
        q[self.jk] = y[self.io]
        return x, q

    def theta(self, p):
        return self.base.theta(p)

    def supply(self, p):
        return self.base.supply(p)

    def du_column(self, x, q, th):
        """∂F/∂u_k at (x, q): central difference (F is linear in a current source)."""
        j = self.jk
        h = 1e-6 * max(1.0, abs(q[j]))
        a, b = q.copy(), q.copy()
        a[j] += h
        b[j] -= h
        return (self.base.F(x, a, th) - self.base.F(x, b, th)) / (2 * h)

    def eval(self, y, p, th=None, jac=True):
        th = self.theta(p) if th is None else th
        x, q = self.split(y, p)
        F, J, regions, bias = self.base.eval(x, q, th, jac)
        if jac:
            J = J.copy()
            J[:, self.io] = self.du_column(x, q, th)
        return F, J, regions, bias

    def F(self, y, p, th=None):
        return self.eval(y, p, th, jac=False)[0]

    def J(self, y, p, th=None):
        return self.eval(y, p, th)[1]

    def sens(self, y, p, th):
        """(∂G/∂p (n×m), ∂G/∂θ): the slot of k (Vo) gives the original column o."""
        Fp = np.zeros((self.n, self.m))
        for j in range(self.m):
            h = 1e-6 * max(1.0, abs(p[j]))
            pp, pm = p.copy(), p.copy()
            pp[j] += h
            pm[j] -= h
            Fp[:, j] = (self.F(y, pp, th) - self.F(y, pm, th)) / (2 * h)
        h = 1e-6
        Fth = (self.F(y, p, th + h) - self.F(y, p, th - h)) / (2 * h)
        return Fp, Fth

    # solving
    def tied(self, p, th=None):
        """Open-loop solution with u = the reference source's value (vid = 0): (y, its v_o)."""
        q = np.array(p, float)
        q[self.jk] = q[self.jref]
        x = numeric.solve(self.net, self.rg_orig, q, theta=th, model=self.base)
        if x is None:
            x = numeric.gmin_solve(self.base, q, th)
        if x is None:
            return None, None
        y = x.copy()
        y[self.io] = q[self.jk]
        return y, x[self.io]

    def solve(self, p, th=None, yguess=None, steps=24):
        """y at p (Vo = p_k): Newton from yguess, else continuation in Vo from the tied point."""
        if yguess is not None:
            y = numeric.newton(self, yguess, p, th)
            if y is not None:
                return y
        y, vo0 = self.tied(p, th)
        if y is None:
            return None
        vo = p[self.jk]
        for t in np.linspace(0, 1, steps + 1)[1:]:
            pp = np.array(p, float)
            pp[self.jk] = vo0 + t * (vo - vo0)
            y = numeric.newton(self, y, pp, th)
            if y is None:
                return None
        return y


def nominal_solution(model: ForcedModel):
    if model._nominal is None:
        p = numeric.nominal_params(model.net, model.rg)
        y = model.solve(p)
        if y is None:
            raise RuntimeError("no nominal forced operating point found")
        model._nominal = (p, y)
    return model._nominal


def sample(net, rg, n=4000, seed=1):
    """Sampled forced solutions over PVT × swing: dict P (box points, Vo in the slot of k),
    Y (forced unknowns, NaN if unsolved), X and Q (original coordinates)."""
    model = ForcedModel(net, rg)
    P = numeric.sample_points(model.rg, n, seed)
    pn, yn = nominal_solution(model)
    Y = np.full((len(P), model.n), np.nan)
    X, Qs = np.full_like(Y, np.nan), np.array(P, float)
    prev = None
    for i, p in enumerate(P):
        y = model.solve(p, yguess=yn)
        if y is None and prev is not None:
            y = model.solve(p, yguess=prev)
        if y is None:
            y = model.solve(p)
        if y is None:      # continuation in every parameter from the nominal point
            y = numeric.continuation(model, p, pn, yn, steps=40)
        if y is not None:
            Y[i] = y
            X[i], Qs[i] = model.split(y, p)
            prev = y
    return dict(P=P, Y=Y, X=X, Q=Qs, model=model, corners=numeric.corner_count(model.rg, n))


def sample_full(net, rg, n=4000, seed=1):
    """`sample` in the shape of numeric.sample (for `cli sample`): P = the original parameters
    (the free source at its solved value u), X = the node voltages (node o = Vo exactly),
    headroom, overdrive, regions, unsolved, nominal; plus Pbox (Vo in the free slot), Y (forced
    unknowns) and the model. An unsolved point has NaN rows."""
    s = sample(net, rg, n, seed)
    fm = s["model"]
    base = fm.base
    X, Q = s["X"], s["Q"]
    H = {dv["name"]: np.full(len(X), np.nan) for dv in base.devs}
    Dd = {dv["name"]: np.full(len(X), np.nan) for dv in base.devs}
    R = {dv["name"]: [None] * len(X) for dv in base.devs}
    unsolved = 0
    for k, (x, q) in enumerate(zip(X, Q)):
        if np.isnan(x[0]):
            unsolved += 1
            continue
        _, _, regions, biases = base.eval(x, q)
        for nm, (vgs, vds, vsb, d) in biases.items():
            Dd[nm][k], H[nm][k] = base.dm.float_spec(d, vds)    # overdrive, vds − vdsat
            R[nm][k] = regions[nm]
    pn, yn = nominal_solution(fm)
    xn, qn = fm.split(yn, pn)
    return dict(P=Q, X=X, headroom=H, overdrive=Dd, regions=R, unsolved=unsolved,
                nominal=(qn, xn), Pbox=s["P"], Y=s["Y"], model=fm, corners=s["corners"])

