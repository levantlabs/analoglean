"""Gain stage of the DEPRECATED Python integer checker (docs/net-checker-spec.md §9; decides
nothing, see check.py and pyref.py; the Lean checker executable decides).

Integer-only, like check.py: imported by the checker, so no float or numpy code here.
`gain_system` is written against the arithmetic interface of `check.circuit_forms` (any `ar`),
so the search builds the same system on its float twin to choose leaves; `gain_stage` here
runs only in its own deprecated unit tests.

The quantities (§9.1): form 1 (loop gain broken at a MOS gate g): M = J with the device's gm
removed from column g, r = −(removed column), T = −x_g; form 2 (transfer gain from source u to
node o): M = J, r = −∂F/∂u, gain x_o; x = M⁻¹·r in both. A leaf carries a preconditioner Cg,
an approximate solution xg and a weight vector wg; the check verifies, exactly,
|I − Cg·M| ≤ Bg, |Cg·(M·xg − r)| ≤ Rg, Bg·wg ≤ q·wg, Bg·wg + Rg ≤ wg, then the gain bound
σ·xg_o − wg_o ≥ min.
"""
from dataclasses import dataclass, field

from .fixed import D


@dataclass
class GainData:
    """Certificate data of one leaf (spec §9.7), fixed ints: Cg (n × n), xg (n), wg (n, > 0)."""
    C: list
    x: list
    w: list


@dataclass
class GainResult:
    failed: str = ""          # '' | 'gain-contraction' | 'gain-enclosure' | 'gain-min'
    reason: str = ""
    gb: int = None            # s·σ·xg_o − wg_o (scale D): the leaf's gain lower bound
    Bg2: list = None
    Rg3: list = None
    bwg3: list = None
    detail: dict = field(default_factory=dict)


# ------------------------------------------------------------------ structure (spec §9.6)

def spec_structure(net, rg) -> str:
    """Item 12 of §9.6: '' if the gain spec fits the netlist, else the reason."""
    g = rg.gain
    why = _spec_netlist(net, rg, g)
    if why:
        return why
    if type(g.min) is not tuple or len(g.min) != 2 or not all(type(v) is int for v in g.min) \
            or g.min[1] <= 0:
        return "gain: min must be a rational (num, den > 0)"
    return ""


def _spec_netlist(net, rg, g) -> str:
    if g.kind == "loop":
        els = [e for e in net.elements if e.name == g.dev]
        if not els:
            return f"gain: break device {g.dev} is not an element of the netlist"
        if els[0].kind != "M":
            return f"gain: break device {g.dev} is not a MOS"
        gate = els[0].terminals[1]
        if gate not in net.nodes:
            return (f"gain: gate {gate} of {g.dev} is not an unknown node (no loop through it)")
        return ""
    if g.kind == "transfer":
        if g.src not in rg.sources:
            return f"gain: from = {g.src} is not a ranged source"
        if g.src in rg.model_exts.values():           # Lean: gainModelOk / modelFree (§5.4)
            return f"gain: from = {g.src} is a model parameter, not a source (§5.4)"
        els = [e for e in net.elements if e.name == g.src]
        if not els or els[0].kind not in ("V", "I"):
            return f"gain: from = {g.src} is not a V or I element of the netlist"
        if g.out not in net.nodes:
            return f"gain: to = {g.out} is not an unknown node"
        return ""
    return f"gain: unknown kind {g.kind!r}"


def data_structure(net, rg, leaf) -> str:
    """Items 9–12 of §9.6 in order: '' or the reason (a `structure` failure)."""
    gd = getattr(leaf, "gain", None)
    if rg.gain is None:
        return "gain data given but the ranges file has no [spec.gain]" if gd is not None else ""
    if gd is None:
        return "the ranges file has [spec.gain] but the leaf has no gain data"
    n = len(net.nodes)
    ints = lambda xs: type(xs) is list and all(type(x) is int for x in xs)
    if (type(gd.C) is not list or len(gd.C) != n or any(not ints(row) or len(row) != n
                                                         for row in gd.C)
            or not ints(gd.x) or len(gd.x) != n or not ints(gd.w) or len(gd.w) != n):
        return "gain data has the wrong shape or non-integer entries"
    if any(v <= 0 for v in gd.w):
        return "gain weights wg must be positive"
    return spec_structure(net, rg)


# ------------------------------------------------------------------ the system (spec §9.3)

def lifted_partials(ar, net, dev, j, name):
    """(gmL, gdsL, gsbL, jsL) of MOS number j: the forms §5.5 adds to J (None for cutoff)."""
    rec = dev[name]
    if "gm" not in rec:
        return None
    aux = ar.Nt > ar.N
    b0 = ar.N + 3 * j
    gm = ar.lift(rec["gm"], b0 if aux else None)
    gds = ar.lift(rec["gds"], b0 + 1 if aux else None)
    gsb = ar.lift(rec["gsb"], b0 + 2 if aux else None)
    js = ar.sub(gsb, ar.add(gm, gds))
    return gm, gds, gsb, js


BRK = " brk"     # the new fixed node β of breakAt: no deck node can contain a space


def broken_netlist(net, dev_name):
    """breakAt(N, dev) (spec §9.3): the same netlist with the gate of the MOS `dev_name` on the
    new fixed node β; element order, unknown nodes and everything else unchanged."""
    import dataclasses
    from .netlist import Netlist
    els = []
    for e in net.elements:
        if e.kind == "M" and e.name == dev_name:
            d_, g_, s_, b_ = e.terminals
            e = dataclasses.replace(e, terminals=(d_, BRK, s_, b_))
        els.append(e)
    return Netlist(path=net.path, sha256=net.sha256, elements=els, nodes=list(net.nodes),
                   fixed=dict(net.fixed))


def node_column(ar, net, dev, v):
    """∂F/∂v_v for a fixed node v (spec §9.3, Form 2's V-source rule): n forms."""
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    col = [ar.zero(True) for _ in net.nodes]
    for j, e in enumerate(net.mos):
        lp = lifted_partials(ar, net, dev, j, e.name)
        if lp is None:
            continue
        gm, gds, gsb, js = lp
        d_, g_, s_, b_ = e.terminals
        for term, form in ((g_, gm), (d_, gds), (s_, js), (b_, ar.neg(gsb))):
            if term != v:
                continue
            for row, sign in ((d_, 1), (s_, -1)):
                if row in idx:
                    col[idx[row]] = ar.add(col[idx[row]], form if sign > 0 else ar.neg(form))
    for e in net.elements:
        if e.kind != "R":
            continue
        a, b = e.terminals
        gf = ar.const_q(e.value[0], e.value[1], True)
        if a == v and b in idx:
            col[idx[b]] = ar.add(col[idx[b]], ar.neg(gf))
        if b == v and a in idx:
            col[idx[a]] = ar.add(col[idx[a]], ar.neg(gf))
    return col


def gain_system(ar, net, rg, X, P, TH, regions, J, dev):
    """(M, r, σ, o) of spec §9.3 from the tube pass of a leaf: input forms X, P, TH, the
    leaf's regions, and the pass's J and device records. M: dict (row, col) -> form; r: n
    forms. Form 1 runs the J pass on breakAt(N, dev) with X_β = X_g."""
    g = rg.gain
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    n = len(net.nodes)
    if g.kind == "loop":
        e = next(x for x in net.mos if x.name == g.dev)
        g_ = e.terminals[1]
        ig = idx[g_]
        nb = broken_netlist(net, g.dev)
        Xb = dict(X)
        Xb[BRK] = X[g_]
        _, M, devb = _circuit_forms(ar, nb, rg, Xb, P, TH, regions)
        bcol = node_column(ar, nb, devb, BRK)
        r = [ar.neg(c) for c in bcol]
        return M, r, -1, ig
    src = next(e for e in net.elements if e.name == g.src)
    if src.kind == "I":
        r = [ar.zero(True) for _ in range(n)]
        a, b = src.terminals
        if a in idx:
            r[idx[a]] = ar.add(r[idx[a]], ar.add_const(ar.zero(True), -D))
        if b in idx:
            r[idx[b]] = ar.add(r[idx[b]], ar.add_const(ar.zero(True), D))
        return dict(J), r, 1, idx[g.out]
    col = node_column(ar, net, dev, src.terminals[0])
    r = [ar.neg(c) for c in col]
    return dict(J), r, 1, idx[g.out]


def _circuit_forms(ar, net, rg, X, P, TH, regions):
    from .check import circuit_forms
    return circuit_forms(ar, net, rg, X, P, TH, regions, "J")


def leaf_system(net, rg, leaf, ar, J, dev, pr, th):
    """gain_system for a leaf's integer tube pass (the input forms rebuilt exactly as
    check.tube_pass builds them)."""
    from .check import leaf_inputs
    P, TH, X = leaf_inputs(ar, net, rg, leaf.box, leaf.c0, leaf.S, leaf.w, pr, th)
    return gain_system(ar, net, rg, X, P, TH, leaf.regions, J, dev)


def sign(rg):
    """s·σ factor of the bound (spec §9.5): s = −1 with inverting = true."""
    return -1 if rg.gain.inverting else 1


# ------------------------------------------------------------------ bounds (spec §9.4)

def bound_Rg(M, r, C, x, n, Nt):
    """Rg3 (scale D³): |Cg·(M·xg − r)| bounded entrywise, the combination formed exactly as
    forms first, absolute values last."""
    rows = {}
    for (l, k), form in M.items():
        rows.setdefault(l, []).append((k, form))
    E = []
    for l in range(n):
        rl = r[l]
        ec = -D * rl.c
        ea = [-D * v for v in rl.a]
        er = D * rl.r
        for k, form in rows.get(l, ()):
            xk = x[k]
            if xk == 0:
                continue
            ec += form.c * xk
            for s_, v in enumerate(form.a):
                if v:
                    ea[s_] += v * xk
            er += form.r * abs(xk)
        E.append((ec, ea, er))
    Rg3 = []
    for i in range(n):
        Ci = C[i]
        c_, a_, r_ = 0, [0] * Nt, 0
        for l in range(n):
            cil = Ci[l]
            if cil == 0:
                continue
            ec, ea, er = E[l]
            c_ += cil * ec
            for s_, v in enumerate(ea):
                if v:
                    a_[s_] += cil * v
            r_ += abs(cil) * er
        Rg3.append(abs(c_) + sum(abs(v) for v in a_) + r_)
    return Rg3


def gain_bounds(M, r, gd: GainData, n, Nt):
    """(Bg2, Rg3, bwg3) of §9.4 for the system (M, r) and the leaf's gain data."""
    from .check import bound_B

    class _Ar:      # bound_B reads only ar.Nt
        pass
    ar = _Ar()
    ar.Nt = Nt
    Bg2, _ = bound_B(ar, M, gd.C, n)
    Rg3 = bound_Rg(M, r, gd.C, gd.x, n, Nt)
    bwg3 = [sum(Bg2[i][k] * gd.w[k] for k in range(n)) for i in range(n)]
    return Bg2, Rg3, bwg3


def compare(M, r, sigma, o, gd: GainData, mn: tuple, n, Nt, names=None) -> GainResult:
    """The comparisons of §9.5 on a system (M, r) (a pure function of forms and data, so the
    singular and degenerate cases can be tested on synthetic forms)."""
    from .check import Q
    qn, qd = Q
    DD = D * D
    Bg2, Rg3, bwg3 = gain_bounds(M, r, gd, n, Nt)
    res = GainResult(Bg2=Bg2, Rg3=Rg3, bwg3=bwg3)
    w = gd.w
    nm = (lambda i: names[i]) if names else str
    for i in range(n):
        if bwg3[i] * qd > qn * w[i] * DD:
            res.failed = "gain-contraction"
            res.reason = (f"gain contraction fails at node {nm(i)}: (Bg·wg)_i/wg_i = "
                          f"{_ratio(bwg3[i], w[i] * DD)} > q")
            res.detail = {"node": i}
            return res
        if bwg3[i] + Rg3[i] > w[i] * DD:
            res.failed = "gain-enclosure"
            res.reason = (f"gain enclosure fails at node {nm(i)}: (Bg·wg + Rg)_i/wg_i = "
                          f"{_ratio(bwg3[i] + Rg3[i], w[i] * DD)} > 1")
            res.detail = {"node": i}
            return res
    gb = sigma * gd.x[o] - w[o]
    res.gb = gb
    if gb * mn[1] < mn[0] * D:
        res.failed = "gain-min"
        res.reason = f"gain bound {_fx(gb)} below min {_rat(mn)}"
    return res


def gain_stage(net, rg, leaf, ar, J, dev, pr, th) -> GainResult:
    """The gain stage of a leaf (§9.5) on the integer tube pass (ar, J, dev) of check_leaf."""
    M, r, sigma, o = leaf_system(net, rg, leaf, ar, J, dev, pr, th)
    return compare(M, r, sign(rg) * sigma, o, leaf.gain, rg.gain.min, len(net.nodes), ar.Nt,
                   net.nodes)


def gain_stages(net, rg, leaf, settings=None, verdict=True) -> dict:
    """Conformance hook (§9.8): every gain stage quantity of a leaf whatever its verdict.
    {"structure": reason} if a structure check (§4.3, §9.6) fails; else Bg2, Rg3 (scale D²,
    D³), bwg3 (scale D³), gb (s·σ·xg_o − wg_o, scale D, computed even when a comparison fails),
    verdict (check_leaf's failed stage or ''; with verdict=False not computed: signoff reads only
    the stage values, never the deprecated Python checker's verdict)."""
    from . import check
    st = settings or check.Settings()
    why, syms = check.leaf_structure(net, rg, leaf, st)
    if why:
        return {"structure": why}
    if rg.gain is None:
        return {"structure": "no gain spec"}
    N, pr, th = syms
    ar, X, J, dev = check.tube_pass(net, rg, leaf, st, N, pr, th)
    M, r, sigma, o = leaf_system(net, rg, leaf, ar, J, dev, pr, th)
    n = len(net.nodes)
    Bg2, Rg3, bwg3 = gain_bounds(M, r, leaf.gain, n, ar.Nt)
    sg = sign(rg) * sigma
    out = {"Bg2": Bg2, "Rg3": Rg3, "bwg3": bwg3, "gb": sg * leaf.gain.x[o] - leaf.gain.w[o]}
    if verdict:
        out["verdict"] = check.check_leaf(net, rg, leaf, st).failed
    return out


# ------------------------------------------------------------------ messages

def _ratio(num, den):
    v = num * 1000 // den
    return f"{v // 1000}.{v % 1000:03d}"


def _fx(a):
    sign = "-" if a < 0 else ""
    a = abs(a)
    return f"{sign}{a // D}.{a % D:012d}"


def _rat(x):
    num, den = x
    v = num * 10**6 // den
    sign = "-" if v < 0 else ""
    v = abs(v)
    return f"{sign}{v // 10**6}.{v % 10**6:06d}"
