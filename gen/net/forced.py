"""Output-forced solve (docs/net-checker-spec.md §12): the integer parts (structure checks and
front-end rules in use; the leaf check belongs to the DEPRECATED Python integer checker and decides
nothing, the Lean checker executable is the gate).

With [solve] (free = source k, ref = source j, force = node o over [lo, hi], offset_max Y) the
unknowns of the DC problem are the node voltages with v_o replaced by u = the value of source
k; the box coordinate of k carries Vo (the forced value of node o). Everything else is the DC
check of §6 on that problem: the input forms of §5.3 with node o's form and source k's form
exchanged (`inputs`), the Jacobian J of §5.5 with column o replaced by ∂F/∂u (`swapped_J`),
plus the offset check |u − u_j| <= Y (`offset_forms`). The gain stage (§9, form 2 from k to o)
uses the ORIGINAL J of the same tube pass.

Integer-only, like check.py (imported by the checker): no float or numpy code here.
"""
from .fixed import D


def free_element(net, rg):
    return next(e for e in net.elements if e.name == rg.solve.free)


# ------------------------------------------------------------------ structure (spec §12.2)

def structure(net, rg) -> str:
    """'' if [solve] and [spec.gain] fit the netlist and each other, else the reason: the
    checker's structure items of §12.2, exactly those of the Lean checker and in its order."""
    s = rg.solve
    # 0. modelFree of free, then of ref (§5.4; before rangesOk in checkCoverForced)
    for key, name in (("free", s.free), ("ref", s.ref)):
        if name in rg.model_exts.values():
            return f"solve: {key} = {name} is a model parameter, not a source (§5.4)"
    # 1. rangesOk on the ORIGINAL ranges: every parameter interval non-empty (free's own too)
    for name in rg.param_names:
        a, b = rg.param_range(name)
        if not _le(a, b):
            return f"solve: range of {name} is empty (lo > hi)"
    # 2. lo <= hi of the swing
    if not _le(s.lo, s.hi):
        return "solve: force.value lo > hi"
    # 3. 0 <= offset_max
    if s.offset_max[0] < 0 or s.offset_max[1] <= 0:
        return "solve: offset_max must be a rational >= 0"
    # 4. free != ref
    if s.free == s.ref:
        return "solve: free and ref must be different sources"
    # 5. free and ref are external parameters (ranged V or I sources)
    els = {e.name: e for e in net.elements}
    for key, name in (("free", s.free), ("ref", s.ref)):
        if name not in rg.sources:
            return f"solve: {key} = {name} is not a ranged source"
        if name not in els or els[name].kind not in ("V", "I"):
            return f"solve: {key} = {name} is not a V or I element of the netlist"
    # 6. the forced node is an unknown node
    if s.node not in net.nodes:
        return f"solve: force.node = {s.node} is not an unknown node"
    # 7. the gain spec is the transfer gain free -> node
    g = rg.gain
    if g is None:
        return "solve: needs [spec.gain] (from = free, to = force.node)"
    if g.kind != "transfer" or g.src != s.free or g.out != s.node:
        return (f"solve: [spec.gain] must be from = {s.free}, to = {s.node} (the free source "
                "and the forced node)")
    return ""


def front_end(net, rg) -> str:
    """Deck rules the front end (cli, prove) enforces before any search, beyond the checker's
    structure items (spec §12.2, front-end rules F1-F2): free and ref of the same kind; a V
    free source's node is a terminal of exactly one other element."""
    s = rg.solve
    els = {e.name: e for e in net.elements}
    if s.free in els and s.ref in els and els[s.free].kind != els[s.ref].kind:
        return "solve: free and ref must be sources of the same kind (both V or both I)"
    e = els.get(s.free)
    if e is not None and e.kind == "V":
        v = e.terminals[0]
        users = [x.name for x in net.elements if x.name != e.name and v in x.terminals]
        if len(users) != 1:
            return (f"solve: the node {v} of free source {s.free} must be a terminal of exactly "
                    f"one other element (found {len(users)})")
    return ""


def _le(a, b):
    return a[0] * b[1] <= b[0] * a[1]


# ------------------------------------------------------------------ input forms (spec §12.4)

def inputs(ar, net, rg, box, c0, S, w, pr, th):
    """(P, TH, X) of the forced problem: check.make_inputs, then node o's form T_o (centre,
    sensitivities and tube of unknown index o) becomes the value of source k, and node o gets
    the box form of coordinate k (Vo)."""
    from .check import make_inputs
    s = rg.solve
    P, TH, X = make_inputs(ar, net, rg, box, c0, S, w, pr, th)
    Tu = X[s.node]
    X[s.node] = P[s.free]
    P = dict(P)
    P[s.free] = Tu
    e = free_element(net, rg)
    if e.kind == "V":
        X[e.terminals[0]] = Tu
    return P, TH, X


# ------------------------------------------------------------------ Jacobian (spec §12.5)

def source_column(ar, net, rg, dev):
    """∂F/∂u for the free source (n forms): an I source (a → b) gives κ(D) at a and κ(−D) at b
    (unknown rows); a V source gives the node column of §9.3 Form 2 (before negation)."""
    from .gain import node_column
    e = free_element(net, rg)
    if e.kind == "V":
        return node_column(ar, net, dev, e.terminals[0])
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    col = [ar.zero(True) for _ in net.nodes]
    a, b = e.terminals[0], e.terminals[1]
    if a in idx:
        col[idx[a]] = ar.add(col[idx[a]], ar.add_const(ar.zero(True), D))
    if b in idx:
        col[idx[b]] = ar.add(col[idx[b]], ar.add_const(ar.zero(True), -D))
    return col


def swapped_J(ar, net, rg, J, dev):
    """J_s: J without its column o, plus (i, o) := (∂F/∂u)_i for every unknown row i."""
    o = net.nodes.index(rg.solve.node)
    col = source_column(ar, net, rg, dev)
    Js = {key: f for key, f in J.items() if key[1] != o}
    for i in range(len(net.nodes)):
        Js[(i, o)] = col[i]
    return Js


# ------------------------------------------------------------------ offset (spec §12.6)

def offset_form(ar, rg, P):
    """Δ = u − u_ref on the tube-pass forms (P of `inputs`: P[free] is u's form)."""
    return ar.sub(P[rg.solve.free], P[rg.solve.ref])


def offset_ok(lo, hi, Y) -> bool:
    """−Y <= lo and hi <= Y, exactly (lo, hi at scale D; Y = (num, den))."""
    yn, yd = Y
    return hi * yd <= yn * D and -lo * yd <= yn * D


def unknown_names(net, rg):
    """Names of the unknowns of the forced problem, in index order: the nodes with node o
    replaced by the free source."""
    s = rg.solve
    return [s.free if nd == s.node else nd for nd in net.nodes]


def claim_by_node(net, rg, claim):
    """The claim with radii in node order (index o: the free source's radius), as the Lean
    `Spec` lists them (`rads` by unknown index, spec §12.6)."""
    from .check import Claim
    names = unknown_names(net, rg)
    return Claim(windows=dict(claim.windows),
                 isolation={nd: claim.isolation[names[i]] for i, nd in enumerate(net.nodes)})


def claim_by_unknown(net, rg, claim):
    """Inverse of `claim_by_node`: radii keyed by the unknown names."""
    from .check import Claim
    names = unknown_names(net, rg)
    return Claim(windows=dict(claim.windows),
                 isolation={names[i]: claim.isolation[nd] for i, nd in enumerate(net.nodes)})

