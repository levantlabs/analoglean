"""Float small-signal DC gain of a netlist at a solved operating point (cross-checks only).

The definition is the one the Lean theorem states (`Net.MeetsGain`, docs/net-checker-spec.md
§9.1), evaluated in floating point for the ngspice cross-checks. With F the KCL residual of numeric.Model and J = ∂F/∂x at the solution:

- loop gain broken at MOS `dev`'s gate g (drain d, source s): b = the device's gm column
  (+gm at d, −gm at s, unknown rows only), J' = J − b·e_gᵀ, T = (J'⁻¹·b)_g, positive for
  negative feedback;
- transfer gain from source u to node o: x = J⁻¹·(−∂F/∂u), gain x_o (V/V, or V/µA for a
  current source).

`signed` applies the spec's sign convention: the bounded quantity is the gain, or −gain with
`inverting = true`.
"""
import numpy as np

from . import numeric


def gm_of(model, x, p, j, th=None):
    """gm of MOS number j by the model's own float law (numeric.Model's device model)."""
    dv = model.devs[j]
    th = model.theta(p) if th is None else th
    vgs, vds, vsb = model.bias(dv, x, p)
    if hasattr(model.dm, "set_device"):
        model.dm.set_device(dv["name"])
    if hasattr(model.dm, "set_point"):
        model.dm.set_point(model.rg.param_names, p)
    _, gm, _, _, _ = model.dm.partials(model.k0(dv, p), model.vt0(dv, p), p[dv["jeta"]],
                                       model.lam(dv, p), dv["kappa"], model.T0, th, p[model.jT],
                                       vgs, vds, vsb, model.mp(dv, p))
    return gm


def loop_gain(model, x, p, dev, th=None):
    net = model.net
    j = [e.name for e in net.mos].index(dev)
    e = net.mos[j]
    gm = gm_of(model, x, p, j, th)
    b = np.zeros(model.n)
    for nd, sg in ((e.terminals[0], 1.0), (e.terminals[2], -1.0)):
        if nd in model.idx:
            b[model.idx[nd]] += sg * gm
    ig = model.idx[e.terminals[1]]
    Jp = model.J(x, p, th)
    Jp[:, ig] -= b
    return float(np.linalg.solve(Jp, b)[ig])


def dF_dsource(model, x, p, src, th=None):
    """∂F/∂u for the ranged source u (central difference; F is linear in a current source)."""
    j = model.pidx[src]
    h = 1e-5 * max(1.0, abs(p[j]))
    pp, pm = p.copy(), p.copy()
    pp[j] += h
    pm[j] -= h
    return (model.F(x, pp, th) - model.F(x, pm, th)) / (2 * h)


def transfer_gain(model, x, p, src, out, th=None):
    J = model.J(x, p, th)
    return float(np.linalg.solve(J, -dF_dsource(model, x, p, src, th))[model.idx[out]])


def gain(model, x, p, g):
    """The gain of spec `g` (a ranges.GainSpec) at the solution x, unsigned."""
    if g.kind == "loop":
        return loop_gain(model, x, p, g.dev)
    return transfer_gain(model, x, p, g.src, g.out)


def safe_gain(model, x, p, g):
    """gain(), or NaN when the (broken) Jacobian is singular: a cross-check counts a non-finite
    gain as a violation, never as a pass."""
    try:
        return gain(model, x, p, g)
    except np.linalg.LinAlgError:
        return float("nan")


def declares_gain(lean_text) -> bool:
    """The module declares `theorem gain` (so a missing or unreadable gainSpec is an error)."""
    import re
    return re.search(r"^theorem gain\b", lean_text, re.M) is not None


def signed(g, value):
    return -value if g.inverting else value


def spec_of_module(net, rg, lean_text):
    """The module's `gainSpec` as a ranges.GainSpec (names resolved with the netlist's node
    order and the ranges' source order), or None for a DC module."""
    from . import lean_emit
    from .ranges import GainSpec
    r = lean_emit.read_gain(lean_text)
    if r is None:
        return None
    mn = (r["min"].numerator, r["min"].denominator)
    if r["kind"] == "loop":
        return GainSpec(kind="loop", min=mn, dev=r["dev"], inverting=r["inverting"])
    return GainSpec(kind="transfer", min=mn, src=list(rg.sources)[r["src_index"]],
                    out=net.nodes[r["out_index"]], inverting=r["inverting"])


def describe(g) -> str:
    s = f"loop gain at {g.dev}.g" if g.kind == "loop" else f"gain {g.src} -> {g.out}"
    return f"-({s})" if g.inverting else s
