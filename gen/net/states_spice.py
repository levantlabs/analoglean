"""ngspice cross-check of a states theorem (spec §14): `cli states --lean-spice`.

On the ORIGINAL deck (spicecheck.deck: LEVEL=1 cards matching the project's model, ranged values
by `alter`; see spicecheck's docstring for what is exact and what is approximated), at
spicecheck.points (nominal, and the corners of temperature and the ranged sources with slow and
fast process), for every window k:

1. the float solution x_k in the window (states_num multistart; exactly one is required, as in
   the sampling check);
2. ngspice `op` with `.nodeset` at the window's centre must converge to a point inside the window
   within TOL_V of x_k ("nodeset at window centre");
3. if it does not (a metastable state is a saddle; ngspice's Newton from the centre may run to a
   stable state), ngspice `op` with `.nodeset` at x_k itself ("nodeset at float solution");
4. if that does not hold either, a pinned-node check: node 0 of the netlist held at x_k[0] by an
   added source `Vpin__`; ngspice solves the other nodes, which must be within TOL_V of x_k, and
   the current the pin supplies, turned into the voltage error it stands for
   (|i| / |s|, s the Schur complement of the float Jacobian at x_k for that node), must be at
   most TOL_V ("pinned node <name>"). This checks that x_k is a DC solution of ngspice's own
   equations without asking ngspice's Newton to stay on a saddle.

One `op` gives one solution, so this check is per window: it does not test "exactly these
states" (no other solution in the box); that is the float multistart's job (states_num,
`--lean-sample`) and the theorem's.

Every (point, window) is reported with the mode that held; a pair where none holds is a
violation. Floats and ngspice, not a proof.

Observed on the latch (2026-12-10): all 27 pairs, the metastable window included, hold by
`.nodeset` at the window centre; ngspice's Newton from a nodeset near the saddle converges to the
saddle (Newton does not prefer stable points). The two fallbacks are exercised by tests (an
off-centre window whose centre leads to a stable state; `op` made unavailable).
"""
import re

import numpy as np

from . import numeric, spicecheck, states_num
from .fixed import D
from .spicecheck import SpiceCheckError, TOL_V

PIN = "Vpin__"
MODES = ("nodeset at window centre", "nodeset at float solution", "pinned node")


def _with_nodeset(d, net, x):
    guess = " ".join(f"v({nd})={float(v)!r}" for nd, v in zip(net.nodes, x))
    return d.replace(".control", f".nodeset {guess}\n.control", 1)


def _pinned_text(sp_text, node, v):
    lines = sp_text.splitlines()
    for i, ln in enumerate(lines):
        if ln.strip().lower() == ".end":
            return "\n".join(lines[:i] + [f"{PIN} {node} 0 {float(v)!r}"] + lines[i:]) + "\n"
    raise SpiceCheckError("no .end line")


def _volts(vals, net):
    return np.array([vals[nd.lower()] for nd in net.nodes])


def _schur(J, i):
    """Schur complement of J for row/column i (µA/V)."""
    r = [k for k in range(J.shape[0]) if k != i]
    if not r:
        return J[i, i]
    return J[i, i] - J[i, r] @ np.linalg.solve(J[np.ix_(r, r)], J[r, i])


def check_window(net, rg, sp_text, p, w, xk, model, exe):
    """(mode, ngspice node voltages, detail) of the first mode that holds; raises
    SpiceCheckError with every mode's reason if none does."""
    inw = lambda v: all(a / D - 1e-9 <= vi <= b / D + 1e-9 for vi, (a, b) in zip(v, w))
    why = []
    base = spicecheck.deck(sp_text, rg, p)
    centre = np.array([(a + b) / 2 / D for a, b in w])
    for mode, guess in ((MODES[0], centre), (MODES[1], xk)):
        try:
            v = _volts(spicecheck.run_ngspice(_with_nodeset(base, net, guess), exe), net)
        except (SpiceCheckError, KeyError) as e:
            why.append(f"{mode}: {str(e).splitlines()[0]}")
            continue
        err = float(np.max(np.abs(v - xk)))
        if inw(v) and err <= TOL_V:
            return mode, v, f"|ngspice − float| {err:.2e} V"
        why.append(f"{mode}: ngspice at {np.round(v, 6).tolist()} "
                   f"({'inside' if inw(v) else 'outside'} the window, |Δ| {err:.2e} V)")
    i0 = 0
    try:
        d = spicecheck.deck(_pinned_text(sp_text, net.nodes[i0], xk[i0]), rg, p)
        d = spicecheck._control(_with_nodeset(d, net, xk), "op\nprint all")
        out = spicecheck._run_raw(d, exe)
        vals = {m.group(1).lower(): float(m.group(2)) for m in re.finditer(
            r"^\s*([A-Za-z_][\w.#]*)\s*=\s*([-+0-9.eE]+)\s*$", out, re.M)}
        v = _volts(vals, net)
        i_pin = vals[f"{PIN.lower()}#branch"]                 # A
        s = abs(_schur(states_num._jac(model, xk, p), i0))     # µA/V
        verr = abs(i_pin) * 1e6 / s if s > 0 else float("inf")
        err = float(np.max(np.abs(v - xk)))
        if err <= TOL_V and verr <= TOL_V:
            return (f"{MODES[2]} {net.nodes[i0]}", v,
                    f"|ngspice − float| {err:.2e} V, pin current {i_pin:.2e} A ≙ {verr:.2e} V")
        why.append(f"{MODES[2]} {net.nodes[i0]}: |Δ| {err:.2e} V, pin current {i_pin:.2e} A "
                   f"≙ {verr:.2e} V")
    except (SpiceCheckError, KeyError, np.linalg.LinAlgError) as e:
        why.append(f"{MODES[2]}: {str(e).splitlines()[0]}")
    raise SpiceCheckError("; ".join(why))


def check(net, rg, sp_text, B, W, exe, log=print):
    """(violations, rows, mode counts)."""
    model = numeric.Model(net, rg)
    viol, rows, counts = [], [], {}
    for label, p in spicecheck.points(rg):
        sols = states_num.solutions(model, p, B, W)
        for k, w in enumerate(W):
            ins = [x for x in sols if all(a / D - 1e-9 <= xi <= b / D + 1e-9
                                          for xi, (a, b) in zip(x, w))]
            if len(ins) != 1:
                viol.append(f"{label}, window {k}: the float multistart finds {len(ins)} solutions")
                continue
            try:
                mode, v, det = check_window(net, rg, sp_text, p, w, ins[0], model, exe)
            except SpiceCheckError as e:
                viol.append(f"{label}, window {k}: no mode holds: {e}")
                continue
            counts[mode] = counts.get(mode, 0) + 1
            rows.append(f"{label}, window {k}: {mode}; ngspice {np.round(v, 9).tolist()}; {det}")
    return viol, rows, counts
