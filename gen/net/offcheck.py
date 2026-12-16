"""Cross-checks of a difference window (`[spec.offset]`, Lean `wins : List (NetCheck.DiffWin n r)`,
`Net.MeetsDiff`; untrusted, nothing proven): −max <= V(a) − V(b) <= max at the DC solution.

The window is read from the module (`def wins`), not from the ranges file, and compared with it.
Points: the caller's (cli sample's random and corner samples; spicecheck's process corners) plus
the corners of the offset box, which random points almost never reach with a dozen offset
variables (`rg.vars`: the [devices] mismatch and [params] variables):
- at every process corner of `spicecheck.points` (offsets at their midpoints there), the two
  offset corners that push V(a) − V(b) up and down: each variable at the end its own
  one-sided steps favour, then single flips while they push further (`extreme_corners`; at the
  nominal process these equal the max and min over all 4096 sign patterns of ota5_unity_mm);
- at the nominal process, every sign pattern of the offset variables when there are at most
  2^MAX_PATTERN_BITS (float only).
Prints the min and max of V(a) − V(b), the smallest slack to the window, and every violation.
"""
import itertools
import re

import numpy as np

from . import lean_emit, numeric
from .ranges import to_float

MAX_PATTERN_BITS = 12


def read_wins(text):
    """[(a, b, lo, hi)] from `def wins` of a generated module: a, b node names ('0' for ground;
    rails by their name in `rails`), lo, hi floats. [] when the module has no `wins`."""
    m = re.search(r"^def wins : List \(NetCheck\.DiffWin \d+ \d+\) :=\s*\[(.*?)\]\s*$", text,
                  re.S | re.M)
    if not m:
        if re.search(r"^def wins\b", text, re.M):
            raise lean_emit.LeanReadError("`def wins` is present but not in the generated form")
        return []
    nl = re.search(r"^def netlist : NetCheck\.Netlist \d+ \d+ \d+ where\n(.*?)(?=^def |\Z)",
                   text, re.S | re.M)
    if not nl:
        raise lean_emit.LeanReadError("netlist definition not found")
    nodes = re.findall(r'"([^"]*)"', re.search(r"nodeNames := \[(.*?)\]", nl.group(1)).group(1))
    rails_txt = re.search(r"rails := \[(.*?)\]\n", nl.group(1), re.S)
    rails = re.findall(r'⟨"([^"]*)", "[^"]*"', rails_txt.group(1)) if rails_txt else []

    def ref(t):
        t = t.strip()
        k = re.fullmatch(r"\.free (\d+)", t)
        if k:
            return nodes[int(k.group(1))]
        k = re.fullmatch(r"\.rail (\d+)", t)
        if k:
            return rails[int(k.group(1))]
        if t == ".gnd":
            return "0"
        raise lean_emit.LeanReadError(f"unreadable node reference {t!r} in wins")

    rat = r"\((-?\d+) / (\d+) : Rat\)"
    out = []
    for a, b, ln, ld, hn, hd in re.findall(
            r"⟨([^,⟩]+),\s*([^,⟩]+),\s*" + rat + r",\s*" + rat + r"⟩", m.group(1)):
        out.append((ref(a), ref(b), int(ln) / int(ld), int(hn) / int(hd)))
    if not out or len(out) != m.group(1).count("⟨"):
        raise lean_emit.LeanReadError(f"`def wins`: {len(out)} windows read of "
                                      f"{m.group(1).count('⟨')} written")
    return out


def module_wins(text, rg):
    """The module's windows; LeanReadError when a module that must have them (a difference
    window checker `checkCertXW` in its text, or [spec.offset] in its ranges file) has none."""
    wins = read_wins(text)
    if not wins and ("checkCertXW" in text or rg.offset is not None):
        raise lean_emit.LeanReadError("the module has no readable `def wins` but "
                                      + ("checks difference windows (checkCertXW)"
                                         if "checkCertXW" in text else
                                         "its ranges file has [spec.offset]"))
    return wins


def wins_problems(wins, rg):
    """'' or why the module's windows are not the ranges file's [spec.offset]."""
    o = rg.offset
    if o is None:
        return "the module has `wins` but the ranges file has no [spec.offset]"
    mx = o.max[0] / o.max[1]
    want = [(o.a, o.b, -mx, mx)]
    norm = lambda w: [(a.lower(), b.lower(), round(lo, 12), round(hi, 12)) for a, b, lo, hi in w]
    if norm(wins) != norm(want):
        return f"module windows {wins} differ from [spec.offset] {want}"
    return ""


def node_volt(net, rg, name, x, p):
    """V(name) at the float solution x, parameter point p: a free node, '0', or a V source's
    node (its value at p)."""
    if name == "0":
        return 0.0
    if name in net.nodes:
        return float(x[net.nodes.index(name)])
    for e in net.elements:
        if e.kind == "V" and e.terminals[0] == name and e.terminals[1] == "0":
            if e.name in rg.param_names:
                return float(p[rg.param_names.index(e.name)])
            return to_float(e.value)
    raise ValueError(f"node {name} is neither free, ground nor a grounded V source's node")


def diff(net, rg, w, x, p):
    a, b = w[0], w[1]
    return node_volt(net, rg, a, x, p) - node_volt(net, rg, b, x, p)


def offset_indices(rg):
    return [rg.param_names.index(v) for v in rg.vars if v in rg.param_names]


def _ends(rg, j):
    lo, hi = (to_float(q) for q in rg.param_range(rg.param_names[j]))
    return lo, hi


def _solver(net, rg, model, wlo, whi):
    """solve(p, x0=None): Newton kept in the proven windows from x0 (a neighbouring point's
    solution) when given, else numeric.solve_in_window."""
    def solve(p, x0=None):
        if x0 is not None:
            x = numeric.newton_window(model, x0, p, wlo, whi)
            if x is not None:
                return x
        return numeric.solve_in_window(net, rg, p, wlo, whi, model=model)[0]
    return solve


def extreme_corners(net, rg, model, w, p, solve, passes=3, obj=None, signs=(1, -1)):
    """The two offset corners at the process point p (every offset variable at an end) that
    push V(a) − V(b) up and down: start from the ends each variable's own one-sided steps
    favour (V(a) − V(b) with only that variable at lo, then at hi), then flip single variables
    while that moves the difference further (up to `passes` sweeps). `solve(p, x0) -> x or
    None`. [] if p has no float solution. `obj(x, q)` in place of V(a) − V(b) (w unused then;
    None or a non-finite value counts as unsolved); `signs`: 1 for the corner raising it, −1
    for the one lowering it."""
    idx = offset_indices(rg)
    x0 = solve(p)
    if x0 is None or not idx:
        return []
    near = lambda q: solve(q, x0)

    def val(q):
        x = near(q)
        if x is None:
            return None
        v = diff(net, rg, w, x, q) if obj is None else obj(x, q)
        return v if v is not None and np.isfinite(v) else None
    ends = {j: _ends(rg, j) for j in idx}
    dlo, dhi = {}, {}
    for j in idx:
        for e, store in ((0, dlo), (1, dhi)):
            q = np.array(p, float)
            q[j] = ends[j][e]
            store[j] = val(q)
    out = []
    for sign in signs:
        q = np.array(p, float)
        for j in idx:
            a, b = dlo[j], dhi[j]
            pick_hi = (a is None) or (b is not None and sign * b >= sign * a)
            q[j] = ends[j][1 if pick_hi else 0]
        best = val(q)
        for _ in range(passes):
            moved = False
            for j in idx:
                r = np.array(q)
                r[j] = ends[j][0] if q[j] == ends[j][1] else ends[j][1]
                v = val(r)
                if v is not None and (best is None or sign * v > sign * best):
                    q, best, moved = r, v, True
            if not moved:
                break
        out.append(q)
    return out


def process_points(rg):
    """spicecheck.points with every offset variable at its midpoint."""
    from . import spicecheck
    idx = offset_indices(rg)
    out = []
    for label, p in spicecheck.points(rg):
        p = np.array(p, float)
        for j in idx:
            lo, hi = _ends(rg, j)
            p[j] = (lo + hi) / 2
        out.append((label, p))
    return out


def corner_points(net, rg, model, w, solve, patterns=True):
    """[(label, p)]: per process point the two extreme offset corners; at the nominal process
    every sign pattern of the offset variables (when they fit in 2^MAX_PATTERN_BITS)."""
    idx = offset_indices(rg)
    out = []
    procs = process_points(rg)
    for label, p in procs:
        for tag, q in zip(("up", "down"), extreme_corners(net, rg, model, w, p, solve)):
            out.append((f"{label} offsets {tag}", q))
    if patterns and idx and len(idx) <= MAX_PATTERN_BITS:
        pn = procs[0][1]
        xn = solve(pn)
        for bits in itertools.product((0, 1), repeat=len(idx)):
            q = np.array(pn, float)
            for b, j in zip(bits, idx):
                q[j] = _ends(rg, j)[b]
            out.append(("nominal offsets " + "".join(map(str, bits)), q, xn))
    return [t if len(t) == 3 else (t[0], t[1], None) for t in out]


def report(wins, vals, log=print):
    """Violations of the windows over vals = {window index: [(label, V(a) − V(b))]}; prints
    min, max and the smallest slack per window."""
    bad = []
    for k, (a, b, lo, hi) in enumerate(wins):
        vs = vals.get(k, [])
        if not vs:
            bad.append(f"window V({a}) - V({b}): no point compared")
            continue
        d = np.array([v for _, v in vs])
        slack = min(float(d.min()) - lo, hi - float(d.max()))
        log(f"  V({a}) - V({b}) in [{lo:g}, {hi:g}] V: {len(vs)} points, min "
            f"{1e3 * d.min():+.4f} mV, max {1e3 * d.max():+.4f} mV, smallest slack "
            f"{1e3 * slack:.4f} mV")
        for lab, v in vs:
            if not lo <= v <= hi:
                bad.append(f"{lab}: V({a}) - V({b}) = {1e3 * v:+.4f} mV outside "
                           f"[{1e3 * lo:g}, {1e3 * hi:g}] mV")
    return bad


def sample_against_lean(net, rg, s, text, log=print):
    """`cli sample --lean`: the window at every solved sample and at the offset-box corners
    (float, solved inside the proven node windows)."""
    try:
        wins = module_wins(text, rg)
    except lean_emit.LeanReadError as e:
        return [f"offset window: {e}"]
    if not wins:
        return []
    why = wins_problems(wins, rg)
    if why:
        return [why]
    claim = lean_emit.read_claim(text)
    wlo, whi = numeric.window_bounds(claim, net.nodes)
    model = numeric.Model(net, rg)
    solve = _solver(net, rg, model, wlo, whi)
    vals = {k: [] for k in range(len(wins))}
    ok = ~np.isnan(s["X"][:, 0])
    for i in np.nonzero(ok)[0]:
        for k, w in enumerate(wins):
            vals[k].append((f"sample {i}", diff(net, rg, w, s["X"][i], s["P"][i])))
    bad, ncorner, unsolved = [], 0, 0
    for k, w in enumerate(wins):
        for lab, q, x0 in corner_points(net, rg, model, w, solve):
            x = solve(q, x0)
            if x is None:
                unsolved += 1
                bad.append(f"{lab}: no float solution inside the proven windows")
                continue
            ncorner += 1
            vals[k].append((lab, diff(net, rg, w, x, q)))
    log(f"offset window (float): {int(ok.sum())} samples and {ncorner} offset-box corners "
        f"({len(offset_indices(rg))} offset variables; extreme corners at every process point, "
        f"every sign pattern at nominal process), {unsolved} corners unsolved")
    return bad + report(wins, vals, log)


def spice_against_lean(net, rg, sp_text, text, exe, log=print):
    """`cli spicecheck --lean`: ngspice's V(a) − V(b) at the process points (offsets at their
    midpoints) and at their two extreme offset corners; each also against the float value."""
    from . import spicecheck as sc
    try:
        wins = module_wins(text, rg)
    except lean_emit.LeanReadError as e:
        return [f"offset window: {e}"]
    if not wins:
        return []
    why = wins_problems(wins, rg)
    if why:
        return [why]
    claim = lean_emit.read_claim(text)
    wlo, whi = numeric.window_bounds(claim, net.nodes)
    model = numeric.Model(net, rg)
    solve = _solver(net, rg, model, wlo, whi)
    vals = {k: [] for k in range(len(wins))}
    bad, worst, retried, n, worst_node = [], 0.0, [], 0, 0.0
    for k, w in enumerate(wins):
        pts = [(lab, p, None) for lab, p in process_points(rg)] + corner_points(
            net, rg, model, w, solve, patterns=False)
        for lab, p, x0 in pts:
            x = solve(p, x0)
            if x is None:
                bad.append(f"{lab}: no float solution inside the proven windows")
                continue
            d0 = sc.deck(sp_text, rg, p)
            try:
                vs, lv = sc.with_retries(lambda lv: sc.run_ngspice(sc._retry(d0, lv, net, x),
                                                                   exe), sc.RETRY_ALL)
            except sc.SpiceCheckError as e:
                bad.append(f"{lab}: {str(e).splitlines()[0]} (after every retry)")
                continue
            if lv:
                retried.append(f"{lab} ({sc.RETRY_NAMES[lv]})")
            a, b = w[0], w[1]
            # a free node from ngspice; ground and a V source's node are fixed values
            sv = lambda nd: vs.get(nd.lower()) if nd in net.nodes else node_volt(net, rg, nd,
                                                                                 x, p)
            va, vb = sv(a), sv(b)
            if va is None or vb is None:
                bad.append(f"{lab}: ngspice printed no voltage for {a if va is None else b}")
                continue
            n += 1
            # every free node at this point against its proven window and the float solution
            # (the offset corners are not among spicecheck's DC points)
            for i, nd in enumerate(net.nodes):
                v = vs.get(nd.lower())
                if v is None:
                    bad.append(f"{lab}: ngspice printed no voltage for node {nd}")
                    continue
                if not wlo[i] <= v <= whi[i]:
                    bad.append(f"{lab}: {nd} = {v:.6f} V outside the proven window "
                               f"[{wlo[i]}, {whi[i]}]")
                worst_node = max(worst_node, abs(v - float(x[i])))
                if abs(v - float(x[i])) > sc.TOL_V:
                    bad.append(f"{lab}: {nd} ngspice {v:.9f} V, float {float(x[i]):.9f} V "
                               f"(difference > {sc.TOL_V:.0e} V)")
            dspice, dfloat = va - vb, diff(net, rg, w, x, p)
            worst = max(worst, abs(dspice - dfloat))
            if abs(dspice - dfloat) > sc.TOL_V:
                bad.append(f"{lab}: V({a}) - V({b}) ngspice {dspice:.9f} V, float "
                           f"{dfloat:.9f} V (difference > {sc.TOL_V:.0e} V)")
            vals[k].append((lab, dspice))
    log(f"offset window (ngspice): {n} points (process corners, offsets at midpoints and at "
        f"the two extreme offset corners of each; every node also against its proven window and "
        f"the float solution: largest |ngspice - float| {worst_node:.2e} V), largest "
        f"|ngspice - float| of V(a) - V(b) {worst:.2e} V; {len(retried)} needed a retry"
        + (": " + "; ".join(retried) if retried else ""))
    return bad + report(wins, vals, log)


def gain_corners(net, rg, model, g, solve, procs):
    """[(label, p, x0)]: per process point (offset/sizing variables at their midpoints) the
    variable corner that lowers the signed gain of spec g (numgain, the theorem's definition)."""
    from . import numgain
    obj = lambda x, q: numgain.signed(g, numgain.safe_gain(model, x, q, g))
    out = []
    for label, p in procs:
        for q in extreme_corners(net, rg, model, None, p, solve, obj=obj, signs=(-1,)):
            out.append((f"{label} variables at the gain-lowering corner", q, solve(p)))
    return out
