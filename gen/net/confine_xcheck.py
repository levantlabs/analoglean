"""Float and ngspice cross-checks of a confinement module (`Net.Confined`; acceptance).

  python -m gen.net.confine_xcheck --sample FILE [-n N] [--seed S]
      at N parameter points (default 2000; acceptance passes -n 200) a float
      multistart (states_num.solutions: window-centre, grid and random starts, Newton and a
      homotopy) finds the DC solutions in the search box; every one must lie in the region, and
      at least one must be found at every point (the theorem does not claim existence; a point
      with none means the cross-check saw nothing there)
  python -m gen.net.confine_xcheck --spice FILE
      ngspice on the original deck at the nominal point and the corners (spicecheck.points):
      (a) a plain `.op` with no nodeset: if its solution lies in the search box it must lie in
      the region (outside the box it is reported, not judged); (b) per float solution in the
      region, `.op` with `.nodeset` (states_spice.check_window) converges to it within 1 µV

A sliced module (`Net.ConfinedSliced`, [[confine.slices]]) is checked slice by slice: for slice k
the parameter points are drawn from its ranges R_k (ceil(N/K) points each, so N stays the total)
and its solutions must lie in its region Rg_k; ngspice runs at R_k's nominal point and corners.

Neither proves anything; both look for a counterexample to the theorem in the float model and
in ngspice. Exit 0 when nothing contradicts it, 1 otherwise."""
import argparse
import pathlib
import re
import sys
import time

import numpy as np

from . import confine, devmodels, numeric, prove, spicecheck, states_num, states_search
from .confine_cli import HEADER_RE
from .fixed import D

TOL_IN = 1e-9          # V, slack on interval membership of a float solution


def _inputs(path):
    """(deck path, net, rg, B, [(rg_k, Rg_k)]) of a confinement module: one pair (rg, Rg) for a
    plain module, one per slice for a sliced one; raises ValueError."""
    text = pathlib.Path(path).read_text()
    m = re.match(HEADER_RE, text)
    if not m:
        raise ValueError("not a generated confinement module (header)")
    deck = prove.resolve(m.group(1))
    net, rg = states_search.load(str(deck), str(prove.resolve(m.group(3))))
    if confine.is_sliced(rg):
        B, slices = confine.statement_sliced(net, rg)
        return deck, net, rg, B, slices
    B, Rg = confine.statement(net, rg)
    return deck, net, rg, B, [(rg, Rg)]


def _inside(x, box):
    return all(a / D - TOL_IN <= xi <= b / D + TOL_IN for xi, (a, b) in zip(x, box))


def _fmt(x):
    return np.round(np.asarray(x, dtype=float), 6).tolist()


def sample(net, rg, B, Rg, n=2000, seed=1):
    """(ok, lines): failing points (at most 10 listed) and a summary line."""
    model = numeric.Model(net, rg)
    P = numeric.sample_points(rg, n, seed)
    return _sample_at(model, P, B, Rg)


def sample_sliced(net, B, slices, n=2000, seed=1):
    """`sample` per slice: ceil(n/K) points drawn from each slice's ranges, judged against its
    region. (ok, lines): failing points (at most 10 per slice), one summary line per slice and
    a total line."""
    per = -(-n // len(slices))
    ok, lines, pts = True, [], 0
    for k, (rk, Rgk) in enumerate(slices):
        model = numeric.Model(net, rk)
        P = numeric.sample_points(rk, per, seed + k)
        okk, ls = _sample_at(model, P, B, Rgk)
        ok &= okk
        pts += len(P)
        lines += [f"slice {k}: {ln}" for ln in ls]
    lines.append(f"{len(slices)} slices, {pts} parameter points in all")
    return ok, lines


def _sample_at(model, P, B, Rg):
    bad, none, total, lines = 0, 0, 0, []
    for p in P:
        sols = states_num.solutions(model, p, B, [Rg])
        total += len(sols)
        out = [x for x in sols if not _inside(x, Rg)]
        why = [f"solution {_fmt(x)} in the box outside the region" for x in out]
        if not sols:
            none += 1
            why.append("no solution found in the box")
        if why:
            bad += 1
            if len(lines) < 10:
                lines.append(f"p = {_fmt(p)}: " + "; ".join(why))
    lines.append(f"{len(P)} parameter points, {total} float solutions found in the box, "
                 f"{bad} points failing ({none} with no solution found)")
    return bad == 0, lines


def spice_sliced(net, sp_text, B, slices, exe):
    """`spice` per slice [(rg_k, Rg_k)], each at its own ranges' points; rows and violations
    prefixed with the slice."""
    viol, rows = [], []
    for k, (rk, Rgk) in enumerate(slices):
        v, r = spice(net, rk, sp_text, B, Rgk, exe)
        viol += [f"slice {k}: {x}" for x in v]
        rows += [f"slice {k}: {x}" for x in r]
    return viol, rows


def spice(net, rg, sp_text, B, Rg, exe):
    """(violations, rows) for one region `Rg` (a list of (lo, hi) node intervals) over `rg`."""
    from . import states_spice
    model = numeric.Model(net, rg)
    viol, rows = [], []
    for label, p in spicecheck.points(rg):
        base = spicecheck.deck(sp_text, rg, p)
        try:
            v = states_spice._volts(spicecheck.run_ngspice(base, exe), net)
        except (spicecheck.SpiceCheckError, KeyError) as e:
            rows.append(f"{label}: plain .op did not converge ({str(e).splitlines()[0]})")
        else:
            if not _inside(v, B):
                rows.append(f"{label}: plain .op at {_fmt(v)}, outside the search box (not judged)")
            elif not _inside(v, Rg):
                viol.append(f"{label}: plain .op at {_fmt(v)}, in the box outside the region")
            else:
                rows.append(f"{label}: plain .op at {_fmt(v)}, in the region")
        sols = [x for x in states_num.solutions(model, p, B, [Rg]) if _inside(x, Rg)]
        if not sols:
            viol.append(f"{label}: the float multistart finds no solution in the region")
        for k, x in enumerate(sols):
            try:
                mode, v, det = states_spice.check_window(net, rg, sp_text, p, Rg, x, model, exe)
            except spicecheck.SpiceCheckError as e:
                viol.append(f"{label}, float solution {k}: no mode holds: {e}")
                continue
            rows.append(f"{label}, float solution {k}: {mode}; ngspice {_fmt(v)}; {det}")
    return viol, rows


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m gen.net.confine_xcheck",
                                 description=__doc__.split("\n\n")[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--sample", metavar="FILE")
    g.add_argument("--spice", metavar="FILE")
    ap.add_argument("-n", type=int, default=None)
    ap.add_argument("--seed", type=int, default=1)
    a = ap.parse_args(argv)
    path = a.sample or a.spice
    t0 = time.time()
    try:
        deck, net, rg, B, slices = _inputs(path)
    except (OSError, ValueError, confine.StatesError) as ex:
        print(f"FAILED {path}: {ex}")
        return 1
    if a.sample:
        n = a.n or 2000
        if len(slices) == 1 and slices[0][0] is rg:
            ok, lines = sample(net, rg, B, slices[0][1], n=n, seed=a.seed)
        else:
            ok, lines = sample_sliced(net, B, slices, n=n, seed=a.seed)
        for ln in lines[:-1]:           # failing points ("p = ..."), and per-slice summaries
            fail = re.sub(r"^slice \d+: ", "", ln).startswith("p = ")
            print(f"FAILED {path}: {ln}" if fail else f"  {ln}")
        print(f"{'passed' if ok else 'FAILED'} {path}: {lines[-1]} ({time.time() - t0:.1f} s)")
        return 0 if ok else 1
    dm = devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT))
    if not dm.HAS_NGSPICE:
        print(f"passed {path}: no ngspice cross-check for device model {dm.NAME!r}")
        return 0
    exe = spicecheck.ngspice_path()
    if exe is None:
        print(f"FAILED {path}: ngspice not found (set NGSPICE or put ngspice on PATH)")
        return 1
    try:
        if len(slices) == 1 and slices[0][0] is rg:
            viol, rows = spice(net, rg, deck.read_text(), B, slices[0][1], exe)
        else:
            viol, rows = spice_sliced(net, deck.read_text(), B, slices, exe)
    except Exception as ex:                       # deck not readable by the writer, etc.
        print(f"FAILED {path}: {type(ex).__name__}: {str(ex).splitlines()[0]}")
        return 1
    for r in rows:
        print(f"  {r}")
    for v in viol:
        print(f"FAILED {path}: {v}")
    print(f"{'passed' if not viol else 'FAILED'} {path}: {len(rows)} rows, {len(viol)} "
          f"violations ({time.time() - t0:.1f} s)")
    return 0 if not viol else 1


if __name__ == "__main__":
    sys.exit(main())
