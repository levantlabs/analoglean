"""Command line: python -m gen.net.cli sample|search|check <netlist> <ranges> [options]

  sample   solve the float model at all corners plus random points (default 4000);
           with --lean FILE, check them against that generated theorem's windows and spec
  search   build a certificate (cover tree) and write it with -o
  check    re-check a certificate (-c cert.json) with the Lean checker executable
  claim    write the claim a certificate implies
  spicecheck  ngspice on the original deck at corner points against the proven windows of
           --lean FILE and the float model (see spicecheck.py)
  prove    netlist + ranges -> certificate -> AnalogLeanCerts/<Name>.lean (see prove.py;
           `prove --check FILE` reports stale generated files)
  signoff  AnalogLeanCerts/<Name>.lean -> the module's theorem proved again with the kernel as
           the only evaluator (no native_decide; see signoff.py)
  states   all DC states in a [states] box: NS1/NS2 certificate and Lean module (spec §14;
           see states_cli.py)
  confine  no DC solution in the [confine] box outside its region (Net.Confined; see
           confine_cli.py)
  states3  a sharded states v3 certificate (skeleton + shards) as Lean modules (Net.AllStates;
           see states3_cli.py)
  dead     a dead DC state (every MOS off) at every parameter point: Lean module with
           `dead` (and `two_states` with --with-dc) by decide +kernel (spec §15; see dead.py)
"""
import argparse
import dataclasses
import json
import re
import sys
import time

from . import cert, check, netlist, ranges
from .fixed import D, to_str
from .ranges import KELVIN

ROOT_DIR = __import__("pathlib").Path(__file__).resolve().parent.parent.parent


def celsius(text: str):
    """A plain decimal (no exponent, nan or inf) read exactly as a Fraction."""
    if not re.fullmatch(r"[+-]?(\d+(\.\d*)?|\.\d+)", text):
        raise argparse.ArgumentTypeError(f"--t-slice takes plain decimals in °C, got {text!r}")
    return ranges.Fraction(text)


def load(args, checker=True):
    """(net, rg) of the command line; with `checker`, refuse what the checker cannot take yet
    (`netlist.checker_support`: G cards, floating V sources, [params]/[elements]/[devices]).
    With `--lean` of a fitted module (spec §18.7), the fit file its header names is loaded."""
    if getattr(args, "lean", None):
        from .devmodels import fit as _fit
        try:
            why = _fit.use_header(open(args.lean, encoding="utf-8").read(), ROOT_DIR)
        except OSError:
            why = ""
        if why:
            sys.exit(f"{args.cmd}: {why}")
    try:
        rg = ranges.load(args.ranges)
    except (ranges.RangesError, OSError, ValueError) as e:
        sys.exit(f"ranges error: {e}")
    if rg.device_model == "fit":            # after --lean's header (FIT_TOML) when given
        from .devmodels import fit as _fit
        why = _fit.bind_ranges(rg, ROOT_DIR)
        if why:
            sys.exit(f"{args.cmd}: {why}")
    if args.t_slice:
        lo, hi = (v + KELVIN for v in args.t_slice)
        if not (ranges.Fraction(*rg.t_lo) <= lo < hi <= ranges.Fraction(*rg.t_hi)):
            sys.exit("--t-slice must lie inside the temperature range")
        rg = dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                                 t_hi=(hi.numerator, hi.denominator))
    try:
        net = netlist.load(args.netlist, models=rg.models)
        netlist.validate_ranges(net, rg)
        netlist.spec_signs(net, rg)
    except (netlist.NetlistError, OSError, UnicodeDecodeError) as e:
        sys.exit(f"netlist error: {e}")
    why = netlist.checker_support(net, rg, reference=True) if checker else None
    if why:
        sys.exit(f"{args.cmd}: {why}")
    if rg.gain is not None:
        from . import gain
        why = gain.spec_structure(net, rg)
        if why:
            sys.exit(f"ranges error: {why}")
    if rg.solve is not None:
        from . import forced
        why = forced.structure(net, rg) or forced.front_end(net, rg)
        if why:
            sys.exit(f"ranges error: {why}")
    return net, rg


def cmd_sample(args):
    import numpy as np
    from . import numeric
    net, rg = load(args, checker=False)
    from . import devmodels
    print(devmodels.about(rg))
    t = time.time()
    if rg.solve is not None:
        from . import forced_num       # PVT x the swing, the forced problem solved (spec §12)
        s = forced_num.sample_full(net, rg, args.n, args.seed)
    else:
        s = numeric.sample(net, rg, args.n, args.seed, windows=_lean_windows(net, args.lean))
    X = s["X"]
    ok = ~np.isnan(X[:, 0])
    print(f"{net.path}: {len(X)} samples ({s['corners']} corners), "
          f"{s['unsolved']} unsolved, {time.time() - t:.1f} s")
    pn, xn = s["nominal"]
    print("node      nominal       min       max   spread mV")
    for i, nd in enumerate(net.nodes):
        print(f"{nd:6s} {xn[i]:9.4f} {np.min(X[ok, i]):9.4f} {np.max(X[ok, i]):9.4f} "
              f"{1e3 * np.ptp(X[ok, i]):9.1f}")
    margin = ranges.to_float(rg.margin)
    dmin = ranges.to_float(rg.d_min)
    print("device  min(vds-d) mV  min d mV  regions seen          note")
    worst = None
    for nm in s["headroom"]:
        h, d = s["headroom"][nm][ok], s["overdrive"][nm][ok]
        regs = sorted(set(r for r, o in zip(s["regions"][nm], ok) if o))
        k = int(np.argmin(h))
        note = "triode by design" if nm in rg.triode_by_design else (
            "BELOW margin" if h[k] < margin or np.min(d) < dmin else "")
        print(f"{nm:6s} {1e3 * h[k]:12.1f} {1e3 * np.min(d):9.1f}  {','.join(regs):20s} {note}")
        if nm not in rg.triode_by_design and (worst is None or h[k] < worst[1]):
            worst = (nm, h[k], s["P"][ok][k])
    if worst:
        print(f"tightest: {worst[0]} {1e3 * worst[1]:.1f} mV at " +
              ", ".join(f"{n}={v:.4g}" for n, v in zip(rg.param_names, worst[2])))
    if args.lean:
        return against_lean(net, rg, s, args.lean)
    return 0


def _lean_windows(net, path):
    """The proven windows of a generated module as (lo, hi) node arrays, or None (no --lean, or
    unreadable: `against_lean` reports that). With them the float solve takes the solution in
    the windows: a dc theorem says nothing about other states (a self-biased circuit has dead
    ones), so a solution elsewhere is information, not a violation."""
    if not path:
        return None
    from . import lean_emit
    try:
        claim = lean_emit.read_claim(open(path, encoding="utf-8").read())
        if list(claim.windows) != list(net.nodes):
            return None
        from . import numeric
        return numeric.window_bounds(claim, net.nodes)
    except (OSError, lean_emit.LeanReadError):
        return None


def against_lean(net, rg, s, path):
    """Cross-check samples against the statement of a generated theorem: every sample solved,
    every node inside its proven window, every MOS not exempt meeting the overdrive and margin
    of the emitted `spec`. Exit 1 on any violation."""
    import numpy as np
    from . import lean_emit
    try:
        text = open(path, encoding="utf-8").read()
        claim = lean_emit.read_claim(text)
        margin, dmin, tbd = lean_emit.read_spec_bounds(text)
        why = lean_emit.input_mismatch(text, net.path, rg.path)
    except (OSError, lean_emit.LeanReadError) as e:
        print(f"cross-check: cannot read {path}: {e}")
        return 1
    if why:
        print(f"cross-check: {why}")
        return 1
    if list(claim.windows) != list(net.nodes):
        print(f"cross-check: node list of {path} {list(claim.windows)} differs from the "
              f"netlist {list(net.nodes)}")
        return 1
    X = s["X"]
    bad = []
    if s.get("only_outside"):
        bad.append(f"{s['only_outside']} samples with no float solution inside the proven "
                   "windows (a solution found outside them)")
    if s["unsolved"] - s.get("only_outside", 0):
        bad.append(f"{s['unsolved'] - s.get('only_outside', 0)} samples unsolved (not compared)")
    ok = ~np.isnan(X[:, 0])
    print(f"cross-check against {path} ({int(ok.sum())} solved samples):")
    if "plain_inside" in s:
        n_all = len(X)
        print(f"step 1, plain solve (no knowledge of the windows): {s['plain_inside']} of "
              f"{n_all} points inside the proven windows, {s['plain_outside']} outside them "
              f"(another DC solution, or a window miss), {s['plain_none']} unsolved")
        Xp = s["X_plain"]
        okp = ~np.isnan(Xp[:, 0])
        if okp.any():
            print("node      window lo  window hi   plain min    plain max")
            for i, nd in enumerate(net.nodes):
                lo, hi = (float(v) for v in claim.windows[nd])
                print(f"{nd:6s} {lo:10.4f} {hi:10.4f} {np.min(Xp[okp, i]):12.4f} "
                      f"{np.max(Xp[okp, i]):12.4f}")
        print("step 2, windowed solve (a root inside the windows by construction; the spec "
              "items below are checked there):")
    print("node      window lo  window hi   sampled min  sampled max  slack mV")
    for i, nd in enumerate(net.nodes):
        lo, hi = (float(v) for v in claim.windows[nd])
        xmin, xmax = np.min(X[ok, i]), np.max(X[ok, i])
        nout = int(np.sum((X[ok, i] < lo) | (X[ok, i] > hi)))
        print(f"{nd:6s} {lo:10.4f} {hi:10.4f} {xmin:12.4f} {xmax:12.4f} "
              f"{1e3 * min(xmin - lo, hi - xmax):9.1f}")
        if nout:
            bad.append(f"{nd}: {nout} samples outside [{lo}, {hi}]")
    mf, df = float(margin), float(dmin)
    for nm in s["headroom"]:
        if nm in tbd:
            continue
        h, d = s["headroom"][nm][ok], s["overdrive"][nm][ok]
        nh, nd_ = int(np.sum(h < mf)), int(np.sum(d < df))
        if nh:
            bad.append(f"{nm}: {nh} samples with vds - vdsat < margin {mf}")
        if nd_:
            bad.append(f"{nm}: {nd_} samples with overdrive < dMin {df}")
    try:
        if rg.solve is not None or lean_emit.read_solve(text) is not None:
            bad += forced_against_lean(net, rg, s, text)
        else:
            bad += gain_against_lean(net, rg, s, text)
            from . import ugfcheck
            bad += ugfcheck.sample_against_lean(net, rg, s, text)
            bad += ugfcheck.sample_pm_against_lean(net, rg, s, text)
            bad += ugfcheck.sample_xover_against_lean(net, rg, s, text)
            from . import offcheck
            bad += offcheck.sample_against_lean(net, rg, s, text)
    except lean_emit.LeanReadError as e:
        bad.append(f"gainSpec or solveSpec unreadable: {e}")
    if s.get("outside"):
        print(f"METRIC the plain solve found a DC solution outside the proven windows at "
              f"{s['outside']} points (the dc theorem does not exclude other states; step 2 "
              "found one inside at each, else it is a violation above)")
    for b in bad:
        print(f"VIOLATION {b}")
    print(f"cross-check: {len(bad)} violations")
    return 1 if bad else 0


def forced_against_lean(net, rg, s, text):
    """With a forced module (spec §12): the sample must be a forced sample of the module's own
    solve spec; at every point the output equals Vo, |u − u_ref| <= offsetMax, and the float
    gain from the free source to the node is finite and >= gainSpec.min. Unsolved = violation
    (counted by against_lean)."""
    import numpy as np
    from . import lean_emit, numgain
    sv = lean_emit.read_solve(text)
    if sv is None:
        return ["forced: the ranges file has [solve] but the module has no solveSpec"]
    if rg.solve is None or "Pbox" not in s:
        return ["forced: the module has a solveSpec but the sample is not a forced sample"]
    why = lean_emit.solve_mismatch(net, rg, text)
    if why:
        return [f"forced: {why}"]
    g = numgain.spec_of_module(net, rg, text)
    if g is None:
        return ["forced: the module has no gainSpec"]
    fm = s["model"]
    ok = ~np.isnan(s["X"][:, 0])
    Pb, Y, X, Q = s["Pbox"][ok], s["Y"][ok], s["X"][ok], s["P"][ok]
    bad = []
    nheld = int(np.sum(X[:, fm.io] != Pb[:, fm.jk]))
    if nheld:
        bad.append(f"forced: {nheld} samples with {rg.solve.node} != Vo")
    off = Y[:, fm.io] - Pb[:, fm.jref]
    ymax = float(sv["offset_max"])
    noff = int(np.sum(~np.isfinite(off) | (np.abs(off) > ymax)))
    A = np.array([numgain.signed(g, numgain.safe_gain(fm.base, x, q, g)) for x, q in zip(X, Q)])
    mn = g.min[0] / g.min[1]
    nnf = int(np.sum(~np.isfinite(A)))
    nlow = int(np.sum(A[np.isfinite(A)] < mn))
    fin = A[np.isfinite(A)]
    if len(fin):
        print(f"forced cross-check: {len(A)} solved samples over PVT x [{float(sv['lo'])}, "
              f"{float(sv['hi'])}] V: offset {rg.solve.free} - {rg.solve.ref} in "
              f"[{1e3 * np.min(off):.4f}, {1e3 * np.max(off):.4f}] mV (theorem: |offset| <= "
              f"{1e3 * ymax:g} mV); gain {numgain.describe(g)} sampled minimum {np.min(fin):.4f}, "
              f"maximum {np.max(fin):.4f} (theorem: >= {check.rat_str(g.min)})")
    if noff:
        bad.append(f"forced: {noff} samples with |offset| > {ymax} or non-finite")
    if nnf:
        bad.append(f"gain: {nnf} samples with a non-finite {numgain.describe(g)}")
    if nlow:
        bad.append(f"gain: {nlow} samples with {numgain.describe(g)} < {check.rat_str(g.min)}")
    return bad


def gain_against_lean(net, rg, s, text):
    """With a gain module: the float gain (numgain, the theorem's definition) at every solved
    sample, signed as the theorem states it, must be finite and >= the module's gainSpec.min.
    A module that declares `theorem gain` without a readable gainSpec fails."""
    import numpy as np
    from . import numeric, numgain
    g = numgain.spec_of_module(net, rg, text)
    if g is None:
        return (["gain: the module declares `theorem gain` but has no gainSpec"]
                if numgain.declares_gain(text) else [])
    model = numeric.Model(net, rg)
    vals = []
    for p, x in zip(s["P"], s["X"]):
        if not np.isnan(x[0]):
            vals.append(numgain.signed(g, numgain.safe_gain(model, x, p, g)))
    nsamp, corner_bad = len(vals), []
    if rg.vars:
        # the offset/sizing variables' gain-lowering corner at every process point (random
        # samples rarely reach a corner of many variables)
        from . import lean_emit, offcheck
        wlo, whi = numeric.window_bounds(lean_emit.read_claim(text), net.nodes)
        solve = offcheck._solver(net, rg, model, wlo, whi)
        corners = offcheck.gain_corners(net, rg, model, g, solve, offcheck.process_points(rg))
        for lab, q, x0 in corners:
            x = solve(q, x0)
            if x is None:
                corner_bad.append(f"gain: {lab}: no float solution inside the proven windows")
                continue
            vals.append(numgain.signed(g, numgain.safe_gain(model, x, q, g)))
        print(f"gain cross-check: {len(corners)} variable corners added ({len(rg.vars)} "
              "offset/sizing variables, the gain-lowering corner at each process point)")
    vals = np.array(vals, dtype=float)
    if len(vals) == 0:
        return ["gain: no solved sample to evaluate the gain at"]
    mn = g.min[0] / g.min[1]
    fin = np.isfinite(vals)
    nnf = int(np.sum(~fin))
    nbad = int(np.sum(vals[fin] < mn))
    if fin.any():
        f = vals[fin]
        k = int(np.argmin(f))
        ratio = f" (sampled minimum / stated = {f[k] / mn:.4f})" if mn else ""
        print(f"gain cross-check: {numgain.describe(g)} at {nsamp} solved samples and "
              f"{len(vals) - nsamp} variable corners: sampled "
              f"minimum {f[k]:.4f}, maximum {np.max(f):.4f}; the theorem states >= "
              f"{check.rat_str(g.min)}{ratio}")
    bad = list(corner_bad)
    if nnf:
        bad.append(f"gain: {nnf} samples with a non-finite {numgain.describe(g)}")
    if nbad:
        bad.append(f"gain: {nbad} samples with {numgain.describe(g)} < {check.rat_str(g.min)}")
    return bad


def cmd_spicecheck(args):
    from . import spicecheck
    net, rg = load(args, checker=False)
    return spicecheck.main(net, rg, args)


def refuse_overwrite(args, outputs, extra_inputs=()):
    """Stop (exit 2) when an output of this command is one of its inputs (outguard.py)."""
    from . import outguard
    ins = [("the netlist", args.netlist), ("the ranges file", args.ranges)]
    why = outguard.problem(args.cmd, outputs, ins + list(extra_inputs)
                           + outguard.ranges_inputs(args.ranges))
    if why:
        sys.exit(why)


def cmd_search(args):
    from . import outguard, search
    refuse_overwrite(args, outguard.search_outputs(args.out, args.log))
    net, rg = load(args)
    from . import leanexe, routing
    try:
        return search.main(net, rg, args)
    except routing.RoutingError as e:
        print(f"search: {e}", file=sys.stderr)
        return routing.EXIT_UNSUPPORTED
    except leanexe.LeanExeError as e:
        print(f"search: Lean checker gate: {e} (see ./analog doctor)", file=sys.stderr)
        return 2


def fx(a: int, digits: int, scale: int = 1) -> str:
    """a·scale/D with `digits` decimals, rounded toward −∞ (integers only)."""
    v = a * scale * 10 ** digits // D
    sign = "-" if v < 0 else ""
    v = abs(v)
    return f"{sign}{v // 10 ** digits}.{v % 10 ** digits:0{digits}d}" if digits else f"{sign}{v}"


def print_cover(net, rg, res):
    print("node      window lo  window hi   isolation radius mV")
    for nd in check.claim_names(net, rg)[0]:
        if nd in res.windows:
            lo, hi = res.windows[nd]
            iso = fx(res.isolation[nd], 4, 1000) if nd in res.isolation else "(forced)"
            print(f"{nd:6s} {fx(lo, 4):>10s} {fx(hi, 4):>10s} {iso:>12s}")
    if rg.solve is not None and s_free_line(res, rg):
        print(s_free_line(res, rg))
    if rg.solve is not None and res.offset is not None:
        s = rg.solve
        print(f"offset {s.free} - {s.ref} in [{fx(res.offset[0], 4, 1000)}, "
              f"{fx(res.offset[1], 4, 1000)}] mV over the leaves (integer check; required "
              f"|offset| <= {check.rat_str(s.offset_max)} V)")
    if not res.headroom:
        return
    print("device  min(vds-d) mV   min d mV   (integer check by the Python reference; not a "
          "Lean theorem)")
    for dv in res.headroom:
        print(f"{dv:6s} {fx(res.headroom[dv], 2, 1000):>14s} {fx(res.overdrive[dv], 2, 1000):>16s}")


def s_free_line(res, rg):
    """With [solve]: the free source's window (report) and radius (index of the forced node)."""
    s = rg.solve
    if s.free not in res.windows or s.free not in res.isolation:
        return ""
    lo, hi = res.windows[s.free]
    return (f"{s.free:6s} {fx(lo, 4):>10s} {fx(hi, 4):>10s} "
            f"{fx(res.isolation[s.free], 4, 1000):>12s}   (solved; {s.node} is forced)")


def print_gain(rg, res):
    """The proven gain bound of a passing cover (spec §9.8): minimum over leaves, rounded down."""
    g = rg.gain
    what = (f"loop gain broken at {g.dev}.g" if g.kind == "loop"
            else f"transfer gain from {g.src} to {g.out}")
    if g.inverting:
        what = f"-({what})"
    if res.ok and res.gain_bound is not None:
        print(f"gain: {what} >= {fx(res.gain_bound, 4)} (integer check by the Python reference, "
              f"no Lean theorem; minimum over leaves, rounded down; required min "
              f"{check.rat_str(g.min)})")
    elif res.ok:
        print(f"gain: {what} >= {check.rat_str(g.min)}: the Lean checker's verdict (no bound "
              "reported)")
    else:
        print(f"gain: {what} >= {check.rat_str(g.min)} NOT accepted (see failures)")


def cmd_check(args):
    """Integer-only: imports cert/check (never search or numpy code)."""
    net, rg = load(args)
    t = time.time()
    try:
        tree, st, base = cert.read(args.cert, net, rg, args.allow_non_normative)
    except cert.CertError as e:
        print(f"certificate rejected: {e}", file=sys.stderr)
        return 2
    from . import devmodels
    print(devmodels.about(rg))
    print(f"variant: rule={st.rule} aux={st.aux} quad={st.quad} "
          f"({'normative' if cert.is_normative(st.rule, st.aux, st.quad) else 'NON-NORMATIVE'})")
    print("root box (fixed point, scale D = 10^12; T in K):")
    for name, (lo, hi) in zip(rg.param_names, check.root_box(net, rg)):
        print(f"  {name:8s} [{to_str(lo)}, {to_str(hi)}]  (fixed {lo}, {hi})")
    claim = None
    if args.claim:
        try:
            claim = cert.read_claim(args.claim, net, rg)
        except cert.CertError as e:
            print(f"claim rejected: {e}", file=sys.stderr)
            return 2
    from . import routing
    routing.route(net, rg)      # no executable row: RoutingError (exit 6)
    from . import leanexe as _lx
    c0 = time.process_time()
    res = _lx.cover_for_claim(net, rg, tree, base)
    if res.ok and claim is not None:
        from . import leanexe
        kind, ctext = leanexe.cert_text(tree, net, rg, base)
        try:
            with leanexe.LeanChecker(net, rg, claim=claim) as g:
                ok = g.check_cert(ctext, kind)
        except leanexe.LeanExeError as e:
            ok, kind = False, f"{kind}: {e}"
        if not ok:
            res.ok = False
            res.failures.append(("", f"Lean checker: CERT {kind} with the claim: fail"))
    cpu = time.process_time() - c0
    print(f"check: ok={res.ok} leaves={res.leaves} ops={res.ops} "
          f"ops/leaf={res.ops // max(1, res.leaves)} wall={time.time() - t:.1f} s "
          f"cpu={cpu:.1f} s")
    nopen = sum(1 for _, r in res.failures if r.startswith("box not covered"))
    print(f"failures: {len(res.failures)} ({nopen} uncovered boxes, "
          f"{len(res.failures) - nopen} rejected leaves or invalid splits)")
    for path, reason in res.failures[:20]:
        print(f"  FAIL leaf {path}: {reason}")
    print_cover(net, rg, res)
    if rg.gain is not None:
        print_gain(rg, res)
    if claim is None:
        print("claim: none given -- node windows and isolation radii above are reports, "
              "NOT verified (use --claim)")
    elif res.ok:
        who = ("the Lean checker executable (CERT with the claim; no theorem: `prove` writes "
               "one)")
        print(f"claim accepted by {who} ({args.claim}): node, window [lo, hi] V, isolation "
              "radius V")
        for nd in check.claim_names(net, rg)[0]:
            lo, hi = claim.windows[nd]
            iso = check.rat_str(claim.isolation[nd]) if nd in claim.isolation else "(forced)"
            print(f"  {nd:6s} [{check.rat_str(lo)}, {check.rat_str(hi)}]  {iso}")
        if rg.solve is not None:
            print(f"  {rg.solve.free:6s} (solved)  {check.rat_str(claim.isolation[rg.solve.free])}")
    else:
        print("claim: NOT accepted (see failures)")
    return 0 if res.ok else 1


def cmd_claim(args):
    """Check a certificate without a claim, then write the claim its leaves imply (spec §7)."""
    refuse_overwrite(args, [("the claim (-o)", args.out or (args.cert or "") + ".claim.json")],
                     [("the certificate (-c)", args.cert)])
    net, rg = load(args)
    try:
        tree, st, base = cert.read(args.cert, net, rg, args.allow_non_normative)
    except cert.CertError as e:
        print(f"certificate rejected: {e}", file=sys.stderr)
        return 2
    from . import leanexe as _lx, routing
    routing.route(net, rg)      # no executable row: RoutingError (exit 6)
    res = _lx.cover_for_claim(net, rg, tree, base)
    if not res.ok:
        print(f"certificate does not pass the check ({len(res.failures)} failures); no claim",
              file=sys.stderr)
        return 1
    out = args.out or args.cert + ".claim.json"
    doc = cert.claim_from_cover(net, rg, res)
    import os
    import tempfile
    from . import leanexe
    with tempfile.TemporaryDirectory() as d:
        cp = os.path.join(d, "claim.json")
        cert.write_claim(cp, doc)
        claim = cert.read_claim(cp, net, rg)
    kind, ctext = leanexe.cert_text(tree, net, rg, base)
    with leanexe.LeanChecker(net, rg, claim=claim) as g:
        if not g.check_cert(ctext, kind):
            print(f"the Lean checker rejects the certificate ({kind}) with the claim; "
                  "no claim", file=sys.stderr)
            return 1
    cert.write_claim(out, doc)
    print(f"claim written to {out}")
    print_claim_doc(net, doc, rg)
    return 0


def print_claim_doc(net, doc, rg=None):
    wn, iname = check.claim_names(net, rg)
    zero = [nd for nd in iname if doc["isolation"][nd].strip("0.-") == ""]
    for nd in wn:
        lo, hi = doc["windows"][nd]
        iso = doc["isolation"].get(nd, "(forced)")
        print(f"  {nd:6s} window [{lo}, {hi}] V  isolation radius {iso} V")
    if zero:
        print(f"  radius rounded down to 0 for: {', '.join(zero)}")


COMMANDS = ("sample", "search", "check", "claim", "spicecheck")
# subcommands whose module has its own parser (main(argv))
OWN_PARSER = ("prove", "signoff", "states3", "states", "dead", "confine")


def parser():
    """One subparser per command, each with the options that command reads and no others: an
    option of another command is a usage error (exit 2), not a silently ignored word."""
    ap = argparse.ArgumentParser(prog="python -m gen.net.cli")
    sub = ap.add_subparsers(dest="cmd", required=True, metavar="{" + ",".join(COMMANDS) + "}")

    def command(name, help):
        p = sub.add_parser(name, help=help)
        p.add_argument("netlist")
        p.add_argument("ranges")
        p.add_argument("--t-slice", nargs=2, type=celsius, metavar=("LO_C", "HI_C"),
                       help="temperature slice in °C, plain decimals (read exactly)")
        return p

    def jobs(p):
        p.add_argument("--jobs", type=int, default=1)

    def lean(p):
        p.add_argument("--lean", metavar="FILE",
                       help="also check every sample against the windows, margin and dMin of "
                            "this generated file (exit 1 on any violation)")

    p = command("sample", "float samples of the DC solution")
    p.add_argument("-n", type=int, default=4000)
    p.add_argument("--seed", type=int, default=1)
    lean(p)

    p = command("search", "build a certificate (cover tree) for the ranges")
    jobs(p)
    p.add_argument("-o", "--out")
    p.add_argument("--t-cuts", nargs="+", type=celsius, metavar="T_C",
                   help="forced top-level temperature cuts in °C (the tree's first splits)")
    p.add_argument("--rule", default=check.DEFAULT_RULE, choices=list(check.affine.RULES),
                   help="product rule (default: tight, the normative check)")
    p.add_argument("--aux", action=argparse.BooleanOptionalAction, default=check.NORMATIVE[1],
                   help="device remainders as their own symbols (spec §5.4; default on)")
    p.add_argument("--quad", action=argparse.BooleanOptionalAction, default=check.NORMATIVE[2],
                   help="residual pass with explicit quadratic symbols (spec §3.8; default on)")
    p.add_argument("--target-extra-mv", type=float, default=1.0,
                   help="aim at margin + this many mV (the check uses the margin)")
    p.add_argument("--no-theta-column", action="store_true",
                   help="centre without a theta column (literal reading of the reference)")
    p.add_argument("--time-cap", type=float, default=3 * 3600, help="seconds, wall")
    p.add_argument("--log")
    p.add_argument("--max-depth", type=int, default=40)

    p = command("check", "check a certificate with the Python integer reference")
    jobs(p)
    p.add_argument("-c", "--cert")
    p.add_argument("--claim", help="claim JSON (windows, isolation radii) to verify")
    p.add_argument("--allow-non-normative", action="store_true",
                   help="accept a certificate of a non-normative variant (measurements)")

    p = command("claim", "check a certificate, then write the claim its leaves imply")
    jobs(p)
    p.add_argument("-c", "--cert")
    p.add_argument("-o", "--out")
    p.add_argument("--allow-non-normative", action="store_true",
                   help="accept a certificate of a non-normative variant (measurements)")

    p = command("spicecheck", "ngspice on the deck against the model or a generated file")
    lean(p)
    return ap


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    from . import routing
    try:                    # ANALOG_GATE=python-reference: refused before anything runs
        routing.gate_mode()
    except routing.ReferenceRefused as e:
        print(f"analog: {e}", file=sys.stderr)
        return routing.EXIT_REFUSED
    except ValueError as e:
        print(f"analog: {e}", file=sys.stderr)
        return 2
    if argv and argv[0] == "prove":
        from . import leanexe, prove, routing
        try:
            return prove.main(argv[1:])
        except routing.RoutingError as e:
            print(f"prove: {e}", file=sys.stderr)
            return routing.EXIT_UNSUPPORTED
        except leanexe.LeanExeError as e:
            print(f"prove: Lean checker gate: {e} (see ./analog doctor)", file=sys.stderr)
            return 2
    if argv and argv[0] == "signoff":
        from . import signoff
        return signoff.main(argv[1:])
    if argv and argv[0] in ("states", "dead", "confine", "states3"):
        from . import confine_cli, dead, leanexe, routing, states3_cli, states_cli
        try:
            return {"states": states_cli, "dead": dead, "confine": confine_cli,
                    "states3": states3_cli}[argv[0]].main(argv[1:])
        except netlist.NetlistError as e:          # e.g. `checker_support` (states_search.load)
            print(f"{argv[0]}: {e}", file=sys.stderr)
            return 2
        except routing.RoutingError as e:          # no Lean checker route: nothing decided
            print(f"{argv[0]}: {e}", file=sys.stderr)
            return routing.EXIT_UNSUPPORTED
        except leanexe.LeanExeError as e:          # the checker failed: nothing decided
            print(f"{argv[0]}: Lean checker gate: {e} (see ./analog doctor)", file=sys.stderr)
            return 2
    args = parser().parse_args(argv)
    from . import leanexe
    try:
        return {"sample": cmd_sample, "search": cmd_search, "check": cmd_check,
                "claim": cmd_claim, "spicecheck": cmd_spicecheck}[args.cmd](args)
    except routing.RoutingError as e:
        print(f"{args.cmd}: {e}", file=sys.stderr)
        return routing.EXIT_UNSUPPORTED
    except leanexe.LeanExeError as e:
        print(f"{args.cmd}: Lean checker gate: {e} (see ./analog doctor)", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
