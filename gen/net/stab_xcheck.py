"""Float cross-check of a stability statement (spec §19; untrusted, nothing proven):
at sampled parameter points (the box corners when they fit, then uniform points) the float DC
solution, J = DF(v), and capacitance matrices C from the admissible box of the regions at that
solution (the centre and random corners of every two-terminal capacitor's [c − r, c + r]); every
eigenvalue of −C⁻¹J must have real part < −σ, and C must be invertible.

With --spice also ngspice `.pz` at the nominal point, the corners and random points
(`spice_check`): the deck's `op` must reach the float solution (spicecheck's retry ladder when it
does not: `.nodeset` at the float solution, looser abstol, gmin 1e-12 S then polish; every
retried point is named); a `.pz` that gives up is rerun on the time-scaled deck (PZ_SCALE);
incomplete pole lists and non-converging points are counted and printed separately.

Point 47 of miller2_unity (2026-12-12): ngspice's plain `op` fails from its own start (gmin and
source stepping, then "Timestep too small" on vdd#branch) under the deck's tolerances
(reltol 1e-9, abstol 1e-15, gmin 1e-20 S); the same DC deck without `.pz` fails the same way,
and it converges from its own start with any one of reltol 1e-6, abstol 1e-12 or gmin 1e-12 S,
or with `.nodeset` at the float solution and the tolerances unchanged, at the float solution
(1e-8 V). A tolerance difficulty of the deck's options, not of the circuit or of `.pz`; the DC
spicecheck has the same ladder.

`python -m gen.net.stab_xcheck <deck> <ranges> [-n N] [--corners K] [--sigma S] [--spice]`
"""
import argparse
import sys
from fractions import Fraction

import numpy as np

from . import freq, numeric


def cap_box_samples(net, rg, regions, k, rng):
    """[C] (µF): the box centre, then k random corners."""
    caps = freq.two_terminal_caps(net, rg, regions)
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    n = len(net.nodes)

    def build(signs):
        C = np.zeros((n, n))
        for (a, b, c, r), sg in zip(caps, signs):
            v = float(c + sg * r) * 1e6
            if a == b or not v:
                continue
            ia, ib = idx.get(a), idx.get(b)
            for i in (ia, ib):
                if i is not None:
                    C[i, i] += v
            if ia is not None and ib is not None:
                C[ia, ib] -= v
                C[ib, ia] -= v
        return C

    out = [build([0] * len(caps))]
    for _ in range(k):
        out.append(build(rng.choice([-1, 1], len(caps))))
    return out


def check(net, rg, sigma, n=2000, corners=16, seed=0, log=print):
    """(violations, figures): worst max Re s over the samples, worst min singular value of C
    relative to its norm."""
    model = numeric.Model(net, rg)
    s = numeric.sample(net, rg, n=n, seed=seed + 1)
    rng = np.random.default_rng(seed)
    worst, cmin, nsol, bad = -np.inf, np.inf, 0, []
    for p, x in zip(s["P"], s["X"]):
        if np.isnan(x[0]):
            continue
        nsol += 1
        _F, J, regions, _b = model.eval(x, p)
        for C in cap_box_samples(net, rg, regions, corners, rng):
            sv = np.linalg.svd(C, compute_uv=False)
            cmin = min(cmin, sv[-1] / sv[0])
            if sv[-1] <= 1e-12 * sv[0]:
                bad.append(f"singular C at p = {list(p)}")
                continue
            ev = np.linalg.eigvals(-np.linalg.solve(C, J))
            mr = float(ev.real.max())
            worst = max(worst, mr)
            if mr >= -sigma:
                bad.append(f"natural frequency with Re s = {mr:.4g} >= -sigma at p = {list(p)}")
    unsolved = len(s["P"]) - nsol
    if unsolved:
        bad.append(f"{unsolved} unsolved samples")
    log(f"stab cross-check: {nsol} solved samples x {corners + 1} capacitance matrices: slowest "
        f"natural frequency max Re s = {worst:.4g} rad/s (theorem: < -{sigma:g}); smallest "
        f"sigma_min(C)/sigma_max(C) = {cmin:.3g}")
    return bad, dict(worst=worst, cmin=cmin, solved=nsol)


# ngspice `.pz` (ngspice-47) gives up ("Pole-zero iteration limit reached; giving up after N
# trials") when a pole lies within a few 10⁻³ of −10⁹ rad/s: on miller2_unity it then prints
# −1.00000e9 in place of the true pole (−1.00226e9, −1.00066e9) and drops the fastest one; the
# printed value does not move with the input/output node, and moves away with the pole. The
# retry time-scales the deck: every capacitance ×PZ_SCALE (capacitor cards, CGSO/CGDO, and TOX/
# PZ_SCALE for the Meyer capacitances), which divides every pole by PZ_SCALE exactly (no
# resistor or source is touched); the poles found are multiplied back. Measured on the two
# points: all five poles then agree with the float eigenvalues to 1e-5.
PZ_SCALE = 2.0
PZ_GAVE_UP = "iteration limit reached"
TOL_POLE = 1e-5          # relative, ngspice pole against its float eigenvalue
TOL_POLE_GMIN = 1e-4     # only for a point whose ngspice op converged at the gmin retry level
NONCONV_MAX = 0.05       # fraction of points ngspice may fail to converge at (reported always)


def pz_deck(net, rg, sp_text, p, node, k=1.0):
    """The `.pz` deck at parameter point p (current input and output at `node`; ngspice MOS1
    Meyer capacitances at its operating point, overlaps and TOX = EPSOX/cox as in
    ugfcheck.ugf_deck), every capacitance multiplied by k."""
    import re
    from . import spicecheck, ugfcheck
    d = spicecheck.deck(sp_text, rg, p)
    ov = {pol: tuple(float(Fraction(*rg.process[pol].get(q, (0, 1)))) for q in ("cgso", "cgdo"))
          for pol in "np"}

    def add_ov(m):
        so, do = ov[m.group(2)]
        cx = float(Fraction(*rg.process[m.group(2)].get("cox", (0, 1))))
        return (m.group(0) + (f" cgso={so * k!r} cgdo={do * k!r}" if so or do else "")
                + (f" tox={ugfcheck.EPSOX / cx / k!r}" if cx else ""))
    d = re.sub(r"^\.model (\S+) ([np])mos level=1 .*$", add_ov, d, flags=re.M)
    if k != 1.0:
        caps = {e.name.lower(): e for e in net.elements if e.kind == "C"}

        def scale_c(m):
            e = caps.get(m.group(1).lower())
            if e is None:
                return m.group(0)
            return f"{m.group(1)} {m.group(2)} {m.group(3)} {float(Fraction(*e.value)) * k!r}"
        d = re.sub(r"^(C\S*)\s+(\S+)\s+(\S+)\s+(\S+)\s*$", scale_c, d, flags=re.M | re.I)
    return spicecheck._control(d, f"pz {node} 0 {node} 0 cur pol\nprint all")


def _parse_poles(out):
    import re
    return [complex(float(m.group(1)), float(m.group(2)))
            for m in re.finditer(r"^\s*pole\(\d+\)\s*=\s*([-+0-9.eE]+),\s*([-+0-9.eE]+)",
                                 out, re.M)]


def spice_poles(net, rg, sp_text, p, exe, node, x=None):
    """(poles rad/s, retry level, scaled, gave_up) of ngspice's `.pz` at p. The deck's own `op`
    must reach the float solution x (spicecheck.run_at_op); when it does not converge the
    spicecheck retry ladder runs (.nodeset at x, looser abstol, gmin 1e-12 S then polish).
    When `.pz` gives up, the time-scaled deck (PZ_SCALE) is tried; `scaled` says its poles are
    the ones returned, `gave_up` that the list may still be incomplete. Raises SpiceCheckError
    when no retry level converges."""
    from . import spicecheck as sc

    def attempt(k):
        d0 = pz_deck(net, rg, sp_text, p, node, k)

        def run(d):
            out = sc.run_at_op(d, exe, net, x)
            return ([z * k for z in _parse_poles(out)], PZ_GAVE_UP in out), out
        return sc.with_polish(lambda lv: run(sc._retry(d0, lv, net, x)),
                              lambda xs: run(sc._polish(d0, net, xs)), x, net)
    (poles, gave), lv = attempt(1.0)
    if not gave:
        return poles, lv, False, False
    (poles2, gave2), lv2 = attempt(PZ_SCALE)
    if not gave2 or len(poles2) > len(poles):
        return poles2, lv2, True, gave2
    return poles, lv, False, True


def match_poles(poles, ev, tol):
    """(unmatched poles, slowest eigenvalue matched): each returned pole to a distinct float
    eigenvalue within `tol` relative (nearest first)."""
    left = list(range(len(ev)))
    unmatched, used = [], set()
    for z in sorted(poles, key=lambda z: z.real, reverse=True):
        best = min(left, key=lambda j: abs(z - ev[j]), default=None)
        if best is None or abs(z - ev[best]) > tol * abs(ev[best]):
            unmatched.append(z)
            continue
        left.remove(best)
        used.add(best)
    slow = int(np.argmax(ev.real))
    return unmatched, slow in used


def spice_check(net, rg, sp_text, sigma, exe, n_rand=8, seed=0, log=print):
    """At the nominal point, every box corner (when they fit in 64) and n_rand random points:
    ngspice's `.pz` poles (current input at the first free node) all have Re s < −σ, and each
    matches a distinct float eigenvalue of −C⁻¹J (C at ngspice MOS1's Meyer point value,
    numfreq.cap_float_at) within TOL_POLE relative. Reported separately, never silently:
    points reached only by a retry level (named), points where `.pz` gave up and the time-scaled
    deck was used, points with an incomplete pole list (every returned pole matched and the
    slowest eigenvalue among them: not a violation), and points where ngspice did not converge
    (a violation only above NONCONV_MAX of the points). A returned pole that matches no
    eigenvalue is a violation."""
    from . import numfreq, spicecheck as sc
    model = numeric.Model(net, rg)
    pn, _xn = numeric.nominal_solution(model)
    pts = [pn] + list(numeric.sample_points(rg, 64 + n_rand, seed)[: 64 + n_rand])
    node = net.nodes[0]
    bad, worst, npts = [], -np.inf, 0
    retried, scaled, incomplete, nonconv = [], [], [], []
    for i, p in enumerate(pts):
        x = numeric.solve(net, rg, p, model=model)
        x = x[0] if isinstance(x, tuple) else x
        if x is None or np.isnan(np.asarray(x, float)[0]):
            bad.append(f"point {i}: no float solution at p = {list(p)}")
            continue
        J = model.J(x, p)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        ev = np.linalg.eigvals(-np.linalg.solve(C, J))
        try:
            poles, lv, sc_used, gave = spice_poles(net, rg, sp_text, p, exe, node, x)
        except sc.SpiceCheckError as e:
            nonconv.append(f"point {i}: {str(e).splitlines()[0]}")
            continue
        npts += 1
        if lv:
            retried.append(f"point {i} ({sc.RETRY_NAMES[lv]})")
        if sc_used:
            scaled.append(i)
        tol = TOL_POLE_GMIN if lv == sc.GMIN_LEVEL else TOL_POLE
        unmatched, slow_ok = match_poles(poles, ev, tol)
        for z in unmatched:
            bad.append(f"point {i}: ngspice pole {z:.6g} matches no float eigenvalue within "
                       f"{tol:.0e} (float: {np.array2string(np.sort_complex(ev), precision=6)})")
        complete = len(poles) == len(ev) and not gave
        if not complete:
            incomplete.append(f"point {i} ({len(poles)} of {len(ev)} poles)")
            if not slow_ok:
                bad.append(f"point {i}: incomplete ngspice pole list without the slowest float "
                           "eigenvalue")
        if poles:
            mr = max(z.real for z in poles)
            worst = max(worst, mr)
            if mr >= -sigma:
                bad.append(f"point {i}: ngspice pole with Re s = {mr:.4g} >= -sigma")
    total = npts + len(nonconv)
    log(f"stab ngspice cross-check: {npts} of {total} points converged, slowest ngspice pole max "
        f"Re s = {worst:.4g} rad/s (theorem: < -{sigma:g})")
    log(f"  reached by a retry level: {len(retried)}" + (f" ({', '.join(retried)})" if retried
                                                         else ""))
    log(f"  .pz gave up, time-scaled deck (capacitances x{PZ_SCALE:g}) used: {len(scaled)}"
        + (f" (points {', '.join(map(str, scaled))})" if scaled else ""))
    log(f"  incomplete ngspice pole lists (each returned pole matched, slowest included): "
        f"{len(incomplete)}" + (f" ({', '.join(incomplete)})" if incomplete else ""))
    log(f"  ngspice did not converge: {len(nonconv)} of {total} points (allowed up to "
        f"{NONCONV_MAX:.0%})")
    for ln in nonconv:
        log(f"    {ln}")
    if total and len(nonconv) > NONCONV_MAX * total:
        bad.append(f"ngspice did not converge at {len(nonconv)} of {total} points (more than "
                   f"{NONCONV_MAX:.0%})")
    return bad


def main(argv=None):
    from . import prove
    ap = argparse.ArgumentParser(prog="python -m gen.net.stab_xcheck")
    ap.add_argument("netlist")
    ap.add_argument("ranges")
    ap.add_argument("-n", type=int, default=2000)
    ap.add_argument("--corners", type=int, default=16)
    ap.add_argument("--sigma", default=None, help="rad/s (default: the ranges file's)")
    ap.add_argument("--spice", action="store_true", help="also ngspice .pz (nominal, corners)")
    a = ap.parse_args(argv)
    net, rg = prove.load_inputs(a.netlist, a.ranges)
    sg = float(Fraction(a.sigma)) if a.sigma is not None else (
        float(Fraction(*rg.stab.sigma)) if rg.stab is not None else 0.0)
    bad, _fig = check(net, rg, sg, a.n, a.corners)
    if a.spice:
        from . import spicecheck
        exe = spicecheck.ngspice_path()
        if exe is None:
            bad.append("ngspice not found")
        else:
            bad += spice_check(net, rg, open(a.netlist).read(), sg, exe)
    for b in bad[:20]:
        print(f"VIOLATION {b}")
    print(f"cross-check: {len(bad)} violations")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
