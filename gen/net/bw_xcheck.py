"""Cross-check of a bandwidth statement (spec §20, `Net.MeetsBW2`; untrusted, nothing proven).

The statement: at the DC solution, for every admissible capacitance matrix C and source
coupling cu (one S2 choice: every two-terminal capacitor at a value in its box), the transfer
H(ω) = x_o with (J + jωC)·x = −(b + jω·cu), b = ∂F/∂p_src, satisfies H(0) = z₀ ≠ 0,
|H(ω)| ≥ a·|z₀| for 0 ≤ ω ≤ 2π·f and |H(ω)| ≤ b·|z₀| for every ω ≥ 0.

Float (`check`): at sampled parameter points (box corners when they fit, then uniform points;
numeric.sample) and `corners` + 1 capacitor choices each (the box centre, then random corners
of every capacitor's [c − r, c + r], C and cu from the same choice), |H| on a frequency grid
(0, a linear grid to 2π·f, a log grid 10² .. 10¹¹ rad/s) against the band and peak bounds.
ngspice (`spice_check`, --spice): at spicecheck's process points, `.ac` with AC 1 on the source
(MOS1 Meyer capacitances at its operating point, overlaps and TOX as in ugfcheck) from 1 Hz;
every point against the bounds (z₀ = ngspice's 1 Hz value) and against the float H with the same
capacitances (numfreq.device_meyer) within TOL_H relative.

The spec is read from the module (`bwSpec`, `stabSpec`) and compared with the ranges file.

`python -m gen.net.bw_xcheck <deck> <ranges> --lean <module> [-n N] [--corners K] [--spice]`
"""
import argparse
import re
import sys
from fractions import Fraction

import numpy as np

from . import freq, numeric

TOL_H = 1e-4            # relative, ngspice |H| against the float |H| at the same capacitances
PPD = 20                # ngspice points per decade
F_LO, F_HI = 1.0, 1e10  # Hz


# ------------------------------------------------------------------ the module's spec

def _rat(t):
    m = re.fullmatch(r"\((-?\d+) / (\d+) : Rat\)", t.strip())
    if not m:
        raise ValueError(f"unreadable rational {t!r}")
    return Fraction(int(m.group(1)), int(m.group(2)))


def read_bw_spec(text):
    """{src, out, f, a, b} (ints and Fractions) of `def bwSpec`, or None."""
    m = re.search(r"^def bwSpec : NetCheck\.BWSpec \d+ \d+ where\n((?:  .*\n)+)", text, re.M)
    if not m:
        return None
    kv = dict(re.findall(r"^  (\w+) := (.*)$", m.group(1), re.M))
    return dict(src=int(kv["src"]), out=int(kv["out"]), f=_rat(kv["f"]), a=_rat(kv["a"]),
                b=_rat(kv["b"]))


def spec_problems(W, net, rg):
    """'' or why the module's bwSpec is not the ranges file's [spec.bw]."""
    w = rg.bw
    if w is None:
        return "the module has a bwSpec but the ranges file has no [spec.bw]"
    want = dict(src=list(rg.sources).index(w.source), out=net.nodes.index(w.out),
                f=Fraction(*w.f), a=Fraction(*w.a), b=Fraction(*w.b))
    if W != want:
        return f"module bwSpec {W} differs from [spec.bw] {want}"
    return ""


# ------------------------------------------------------------------ float transfer

def stamp(net, src, caps):
    """(C, cu) µF from [(a, b, value F)]: cu_i = Σ 10⁶·c·(w_a(i) − w_b(i))·(ρ_a − ρ_b), ρ = 1 on
    the node of V source `src` (Lean capU / cuCR)."""
    n = len(net.nodes)
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    rail = {e.terminals[0] for e in net.elements if e.kind == "V" and e.name == src}
    C, cu = np.zeros((n, n)), np.zeros(n)
    for a, b, c in caps:
        v = float(c) * 1e6
        if a == b or not v:
            continue
        ia, ib = idx.get(a), idx.get(b)
        for i in (ia, ib):
            if i is not None:
                C[i, i] += v
        if ia is not None and ib is not None:
            C[ia, ib] -= v
            C[ib, ia] -= v
        rho = (1 if a in rail else 0) - (1 if b in rail else 0)
        if rho:
            if ia is not None:
                cu[ia] += v * rho
            if ib is not None:
                cu[ib] -= v * rho
    return C, cu


def box_choices(net, rg, regions, k, rng):
    """[[(a, b, value F)]]: the box centre, then k random corners."""
    caps = freq.two_terminal_caps(net, rg, regions)
    out = [[(a, b, c) for a, b, c, r in caps]]
    for _ in range(k):
        sg = rng.choice([-1, 1], len(caps))
        out.append([(a, b, c + int(s) * r) for (a, b, c, r), s in zip(caps, sg)])
    return out


def meyer_choice(net, rg, model, x, p):
    """[(a, b, value F)] at ngspice MOS1's point values: C cards, overlaps, Meyer at the bias."""
    from . import numfreq
    caps = [(a, b, c) for a, b, c, r in freq.two_terminal_caps(net, rg, None)]
    for name, mc in numfreq.device_meyer(net, rg, model, x, p).items():
        d, g, s, bk = net.element(name).terminals
        caps += [(g, o, c) for o, c in zip((s, d, bk), mc)]
    return caps


def src_column(model, x, p, k, h=1e-6):
    """b = ∂F/∂p_k at (x, p), central difference."""
    p1, p2 = np.array(p, float), np.array(p, float)
    s = h * max(1.0, abs(p[k]))
    p1[k] += s
    p2[k] -= s
    return (model.F(x, p1) - model.F(x, p2)) / (2 * s)


def transfer(J, C, b, cu, o, w):
    """H at angular frequencies w (rad/s)."""
    out = []
    for om in np.atleast_1d(w):
        A = J + 1j * om * C
        out.append(np.linalg.solve(A, -(b + 1j * om * cu))[o])
    return np.array(out)


def grid(f):
    return np.unique(np.concatenate([[0.0], np.linspace(0, 2 * np.pi * float(f), 60),
                                     np.logspace(2, 11, 400)]))


def judge(H, w, W, label):
    """Violations of the band and peak bounds for |H| on the grid w (H[0] at ω = 0)."""
    z0 = abs(H[0])
    if not z0 > 0:
        return [f"{label}: H(0) = 0"], 0.0, 0.0
    a, b, f = float(W["a"]), float(W["b"]), float(W["f"])
    band = w <= 2 * np.pi * f
    rel = np.abs(H) / z0
    low = float(rel[band].min())
    high = float(rel.max())
    bad = []
    if low < a:
        k = int(np.argmin(np.where(band, rel, np.inf)))
        bad.append(f"{label}: |H| = {low:.6f}·|z0| < a = {a:.6f} at {w[k] / (2 * np.pi):.6g} Hz")
    if high > b:
        k = int(np.argmax(rel))
        bad.append(f"{label}: |H| = {high:.6f}·|z0| > b = {b:.6f} at {w[k] / (2 * np.pi):.6g} Hz")
    return bad, low, high


def check(net, rg, W, n=500, corners=8, seed=0, log=print):
    src = list(rg.sources)[W["src"]]
    k = rg.param_names.index(src)
    model = numeric.Model(net, rg)
    s = numeric.sample(net, rg, n=n, seed=seed + 1)
    rng = np.random.default_rng(seed)
    w = grid(W["f"])
    bad, lows, highs, nsol = [], [], [], 0
    for i, (p, x) in enumerate(zip(s["P"], s["X"])):
        if np.isnan(x[0]):
            continue
        nsol += 1
        _F, J, regions, _b = model.eval(x, p)
        bcol = src_column(model, x, p, k)
        for c, caps in enumerate(box_choices(net, rg, regions, corners, rng)):
            C, cu = stamp(net, src, caps)
            H = transfer(J, C, bcol, cu, W["out"], w)
            b2, lo, hi = judge(H, w, W, f"sample {i} capacitance choice {c}")
            bad += b2
            lows.append(lo)
            highs.append(hi)
    if s["unsolved"]:
        bad.append(f"{s['unsolved']} unsolved samples")
    log(f"bw cross-check (float): {nsol} solved samples x {corners + 1} capacitance choices, "
        f"{len(w)} frequencies to {w[-1] / (2 * np.pi):.3g} Hz: min over the band of |H|/|z0| "
        f"{min(lows):.6f} (theorem: >= {float(W['a']):.6f}), max |H|/|z0| {max(highs):.6f} "
        f"(theorem: <= {float(W['b']):.6f})")
    return bad


# ------------------------------------------------------------------ ngspice

def ac_deck(net, rg, sp_text, p, src, out):
    """`.ac` deck from F_LO to F_HI with AC 1 on `src`, printing real and imag of v(out)."""
    from . import spicecheck, ugfcheck
    d = spicecheck.deck(spicecheck._with_ac(sp_text, src), rg, p)
    ov = {pol: tuple(float(Fraction(*rg.process[pol].get(q, (0, 1)))) for q in ("cgso", "cgdo"))
          for pol in "np"}

    def add_ov(m):
        so, do = ov[m.group(2)]
        cx = float(Fraction(*rg.process[m.group(2)].get("cox", (0, 1))))
        return (m.group(0) + (f" cgso={so!r} cgdo={do!r}" if so or do else "")
                + (f" tox={ugfcheck.EPSOX / cx!r}" if cx else ""))
    d = re.sub(r"^\.model (\S+) ([np])mos level=1 .*$", add_ov, d, flags=re.M)
    return spicecheck._control(d, f"ac dec {PPD} {F_LO!r} {F_HI!r}\nset width=400\n"
                                  f"print real(v({out})) imag(v({out}))")


def ac_rows(text):
    rows = []
    for ln in text.splitlines():
        tok = ln.split()
        if len(tok) == 4 and tok[0].isdigit():
            try:
                f, re_, im = (float(t.rstrip(",")) for t in tok[1:])
            except ValueError:
                continue
            rows.append((f, complex(re_, im)))
    return rows


def spice_check(net, rg, sp_text, W, exe, log=print):
    from . import spicecheck as sc
    src = list(rg.sources)[W["src"]]
    k = rg.param_names.index(src)
    out = net.nodes[W["out"]]
    model = numeric.Model(net, rg)
    bad, worst, retried, npts, lows, highs = [], 0.0, [], 0, [], []
    for label, p in sc.points(rg):
        x = numeric.solve(net, rg, p, model=model)
        x = x[0] if isinstance(x, tuple) else x
        if x is None:
            bad.append(f"{label}: no float solution")
            continue
        d0 = ac_deck(net, rg, sp_text, p, src, out)
        def run(d):
            o = sc.run_at_op(d, exe, net, x)
            return ac_rows(o), o
        try:
            rows, lv = sc.with_polish(lambda lv: run(sc._retry(d0, lv, net, x)),
                                      lambda xs: run(sc._polish(d0, net, xs)), x, net)
        except sc.SpiceCheckError as e:
            bad.append(f"{label}: {str(e).splitlines()[0]} (after every retry)")
            continue
        if lv:
            retried.append(f"{label} ({sc.RETRY_NAMES[lv]})")
        if len(rows) < 2:
            bad.append(f"{label}: ngspice printed {len(rows)} AC rows")
            continue
        npts += 1
        fs = np.array([r[0] for r in rows])
        Hs = np.array([r[1] for r in rows])
        J = model.J(x, p)
        C, cu = stamp(net, src, meyer_choice(net, rg, model, x, p))
        Hf = transfer(J, C, src_column(model, x, p, k), cu, W["out"], 2 * np.pi * fs)
        rel = np.abs(np.abs(Hs) - np.abs(Hf)) / np.abs(Hf)
        worst = max(worst, float(rel.max()))
        if rel.max() > TOL_H:
            j = int(np.argmax(rel))
            bad.append(f"{label}: |H| ngspice {abs(Hs[j]):.9g}, float {abs(Hf[j]):.9g} at "
                       f"{fs[j]:.6g} Hz (relative {rel[j]:.2e} > {TOL_H:.0e})")
        b2, lo, hi = judge(Hs, 2 * np.pi * fs, W, label)
        bad += b2
        lows.append(lo)
        highs.append(hi)
    log(f"bw cross-check (ngspice .ac {F_LO:g} Hz .. {F_HI:g} Hz, {PPD}/decade): {npts} points, "
        f"largest relative |ngspice - float| of |H| {worst:.2e}; min over the band of |H|/|H(1 Hz)| "
        f"{min(lows) if lows else float('nan'):.6f}, max {max(highs) if highs else float('nan'):.6f}"
        f"; {len(retried)} needed a retry" + (": " + "; ".join(retried) if retried else ""))
    return bad


def main(argv=None):
    from . import prove
    ap = argparse.ArgumentParser(prog="python -m gen.net.bw_xcheck")
    ap.add_argument("netlist")
    ap.add_argument("ranges")
    ap.add_argument("--lean", required=True, help="the generated bw2 module")
    ap.add_argument("-n", type=int, default=500)
    ap.add_argument("--corners", type=int, default=8)
    ap.add_argument("--spice", action="store_true", help="also ngspice .ac at the process points")
    a = ap.parse_args(argv)
    from . import lean_emit
    net, rg = prove.load_inputs(a.netlist, a.ranges)
    text = open(a.lean, encoding="utf-8").read()
    why = lean_emit.input_mismatch(text, net.path, rg.path)
    W = read_bw_spec(text)
    if why or W is None:
        print(f"bw cross-check: {why or 'no bwSpec in ' + a.lean}")
        return 1
    why = spec_problems(W, net, rg)
    if why:
        print(f"bw cross-check: {why}")
        return 1
    bad = check(net, rg, W, a.n, a.corners)
    if a.spice:
        from . import spicecheck
        exe = spicecheck.ngspice_path()
        if exe is None:
            bad.append("ngspice not found")
        else:
            bad += spice_check(net, rg, open(a.netlist).read(), W, exe)
    for b in bad[:20]:
        print(f"VIOLATION {b}")
    print(f"cross-check: {len(bad)} violations")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
