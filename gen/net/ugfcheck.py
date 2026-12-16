"""Cross-checks of a UGF module (spec §13; `theorem ugf`) against floats and ngspice. Untrusted;
nothing here is proven. Measurements only: they can find a wrong statement or a wrong reading
of the deck, never confirm the theorem.

- `sample_against_lean`: at every solved sample of `cli sample` the float loop gain
  (numfreq.loop_gain_at, the definition of `Net.LoopGainAt`) has |T| >= 1 on a grid of
  [0, 2πf] (f = the module's ugfSpec), and the sampled unity-gain frequency (first crossing,
  numfreq.ugf_hz) is at least f.
- `spice_against_lean`: at the spicecheck points (nominal and corners) ngspice's .ac analysis
  of the probe deck (`ugf_deck`) gives |T| >= 1 at every frequency of a log sweep up to f,
  and agrees with the float T at each frequency within TOL_T (relative).

The probe deck (Tian et al., "Striving for small-signal stability", IEEE Circuits & Devices
2001, eq. 30; the formula and orientation of silk's silk/circuit/loop_gain.py, method tian/v1;
`spicecheck.probe_text`, `probe_control`): the break device's gate token (only) moves to a new
node e; a 0 V source from e to the original gate node f and a 0 A current source into e. Both
are zero at DC, so ngspice's operating point is that of the unchanged closed loop (no break
element: the earlier 1e20 H / 1e20 F break could be turned into dynamic elements by ngspice's
transient-op fallback and "converge" to a non-solution). Two .ac runs, 1 V in the series
source, then 1 A into e, give T by Tian's combination; the excitations are checked
(`spicecheck.TOL_EXC`). The device keeps its source, drain and bulk, so it keeps −gm·v_s (the
return ratio of gm·v_g, not Bode's T_gm). It sits on a copy of its model card without
capacitances, and its own gate capacitances (overlaps cgso·W, cgdo·W, and with cox > 0 its
Meyer caps at the point) are explicit capacitors on its ORIGINAL gate node f, so the device side
of the probe draws no current and Tian's T is the theorem's T exactly
(`numfreq.tian_loop_gain_at(..., caps_on="wire")` equals `numfreq.loop_gain_at` to roundoff,
gen/tests/net/test_tian.py). Every other MOS card gets CGSO = cgso, CGDO = cgdo (ngspice reads
W=8 as 8 m, so its F/m equals the ranges file's F/µm), and TOX = EPSOX/cox with cox > 0;
junction capacitances are zero by default.

Informative, never a violation (`PinFigures`): Tian's T with the probe at the device's gate PIN
(its gate capacitances on the device side, what a probe in a real deck reads) against the
theorem's T at the same points, in floats: largest relative difference where |T| >= 1, the
first crossings' distance and the phase margins' distance. On ota5_unity_cl and miller2_unity
the crossings differ by up to about 2 % and the margins by up to about 1° with cox > 0.
"""
import math
import re
from fractions import Fraction

import numpy as np

from . import lean_emit, numeric, numfreq

TOL_T = 1e-5          # relative |T_ngspice − T_float| / |T_float|
SWEEP_PPD = 10        # ngspice points per decade
SWEEP_DECADES = 6     # sweep from f·1e-6 to f


def module_ugf(net, rg, lean_text):
    """(f Hz as float, dev) of the module's ugfSpec, or None for a module without one; raises
    LeanReadError when it does not match the ranges file."""
    f = lean_emit.read_ugf(lean_text)
    if f is None:
        return None
    why = lean_emit.ugf_mismatch(net, rg, lean_text)
    if why:
        raise lean_emit.LeanReadError(why)
    return float(f), rg.ugf.dev


def sample_against_lean(net, rg, s, lean_text, log=print):
    """Violations (list of str) of the float UGF at the solved samples `s` (numeric.sample)."""
    try:
        mu = module_ugf(net, rg, lean_text)
    except lean_emit.LeanReadError as e:
        return [f"ugf: {e}"]
    if mu is None:
        return (["ugf: the module declares `theorem ugf` but has no ugfSpec"]
                if re.search(r"^theorem ugf\b", lean_text, re.M) else [])
    f, dev = mu
    model = numeric.Model(net, rg)
    W = numfreq.grid(f)
    nlow, ugfs, worst = 0, [], math.inf
    for p, x in zip(s["P"], s["X"]):
        if np.isnan(x[0]):
            continue
        Jp, b, ig = numfreq.loop_system(model, x, p, dev)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        m = np.abs(numfreq.loop_gain_at(Jp, b, ig, C, W))
        worst = min(worst, float(np.min(m)))
        if np.any(m < 1):
            nlow += 1
        ugfs.append(numfreq.ugf_hz(Jp, b, ig, C, f))
    if not ugfs:
        return ["ugf: no solved sample"]
    u = np.array(ugfs)
    log(f"ugf cross-check: loop at {dev}, {len(u)} solved samples: sampled unity-gain "
        f"frequency minimum {np.min(u) / 1e6:.4f} MHz, median {np.median(u) / 1e6:.4f} MHz; "
        f"smallest |T| on [0, 2πf] {worst:.4f}; the theorem states f >= {f / 1e6:g} MHz "
        f"(sampled minimum / stated = {np.min(u) / f:.4f})")
    bad = []
    if nlow:
        bad.append(f"ugf: {nlow} samples with |T| < 1 somewhere on [0, 2π·{f:g}] rad/s")
    nb = int(np.sum(u < f))
    if nb:
        bad.append(f"ugf: {nb} samples with a unity-gain frequency below {f:g} Hz")
    return bad


EPSOX = 3.9 * 8.854214871e-12   # ngspice MOS1: Cox = EPSOX / TOX (F/m)


def ugf_deck(net, rg, sp_text, p, dev, f, brk_meyer=(0.0, 0.0, 0.0)):
    """(ngspice deck text, gate node) of the probe deck (`spicecheck.probe_text`) at parameter
    point p, sweeping from f·10^−SWEEP_DECADES to f. The break device sits on a copy of its
    model card without capacitances, and its own gate capacitances (overlaps cgso·W, cgdo·W and
    `brk_meyer` = (Cgs, Cgd, Cgb) F at the point) are explicit capacitors on its ORIGINAL gate
    node, the wire side of the probe: the device side draws no current, so Tian's T is the
    theorem's T (`numfreq.tian_loop_gain_at(..., caps_on="wire")`). S2 (cox > 0): every other
    card gets TOX = EPSOX/cox (so ngspice's Meyer caps are cox·W·L with the deck's W, L read as
    metres)."""
    import dataclasses
    from . import spicecheck
    e = net.element(dev)
    Wd = float(Fraction(*e.wl) * Fraction(*e.l))
    ov = {pol: tuple(float(Fraction(*rg.process[pol].get(k, (0, 1)))) for k in ("cgso", "cgdo"))
          for pol in "np"}
    cgso, cgdo = ov[e.pol]

    def edit(tok, gate):
        d, s_, bk = tok[1], tok[3], tok[4]
        tok[5] = tok[5] + "_nocap"
        ln = " ".join(tok)
        cgs, cgd, cgb = cgso * Wd + brk_meyer[0], cgdo * Wd + brk_meyer[1], brk_meyer[2]
        if cgs and gate != s_:
            ln += f"\nCbrkgs__ {gate} {s_} {cgs!r}"
        if cgd and gate != d:
            ln += f"\nCbrkgd__ {gate} {d} {cgd!r}"
        if cgb and gate != bk:
            ln += f"\nCbrkgb__ {gate} {bk} {cgb!r}"
        return ln
    text, gate = spicecheck.probe_text(sp_text, dev, edit)
    models = dict(rg.models)
    for m, pol in list(models.items()):
        models[m + "_nocap"] = pol
    d = spicecheck.deck(text, dataclasses.replace(rg, models=models), p)

    def add_ov(m):
        name, pol = m.group(1), m.group(2)
        if name.split("__")[0].endswith("_nocap"):
            return m.group(0)
        so, do = ov[pol]
        cx = float(Fraction(*rg.process[pol].get("cox", (0, 1))))
        return (m.group(0) + (f" cgso={so!r} cgdo={do!r}" if so or do else "")
                + (f" tox={EPSOX / cx!r}" if cx else ""))
    d = re.sub(r"^\.model (\S+) ([np])mos level=1 .*$", add_ov, d, flags=re.M)
    lo = f / 10 ** SWEEP_DECADES
    return spicecheck._control(d, spicecheck.probe_control(gate, f"ac dec {SWEEP_PPD} {lo!r} {f!r}")), gate


class PinFigures:
    """Tian's T with the probe at the break device's gate PIN (its own gate capacitances on the
    device side: `numfreq.tian_loop_gain_at(..., caps_on="pin")`, what a probe in a real deck
    reads) against the theorem's T, at the spicecheck points (float, informative: never a
    violation). The theorem states the return ratio of gm·v_g with the device's gate
    capacitances on its original gate node; the two differ where those capacitances matter."""

    def __init__(self, dev):
        self.dev, self.rel, self.dfc, self.dpm, self.n = dev, 0.0, 0.0, 0.0, 0
        self.retried = []         # the ngspice points of the check that needed a retry

    def add(self, net, rg, model, x, p, Jp, b, ig, C, fs, f_hint):
        w = 2 * math.pi * np.asarray(fs)
        pin = lambda ws: numfreq.tian_loop_gain_at(net, rg, model, x, p, self.dev, ws, "pin")
        Td, Tp = numfreq.loop_gain_at(Jp, b, ig, C, w), pin(w)
        band = np.abs(Td) >= 1
        if np.any(band):
            self.rel = max(self.rel, float(np.max(np.abs(Tp - Td)[band] / np.abs(Td)[band])))
        fd = numfreq.ugf_hz(Jp, b, ig, C, f_hint)
        fp = numfreq.first_crossing(pin, f_hint)
        if all(math.isfinite(v) and v > 0 for v in (fd, fp)):
            self.dfc = max(self.dfc, abs(fp / fd - 1))
            pmd = math.degrees(abs(float(np.angle(-numfreq.loop_gain_at(
                Jp, b, ig, C, [2 * math.pi * fd])[0]))))
            pmp = math.degrees(abs(float(np.angle(-pin([2 * math.pi * fp])[0]))))
            self.dpm = max(self.dpm, abs(pmp - pmd))
        self.n += 1

    def log(self, log, what):
        log(f"{what}: {len(self.retried)} ngspice points needed a retry"
            + (": " + "; ".join(self.retried) if self.retried else ""))
        log(f"{what}: Tian probe at {self.dev}'s gate pin (informative, float, not the theorem's "
            f"T: the device's gate capacitances on the device side of the cut), {self.n} points: "
            f"largest |T_pin − T|/|T| where |T| >= 1 {self.rel:.1e}; first crossing "
            f"{100 * self.dfc:.2f} % apart; phase margin at the crossing {self.dpm:.2f}° apart")


def spice_against_lean(net, rg, sp_text, lean_text, exe, log=print):
    """Violations (list of str) of ngspice's gate-break loop gain at the spicecheck points."""
    from . import spicecheck
    try:
        mu = module_ugf(net, rg, lean_text)
    except lean_emit.LeanReadError as e:
        return [f"ugf: {e}"]
    if mu is None:
        return (["ugf: the module declares `theorem ugf` but has no ugfSpec"]
                if re.search(r"^theorem ugf\b", lean_text, re.M) else [])
    f, dev = mu
    model = numeric.Model(net, rg)
    bad, worst_rel, worst_mag, npts = [], 0.0, math.inf, 0
    pin = PinFigures(dev)
    for label, p in spicecheck.points(rg):
        x = numeric.solve(net, rg, p, model=model)
        if x is None:
            bad.append(f"{label}: no float solution")
            continue
        bm = numfreq.device_meyer(net, rg, model, x, p).get(dev, (0.0, 0.0, 0.0))
        d0, _ = ugf_deck(net, rg, sp_text, p, dev, f, bm)
        try:
            rows, lv = spicecheck.with_retries(lambda lv: spicecheck.probe_rows(
                spicecheck.run_at_op(spicecheck._retry(d0, lv, net, x), exe, net, x)))
            if lv:
                pin.retried.append(f"{label} ({spicecheck.RETRY_NAMES[lv]})")
        except spicecheck.SpiceCheckError as e:
            bad.append(f"{label}: ugf: {str(e).splitlines()[0]} (after every retry)")
            continue
        if len(rows) < SWEEP_DECADES * SWEEP_PPD:
            bad.append(f"{label}: ugf: ngspice printed {len(rows)} AC rows")
            continue
        Jp, b, ig = numfreq.loop_system(model, x, p, dev)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        fs = np.array([r[0] for r in rows])
        Ts = np.array([r[1] for r in rows])
        Tf = numfreq.loop_gain_at(Jp, b, ig, C, 2 * math.pi * fs)
        pin.add(net, rg, model, x, p, Jp, b, ig, C, fs, f)
        rel = float(np.max(np.abs(Ts - Tf) / np.abs(Tf)))
        worst_rel = max(worst_rel, rel)
        mag = float(np.min(np.abs(Ts)))
        worst_mag = min(worst_mag, mag)
        npts += 1
        if rel > TOL_T:
            bad.append(f"{label}: ugf: ngspice T differs from the float T by {rel:.2e} relative "
                       f"(> {TOL_T:.0e})")
        if mag < 1:
            k = int(np.argmin(np.abs(Ts)))
            bad.append(f"{label}: ugf: ngspice |T| = {mag:.6g} < 1 at {fs[k]:.6g} Hz <= f")
    log(f"ugf (ngspice .ac, Tian probe at {dev}'s gate wire, {SWEEP_PPD} points/decade from f·1e-"
        f"{SWEEP_DECADES} to f = {f / 1e6:g} MHz): {npts} points; smallest ngspice |T| "
        f"{worst_mag:.4f}; largest |T_ngspice − T_float|/|T_float| {worst_rel:.1e} "
        f"(threshold {TOL_T:.0e})")
    pin.log(log, "ugf")
    return bad


# ---------------------------------------------------------------- phase margin (spec §13.11)

PM_SPAN = 100         # PM checks look at ω up to PM_SPAN × the crossing (float) or × f (ngspice)


def module_pm(net, rg, lean_text):
    """(t as float, dev) of the module's pmSpec, or None for a module without one; raises
    LeanReadError when it does not match the ranges file."""
    pm = lean_emit.read_pm(lean_text)
    if pm is None:
        return None
    why = lean_emit.pm_mismatch(net, rg, lean_text)
    if why:
        raise lean_emit.LeanReadError(why)
    return float(pm[0]), rg.pm.dev


def _pm_bad(T, t):
    """Indices where |T| >= 1 and |arg(−T)| < arctan t."""
    return np.nonzero((np.abs(T) >= 1) & (np.abs(np.angle(-T)) < math.atan(t)))[0]


def sample_pm_against_lean(net, rg, s, lean_text, log=print):
    """Violations of the float phase margin at the solved samples: on a log grid from 1 rad/s to
    PM_SPAN × the first crossing (plus ω = 0 and the crossing itself), every ω with |T| >= 1 has
    |arg(−T)| >= arctan t. Logs the sampled phase margin at the first crossing."""
    try:
        mp = module_pm(net, rg, lean_text)
    except lean_emit.LeanReadError as e:
        return [f"pm: {e}"]
    if mp is None:
        return (["pm: the module declares `theorem pm` but has no pmSpec"]
                if re.search(r"^theorem pm\b", lean_text, re.M) else [])
    t, dev = mp
    model = numeric.Model(net, rg)
    f_hint = float(Fraction(*rg.ugf.f)) if rg.ugf else 1e6
    nbad, pms, nsol = 0, [], 0
    for p, x in zip(s["P"], s["X"]):
        if np.isnan(x[0]):
            continue
        nsol += 1
        Jp, b, ig = numfreq.loop_system(model, x, p, dev)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        fc = numfreq.ugf_hz(Jp, b, ig, C, f_hint)
        if not math.isfinite(fc):
            nbad += 1                    # |T| >= 1 up to 100·f_hint: no margin seen, count it
            continue
        wc = 2 * math.pi * fc
        W = np.concatenate([[0.0, wc], np.geomspace(1.0, max(wc, 1.0) * PM_SPAN, 800)])
        T = numfreq.loop_gain_at(Jp, b, ig, C, W)
        if fc > 0:
            pms.append(math.degrees(abs(float(np.angle(-T[1])))))
        if len(_pm_bad(T, t)):
            nbad += 1
    if not nsol:
        return ["pm: no solved sample"]
    deg = math.degrees(math.atan(t))
    if pms:
        log(f"pm cross-check: loop at {dev}, {nsol} solved samples: sampled phase margin at the "
            f"first crossing minimum {min(pms):.3f}°, median {float(np.median(pms)):.3f}°; the "
            f"theorem states >= arctan t = {deg:.4f}°")
    return [f"pm: {nbad} samples with |arg(−T)| < arctan t = {deg:.4f}° somewhere |T| >= 1 "
            f"(grid to {PM_SPAN}× the crossing)"] if nbad else []


def spice_pm_against_lean(net, rg, sp_text, lean_text, exe, log=print):
    """Violations of ngspice's gate-break loop gain against the PM at the spicecheck points: a
    log sweep from f_top·1e-6 to f_top (f_top = PM_SPAN × the UGF spec's f, or × the float
    crossing without one) agrees with the float T within TOL_T and has |arg(−T)| >= arctan t
    wherever |T| >= 1."""
    from . import spicecheck
    try:
        mp = module_pm(net, rg, lean_text)
    except lean_emit.LeanReadError as e:
        return [f"pm: {e}"]
    if mp is None:
        return (["pm: the module declares `theorem pm` but has no pmSpec"]
                if re.search(r"^theorem pm\b", lean_text, re.M) else [])
    t, dev = mp
    model = numeric.Model(net, rg)
    bad, worst_rel, worst_pm, worst_cross, npts = [], 0.0, math.inf, math.inf, 0
    pin = PinFigures(dev)
    for label, p in spicecheck.points(rg):
        x = numeric.solve(net, rg, p, model=model)
        if x is None:
            bad.append(f"{label}: no float solution")
            continue
        Jp, b, ig = numfreq.loop_system(model, x, p, dev)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        f0 = (float(Fraction(*rg.ugf.f)) if rg.ugf else
              numfreq.ugf_hz(Jp, b, ig, C, 1e6))
        if not math.isfinite(f0) or f0 <= 0:
            bad.append(f"{label}: pm: no float crossing to sweep to")
            continue
        bm = numfreq.device_meyer(net, rg, model, x, p).get(dev, (0.0, 0.0, 0.0))
        d0, _ = ugf_deck(net, rg, sp_text, p, dev, PM_SPAN * f0, bm)
        try:
            rows, lv = spicecheck.with_retries(lambda lv: spicecheck.probe_rows(
                spicecheck.run_at_op(spicecheck._retry(d0, lv, net, x), exe, net, x)))
            if lv:
                pin.retried.append(f"{label} ({spicecheck.RETRY_NAMES[lv]})")
        except spicecheck.SpiceCheckError as e:
            bad.append(f"{label}: pm: {str(e).splitlines()[0]} (after every retry)")
            continue
        if len(rows) < SWEEP_DECADES * SWEEP_PPD:
            bad.append(f"{label}: pm: ngspice printed {len(rows)} AC rows")
            continue
        fs = np.array([r[0] for r in rows])
        Ts = np.array([r[1] for r in rows])
        Tf = numfreq.loop_gain_at(Jp, b, ig, C, 2 * math.pi * fs)
        pin.add(net, rg, model, x, p, Jp, b, ig, C, fs, f0)
        rel = float(np.max(np.abs(Ts - Tf) / np.abs(Tf)))
        worst_rel = max(worst_rel, rel)
        hi = np.abs(Ts) >= 1
        lo_ = np.nonzero(~hi)[0]
        if len(lo_) and lo_[0] > 0:                  # phase at the last row before |T| < 1
            kc = lo_[0] - 1
            pmc = math.degrees(abs(float(np.angle(-Ts[kc]))))
            worst_cross = min(worst_cross, pmc)
            if pmc < math.degrees(math.atan(t)):
                bad.append(f"{label}: pm: ngspice phase margin at the unity crossing "
                           f"({fs[kc]:.6g} Hz) {pmc:.4f}° < arctan t")
        else:
            bad.append(f"{label}: pm: no unity crossing in the ngspice sweep")
        if np.any(hi):
            worst_pm = min(worst_pm, math.degrees(float(np.min(np.abs(np.angle(-Ts[hi]))))))
        npts += 1
        if rel > TOL_T:
            bad.append(f"{label}: pm: ngspice T differs from the float T by {rel:.2e} relative "
                       f"(> {TOL_T:.0e})")
        k = _pm_bad(Ts, t)
        if len(k):
            bad.append(f"{label}: pm: ngspice |arg(−T)| = "
                       f"{math.degrees(abs(float(np.angle(-Ts[k[0]])))):.4f}° < arctan t at "
                       f"{fs[k[0]]:.6g} Hz with |T| = {abs(Ts[k[0]]):.6g}")
    log(f"pm (ngspice .ac, Tian probe at {dev}'s gate wire, sweep to {PM_SPAN}× f): {npts} points; smallest "
        f"ngspice phase margin at the unity crossing {worst_cross:.4f}°; smallest "
        f"ngspice |arg(−T)| where |T| >= 1: {worst_pm:.4f}° (theorem: arctan t = "
        f"{math.degrees(math.atan(t)):.4f}°); largest |T_ngspice − T_float|/|T_float| "
        f"{worst_rel:.1e}")
    pin.log(log, "pm")
    return bad


# ---- crossover bracket (spec §13.13; kind pmx2)

def module_xover(net, rg, lean_text):
    """(fhi Hz as float, θ degrees as float, dev) of the module's xSpec, or None for a module
    without one; raises LeanReadError when it does not match the ranges file."""
    x = lean_emit.read_x(lean_text)
    if x is None:
        return None
    why = lean_emit.xover_mismatch(net, rg, lean_text)
    if why:
        raise lean_emit.LeanReadError(why)
    return float(x[0]), float(x[1]), rg.xover.dev


def _xover_bad(Jp, b, ig, C, f, fhi, theta):
    """Violations of one float loop gain against the bracket: |T| < 1 on a log grid from fhi to
    PM_SPAN·fhi, the first crossing (numfreq.ugf_hz) in [f, fhi], |arg(−T)| ≥ θ° wherever
    |T| ≥ 1 on a grid from 1 rad/s to PM_SPAN·fhi. Returns (problems, first crossing in Hz)."""
    out = []
    W = 2 * math.pi * np.geomspace(fhi, PM_SPAN * fhi, 400)
    T = numfreq.loop_gain_at(Jp, b, ig, C, W)
    k = np.nonzero(np.abs(T) >= 1)[0]
    if len(k):
        out.append(f"|T| = {abs(T[k[0]]):.6g} >= 1 at {W[k[0]] / (2 * math.pi):.6g} Hz >= fhi")
    fc = numfreq.ugf_hz(Jp, b, ig, C, f)
    if not (f <= fc <= fhi):
        out.append(f"first crossing {fc:.6g} Hz outside [{f:.6g}, {fhi:.6g}] Hz")
    W2 = np.concatenate([[0.0], np.geomspace(1.0, 2 * math.pi * PM_SPAN * fhi, 800)])
    T2 = numfreq.loop_gain_at(Jp, b, ig, C, W2)
    hi = np.abs(T2) >= 1
    if np.any(hi) and math.degrees(float(np.min(np.abs(np.angle(-T2[hi]))))) < theta:
        out.append(f"|arg(−T)| below {theta}° where |T| >= 1")
    return out, fc


def sample_xover_against_lean(net, rg, s, lean_text, log=print):
    """Violations of the float loop gain at the solved samples against the module's bracket and
    margin in degrees (`_xover_bad`); logs the sampled crossings against [f, fhi]."""
    try:
        mx = module_xover(net, rg, lean_text)
    except lean_emit.LeanReadError as e:
        return [f"xover: {e}"]
    if mx is None:
        return (["xover: the module declares `theorem pmx` but has no xSpec"]
                if re.search(r"^theorem pmx\b", lean_text, re.M) else [])
    fhi, theta, dev = mx
    f = float(Fraction(*rg.ugf.f))
    model = numeric.Model(net, rg)
    nbad, fcs, first = 0, [], None
    for p, x in zip(s["P"], s["X"]):
        if np.isnan(x[0]):
            continue
        Jp, b, ig = numfreq.loop_system(model, x, p, dev)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        bad, fc = _xover_bad(Jp, b, ig, C, f, fhi, theta)
        fcs.append(fc)
        if bad:
            nbad += 1
            first = first or bad[0]
    if not fcs:
        return ["xover: no solved sample"]
    log(f"xover cross-check: loop at {dev}, {len(fcs)} solved samples: sampled crossing "
        f"{min(fcs) / 1e6:.4f} to {max(fcs) / 1e6:.4f} MHz; the theorem states the first drop below "
        f"1 in [{f / 1e6:g}, {fhi / 1e6:g}) MHz, a crossing in [{f / 1e6:g}, {fhi / 1e6:g}] MHz and "
        f"a margin >= {theta:g}° wherever |T| >= 1")
    return [f"xover: {nbad} samples violate the bracket or the margin; first: {first}"] if nbad else []


def spice_xover_against_lean(net, rg, sp_text, lean_text, exe, log=print):
    """Violations of ngspice's gate-break loop gain against the bracket at the spicecheck points:
    a log sweep from fhi·1e-6 to PM_SPAN·fhi agrees with the float T within TOL_T, has |T| < 1
    at every row at or above fhi and |T| >= 1 at every row below f (so the first crossing on the
    grid lies in [f, fhi] up to the grid spacing)."""
    from . import spicecheck
    try:
        mx = module_xover(net, rg, lean_text)
    except lean_emit.LeanReadError as e:
        return [f"xover: {e}"]
    if mx is None:
        return []
    fhi, theta, dev = mx
    f = float(Fraction(*rg.ugf.f))
    model = numeric.Model(net, rg)
    bad, npts, lo_c, hi_c = [], 0, math.inf, 0.0
    pin = PinFigures(dev)
    for label, p in spicecheck.points(rg):
        x = numeric.solve(net, rg, p, model=model)
        if x is None:
            bad.append(f"{label}: no float solution")
            continue
        Jp, b, ig = numfreq.loop_system(model, x, p, dev)
        C = numfreq.cap_float_at(net, rg, model, x, p)
        bm = numfreq.device_meyer(net, rg, model, x, p).get(dev, (0.0, 0.0, 0.0))
        d0, _ = ugf_deck(net, rg, sp_text, p, dev, PM_SPAN * fhi, bm)
        try:
            rows, lv = spicecheck.with_retries(lambda lv: spicecheck.probe_rows(
                spicecheck.run_at_op(spicecheck._retry(d0, lv, net, x), exe, net, x)))
            if lv:
                pin.retried.append(f"{label} ({spicecheck.RETRY_NAMES[lv]})")
        except spicecheck.SpiceCheckError as e:
            bad.append(f"{label}: xover: {str(e).splitlines()[0]} (after every retry)")
            continue
        fs = np.array([r[0] for r in rows])
        Ts = np.array([r[1] for r in rows])
        if not len(rows):
            bad.append(f"{label}: xover: ngspice printed no AC rows")
            continue
        Tf = numfreq.loop_gain_at(Jp, b, ig, C, 2 * math.pi * fs)
        pin.add(net, rg, model, x, p, Jp, b, ig, C, fs, f)
        rel = float(np.max(np.abs(Ts - Tf) / np.abs(Tf)))
        if rel > TOL_T:
            bad.append(f"{label}: xover: ngspice T differs from the float T by {rel:.2e} relative")
        # ngspice prints 6 significant digits: a row at fhi may read slightly below it
        k = np.nonzero((fs >= fhi * (1 - 1e-5)) & (np.abs(Ts) >= 1))[0]
        if len(k):
            bad.append(f"{label}: xover: ngspice |T| = {abs(Ts[k[0]]):.6g} >= 1 at "
                       f"{fs[k[0]]:.6g} Hz >= fhi")
        lo_ = np.nonzero(np.abs(Ts) < 1)[0]
        if len(lo_):
            fc = fs[lo_[0]]
            lo_c, hi_c = min(lo_c, fc), max(hi_c, fc)
            if fc < f:              # (rows at or above fhi with |T| >= 1 are caught above)
                bad.append(f"{label}: xover: ngspice |T| < 1 at {fc:.6g} Hz, below f = {f:.6g} Hz")
        npts += 1
    log(f"xover (ngspice .ac, Tian probe at {dev}'s gate wire, sweep to {PM_SPAN}× fhi): {npts} points; first "
        f"rows with |T| < 1 from {lo_c / 1e6:.4f} to {hi_c / 1e6:.4f} MHz (theorem: the first drop "
        f"below 1 in [{f / 1e6:g}, {fhi / 1e6:g}) MHz)")
    pin.log(log, "xover")
    return bad
