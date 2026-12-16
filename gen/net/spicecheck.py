"""Independent cross-check with ngspice: the original deck, LEVEL=1 model cards, node voltages.

    python -m gen.net.cli spicecheck <netlist.sp> <ranges.toml> --lean AnalogLeanCerts/<Name>.lean

What it checks. At a set of parameter points (the nominal point, and every corner of
temperature and the ranged sources with the process of both polarities at its slow extreme,
at its fast extreme, and at the two skew corners, NMOS fast with PMOS slow and the reverse)
ngspice solves the ORIGINAL deck text, and the node voltages it finds
are compared with (i) the proven node windows of the generated theorem (each must lie inside)
and (ii) the project's own float solution at the same point (`numeric.solve`). ngspice reads
the deck itself, so the reading of the netlist (connectivity, terminal order, W/L ratios, the
nodes and direction of each source, unranged values) is checked independently of `netlist.py`
and silk. Shared, not independent: ranged source values (set by `alter` from the ranges file),
each model's polarity (the ranges file's `[models]`) and lambda (from this module's own reading
of each card's `L=`). And ngspice
evaluates its own LEVEL=1 MOS equations, so the device equations of `numeric.py` (and of the
Lean semantics they mirror, `Net.IsDCSolution`) are checked against a second implementation.

How the deck is written. The deck text is kept line for line, with three changes, all in
`deck()`: (1) the model name of every MOS card gets a suffix naming the card's own channel
length (`nfet_01v8` with L=0.5 becomes `nfet_01v8__L0p5`), because the project's
lambda = lambda0/L depends on L and a LEVEL=1 card has one LAMBDA; (2) the `.end` line is
removed and the model cards, options and control block are appended before a new `.end`;
(3) a D card's area is written `area=<value>` (ngspice-47 does not read it positionally);
(4) nothing else. Source values for the point are set with `alter` in the control block.
Geometry is read by ngspice as written (W=8 is 8 m to ngspice; LEVEL=1 DC current uses only
W/L, and LD = 0, so the scale does not matter).

How the model is matched (per point, per polarity; T is the point's temperature, T0 the
ranges file's reference temperature):
- KP = mucox·(T/T0)^(−3/2) (µA/V² → A/V²), VTO = ±(vt0 − kappa·(T − T0)): the project's
  temperature laws are baked into the card, and ngspice runs with TEMP = TNOM = 27 °C so it
  applies no temperature law of its own. Exact.
- LAMBDA = lambda0/L per length (above). ngspice LEVEL=1 applies (1 + LAMBDA·vds) in triode
  and in saturation, as the project's model does. Exact.
- Square law, triode polynomial, zero cutoff current: the same equations. Exact. Source/drain
  swap for vds < 0: both swap (no device has vds < 0 at these solutions anyway).
- Body effect: ngspice's threshold is VTO + GAMMA·(√(PHI + vsb) − √PHI) (and for vsb < 0 the
  linearised form GAMMA·vsb/(2√PHI), which is exactly linear). The project's is linear,
  eta·vsb. With PHI = 1e6 V and GAMMA = 2·eta·√PHI the square-root law equals
  eta·vsb − eta·vsb²/(4·PHI) + ..., so the threshold differs by at most eta·vsb²/(4·PHI)
  (below 2e-8 V for vsb ≤ 0.8 V, eta ≤ 0.25). Approximated, with that bound; this is not a
  per-device fit and uses nothing from our solution.
- No junction current (IS = JS = 0), gmin tiny, tight tolerances, 15 printed digits.

Convergence retries (DC and gain decks). When ngspice does not converge from its own start
(seen at 3 of fc_unity_lam's 65 points: "Timestep too small" in the source-stepping fallback)
the point is run again with `.nodeset` at the float solution (a starting guess only), then also
with abstol 1e-14 A in place of 1e-15 A (a stopping rule of Newton's iteration, not a change of
the circuit), as for forced points below; `.tf` skips the `.nodeset` level (it crashes
ngspice-47). The comparisons use the same tolerances for retried points, the retried points are
listed, and a point that fails every retry is a violation whose reason is ngspice's own
diagnosis line (never empty). The last level also raises gmin from 1e-20 to 1e-12 S (added for
the skew corners; 1e-12 moved a gain by 5e-6, so it is used only when the others fail). Two
outcomes count as not converged even though ngspice reports success: (i) an operating point
reached by ngspice's transient-op fallback (`Transient op` in its output, after gmin and source
stepping failed): there any inductor or capacitor is dynamic and keeps its initial state
instead of its DC equation; on the Miller deck's fs corner the former loop-break deck (1e20 H,
1e20 F; replaced by Tian's probe, which has neither) ended at a point that is not a DC solution
(an inductor's DC equation off by 1.84 V, residual about 4 mA); (ii) an AC deck whose own `op` lies more
than TOL_OP from the float solution (another DC state; `run_at_op`).

Ranged λ0 (spec §4.2): LAMBDA = lambda0/L per card at the point's λ0, and the corners get one
more bit, last, moving lambda0_n and lambda0_p together (both low, then both high): the points
double. λ0 is independent of the process speed, and the gain's worst case sits at high λ0.

Gain (a module with `gainSpec`, docs/net-checker-spec.md §9). At the same points ngspice also
evaluates the stated gain on the original deck: a loop gain by Tian's probe in the break
device's gate wire (`probe_text`: the gate on a new node e, a 0 V series source from e to the
original gate node, a 0 A shunt source into e, so the DC point is the closed loop's; `.ac` at
1 Hz with voltage, then current injection, combined by Tian et al. 2001, eq. 30, as silk's
silk/circuit/loop_gain.py; the gain decks carry no capacitances, so the device side draws no
current and this is the theorem's gate-break return ratio); a transfer gain by `.tf`
(V/A converted to V/µA for a current source). It must agree with the float gain
(`numgain`, the theorem's definition) within TOL_GAIN relative (measured 1e-9 on ota5_unity,
2.6e-8 on fc_unity: the PHI body-effect approximation above), and its signed value must be at
least the module's `min`. A point whose ngspice run converged only at the gmin retry level
(gmin 1e-12 S, which changes the circuit) is polished first: the operating point ngspice found
there is the `.nodeset` of one more run with the circuit's own gmin 1e-20 S and abstol 1e-13 A
(POLISH_LEVEL; a Newton stopping rule, 0.1 pA); when that converges (its operating point again within TOL_OP of the float
solution) the gain is compared within TOL_GAIN like any other point and the log lists it as
polished. Only when the polish run does not converge is the gmin-level gain compared within
TOL_GAIN_GMIN = 1e-5 instead, and only such a point; the log names those points and counts them ("compared at gmin 1e-12 S,
tolerance 1e-5"), and the bound `min` is checked there as everywhere (FcUnityGain's fs corner
`fs T=lo vdd=hi vcm=hi iref=lo`: 4.6e-6, the plain DC deck needs the gmin level there too).
The probe does not make a hard corner converge unaided: the fs corner of the Miller deck needs
`.nodeset` in every deck, the plain DC deck included; what the probe removes is the false
operating point of the former L/C break (a transient-op fallback or another DC state).

Forced gain (a module with `solveSpec`, gain form 3, docs/net-checker-spec.md §12). The
points are the corners above with the free source's slot holding the output voltage Vo (the
swing's two ends). At each point the float model solves the forced problem for the free
source's value u; ngspice then runs the deck with node `node` pinned at Vo by an added source
`Vforce__` and the free source set to u. Nothing in that deck is left to find by a free
high-gain node (a plain DC solve of the circuit without feedback did not converge at 10 of 30
points of fc_open; a servo with a 1e12 V/A current-controlled source in place of the free
source failed at the hot corners). Checked at each point: ngspice converged; every node within
TOL_V of the float solution and inside the proven window; KCL at the pinned node, as
|i(Vforce__)| · Rout ≤ TOL_V with Rout = 1/|∂i/∂Vo| (the current the pin supplies, turned
into the voltage error it stands for); the float offset |u − ref| at most `offsetMax`; and the
gain A = −(∂i/∂u)/(∂i/∂Vo) from two `.ac` runs at 1 Hz (AC 1 on the free source, then on
`Vforce__`) within TOL_GAIN relative of the float gain and at least the module's `min`. When
ngspice does not converge from its own start it is run again with `.nodeset` at the float
solution (a starting guess only), then also with the current tolerance abstol 1e-14 A in place
of 1e-15 A (a stopping rule of ngspice's Newton iteration, not a change of the circuit; at
fc_open's hardest corner Newton did not settle at 1e-15 A even when started at the solution).
The points that needed the last retry are listed, and the comparisons above use the same
tolerances for them. A point ngspice does not solve in any of the three runs is a violation.
(`.tf` is not used: with `.nodeset` it crashes ngspice-47.)

What it does not check: anything the two implementations share by construction of this deck
(the project's parameter values, the temperature laws, the linear body-effect law itself),
the exact rational arithmetic of the checker, and parameter points other than those sampled.
"""
import math
import os
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction

import numpy as np

from . import lean_emit, numeric, pexpr
from .ranges import to_float

PHI = 1e6
OPTIONS = "reltol=1e-9 abstol=1e-15 vntol=1e-12 gmin=1e-20"
TOL_V = 1e-6          # pass threshold for |ngspice − float solution| per node, V (see docs/trust.md)


class SpiceCheckError(Exception):
    pass


LOOSE = "abstol=1e-14"     # the retry's current tolerance (OPTIONS has 1e-15 A)
LOOSE_TEXT = "abstol 1e-14 A"


def ngspice_path():
    """NGSPICE environment variable, else ngspice on PATH, else None."""
    env = os.environ.get("NGSPICE")
    if env:
        return env if os.access(env, os.X_OK) else None
    return shutil.which("ngspice")


def _len_tag(l_text):
    return "L" + l_text.replace(".", "p").replace("-", "m").replace("+", "")


def _fmt(x):
    return format(float(x), ".15g")


MAX_VAR_BITS = 4


def points(rg):
    """[(label, params)] : nominal, then every corner of T and the sources (and, with ranged
    λ0, one more bit moving lambda0_n and lambda0_p together, last) with the process of both
    polarities slow (mucox low, vt0 high, eta high), both fast (the opposite), then the skew
    corners: `fs` (NMOS fast, PMOS slow) and `sf` (NMOS slow, PMOS fast)."""
    names = rg.param_names
    lo = {n: to_float(rg.param_range(n)[0]) for n in names}
    hi = {n: to_float(rg.param_range(n)[1]) for n in names}
    out = [("nominal", np.array([(lo[n] + hi[n]) / 2 for n in names]))]
    lams = set(getattr(rg, "lambdas", {}).values())
    # [params] and [devices] variables (rg.vars) are corner bits only when there are at most
    # MAX_VAR_BITS of them; otherwise (a mismatch box: 12 variables would make 2^16 corners per
    # process) they sit at their midpoints here and offcheck.py adds the offset-box corners
    many = len(rg.vars) > MAX_VAR_BITS
    corner_names = ["T"] + [s for s in rg.sources if s not in lams
                            and not (many and s in rg.vars)]
    nbits = len(corner_names) + (1 if lams else 0)
    fast_pols = {"slow": (), "fast": ("n", "p"), "fs": ("n",), "sf": ("p",)}
    for proc in ("slow", "fast", "fs", "sf"):
        for bits in range(2 ** nbits):
            p, lab = {}, [proc]
            for n in names:
                pol_key = n.split(".")
                if n in corner_names:
                    up = (bits >> corner_names.index(n)) & 1
                    p[n] = hi[n] if up else lo[n]
                    lab.append(f"{n}={'hi' if up else 'lo'}")
                elif many and n in rg.vars:
                    p[n] = (lo[n] + hi[n]) / 2
                elif n in lams:          # one corner bit for both ranged lambda0
                    p[n] = hi[n] if (bits >> len(corner_names)) & 1 else lo[n]
                else:
                    want_hi = (pol_key[1] == "mucox") == (pol_key[0] in fast_pols[proc])
                    p[n] = hi[n] if want_hi else lo[n]
            if lams:
                lab.append(f"lambda0={'hi' if (bits >> len(corner_names)) & 1 else 'lo'}")
            out.append((" ".join(lab), np.array([p[n] for n in names])))
    return out


def deck(text, rg, p):
    """The ngspice deck for parameter vector p (ordered as rg.param_names)."""
    lines = text.splitlines()
    if not lines or not lines[0].lstrip().startswith("*"):
        raise SpiceCheckError("the first line of the deck is not a comment: ngspice reads it as "
                              "the title and would drop it, while the project's reader does not")
    P = dict(zip(rg.param_names, p))
    T0 = to_float(rg.t0)
    T = P["T"]
    th = (T / T0) ** -1.5
    out, models, end_seen, kinds, dmodels = [], {}, False, {}, set()
    for i, raw in enumerate(lines):
        s = raw.split(";")[0].strip()
        if end_seen:
            # nothing after .end but blank and comment lines (a `.control` block there would
            # run commands, `shell` included, in ngspice)
            if s and not s.startswith("*"):
                raise SpiceCheckError(f"line {i + 1}: text after .end ({s.split()[0]})")
            continue
        if s.startswith("+"):
            raise SpiceCheckError(f"line {i + 1}: continuation lines are not supported here")
        if s.lower() == ".end":
            end_seen = True
            continue
        if i > 0 and s.startswith("."):
            # the deck's dot cards are written here (models, options, control), never copied
            raise SpiceCheckError(f"line {i + 1}: dot card {s.split()[0]} in the deck (only a "
                                  "final .end)")
        if i > 0 and s and not s.startswith("*") and not s.startswith("."):
            tok = s.split()
            if tok[0][0].upper() not in "MRVICGD":
                raise SpiceCheckError(f"line {i + 1}: element kind {tok[0][0]} is not copied "
                                      "into an ngspice deck (M, R, V, I, C, G, D only)")
            kinds[tok[0].lower()] = tok[0][0].upper()
            if tok[0][0] in "dD":        # spec §17: a diode of a [diodes.<model>] table
                if len(tok) not in (4, 5) or tok[3] not in getattr(rg, "diodes", {}):
                    raise SpiceCheckError(f"{tok[0]}: need anode, cathode, a [diodes.<model>] "
                                          "model and an optional area")
                dmodels.add(tok[3])
                if len(tok) == 5:         # this ngspice reads the area only as `area=`
                    raw = " ".join(tok[:4] + [f"area={tok[4]}"])
            if tok[0][0] in "mM":
                model = tok[5]
                lt = [t.split("=", 1)[1] for t in tok[6:] if t.lower().startswith("l=")]
                if len(lt) != 1 or model not in rg.models:
                    raise SpiceCheckError(f"{tok[0]}: need one L= and a model of the ranges file")
                new = f"{model}__{_len_tag(lt[0])}"
                off = getattr(rg, "dev_off", {}).get((tok[0], "dvt0"))
                offb = getattr(rg, "dev_off", {}).get((tok[0], "dbeta"))
                dvt, kf = 0.0, 1.0
                if off is not None or offb is not None:   # per-device offsets: own model card
                    new += f"__{tok[0]}"
                if off is not None:
                    dvt = float(pexpr.evaluate(off, lambda nm: P[nm]))
                if offb is not None:     # gain factor: kp·(1 + δβ)
                    kf = 1.0 + float(pexpr.evaluate(offb, lambda nm: P[nm]))
                models[new] = (rg.models[model], Fraction(lt[0]), dvt, kf)
                raw = re.sub(r"(?<=\s)" + re.escape(model) + r"(?=\s)", new, raw, count=1)
        out.append(raw)
    if not end_seen:
        raise SpiceCheckError("no .end line")
    for name, (pol, L, dvt, kf) in sorted(models.items()):
        pr = rg.process[pol]
        sg = 1 if pol == "n" else -1
        kp = P[f"{pol}.mucox"] * kf * th * 1e-6
        vto = P[f"{pol}.vt0"] + dvt - to_float(pr["kappa"]) * (T - T0)
        lam = (to_float(pr["lambda0"]) if pr["lambda0"] is not None
               else P[rg.lambda_name(pol)]) / float(L)
        gam = 2 * P[f"{pol}.eta"] * math.sqrt(PHI)
        out.append(f".model {name} {pol}mos level=1 vto={_fmt(sg * vto)} kp={_fmt(kp)} "
                   f"lambda={_fmt(lam)} gamma={_fmt(gam)} phi={_fmt(PHI)} is=0 js=0")
    for name in sorted(dmodels):
        out.append(diode_card(name, rg, P, T, T0))
    out.append(f".options {OPTIONS} tnom=27")
    out.append(".temp 27")
    out.append(".control")
    for name in rg.deck_sources():
        k = kinds.get(name.lower())
        if k not in ("V", "I"):
            raise SpiceCheckError(f"ranged source {name} is not a V or I card of the deck")
        val = P[name] * (1e-6 if k == "I" else 1.0)
        out.append(f"alter {name} = {_fmt(val)}")
    for name, ge in sorted(getattr(rg, "elem_g", {}).items()):   # ranged R: ohms = 1e6 / µS
        if kinds.get(name.lower()) != "R":
            raise SpiceCheckError(f"ranged element {name} is not an R card of the deck")
        out.append(f"alter {name} = {_fmt(1e6 / float(pexpr.evaluate(ge, lambda nm: P[nm])))}")
    out += ["op", "set numdgt=15", "print all", ".endc", ".end"]
    return "\n".join(out) + "\n"


TNOM_K = 300.15                      # ngspice's TNOM = TEMP = 27 °C, in kelvin
Q_OVER_K = 16021766340 / 1380649     # q/k_B in K/V (the project's exact SI value, as a float)


def diode_card(name, rg, P, T, T0):
    """The `.model <name> d` card of a [diodes.<model>] table at temperature T (spec §17.2): the
    project's temperature law baked into IS and N, as for the MOS cards, since ngspice runs at
    TEMP = TNOM and applies none of its own. ngspice's current area·IS·(exp(V/(N·Vt_nom)) − 1)
    equals the law's A·Is(T)·(exp(c·V/T) − 1) with IS = Is0·(T/T0)^(XTI/N)·exp(c·EG/T0·(T −
    T0)/T) (amperes; Is0 = e^lnIs µA, lnIs rounded at 1e-12 as the checker reads it, or the
    point's lnis_<model>) and N = T/(c·Vt_nom), c = q/(N_file·k_B), Vt_nom = TNOM/(q/k_B) with
    the project's constants (ngspice's own q and k_B differ in the 9th digit: under 1e-8 V at
    the junction voltages here). No series resistance, breakdown or capacitance (RS = 0, BV
    infinite, CJO = 0: ngspice's defaults); the law's exponent clamp at 128 is not active at
    any compared point (a diode near it is no DC solution of these decks)."""
    dm = rg.diodes[name]
    n, xti, eg = (to_float(dm.n), to_float(dm.xti), to_float(dm.eg))
    lnis = to_float(dm.lnis) if dm.lnis is not None else P[f"lnis_{name}"]
    c = Q_OVER_K / n
    ln_is = lnis + (xti / n) * math.log(T / T0) + c * eg / T0 * (T - T0) / T
    is_a = math.exp(ln_is) * 1e-6
    n_eff = T / (c * TNOM_K / Q_OVER_K)
    return f".model {name} d is={_fmt(is_a)} n={_fmt(n_eff)}"


def run_ngspice(text, exe, timeout=60):
    """Node voltages {lowercase name: V} printed by `print all`."""
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "deck.cir")
        with open(f, "w") as fh:
            fh.write(text)
        r = subprocess.run([exe, "-b", f], capture_output=True, text=True, timeout=timeout,
                           cwd=d)
    out = r.stdout + r.stderr
    vals = {m.group(1).lower(): float(m.group(2))
            for m in re.finditer(r"^\s*v\(([^)]+)\)\s*=\s*(\S+)", out, re.M)}
    vals.update({m.group(1).lower(): float(m.group(2))
                 for m in re.finditer(r"^\s*([A-Za-z_][\w.]*)\s*=\s*([-+0-9.eE]+)\s*$", out, re.M)
                 if "#" not in m.group(1)})
    if r.returncode != 0 or re.search(r"(?i)\berror\b", out) or not vals:
        raise SpiceCheckError(_failure(out, r.returncode))
    _no_transient_op(out)
    return vals


TRANSIENT_OP = "Transient op"


def _no_transient_op(out):
    """A run whose operating point came from ngspice's last fallback, the transient op (after
    gmin and source stepping failed), is a convergence failure for the retry ladder, never a
    result: there any inductor or capacitor is dynamic and keeps its initial state rather than
    its DC equation, and the run can end at a point that is not a DC solution of the deck (the
    Miller deck's fs corner with the former 1e20 H / 1e20 F loop break, an
    inductor's DC equation off by 1.84 V)."""
    if TRANSIENT_OP in out:
        raise SpiceCheckError("ngspice failed: the operating point came from the transient-op "
                              "fallback (gmin and source stepping failed); not a DC solution "
                              "of the deck in general\n" + "\n".join(out.splitlines()[-15:]))


def _failure(out, code):
    """'ngspice failed: <reason>' (never an empty reason: ngspice's diagnosis line, else its
    first error line, else its last line, else the exit code), then ngspice's last 15 lines."""
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    why = (next((ln for ln in lines if "trouble with" in ln), None)
           or next((ln for ln in lines if re.match(r"(?i)error\b", ln)), None)
           or (lines[-1] if lines else f"exit code {code}, no output"))
    return f"ngspice failed: {why}\n" + "\n".join(out.splitlines()[-15:])


# Retries when ngspice does not converge from its own start (module docstring): level 0 the
# plain deck, 1 with `.nodeset` at the float solution (a starting guess only), 2 also with
# LOOSE in place of abstol=1e-15, 3 also with GMIN_RETRY in place of gmin=1e-20 (a 1e-12 S
# conductance across each junction: about 1 pA at 1 V against µA device currents; added for the
# skew corners, where fc_unity's fs corner otherwise stops with "Timestep too
# small").
GMIN_RETRY = "gmin=1e-12"
POLISH = "abstol=1e-13"        # the polish run's current tolerance (below)
POLISH_TEXT = "abstol 1e-13 A"
RETRY_NAMES = ("", ".nodeset", f".nodeset and {LOOSE_TEXT}",
               f".nodeset, {LOOSE_TEXT} and gmin 1e-12 S",
               f"polished: {POLISH_TEXT}, gmin 1e-20 S, .nodeset at the gmin 1e-12 S operating "
               "point")
RETRY_ALL = (0, 1, 2, 3)
# Polish after the gmin level (gain decks): the operating point ngspice found at gmin 1e-12 S is
# the starting guess (`.nodeset`) of a run with the circuit's own gmin 1e-20 S and abstol 1e-13 A
# (POLISH; a stopping rule of Newton's iteration, 0.1 pA against µA device currents, not a change
# of the circuit). If that run converges, the gain is compared at TOL_GAIN like any other point:
# gmin 1e-12 S was only a way to reach the operating point, not part of the result. Measured on
# FcUnityGain's fs corner `fs T=lo vdd=hi vcm=hi iref=lo` (2026-12-11): at abstol 1e-14 A Newton
# still stops with "Timestep too small" from that start; at 1e-13 A it converges and the gain
# is within 2.5e-8 of the float gain (4.6e-6 at gmin 1e-12 S).
POLISH_LEVEL = 4


def _polish(d, net, xs):
    """Deck `d` at POLISH_LEVEL: POLISH in place of abstol=1e-15 (gmin stays 1e-20 S),
    `.nodeset` at xs (ngspice's operating point at the gmin level)."""
    d = d.replace(f".options {OPTIONS}", f".options {OPTIONS.replace('abstol=1e-15', POLISH)}", 1)
    guess = " ".join(f"v({nd})={float(v)!r}" for nd, v in zip(net.nodes, xs))
    return d.replace(".control", f".nodeset {guess}\n.control", 1)


def op_volts(out, net):
    """Node voltages (V, in `net.nodes` order) printed by an `op` / `print all` run, or None if
    one is missing."""
    vals = {m.group(1).lower(): float(m.group(2))
            for m in re.finditer(r"^\s*v\(([^)]+)\)\s*=\s*(\S+)", out, re.M)}
    vals.update({m.group(1).lower(): float(m.group(2))
                 for m in re.finditer(r"^\s*([A-Za-z_][\w.]*)\s*=\s*([-+0-9.eE]+)\s*$", out,
                                      re.M) if "#" not in m.group(1)})
    xs = [vals.get(nd.lower()) for nd in net.nodes]
    return None if any(v is None for v in xs) else xs


def with_polish(run, polish, x, net):
    """(result, level) of `with_retries(run)` for `run(level) -> (value, ngspice output)` (an AC
    deck after `op`/`print all`, `run_at_op`); a result at the gmin level is replaced by
    `polish(xs)` (POLISH_LEVEL, `.nodeset` at the gmin level's operating point xs) when that
    converges. Without x (no float solution) only level 0."""
    (val, out), lv = with_retries(run, RETRY_ALL if x is not None else (0,))
    if lv == GMIN_LEVEL:
        xs = op_volts(out, net)
        if xs is not None:
            try:
                return polish(xs)[0], POLISH_LEVEL
            except SpiceCheckError:
                pass
    return val, lv


def _retry(d, level, net, x, skip=()):
    """Deck `d` at retry `level` (see RETRY_NAMES); x: float node voltages for .nodeset."""
    if level >= 2:
        o = OPTIONS.replace('abstol=1e-15', LOOSE)
        if level >= 3:
            o = o.replace("gmin=1e-20", GMIN_RETRY)
        d = d.replace(f".options {OPTIONS}", f".options {o}", 1)
    if level >= 1:
        guess = " ".join(f"v({nd})={float(v)!r}" for nd, v in zip(net.nodes, x)
                         if nd not in skip)
        d = d.replace(".control", f".nodeset {guess}\n.control", 1)
    return d


def with_retries(run, levels=RETRY_ALL):
    """(result, level) of the first level at which run(level) does not raise SpiceCheckError;
    the last level's error if none."""
    for lv in levels:
        try:
            return run(lv), lv
        except SpiceCheckError as e:
            err = e
    raise err


TOL_GAIN = 1e-6       # relative, ngspice gain against the float gain
# relative, ONLY for a point whose ngspice run converged at the gmin retry level (gmin 1e-12 S
# changes the circuit: it moved FcUnityGain's gain at its hardest fs corner by 4.6e-6); such
# points are listed by name in the log; the proven bound is still checked there
TOL_GAIN_GMIN = 1e-5
GMIN_LEVEL = 3


def gain_problems(label, gs, gf, lv, desc, mn, sg):
    """Violations of one ngspice gain `gs` (retry level `lv`) against the float gain `gf` and
    the proven bound `mn` (signed ngspice gain `sg`): relative difference above TOL_GAIN, or
    above TOL_GAIN_GMIN when (and only when) the run converged at the gmin level; sg < mn."""
    out = []
    tol = TOL_GAIN_GMIN if lv == GMIN_LEVEL else TOL_GAIN
    rel = abs(gs / gf - 1) if gf else abs(gs)
    if rel > tol:
        out.append(f"{label}: gain ngspice {gs:.9g}, float {gf:.9g} (relative difference "
                   f"{rel:.2e} > {tol:.0e}" + (", compared at gmin 1e-12 S" if lv == GMIN_LEVEL
                                               else "") + ")")
    if sg < mn:
        out.append(f"{label}: {desc} = {sg:.6g} (ngspice) below the proven {mn:g}")
    return out


# Tian's probe (Tian et al. 2001, eq. 30; silk/circuit/loop_gain.py, method tian/v1): the
# break device's gate token moves to node PROBE_E; a 0 V source PROBE_V from PROBE_E (+) to the
# original gate node (−) and a 0 A source PROBE_I from ground into PROBE_E. Both are zero at DC,
# so the operating point is the unchanged closed loop (no break element, nothing to hold).
PROBE_E, PROBE_V, PROBE_I = "tianprobe__e", "Vtianprobe__", "Itianprobe__"
TOL_EXC = 1e-6        # V: |v(e) − v(f) − 1| (voltage run) and |v(e) − v(f)| (current run)


def probe_text(sp_text, dev, edit=None):
    """The deck with Tian's probe in MOS `dev`'s gate wire; (text, original gate node).
    `edit(tok, gate)`, if given, returns the device's line(s) from its tokens (gate already
    PROBE_E)."""
    out, gate = [], None
    for ln in sp_text.splitlines():
        tok = ln.split(";")[0].split()
        if tok and tok[0] == dev:
            gate = tok[2]
            tok[2] = PROBE_E
            ln = edit(tok, gate) if edit else " ".join(tok)
        if ln.strip().lower() == ".end":
            if gate is None:
                raise SpiceCheckError(f"break device {dev} not found in the deck")
            out += [f"{PROBE_V} {PROBE_E} {gate} DC 0 AC 1", f"{PROBE_I} 0 {PROBE_E} DC 0 AC 0"]
        out.append(ln)
    return "\n".join(out) + "\n", gate


def probe_control(gate, sweep):
    """Control commands: the `.ac` sweep with voltage injection (plot ac1), then current
    injection (plot ac2), Tian's T and the two excitation residuals, printed as one table with
    columns index, frequency, real(tr), imag(tr), mag(xv), mag(xi) (`probe_rows`)."""
    br = f"{PROBE_V.lower()}#branch"
    ve, vf = f"v({PROBE_E})", f"v({gate})"
    return (f"{sweep}\nalter @{PROBE_V.lower()}[acmag] = 0\nalter @{PROBE_I.lower()}[acmag] = 1\n"
            f"{sweep}\n"
            f"let ta = -ac2.{br}\nlet tb = -ac1.{br}\nlet tc = ac2.{ve}\nlet td = ac1.{ve}\n"
            "let tn = 2*(ta*td - tb*tc) - ta + td\nlet tr = tn/(1 - tn)\n"
            f"let xv = ac1.{ve} - ac1.{vf} - 1\nlet xi = ac2.{ve} - ac2.{vf}\n"
            "set width=400\nprint real(tr) imag(tr) mag(xv) mag(xi)")


def probe_rows(out):
    """[(frequency Hz, T complex)] of `probe_control`'s table; raises SpiceCheckError when an
    excitation residual exceeds TOL_EXC (the decks did not inject what Tian's formula assumes).
    A one-point sweep is printed by ngspice as `name = value` lines: its frequency reads None."""
    rows = []
    if not re.search(r"^\s*0\s", out, re.M) and re.search(r"^\s*real\(tr\)\s*=", out, re.M):
        xv, xi = _num(out, "mag(xv)"), _num(out, "mag(xi)")
        if xv > TOL_EXC or xi > TOL_EXC:
            raise SpiceCheckError(f"Tian probe: excitation residual {max(xv, xi):.2e} V "
                                  f"(> {TOL_EXC:.0e})")
        return [(None, complex(_num(out, "real(tr)"), _num(out, "imag(tr)")))]
    for ln in out.splitlines():
        tok = ln.split()
        if len(tok) == 6 and tok[0].isdigit():
            try:
                f, re_, im, xv, xi = (float(t.rstrip(",")) for t in tok[1:])
            except ValueError:
                continue
            if xv > TOL_EXC or xi > TOL_EXC:
                raise SpiceCheckError(f"Tian probe: excitation residual {max(xv, xi):.2e} V at "
                                      f"{f:.6g} Hz (> {TOL_EXC:.0e})")
            rows.append((f, complex(re_, im)))
    return rows


def _control(deck_text, cmds):
    old = "op\nset numdgt=15\nprint all\n"
    if old not in deck_text:
        raise SpiceCheckError("unexpected deck control block")
    return deck_text.replace(old, "set numdgt=15\n" + cmds + "\n")


def _num(out, name):
    m = re.search(r"^\s*" + re.escape(name) + r"\s*=\s*(\S+)", out, re.M | re.I)
    if not m:
        raise SpiceCheckError(f"ngspice printed no {name}")
    return float(m.group(1).rstrip(","))


def _run_raw(text, exe, timeout=60):
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "deck.cir")
        with open(f, "w") as fh:
            fh.write(text)
        r = subprocess.run([exe, "-b", f], capture_output=True, text=True, timeout=timeout,
                           cwd=d)
    out = r.stdout + r.stderr
    if r.returncode != 0 or re.search(r"(?i)\berror\b", out):
        raise SpiceCheckError(_failure(out, r.returncode))
    _no_transient_op(out)
    return out


TOL_OP = 1e-4        # V: an AC deck's operating point must be the float solution's (run_at_op)


def run_at_op(text, exe, net, x):
    """Run an AC deck (`_run_raw`) after an `op` whose node voltages must lie within TOL_OP of
    the float solution x: a loop-break or gate-break deck can converge to another DC state (the
    fs skew corner of the Miller and folded-cascode decks did, giving T ≈ 0), which is a
    convergence failure for the retry ladder, not a gain to compare."""
    marker = "set numdgt=15\n"
    if marker not in text:
        raise SpiceCheckError("unexpected deck control block")
    out = _run_raw(text.replace(marker, marker + "op\nprint all\n", 1), exe)
    if x is None:
        return out
    vals = {m.group(1).lower(): float(m.group(2))
            for m in re.finditer(r"^\s*v\(([^)]+)\)\s*=\s*(\S+)", out, re.M)}
    vals.update({m.group(1).lower(): float(m.group(2))
                 for m in re.finditer(r"^\s*([A-Za-z_][\w.]*)\s*=\s*([-+0-9.eE]+)\s*$", out,
                                      re.M) if "#" not in m.group(1)})
    for nd, v in zip(net.nodes, x):
        got = vals.get(nd.lower())
        if got is None or abs(got - float(v)) > TOL_OP:
            raise SpiceCheckError(f"ngspice failed: operating point of the AC deck at node {nd} "
                                  f"is {got} V, the float solution {float(v):.6f} V (another "
                                  "DC state)")
    return out


def spice_gain(net, rg, sp_text, p, g, exe, x=None):
    """(ngspice's value of the (unsigned) gain of spec g at parameter point p, retry level).
    With x (float node voltages) a deck that does not converge is retried (RETRY_NAMES; `.tf`
    skips the `.nodeset` level, which crashes ngspice-47 with `.tf`)."""
    if g.kind == "loop":
        text, gate = probe_text(sp_text, g.dev)
        d0 = _control(deck(text, rg, p), probe_control(gate, "ac lin 1 1 1"))

        def run_deck(d):
            out = run_at_op(d, exe, net, x)
            rows = probe_rows(out)
            if len(rows) != 1:
                raise SpiceCheckError(f"Tian probe: {len(rows)} AC rows at 1 Hz")
            return rows[0][1].real, out
        return with_polish(lambda lv: run_deck(_retry(d0, lv, net, x)),
                           lambda xs: run_deck(_polish(d0, net, xs)), x, net)
    d0 = _control(deck(sp_text, rg, p), f"tf v({g.out}) {g.src}\nprint all")
    loose = lambda d: d.replace(f".options {OPTIONS}",
                                f".options {OPTIONS.replace('abstol=1e-15', LOOSE)}", 1)
    run = lambda lv: _num(_run_raw(loose(d0) if lv else d0, exe), "transfer_function")
    tf, lv = with_retries(run, (0, 2) if x is not None else (0,))
    return (tf * 1e-6 if net.element(g.src).kind == "I" else tf), lv


def check_gain(net, rg, sp_text, lean_text, exe, log=print):
    """(violations, worst relative ngspice/float gain difference, ngspice minimum signed gain)
    for a gain module; ([], 0, None) for a DC module."""
    from . import numgain
    g = numgain.spec_of_module(net, rg, lean_text)
    if g is None:
        if numgain.declares_gain(lean_text):
            return ["the module declares `theorem gain` but has no gainSpec"], math.inf, None
        return [], 0.0, None
    model = numeric.Model(net, rg)
    mn = g.min[0] / g.min[1]
    bad, worst, smin, retried = [], 0.0, math.inf, []
    at_gmin, worst_gmin, polished = [], 0.0, []
    pts = [(label, p, None) for label, p in points(rg)]
    if rg.vars:
        # the offset/sizing variables' gain-lowering corner at every process point (float
        # sensitivities, offcheck.gain_corners)
        from . import offcheck
        wlo, whi = numeric.window_bounds(lean_emit.read_claim(lean_text), net.nodes)
        solve = offcheck._solver(net, rg, model, wlo, whi)
        pts += offcheck.gain_corners(net, rg, model, g, solve, offcheck.process_points(rg))
    ncorner = len(pts) - len(list(points(rg)))
    for label, p, x0 in pts:
        x = numeric.solve(net, rg, p, x0=x0, model=model)
        if x is None:
            bad.append(f"{label}: no float solution")
            continue
        try:
            gs, lv = spice_gain(net, rg, sp_text, p, g, exe, x=x)
        except SpiceCheckError as e:
            bad.append(f"{label}: gain: {str(e).splitlines()[0]} (after every retry)")
            continue
        if lv:
            retried.append(f"{label} ({RETRY_NAMES[lv]})")
        gf = numgain.safe_gain(model, x, p, g)
        if not (math.isfinite(gs) and math.isfinite(gf)):
            bad.append(f"{label}: non-finite gain (ngspice {gs}, float {gf})")
            worst = math.inf
            continue
        rel = abs(gs / gf - 1) if gf else abs(gs)
        if lv == GMIN_LEVEL:
            at_gmin.append(f"{label} ({rel:.1e})")
            worst_gmin = max(worst_gmin, rel)
        else:
            worst = max(worst, rel)
            if lv == POLISH_LEVEL:
                polished.append(f"{label} ({rel:.1e})")
        sg = numgain.signed(g, gs)
        smin = min(smin, sg)
        bad += gain_problems(label, gs, gf, lv, numgain.describe(g), mn, sg)
    log(f"gain {numgain.describe(g)}: {len(pts)} points ({ncorner} variable corners); ngspice "
        f"minimum {smin:.4f} over the points, theorem "
        f">= {mn:g}; largest |ngspice/float - 1| {worst:.1e} (threshold {TOL_GAIN:.0e}) at the "
        f"points that converged without the gmin level")
    log(f"gain: polished (reached at gmin 1e-12 S, then converged at gmin 1e-20 S from that "
        f"operating point; compared at {TOL_GAIN:.0e}): {len(polished)} points"
        + (": " + "; ".join(polished) if polished else ""))
    log(f"gain: compared at gmin 1e-12 S, tolerance {TOL_GAIN_GMIN:.0e}; {len(at_gmin)} points"
        + (f": {'; '.join(at_gmin)}; largest |ngspice/float - 1| {worst_gmin:.1e}"
           if at_gmin else ""))
    log(f"gain: {len(retried)} points needed a retry" + (": " + "; ".join(retried) if retried
                                                         else ""))
    return bad, worst, smin


def check(net, rg, sp_text, lean_text, exe, tol=TOL_V, log=print):
    """Run every point; returns (violations list, worst |ngspice − float| V, rows)."""
    claim = lean_emit.read_claim(lean_text)
    lower = {}
    for nd in net.nodes:
        if nd.lower() in lower:
            raise SpiceCheckError(f"nodes {lower[nd.lower()]} and {nd} differ only in case "
                                  "(ngspice folds case)")
        lower[nd.lower()] = nd
    model = numeric.Model(net, rg)
    bad, worst, rows, retried = [], 0.0, [], []
    per_node = {nd: 0.0 for nd in net.nodes}
    npts = outside = nodeset = 0
    wlo, whi = numeric.window_bounds(claim, net.nodes)
    for label, p in points(rg):
        npts += 1
        # the float solution in the proven windows (a dc theorem does not exclude other states:
        # a self-biased circuit has dead ones, and the nominal branch may be one of them)
        x, other = numeric.solve_in_window(net, rg, p, wlo, whi, model=model)
        outside += other is not None
        d0 = deck(sp_text, rg, p)
        try:
            vs, lv = with_retries(lambda lv: run_ngspice(_retry(d0, lv, net, x), exe),
                                  RETRY_ALL if x is not None else (0,))
        except SpiceCheckError as e:
            bad.append(f"{label}: {str(e).splitlines()[0]}"
                       + (" (after every retry)" if x is not None else ""))
            worst = math.inf
            continue
        if lv:
            retried.append(f"{label} ({RETRY_NAMES[lv]})")
            nodeset += lv >= 1
        if x is None:
            bad.append(f"{label}: no float solution")
            continue
        for i, nd in enumerate(net.nodes):
            if nd.lower() not in vs:
                bad.append(f"{label}: ngspice printed no voltage for node {nd}")
                continue
            v = vs[nd.lower()]
            lo, hi = (float(q) for q in claim.windows[nd])
            if not lo <= v <= hi:
                bad.append(f"{label}: {nd} = {v:.6f} V outside the proven window [{lo}, {hi}]")
            dv = abs(v - x[i])
            per_node[nd] = max(per_node[nd], dv)
            worst = max(worst, dv)
            if dv > tol:
                bad.append(f"{label}: {nd} ngspice {v:.9f} V, float model {x[i]:.9f} V "
                           f"(difference {dv:.3e} V > {tol:.0e} V)")
        rows.append((label, max(abs(vs[nd.lower()] - x[i]) for i, nd in enumerate(net.nodes)
                                if nd.lower() in vs)))
    log(f"{npts} points, {len(rows)} compared; largest |ngspice - float model| per node (V):")
    log("  " + ", ".join(f"{nd} {per_node[nd]:.1e}" for nd in net.nodes))
    log(f"window containment: ngspice without a .nodeset at {npts - nodeset} points (an "
        f"independent check), with a .nodeset at the in-window float solution at {nodeset} "
        "(retries; containment there is not independent)")
    if outside:
        log(f"METRIC the plain float solve found a DC solution outside the proven windows at "
            f"{outside} points (the dc theorem does not exclude other states)")
    log(f"DC: {len(retried)} points needed a retry" + (": " + "; ".join(retried) if retried
                                                       else ""))
    return bad, worst, rows


FORCE = "Vforce__"


def _with_ac(sp_text, src):
    """The deck with ' AC 1' on source card `src` (before any ';' comment)."""
    out, hit = [], False
    for ln in sp_text.splitlines():
        body, sep, com = ln.partition(";")
        if body.split()[:1] == [src]:
            ln, hit = body.rstrip() + " AC 1" + (" " + sep + com if sep else ""), True
        out.append(ln)
    if not hit:
        raise SpiceCheckError(f"source {src} not found in the deck")
    return "\n".join(out) + "\n"


def _pinned(sp_text, node, vo, ac_on):
    """The deck with `node` held at vo by FORCE; AC 1 on `ac_on` (the free source or FORCE)."""
    t = sp_text if ac_on == FORCE else _with_ac(sp_text, ac_on)
    card = f"{FORCE} {node} 0 {float(vo)!r}" + (" AC 1" if ac_on == FORCE else "")
    lines = t.splitlines()
    for i, ln in enumerate(lines):
        if ln.strip().lower() == ".end":
            return "\n".join(lines[:i] + [card] + lines[i:]) + "\n"
    raise SpiceCheckError("no .end line")


def forced_point(net, rg, sp_text, s, vo, q, exe, x=None):
    """ngspice at one forced point: (node voltages {lower: V}, DC pin current A,
    [∂i/∂u, ∂i/∂Vo], shunt used). q: the parameters with u in the free source's slot; x: the
    float node voltages, used only as a `.nodeset` starting guess on a retry."""
    tries = [(False, False), (False, True), (True, True)] if x is not None else [(False, False)]
    for shunt, ns in tries:
        try:
            res = []
            for ac_on in (s.free, FORCE):
                d = deck(_pinned(sp_text, s.node, vo, ac_on), rg, q)
                if shunt:
                    d = d.replace(f".options {OPTIONS}",
                                  f".options {OPTIONS.replace('abstol=1e-15', LOOSE)}", 1)
                if ns:
                    guess = " ".join(f"v({nd})={float(v)!r}" for nd, v in zip(net.nodes, x)
                                     if nd != s.node)
                    d = d.replace(".control", f".nodeset {guess}\n.control", 1)
                d = _control(d, "op\nprint all\nac lin 1 1 1\nprint i(vforce__)")
                out = _run_raw(d, exe)
                head, _, tail = out.partition("i(vforce__) =")
                if not tail:
                    raise SpiceCheckError("ngspice printed no i(vforce__)")
                vals = {m.group(1).lower(): float(m.group(2)) for m in re.finditer(
                    r"^\s*([A-Za-z_][\w.#]*)\s*=\s*([-+0-9.eE]+)\s*$", head, re.M)}
                res.append((vals, float(tail.split(",")[0])))
            (vals, a), (_, b) = res
            return vals, vals[f"{FORCE.lower()}#branch"], [a, b], shunt
        except SpiceCheckError as e:
            err = e
    raise err


def check_forced(net, rg, sp_text, lean_text, exe, log=print):
    """(violations, rows) for a forced module (module docstring, "Forced gain")."""
    from . import forced_num, numgain
    claim = lean_emit.read_claim(lean_text)
    sv = lean_emit.read_solve(lean_text)
    why = lean_emit.solve_mismatch(net, rg, lean_text)
    if sv is None or why:
        return [f"forced: {why or 'the module has no solveSpec'}"], []
    g = numgain.spec_of_module(net, rg, lean_text)
    if g is None:
        return ["forced: the module has no gainSpec"], []
    s = rg.solve
    fm = forced_num.ForcedModel(net, rg)
    pn, yn = forced_num.nominal_solution(fm)
    jref = rg.param_names.index(s.ref)
    unit = 1e-6 if net.element(s.free).kind == "I" else 1.0     # ngspice A, ours µA
    mn, ymax = g.min[0] / g.min[1], float(sv["offset_max"])
    bad, rows, shunted = [], [], []
    wv = wk = wg = 0.0
    smin, offs = math.inf, []
    for label, pb in points(forced_num.box_ranges(rg)):
        label = label.replace(f" {s.free}=", " Vo=")    # the free slot carries Vo here
        vo = float(pb[fm.jk])
        y = fm.solve(pb)
        if y is None:
            y = numeric.continuation(fm, pb, pn, yn, steps=40)
        if y is None:
            bad.append(f"{label} Vo={vo}: no float solution of the forced problem")
            continue
        x, q = fm.split(y, pb)
        u = float(y[fm.io])
        off = u - float(q[jref])
        offs.append(off)
        if not abs(off) <= ymax:
            bad.append(f"{label} Vo={vo}: float offset {off:.6g} beyond the proven {ymax:g}")
        try:
            vals, i0, (a, b), shunt = forced_point(net, rg, sp_text, s, vo, q, exe, x)
        except SpiceCheckError as e:
            bad.append(f"{label} Vo={vo}: ngspice did not solve the pinned deck: "
                       f"{str(e).splitlines()[0]}")
            continue
        if shunt:
            shunted.append(f"{label} Vo={vo}")
        for i, nd in enumerate(net.nodes):
            v = vals.get(nd.lower())
            if v is None:
                bad.append(f"{label}: ngspice printed no voltage for node {nd}")
                continue
            lo, hi = (float(z) for z in claim.windows[nd])
            if not lo <= v <= hi:
                bad.append(f"{label} Vo={vo}: {nd} = {v:.6f} V outside the proven window "
                           f"[{lo}, {hi}]")
            dv = abs(v - x[i])
            wv = max(wv, dv)
            if dv > TOL_V:
                bad.append(f"{label} Vo={vo}: {nd} ngspice {v:.9f} V, float {x[i]:.9f} V "
                           f"(difference {dv:.3e} V > {TOL_V:.0e} V)")
        kv = abs(i0 / b) if b else math.inf
        wk = max(wk, kv)
        if not kv <= TOL_V:
            bad.append(f"{label} Vo={vo}: pin current {i0:.3e} A stands for {kv:.3e} V > "
                       f"{TOL_V:.0e} V (KCL at {s.node})")
        gs = -a / b * unit if b else math.nan
        gf = numgain.safe_gain(fm.base, x, q, g)
        if not (math.isfinite(gs) and math.isfinite(gf)):
            bad.append(f"{label} Vo={vo}: non-finite gain (ngspice {gs}, float {gf})")
            continue
        rel = abs(gs / gf - 1) if gf else abs(gs)
        wg = max(wg, rel)
        if rel > TOL_GAIN:
            bad.append(f"{label} Vo={vo}: gain ngspice {gs:.9g}, float {gf:.9g} (relative "
                       f"difference {rel:.2e} > {TOL_GAIN:.0e})")
        sg = numgain.signed(g, gs)
        smin = min(smin, sg)
        if sg < mn:
            bad.append(f"{label} Vo={vo}: {numgain.describe(g)} = {sg:.6g} (ngspice) below the "
                       f"proven {mn:g}")
        rows.append((label, vo, dv))
    log(f"forced: {len(rows)} points solved by ngspice with {s.node} pinned at the swing ends; "
        f"largest |ngspice - float| {wv:.1e} V, largest KCL error at the pin {wk:.1e} V "
        f"(threshold {TOL_V:.0e} V); gain {numgain.describe(g)} ngspice minimum {smin:.4f} "
        f"(theorem >= {mn:g}), largest |ngspice/float - 1| {wg:.1e} (threshold "
        f"{TOL_GAIN:.0e}); float offset in [{1e3 * min(offs, default=0):.4f}, "
        f"{1e3 * max(offs, default=0):.4f}] mV (theorem |offset| <= {1e3 * ymax:g} mV)")
    log(f"forced: {len(shunted)} points needed the retry with {LOOSE}"
        + (": " + "; ".join(shunted) if shunted else ""))
    return bad, rows


def main(net, rg, args):
    from . import devmodels
    print(devmodels.about(rg))
    if getattr(rg, "device_model", "") == "fit":
        # spec §18.7: the simulator model the fit file was made from (fitspice.py)
        from . import fitspice
        return fitspice.main(net, rg, args)
    if not devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT)).HAS_NGSPICE:
        # ngspice's MOS1 is the reference law; no ngspice model matches this device model
        print(f"spicecheck: no ngspice cross-check for device model {rg.device_model} (no "
              "matching ngspice model); the sampling cross-check covers it")
        return 0
    exe = ngspice_path()
    if exe is None:
        print("spicecheck: ngspice not found (set NGSPICE to the executable or put ngspice on "
              "PATH)")
        return 2
    if not args.lean:
        print("spicecheck: --lean FILE (the generated theorem) is required")
        return 2
    with open(net.path, encoding="utf-8") as fh:
        sp_text = fh.read()
    with open(args.lean, encoding="utf-8") as fh:
        lean_text = fh.read()
    try:
        why = lean_emit.input_mismatch(lean_text, net.path, rg.path)
    except OSError as e:
        why = str(e)
    if why:
        print(f"spicecheck: {why}")
        return 1
    try:
        if rg.solve is not None or lean_emit.read_solve(lean_text) is not None:
            if rg.solve is None:
                print("spicecheck: the module has a solveSpec but the ranges file has no [solve]")
                return 1
            bad, rows = check_forced(net, rg, sp_text, lean_text, exe)
            for b in bad:
                print(f"VIOLATION {b}")
            print(f"spicecheck {net.path}: {len(rows)} forced points with {exe}; all ngspice "
                  f"node voltages inside the proven windows: "
                  f"{'no' if any('window' in b for b in bad) else 'yes'}; {len(bad)} violations")
            return 1 if bad else 0
        bad, worst, rows = check(net, rg, sp_text, lean_text, exe)
        gbad, _, _ = check_gain(net, rg, sp_text, lean_text, exe)
        bad += gbad
        from . import ugfcheck
        bad += ugfcheck.spice_against_lean(net, rg, sp_text, lean_text, exe)
        bad += ugfcheck.spice_pm_against_lean(net, rg, sp_text, lean_text, exe)
        bad += ugfcheck.spice_xover_against_lean(net, rg, sp_text, lean_text, exe)
        from . import offcheck
        bad += offcheck.spice_against_lean(net, rg, sp_text, lean_text, exe)
    except (SpiceCheckError, lean_emit.LeanReadError, subprocess.TimeoutExpired) as e:
        print(f"spicecheck: {e}")
        return 1
    for b in bad:
        print(f"VIOLATION {b}")
    print(f"spicecheck {net.path}: {len(list(points(rg)))} points ({len(rows)} compared) with "
          f"{exe}; largest difference "
          f"{worst:.2e} V (threshold {TOL_V:.0e} V); all ngspice node voltages inside the "
          f"proven windows: {'no' if any('window' in b for b in bad) else 'yes'}; "
          f"{len(bad)} violations")
    return 1 if bad else 0
