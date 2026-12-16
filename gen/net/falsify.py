"""Falsifier: when a proof attempt fails, look for a counterexample on the float model.

A failed search alone does not say whether the spec is false or merely not proven yet. This
module samples the parameter box (every corner, as `numeric.sample_points`, plus random points),
evaluates every spec item at each point on the float model, then runs a local coordinate descent
from the tightest points. It reports one of:

  VIOLATED at p = {…}: <item> = <value> vs <bound> (float model; ngspice at that point: <value>)
  NOT PROVEN (no violation found in N samples and M descent steps; tightest item <item> = <value>
      vs <bound> at p = {…})

The verdict is a float-model measurement, never a proof in either direction: VIOLATED means
the float model breaks the spec at that point (ngspice confirms or not where it can be run);
NOT PROVEN means no counterexample was found. `EXIT_VIOLATED` (3) is the exit code of a
VIOLATED verdict for `cli prove`, `cli states` and `cli dead`; NOT PROVEN keeps exit code 1.

Spec items (the theorem's, docs/net-checker-spec.md):
- DC (`MeetsSpec`): every MOS not triode-by-design has vds - vdsat >= margin and vgs - vt >=
  d_min at the operating point; a point where the float solver finds no solution is reported
  as a note, not a violation (the solver may have failed);
- [spec.gain]: the gain (signed as stated) >= min;
- [spec.ugf]: the unity-gain frequency of the loop gain >= f (and |T| >= 1 below it);
- [spec.pm]: the phase margin at the first crossing >= arctan t;
- [solve] (forced): |u - u_ref| <= offset_max over PVT x the swing, plus the gain and the DC
  items at the forced point.
States (`cli states`): a float solution in the search box outside every window, or a window
holding no or two solutions, at some parameter point. Dead (`cli dead`) is not a user claim:
when the all-off conditions (every MOS off in both orientations, resistor ends equal, current
sources 0) are infeasible as a linear program in the node voltages at the sampled points, the
report is `NO ALL-OFF DC POINT at N sampled parameter points …` with exit code `EXIT_NO_DEAD`
(5), evidence (not a proof) that the circuit has no dead state.
"""
import math
from dataclasses import dataclass
from fractions import Fraction

import numpy as np

from . import devmodels, numeric
from .ranges import to_float

EXIT_VIOLATED = 3        # a claim the user made is false on the float model
EXIT_NO_DEAD = 5         # `cli dead`: no all-off DC point at the sampled points (evidence of no
                         # dead state, which is what a start-up circuit is for: not a violation)


@dataclass
class Item:
    name: str
    value: float
    bound: float
    unit: str                       # "V", "", "Hz", "deg"
    upper: bool = False             # True: value <= bound required (offset)

    @property
    def slack(self) -> float:
        """Relative slack: < 0 is a violation."""
        d = (self.bound - self.value) if self.upper else (self.value - self.bound)
        scale = {"V": 0.1, "deg": 10.0}.get(self.unit, max(abs(self.bound), 1e-12))
        return d / scale

    def text(self) -> str:
        u = f" {self.unit}" if self.unit else ""
        rel = "<=" if self.upper else ">="
        return f"{self.name} = {_g(self.value)}{u} vs {rel} {_g(self.bound)}{u}"


def _g(x):
    return f"{x:.6g}" if math.isfinite(x) else str(x)


def point_text(names, p) -> str:
    return "{" + ", ".join(f"{n}={_g(float(v))}" for n, v in zip(names, p)) + "}"


class Ctx:
    """The float model and spec items of a ranges file (forced or not)."""

    def __init__(self, net, rg):
        self.net, self.rg = net, rg
        self.forced = rg.solve is not None
        if self.forced:
            from . import forced_num
            self.fm = forced_num.ForcedModel(net, rg)
            self.prg = forced_num.box_ranges(rg)
            self.model = self.fm.base
        else:
            self.model = numeric.Model(net, rg)
            self.prg = rg
        self.names = list(self.prg.param_names)
        self.lo = np.array([to_float(self.prg.param_range(n)[0]) for n in self.names])
        self.hi = np.array([to_float(self.prg.param_range(n)[1]) for n in self.names])
        if self.forced:                 # the free source's slot carries the forced output value
            self.names[self.fm.jk] = f"V({rg.solve.node}) forced"
        self.margin, self.dmin = to_float(rg.margin), to_float(rg.d_min)
        self.tbd = set(rg.triode_by_design)
        self._x = None

    def solve(self, p):
        """(x, q): node voltages and original parameters at box point p, or (None, None)."""
        if self.forced:
            y = self.fm.solve(p)
            if y is None or not np.all(np.isfinite(y)):
                return None, None
            x, q = self.fm.split(y, p)
            self._y = y
            return x, q
        x = numeric.solve(self.net, self.rg, p, x0=self._x, model=self.model)
        if x is not None:
            self._x = x
        return x, p

    def items(self, p):
        """(list of Item, note or None) at box point p."""
        x, q = self.solve(p)
        if x is None:
            return [], "no float solution found"
        out = []
        _, _, _, biases = self.model.eval(x, q)
        for nm, (vgs, vds, vsb, d) in biases.items():
            if nm in self.tbd:
                continue
            over, head = self.model.dm.float_spec(d, vds)          # the model's vdsat
            out.append(Item(f"{nm} vds - vdsat", head, self.margin, "V"))
            out.append(Item(f"{nm} vgs - vt", over, self.dmin, "V"))
        rg = self.rg
        if rg.gain is not None:
            from . import numgain
            g = rg.gain
            v = numgain.signed(g, numgain.safe_gain(self.model, x, q, g))
            out.append(Item(numgain.describe(g), v if math.isfinite(v) else -math.inf,
                            g.min[0] / g.min[1], ""))
        if self.forced:
            off = self._y[self.fm.io] - p[self.fm.jref]
            out.append(Item(f"|offset {rg.solve.free} - {rg.solve.ref}|", abs(off),
                            to_float(rg.solve.offset_max), "V", upper=True))
        if getattr(rg, "ugf", None) is not None or getattr(rg, "pm", None) is not None:
            out += self._freq_items(x, q)
        return out, None

    def _freq_items(self, x, q):
        from . import numfreq
        rg, out = self.rg, []
        dev = (rg.ugf or rg.pm).dev
        Jp, b, ig = numfreq.loop_system(self.model, x, q, dev)
        C = numfreq.cap_float_at(self.net, rg, self.model, x, q)
        f_hint = float(Fraction(*rg.ugf.f)) if rg.ugf else 1e6
        fc = numfreq.ugf_hz(Jp, b, ig, C, f_hint)
        if rg.ugf is not None:
            f = float(Fraction(*rg.ugf.f))
            m = float(np.min(np.abs(numfreq.loop_gain_at(Jp, b, ig, C, numfreq.grid(f)))))
            out.append(Item(f"unity-gain frequency (loop at {dev})",
                            fc if math.isfinite(fc) else math.inf, f, "Hz"))
            out.append(Item(f"min |T| on [0, 2π·{_g(f)}] rad/s", m, 1.0, ""))
        if rg.pm is not None:
            t = to_float(rg.pm.t)
            if math.isfinite(fc) and fc > 0:
                T = numfreq.loop_gain_at(Jp, b, ig, C, np.array([2 * math.pi * fc]))
                pm = math.degrees(abs(float(np.angle(-T[0]))))
            else:
                pm = math.inf if not math.isfinite(fc) else 180.0
            out.append(Item(f"phase margin at the first crossing (loop at {dev})", pm,
                            math.degrees(math.atan(t)), "deg"))
        return out


@dataclass
class Verdict:
    violated: bool
    item: Item
    p: np.ndarray
    names: list
    samples: int
    steps: int
    notes: list
    spice: str = ""
    source: str = "float model"     # what the violated value was measured on

    def lines(self):
        pt = point_text(self.names, self.p)
        if self.violated:
            sp = f"; ngspice at that point: {self.spice}" if self.spice else ""
            out = [f"VIOLATED at p = {pt}: {self.item.text()} ({self.source}{sp})"]
        elif self.item is None:
            out = [f"NOT PROVEN (no violation found in {self.samples} samples and {self.steps} "
                   "descent steps; no spec item could be evaluated)"]
        else:
            out = [f"NOT PROVEN (no violation found in {self.samples} samples and {self.steps} "
                   f"descent steps; tightest item {self.item.text()} at p = {pt})"]
        return out + self.notes


def _worst(items):
    return min(items, key=lambda it: it.slack) if items else None


def falsify(net, rg, n=400, seed=7, starts=3, evals=120, spice=True, log=None):
    """Search for a violated spec item; returns a Verdict. No ngspice figure is attached for a
    device model without a matching ngspice model (`HAS_NGSPICE`)."""
    spice = spice and devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT)).HAS_NGSPICE
    ctx = Ctx(net, rg)
    P = numeric.sample_points(ctx.prg, n, seed)
    best = {}                                   # item name -> (slack, Item, p)
    unsolved = []
    for p in P:
        its, note = ctx.items(p)
        if note:
            unsolved.append(p)
        for it in its:
            if it.name not in best or it.slack < best[it.name][0]:
                best[it.name] = (it.slack, it, p.copy())
    steps = 0
    order = sorted(best.values(), key=lambda t: t[0])
    for slack, it, p0 in order[:starts]:
        if slack < 0:
            break
        p, cur = p0.copy(), slack
        step = 0.25 * (ctx.hi - ctx.lo)
        while steps < evals * starts and np.max(step) > 1e-4 * np.max(ctx.hi - ctx.lo):
            moved = False
            for j in range(len(p)):
                if step[j] == 0:
                    continue
                for s in (+1, -1):
                    q = p.copy()
                    q[j] = min(max(q[j] + s * step[j], ctx.lo[j]), ctx.hi[j])
                    if q[j] == p[j]:
                        continue
                    its, _ = ctx.items(q)
                    steps += 1
                    v = [i for i in its if i.name == it.name]
                    for i2 in its:
                        if i2.name not in best or i2.slack < best[i2.name][0]:
                            best[i2.name] = (i2.slack, i2, q.copy())
                    if v and v[0].slack < cur:
                        p, cur, moved = q, v[0].slack, True
                        break
            if cur < 0:
                break
            if not moved:
                step = step / 2
    order = sorted(best.values(), key=lambda t: t[0])
    if getattr(rg, "device_model", "") == "fit":
        # spec §18.7: the simulator model the fit file was made from, on the deck itself
        # (fitspice.py); raises FitSpiceError when it cannot be run (prove fails closed)
        from . import fitspice
        sk = []
        for q, its in fitspice.check(net, rg, log=log or print):
            pv = ctx.lo.copy()
            for s_, v_ in q.items():
                pv[ctx.names.index(s_)] = v_
            for nm_, val, bd, up in its:
                it_ = Item(nm_, val, bd, "", upper=up)
                sk.append((it_.slack, it_, pv))
        s0 = min(sk, key=lambda t: t[0])
        if s0[0] < 0:
            return Verdict(True, s0[1], s0[2], ctx.names, len(P), steps, [],
                           source="Sky130 ngspice, the fit file's model")
    notes = []
    if unsolved:
        notes.append(f"note: the float solver found no solution at {len(unsolved)} of {len(P)} "
                     f"sample points (e.g. p = {point_text(ctx.names, unsolved[0])}); not "
                     "counted as a violation")
    if not order:
        return Verdict(False, None, P[0], ctx.names, len(P), steps, notes)
    slack, it, p = order[0]
    v = Verdict(slack < 0, it, p, ctx.names, len(P), steps, notes)
    if v.violated and spice:
        v.spice = spice_value(net, rg, ctx, it, p)
    return v


def spice_value(net, rg, ctx, it, p) -> str:
    """The item's value from ngspice's operating point at p (DC items and the gain); a short
    reason when ngspice cannot be run or the item is not a DC quantity."""
    from . import spicecheck
    if ctx.forced:
        return "not run for a forced spec"
    exe = spicecheck.ngspice_path()
    if exe is None:
        return "not run (ngspice not found)"
    try:
        sp_text = open(net.path, encoding="utf-8").read()
        vals = spicecheck.run_ngspice(spicecheck.deck(sp_text, rg, p), exe)
        x = np.array([vals[nd.lower()] for nd in net.nodes])
    except Exception as e:                                       # noqa: BLE001
        return f"not run ({str(e).splitlines()[0][:80]})"
    nm = it.name.split(" ")[0]
    _, _, _, biases = ctx.model.eval(x, p)
    if it.name.endswith("vds - vdsat") and nm in biases:
        vgs, vds, vsb, d = biases[nm]
        return f"{_g(ctx.model.dm.float_spec(d, vds)[1])} V"
    if it.name.endswith("vgs - vt") and nm in biases:
        vgs, vds, vsb, d = biases[nm]
        return f"{_g(ctx.model.dm.float_spec(d, vds)[0])} V"
    if rg.gain is not None and it.name.startswith(("loop gain", "gain", "-(")):
        try:
            from . import numgain
            g, _retry = spicecheck.spice_gain(net, rg, sp_text, p, rg.gain, exe, x=x)
            return f"{_g(numgain.signed(rg.gain, g))}"
        except Exception as e:                                   # noqa: BLE001
            return f"gain not run ({str(e).splitlines()[0][:80]})"
    return "not compared (not a DC quantity)"


# ------------------------------------------------------------------ states (spec §14)

def falsify_states(net, rg, B, W, n=300, seed=7, time_cap=None):
    """(violated, lines): a parameter point where a float solution in the box lies in no window,
    or a window holds no or two solutions (states_num.solutions, multistart). With `time_cap`
    (seconds), stops after the point in progress when the cap is reached and says how many points
    it checked."""
    import time
    from . import states_num
    from .fixed import D
    t0 = time.time()
    model = numeric.Model(net, rg)
    P = numeric.sample_points(rg, n, seed)
    Wf = [[(a / D, b / D) for a, b in w] for w in W]
    inw = lambda x, w: all(a - 1e-9 <= xi <= b + 1e-9 for xi, (a, b) in zip(x, w))
    names = list(rg.param_names)
    done = 0
    for p in P:
        if time_cap is not None and time.time() - t0 > time_cap:
            return False, [f"NOT PROVEN (no violation found in {done} of {len(P)} parameter "
                           f"points; falsifier stopped at its time cap, {time_cap:.0f} s)"]
        done += 1
        sols = states_num.solutions(model, p, B, W)
        for x in sols:
            if not any(inw(x, w) for w in Wf):
                return True, [f"VIOLATED at p = {point_text(names, p)}: a DC solution "
                              f"{point_text(net.nodes, x)} in the search box lies in no window "
                              "(float model, Newton multistart)"]
        for k, w in enumerate(Wf):
            c = sum(inw(x, w) for x in sols)
            if c > 1:
                return True, [f"VIOLATED at p = {point_text(names, p)}: window {k} holds {c} "
                              "DC solutions (float model, Newton multistart)"]
            if c == 0:
                return True, [f"VIOLATED at p = {point_text(names, p)}: no DC solution found in "
                              f"window {k} (float model, Newton multistart; the solver may have "
                              "missed it)"]
    return False, [f"NOT PROVEN (no violation found in {len(P)} parameter points: every float "
                   "solution found lies in a window, one per window)"]


# ------------------------------------------------------------------ dead (spec §15)

def falsify_dead(net, rg, n=200, seed=7):
    """(none_found, lines): at each sample parameter point, is there any node-voltage vector
    with every MOS off (Level1T: σ(vg − vx) ≤ vt(σ(vx − vb)) for x = s, d; linear in the
    nodes), resistor ends equal and current sources 0? none_found when the linear program is
    infeasible at every sampled point: no dead state there (evidence, not a proof)."""
    from scipy.optimize import linprog
    from . import netlist as _netlist
    model = numeric.Model(net, rg)
    names = list(rg.param_names)
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    nn = len(net.nodes)
    P = numeric.sample_points(rg, n, seed)
    feasible_at, infeasible, first_why = None, 0, None
    for p in P:
        A_ub, b_ub, A_eq, b_eq, why = [], [], [], [], None

        def lin(nd):
            """(coefficient row, constant) of a terminal voltage."""
            row = np.zeros(nn)
            if nd == _netlist.GROUND:
                return row, 0.0
            if nd in idx:
                row[idx[nd]] = 1.0
                return row, 0.0
            return row, model.volt(np.zeros(nn), p, nd)

        T = p[model.jT]
        for dv in model.devs:
            d_, g_, s_, b_ = dv["term"]
            sg = dv["sg"]
            vt0 = model.vt0(dv, p) - dv["kappa"] * (T - model.T0)
            eta = p[dv["jeta"]]
            (rg_, cg), (rb, cb) = lin(g_), lin(b_)
            for x_ in (s_, d_):
                rx, cx = lin(x_)
                # sg*(g - x) <= vt0 + eta*sg*(x - b)  ->  sg*g - sg*x - eta*sg*x + eta*sg*b <= vt0
                row = sg * rg_ - sg * (1 + eta) * rx + eta * sg * rb
                const = sg * cg - sg * (1 + eta) * cx + eta * sg * cb
                A_ub.append(row)
                b_ub.append(vt0 - const)
        for e in net.elements:
            if e.kind == "R":
                (ra, ca), (rb2, cb2) = lin(e.terminals[0]), lin(e.terminals[1])
                A_eq.append(ra - rb2)
                b_eq.append(cb2 - ca)
            elif e.kind == "I":
                v = p[names.index(e.name)] if e.name in names else e.value[0] / e.value[1]
                if v != 0:
                    why = f"current source {e.name} = {_g(v)} µA is not 0"
        if why is None:
            # a row with no unknowns is a plain inequality / equation
            bad = [k for k, r in enumerate(A_ub) if not r.any() and b_ub[k] < -1e-12]
            bad_eq = [k for k, r in enumerate(A_eq) if not r.any() and abs(b_eq[k]) > 1e-12]
            if bad or bad_eq:
                why = "a device or resistor with only fixed terminals cannot be off"
            else:
                res = linprog(np.zeros(nn), A_ub=np.array(A_ub) if A_ub else None,
                              b_ub=np.array(b_ub) if b_ub else None,
                              A_eq=np.array(A_eq) if A_eq else None,
                              b_eq=np.array(b_eq) if b_eq else None,
                              bounds=[(None, None)] * nn, method="highs")
                if res.status == 2:
                    why = "the all-off conditions are infeasible (linear program)"
                elif res.status == 0 and feasible_at is None:
                    feasible_at = (p, res.x)
        if why is not None:
            infeasible += 1
            first_why = first_why or (p, why)
    if infeasible == len(P):
        return True, [f"NO ALL-OFF DC POINT at {len(P)} sampled parameter points (LP infeasible; "
                      f"float model; e.g. at p = {point_text(names, first_why[0])}: "
                      f"{first_why[1]}) — this is evidence, not a proof, that the circuit has no "
                      "dead state"]
    extra = ""
    if feasible_at is not None:
        extra = (f"; an all-off point exists at p = {point_text(names, feasible_at[0])}, e.g. "
                 f"{point_text(net.nodes, feasible_at[1])}, but no candidate of constants and "
                 "ranged sources was found")
    part = (f" ({infeasible} of {len(P)} sampled points have none: e.g. p = "
            f"{point_text(names, first_why[0])}, {first_why[1]})" if infeasible else "")
    return False, [f"NOT PROVEN (the all-off conditions are feasible at {len(P) - infeasible} of "
                   f"{len(P)} sampled parameter points{part}{extra})"]
