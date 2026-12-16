"""Sizing boxes (front end; nothing here is proven): the largest box of sizings found by
growth such that EVERY sizing in the box meets the DC specs over the whole PVT box. The result is
a generated ranges file; `prove` on it states the theorem over PVT ranges ∪ sizing box.

Sizing axes (a sizing TOML, `[[axis]]` tables):

    kind = "width"     name = a fresh [params] variable s; devices = [MOS, ...] share it as their
                       gain factor (`dbeta = "s"`, Lean `betaOff`): W = W0·(1 + s) at fixed L,
                       with W0 the deck width; region, centre and resolution in units of s,
                       inside [−1/2, 1/2] (the checker's `betaOffOk`). Valid for DC (and DC gain
                       once that check takes betaOff); capacitances stay at the nominal W.
    kind = "source"    name = a ranged source of the base file (e.g. iref); the axis is its
                       NOMINAL value v; the ranges carry [v_lo·(1 − tol), v_hi·(1 + tol)], i.e.
                       every nominal in the box with its PVT tolerance ±tol.

Algorithm (`grow`): the oracle is the cover check (search, then every leaf of the found tree
through the Lean checker executable, `prove.cover_for_claim`) on the candidate box, after a float pre-screen (every corner of the candidate's
moved face × all other parameters at their corners: any point with no solution, or violating a
margin, an overdrive or the offset window, rejects the candidate and names the binding spec).
1. the centre box (zero width on every axis) must pass;
2. symmetric phase: bisect a common fraction t ∈ [0, 1] of the way from the centre to the
   region's faces (all faces move together);
3. per-face phase, in rounds: for each face, bisect its position between the current face and the
   region limit (resolution: the axis' `resolution`), keeping the other faces fixed.
The result is maximal (no face can move outward by one resolution step with the others fixed), not
the maximum-volume box. Every probe is recorded in a state file (JSON); a rerun with the same
state file reuses them, so a killed run resumes.
"""
import argparse
import itertools
import json
import math
import os
import pathlib
import re
import sys
import time
import tomllib
from fractions import Fraction

import numpy as np

from . import check, netlist as _netlist, numeric, ranges as _ranges, search
from .fixed import D


class SizingError(Exception):
    pass


def _q(x) -> Fraction:
    return Fraction(str(x))


def dec(q: Fraction) -> str:
    """Exact decimal text of q (its denominator must divide a power of 10)."""
    q = Fraction(q)
    k = 0
    while (q * 10 ** k).denominator != 1:
        k += 1
        if k > 30:
            raise SizingError(f"{q} has no finite decimal")
    n = int(q * 10 ** k)
    s = str(abs(n)).rjust(k + 1, "0")
    out = s if k == 0 else s[:-k] + "." + s[-k:]
    return ("-" if n < 0 else "") + out


def load_axes(path):
    data = tomllib.loads(pathlib.Path(path).read_text("utf-8"))
    axes = []
    for a in data.get("axis", []):
        kind = a.get("kind")
        ax = dict(kind=kind, name=a["name"], region=tuple(_q(x) for x in a["region"]),
                  centre=_q(a["centre"]), res=_q(a["resolution"]), label=a.get("label", a["name"]))
        if kind == "width":
            ax["devices"] = list(a["devices"])
            if not (Fraction(-1, 2) <= ax["region"][0] <= ax["centre"] <= ax["region"][1]
                    <= Fraction(1, 2)):
                raise SizingError(f"{ax['name']}: width region must lie in [-1/2, 1/2] and "
                                  "contain the centre")
        elif kind == "source":
            ax["tol"] = _q(a["tol"])
            ax["unit"] = a.get("unit", "")
        else:
            raise SizingError(f"axis {a.get('name')}: kind must be width or source")
        axes.append(ax)
    if not axes:
        raise SizingError("no [[axis]]")
    return axes


def _set_source(text, name, lo, hi):
    """Replace `value = [...]` in the [sources.<name>] table."""
    pat = re.compile(r"(^\[sources\." + re.escape(name) + r"\][^\n]*\n(?:(?!\[)[^\n]*\n)*?)"
                     r"(value\s*=\s*\[[^\]]*\])", re.M)
    m = pat.search(text)
    if not m:
        raise SizingError(f"[sources.{name}] value line not found in the base file")
    return text[:m.start(2)] + f"value = [{dec(lo)}, {dec(hi)}]" + text[m.end(2):]


def render(base_text, axes, box, deck_name, base_name) -> str:
    """The ranges text of a sizing box {axis name: (lo, hi)}."""
    text = base_text
    for ax in axes:
        if ax["kind"] == "source":
            lo, hi = box[ax["name"]]
            text = _set_source(text, ax["name"], lo * (1 - ax["tol"]), hi * (1 + ax["tol"]))
    rec = []
    for ax in axes:
        lo, hi = box[ax["name"]]
        if ax["kind"] == "width":
            rec.append(f"#   {ax['name']}: width variable of {', '.join(ax['devices'])} in "
                       f"[{dec(lo)}, {dec(hi)}] (W = W0·(1 + {ax['name']}))")
        else:
            rec.append(f"#   {ax['name']}: nominal in [{dec(lo)}, {dec(hi)}] with ±"
                       f"{dec(ax['tol'] * 100)} % tolerance (ranged as [{dec(lo * (1 - ax['tol']))}"
                       f", {dec(hi * (1 + ax['tol']))}])")
    widths = [ax["name"] for ax in axes if ax["kind"] == "width"]
    out = [f"# Generated by `python -m gen.net.sizing` from {base_name} and {deck_name}. Do not "
           "edit; regenerate.",
           "# Sizing box: width variables are gain factors W = W0·(1 + s) at fixed L (DC only; "
           "capacitances at nominal W);",
           "# source axes are nominal values with their PVT tolerance.", "",
           text.rstrip("\n"), "",
           "# The sizing box:"] + rec + [
           "[sizing]                    # [params] variables used as widths (gain-factor slot)",
           "params = [" + ", ".join(f'"{w}"' for w in widths) + "]", "",
           "[params]                    # width variables of the sizing box"]
    for ax in axes:
        if ax["kind"] == "width":
            lo, hi = box[ax["name"]]
            out.append(f"{ax['name']} = [{dec(lo)}, {dec(hi)}]")
    for ax in axes:
        if ax["kind"] == "width":
            for d in ax["devices"]:
                out += ["", f"[devices.{d}]", f'dbeta = "{ax["name"]}"']
    return "\n".join(out) + "\n"


# ------------------------------------------------------------------ the oracle

def prescreen(net, rg, limit=4096, slack=None):
    """Float check over the corners of the candidate's whole parameter box (random corners past
    `limit`).
    Returns '' or the violated specs, each with its worst value (relative excess first)."""
    model = numeric.Model(net, rg)
    lo = np.array([float(Fraction(*rg.param_range(nm)[0])) for nm in rg.param_names])
    hi = np.array([float(Fraction(*rg.param_range(nm)[1])) for nm in rg.param_names])
    m = len(lo)
    bits = [j for j in range(m) if hi[j] > lo[j]]
    rng = np.random.default_rng(5)
    if 2 ** len(bits) <= limit:
        pts = []
        for b in itertools.product([0, 1], repeat=len(bits)):
            p = lo.copy()
            for bb, j in zip(b, bits):
                p[j] = hi[j] if bb else lo[j]
            pts.append(p)
    else:
        pts = [np.where(rng.random(m) < 0.5, lo, hi) for _ in range(limit)]
    margin = float(Fraction(*rg.margin))
    dmin = float(Fraction(*rg.d_min))
    off = getattr(rg, "offset", None)
    worst = {}                                   # spec -> (relative excess, text)

    def note(key, rel, text):
        if rel > worst.get(key, (0.0, ""))[0]:
            worst[key] = (rel, text)

    def keep(key, rel):                          # smallest relative slack per spec (floats)
        if slack is not None and (key not in slack or rel < slack[key]):
            slack[key] = rel
    x0 = None
    for p in pts:
        x = numeric.solve(net, rg, p, x0=x0, model=model)
        if x is None or np.any(np.isnan(x)):
            return "no DC solution found at a corner (float)"
        x0 = x
        _, _, regions, biases = model.eval(x, p)
        for nm, (vgs, vds, vsb, d) in biases.items():
            if nm in rg.triode_by_design:
                continue
            od, hr = model.dm.float_spec(d, vds)
            for val, lim, what in ((od, dmin, "overdrive"), (hr, margin, "headroom")):
                keep(f"{nm} {what}", (val - lim) / lim)
                if val < lim:
                    note(f"{nm} {what}", (lim - val) / lim,
                         f"{nm} {what} {val * 1e3:.1f} mV < {lim * 1e3:.0f} mV")
        if rg.gain is not None:
            from . import numgain
            gv = numgain.signed(rg.gain, numgain.safe_gain(model, x, p, rg.gain))
            gmin = float(Fraction(*rg.gain.min))
            if math.isfinite(gv):
                keep("gain", (gv - gmin) / gmin)
            if not gv >= gmin:
                if not math.isfinite(gv):
                    return "gain not finite at a corner (float)"
                note("gain", (gmin - gv) / gmin, f"gain {gv:.2f} < {gmin:g}")
        if off is not None:
            v = model.volt(x, p, off.a) - model.volt(x, p, off.b)
            y = float(Fraction(*off.max))
            keep("offset", (y - abs(v)) / y)
            if abs(v) > y:
                note("offset", (abs(v) - y) / y, f"offset V({off.a}) - V({off.b}) = "
                     f"{v * 1e3:.2f} mV")
    return "; ".join(t for _r, t in sorted(worst.values(), reverse=True))


def oracle(net_path, base_text, axes, box, probe_cap, names, jobs=1, max_leaves=None):
    """(ok, reason, leaves, seconds) of a candidate box: it passes when the search closes within
    `probe_cap` CPU seconds (one job; wall seconds with several), the exact cover check accepts the tree, and (if given) the cover has
    at most `max_leaves` leaves (a module the Lean build can take)."""
    t0 = time.time()
    text = render(base_text, axes, box, *names)
    try:
        rg = _ranges.parse(text, "<sizing>")
        net = _netlist.load(net_path, models=rg.models)
        _netlist.validate_ranges(net, rg)
    except (_ranges.RangesError, _netlist.NetlistError) as e:
        return False, f"ranges: {e}", 0, time.time() - t0
    why = check.beta_off_ok(rg)
    if why:
        return False, why, 0, time.time() - t0
    slack = {}
    why = prescreen(net, rg, slack=slack)
    if why:
        return False, "float: " + why, 0, time.time() - t0
    tight = sorted(slack.items(), key=lambda kv: kv[1])[:2]
    slack_txt = "; float min slack " + ", ".join(f"{k} {v * 100:+.1f} %" for k, v in tight)
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        # the cap is CPU seconds of this process (load-independent) with one job
        tree, st, _ = search.build(net, rg, jobs=jobs, log=lambda *a: None, time_cap=probe_cap,
                                   ckpt_dir=os.path.join(d, "c.json.parts"),
                                   clock=time.process_time if jobs == 1 else time.time)
        if st.open_boxes:
            cats = {k: getattr(st, k) for k in ("split_region", "split_contraction",
                                               "split_selfmap", "split_spec", "split_nosolve",
                                               "split_offset", "split_gain")}
            top = max(cats, key=cats.get)
            return (False, f"cover did not close in {probe_cap:.0f} CPU s (most splits: "
                    f"{top[6:]} {cats[top]}){slack_txt}", st.leaves, time.time() - t0)
        from . import prove as _prove          # the Lean cover under the Lean gate
        cr = _prove.cover_for_claim(net, rg, tree, base=d)
    if not cr.ok:
        return False, f"exact check: {cr.failures[0][1]}", cr.leaves, time.time() - t0
    if max_leaves is not None and cr.leaves > max_leaves:
        top = max((("offset", st.split_offset), ("region", st.split_region),
                   ("contraction", st.split_contraction), ("gain", st.split_gain)),
                  key=lambda x: x[1])[0]
        return (False, f"cover has {cr.leaves} leaves > {max_leaves} (most splits: {top})"
                f"{slack_txt}", cr.leaves, time.time() - t0)
    return True, "", cr.leaves, time.time() - t0


# ------------------------------------------------------------------ growth

def _key(box):
    return json.dumps({k: [str(v[0]), str(v[1])] for k, v in sorted(box.items())})


def grow(net_path, base_path, axes, state_path, probe_cap=300.0, log=print, max_rounds=2,
         max_leaves=None):
    base_text = pathlib.Path(base_path).read_text("utf-8")
    names = (pathlib.Path(net_path).name, pathlib.Path(base_path).name)
    settings = {"probe_cap": probe_cap, "cap_clock": "cpu", "max_leaves": max_leaves,
                "base": base_text, "axes": [{k: str(v) for k, v in ax.items()} for ax in axes]}
    state = {"settings": settings, "probes": {}}
    if state_path and os.path.exists(state_path):
        state = json.loads(pathlib.Path(state_path).read_text("utf-8"))
        if state.get("settings") != settings:
            raise SizingError(f"{state_path} was made with other inputs or oracle settings")
        log(f"resume: {len(state['probes'])} probes from {state_path}")

    def probe(box, what):
        k = _key(box)
        if k in state["probes"]:
            r = state["probes"][k]
        else:
            ok, why, leaves, secs = oracle(net_path, base_text, axes, box, probe_cap, names,
                                           max_leaves=max_leaves)
            r = dict(ok=ok, why=why, leaves=leaves, secs=round(secs, 1), what=what)
            state["probes"][k] = r
            if state_path:
                tmp = state_path + ".tmp"
                pathlib.Path(tmp).write_text(json.dumps(state, indent=1), "utf-8")
                os.replace(tmp, state_path)
        log(f"  {what}: {'ok' if r['ok'] else 'FAIL'} {r['leaves']} leaves {r['secs']} s "
            f"{r['why']}", flush=True)
        return r

    def snap(ax, v, toward):
        """v rounded to the axis' resolution grid (relative to the centre), toward `toward`."""
        steps = (v - ax["centre"]) / ax["res"]
        n = math.floor(steps) if toward < v else math.ceil(steps)
        return ax["centre"] + n * ax["res"]

    box = {ax["name"]: (ax["centre"], ax["centre"]) for ax in axes}
    r = probe(box, "centre")
    if not r["ok"]:
        raise SizingError(f"the centre fails: {r['why']}")
    binding = {}
    # symmetric phase: fraction t of the way to the region faces, bisected on a 1/64 grid
    def at(t):
        return {ax["name"]: (snap(ax, ax["centre"] - t * (ax["centre"] - ax["region"][0]),
                                  ax["centre"]),
                             snap(ax, ax["centre"] + t * (ax["region"][1] - ax["centre"]),
                                  ax["centre"])) for ax in axes}
    lo_t, hi_t = Fraction(0), Fraction(1)
    if probe(at(hi_t), "symmetric t=1")["ok"]:
        lo_t = hi_t
    while hi_t - lo_t > Fraction(1, 64):
        mid = (lo_t + hi_t) / 2
        if probe(at(mid), f"symmetric t={float(mid):.4f}")["ok"]:
            lo_t = mid
        else:
            hi_t = mid
    box = at(lo_t)
    log(f"symmetric phase: t = {float(lo_t):.4f}", flush=True)
    # per-face phase
    for rnd in range(max_rounds):
        moved = False
        for ax in axes:
            for side in (0, 1):
                nm = ax["name"]
                cur = box[nm][side]
                lim = ax["region"][side]
                if cur == lim:
                    binding[(nm, side)] = "region limit"
                    continue
                good, bad = cur, lim
                last_fail = None
                trial = dict(box)
                trial[nm] = (lim, box[nm][1]) if side == 0 else (box[nm][0], lim)
                r = probe(trial, f"{nm} {'lo' if side == 0 else 'hi'} -> {dec(lim)}")
                if r["ok"]:
                    good = lim
                else:
                    last_fail = r["why"]
                    while abs(bad - good) > ax["res"]:
                        mid = snap(ax, (good + bad) / 2, good)
                        if mid == good:
                            mid = good + (ax["res"] if bad > good else -ax["res"])
                        if mid == bad:
                            break
                        trial = dict(box)
                        trial[nm] = (mid, box[nm][1]) if side == 0 else (box[nm][0], mid)
                        r = probe(trial, f"{nm} {'lo' if side == 0 else 'hi'} -> {dec(mid)}")
                        if r["ok"]:
                            good = mid
                        else:
                            bad, last_fail = mid, r["why"]
                if good != cur:
                    moved = True
                box[nm] = (good, box[nm][1]) if side == 0 else (box[nm][0], good)
                binding[(nm, side)] = ("region limit" if good == lim else
                                       f"next step {dec(bad)} fails: {last_fail}")
        if not moved:
            break
    final = probe(box, "final")
    if not final["ok"]:
        raise SizingError(f"the final box fails: {final['why']}")
    return box, binding, final, render(base_text, axes, box, *names), state


def designer_lines(net, axes, box):
    """The box in designer units (µm, source units) and % of nominal."""
    out = []
    for ax in axes:
        lo, hi = box[ax["name"]]
        if ax["kind"] == "width":
            for d in ax["devices"]:
                e = net.element(d)
                w0 = Fraction(*e.wl) * Fraction(*e.l)
                out.append(f"W({d}) ∈ [{float(w0 * (1 + lo)):.3f}, {float(w0 * (1 + hi)):.3f}] µm "
                           f"(nominal {float(w0):g} µm: {float(lo) * 100:+.1f} % .. "
                           f"{float(hi) * 100:+.1f} %; L = {float(Fraction(*e.l)):g} µm fixed)")
        else:
            c = ax["centre"]
            out.append(f"{ax['label']} nominal ∈ [{float(lo):g}, {float(hi):g}] {ax['unit']} "
                       f"({float((lo - c) / c) * 100:+.1f} % .. {float((hi - c) / c) * 100:+.1f} % "
                       f"of {float(c):g}), each with ±{float(ax['tol']) * 100:g} % PVT tolerance")
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m gen.net.sizing")
    ap.add_argument("netlist")
    ap.add_argument("base")
    ap.add_argument("axes")
    ap.add_argument("-o", "--out", required=True, help="the generated ranges file")
    ap.add_argument("--state", required=True, help="probe record (JSON); reused on rerun")
    ap.add_argument("--probe-cap", type=float, default=300.0)
    ap.add_argument("--max-leaves", type=int, default=None)
    ap.add_argument("--rounds", type=int, default=2, help="per-face rounds (default 2)")
    a = ap.parse_args(argv)
    from . import outguard
    why = outguard.problem("sizing", [("the generated ranges file (-o)", a.out),
                                      ("the probe record (--state)", a.state),
                                      ("the probe record's temporary file", a.state + ".tmp")],
                           [("the netlist", a.netlist), ("the base ranges file", a.base),
                            ("the axes file", a.axes)] + outguard.ranges_inputs(a.base))
    if why:
        print(why)
        return 2
    t0 = time.time()
    try:
        axes = load_axes(a.axes)
        box, binding, final, text, state = grow(a.netlist, a.base, axes, a.state, a.probe_cap,
                                                   max_leaves=a.max_leaves,
                                                   max_rounds=a.rounds)
    except (SizingError, _ranges.RangesError, _netlist.NetlistError) as e:
        print(f"sizing: {e}")
        return 1
    pathlib.Path(a.out).write_text(text, "utf-8")
    rg = _ranges.parse(text, a.out)
    net = _netlist.load(a.netlist, models=rg.models)
    print(f"sizing: box found, {final['leaves']} leaves (final cover {final['secs']} s), "
          f"{len(state['probes'])} probes, {time.time() - t0:.0f} s this run")
    for ln in designer_lines(net, axes, box):
        print("  " + ln)
    for (nm, side), why in sorted(binding.items()):
        print(f"  face {nm} {'lo' if side == 0 else 'hi'}: {why}")
    print(f"sizing: wrote {a.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
