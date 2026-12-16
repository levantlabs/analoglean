"""`prove --tighten`: the tightest bound of one spec item that closes within a time budget.

The bound in a ranges file is what the theorem states, not what the circuit can do. `--tighten`
raises one bound (the loop or transfer gain `[spec.gain] min`, the unity-gain frequency
`[spec.ugf] min_hz`, or the phase margin `[spec.pm] min_deg`) towards the float model's sampled
worst case:

1. The falsifier's sampling (every corner plus random points, then coordinate descent on the
   item) gives the sampled worst case Y of the item. It is a float measurement, never proven.
2. Bisection between the file's bound L and Y. Each probe writes a copy of the ranges file
   with only that bound changed (to `--write-ranges`, default `<ranges stem>.tight.toml` beside
   the ranges file) and runs an ordinary `prove` on it: the untrusted search with the remaining
   budget as its time cap, then the Lean checker executable's check of the cover. A probe is accepted
   only when that `prove` wrote its module.
3. The module of the highest accepted probe is the output, unchanged: its header names the
   tightened ranges file and its SHA-256, so `prove --check` regenerates it byte for byte like
   any hand-set bound. The ranges file left at `--write-ranges` is the accepted one.

Nothing here is trusted: the theorem is whatever the emitted module states, at the bound written
in the ranges file it names. `Y` and the ratio are printed as float measurements.
"""

from __future__ import annotations

import contextlib
import io
import math
import os
import pathlib
import re
import shutil
import sys
import tempfile
import time
from dataclasses import dataclass
from fractions import Fraction

import numpy as np

from . import numeric, ranges

# item key -> (TOML table, key, falsifier item name prefix or None for the gain, unit)
TARGETS = {
    "gain": ("spec.gain", "min", None, ""),
    "ugf": ("spec.ugf", "min_hz", "unity-gain frequency", "Hz"),
    "pm": ("spec.pm", "min_deg", "phase margin at the first crossing", "deg"),
}
DEFAULT_BUDGET = 120.0
SIG_DIGITS = 3            # written bounds are rounded down to 3 significant digits ...
PM_STEP = Fraction(1, 10)  # ... and a phase margin to 0.1 degree


class TightenError(Exception):
    pass


class _NoBase(Exception):
    pass


def target_of(rg, want=None) -> str:
    """The item to tighten: `want` if given, else the phase margin, the UGF, the gain, the first
    the ranges file has. A forced ([solve]) gain module tightens its `[spec.gain] min` too."""
    have = [k for k, ok in (("pm", rg.pm is not None), ("ugf", rg.ugf is not None),
                            ("gain", rg.gain is not None)) if ok]
    if want is not None:
        if want not in have:
            raise TightenError(f"--tighten-item {want}: the ranges file has no "
                               f"[{TARGETS[want][0]}]")
        return want
    if getattr(rg, "xover", None) is not None:
        raise TightenError("--tighten: a [spec.xover] module is not supported (its degrees "
                           "bound comes from [spec.xover], not [spec.pm])")
    if not have:
        raise TightenError("--tighten needs [spec.gain], [spec.ugf] or [spec.pm] in the ranges "
                           "file (a DC-only module has no bound to raise; window margin later)")
    return have[0]


def file_bound(rg, tgt) -> Fraction:
    if tgt == "gain":
        return Fraction(*rg.gain.min)
    if tgt == "ugf":
        return Fraction(*rg.ugf.f)
    return Fraction(*rg.pm.min_deg)


def _item(ctx, p, tgt):
    from . import numgain
    its, _ = ctx.items(p)
    if tgt == "gain":
        name = numgain.describe(ctx.rg.gain)
        v = [i for i in its if i.name == name]
    else:
        v = [i for i in its if i.name.startswith(TARGETS[tgt][2])]
    return v[0].value if v else None


@dataclass
class Worst:
    value: float
    p: np.ndarray
    names: list
    samples: int
    steps: int
    unsolved: int


def sampled_worst(net, rg, tgt, n=400, seed=7, starts=3, evals=120) -> Worst:
    """The falsifier's sampling and descent, on the one item: its smallest float value found."""
    from . import falsify
    ctx = falsify.Ctx(net, rg)
    P = numeric.sample_points(ctx.prg, n, seed)
    vals, unsolved = [], 0
    for p in P:
        v = _item(ctx, p, tgt)
        if v is None or not math.isfinite(v):
            unsolved += v is None
            vals.append(math.inf if v is None else v)
        else:
            vals.append(v)
    order = sorted(range(len(P)), key=lambda i: vals[i])
    best_v, best_p, steps = vals[order[0]], P[order[0]].copy(), 0
    for i in order[:starts]:
        p, cur = P[i].copy(), vals[i]
        if not math.isfinite(cur):
            continue
        step = 0.25 * (ctx.hi - ctx.lo)
        k = 0
        while k < evals and np.max(step) > 1e-4 * np.max(ctx.hi - ctx.lo):
            moved = False
            for j in range(len(p)):
                if step[j] == 0:
                    continue
                for s in (+1, -1):
                    q = p.copy()
                    q[j] = min(max(q[j] + s * step[j], ctx.lo[j]), ctx.hi[j])
                    if q[j] == p[j]:
                        continue
                    v = _item(ctx, q, tgt)
                    k += 1
                    if v is not None and v < cur:
                        p, cur, moved = q, v, True
                        break
                if moved:
                    break
            if not moved:
                step = step / 2
        steps += k
        if cur < best_v:
            best_v, best_p = cur, p
    return Worst(best_v, best_p, list(ctx.names), len(P), steps, unsolved)


def round_down(q: Fraction, tgt) -> Fraction:
    """q rounded down to the written precision (never up: the written bound is what is proven)."""
    if q <= 0:
        return q
    if tgt == "pm":
        return Fraction(math.floor(q / PM_STEP)) * PM_STEP
    e = math.floor(math.log10(q)) - (SIG_DIGITS - 1)
    u = Fraction(10) ** e
    return Fraction(math.floor(q / u)) * u


def toml_number(q: Fraction) -> str:
    """An exact TOML literal for a rational with a terminating decimal expansion."""
    if q.denominator == 1:
        return str(q.numerator)
    s, d = q, 0
    while (s * 10 ** d).denominator != 1:
        d += 1
        if d > 30:
            raise TightenError(f"bound {q} has no short decimal form")
    n = q.numerator * 10 ** d // q.denominator
    sign = "-" if n < 0 else ""
    digits = str(abs(n)).rjust(d + 1, "0")
    return f"{sign}{digits[:-d]}.{digits[-d:]}"


def rewrite(text: str, table: str, key: str, value: str, note: str) -> str:
    """`text` with `key`'s value in `[table]` replaced by `value` and its comment by `note`;
    every other byte unchanged. Refuses unless exactly one such line exists."""
    lines = text.splitlines(keepends=True)
    hdr = re.compile(r"^\s*\[\s*([A-Za-z0-9_.\"-]+)\s*\]")
    kv = re.compile(rf"^([ \t]*{re.escape(key)}[ \t]*=[ \t]*)([^#\n]*?)([ \t]*)(#[^\n]*)?(\r?\n?)$")
    cur, hits = None, []
    for i, ln in enumerate(lines):
        m = hdr.match(ln)
        if m:
            cur = m.group(1)
            continue
        if cur == table and kv.match(ln):
            hits.append(i)
    if len(hits) != 1:
        raise TightenError(f"[{table}] {key}: expected one line to rewrite, found {len(hits)} "
                           "(write the bound as `key = value` on its own line)")
    m = kv.match(lines[hits[0]])
    pad = m.group(3) or "  "
    lines[hits[0]] = f"{m.group(1)}{value}{pad}# {note}{m.group(5)}"
    return "".join(lines)


@dataclass
class Probe:
    bound: Fraction
    ok: bool
    leaves: int | None
    seconds: float
    why: str


class _Tee(io.TextIOBase):
    def __init__(self, *s):
        self.s = s

    def write(self, x):
        for s in self.s:
            s.write(x)
        return len(x)

    def flush(self):
        for s in self.s:
            s.flush()


def probe(a, P, text, out_name, work, cap, verbose) -> tuple[Probe, str | None]:
    """One `prove` at the ranges text `text` (written to P). (Probe, module path or None)."""
    from . import prove
    pathlib.Path(P).write_text(text, encoding="utf-8")
    os.makedirs(work, exist_ok=True)
    mod = os.path.join(work, out_name)
    argv = [a.netlist, str(P), "-o", mod, "--no-falsify", "--time-cap", f"{max(cap, 1.0):.1f}",
            "--jobs", str(a.jobs), "--work", os.path.join(work, "search"),
            "--second-reader", a.second_reader, "--rule", a.rule,
            "--aux" if a.aux else "--no-aux", "--quad" if a.quad else "--no-quad",
            "--dc" if a.with_dc else "--no-dc"]
    buf = io.StringIO()
    t = time.time()
    sink = _Tee(buf, sys.stdout) if verbose else buf
    with contextlib.redirect_stdout(sink):
        rc = prove.main(argv)
    dt = time.time() - t
    log = buf.getvalue()
    m = re.search(r"\((\d+) bytes, (\d+) leaves", log)
    leaves = int(m.group(2)) if m else None
    ok = rc == 0 and os.path.exists(mod)
    why = "" if ok else (next((ln[len("prove: "):] for ln in log.splitlines()
                               if ln.startswith("prove: ") and "silk" not in ln
                               and "deck read" not in ln), f"exit {rc}"))
    return Probe(Fraction(0), ok, leaves, dt, why[:160]), (mod if ok else None)


def fmt(q, tgt) -> str:
    v = float(q)
    if tgt == "ugf":
        return f"{v / 1e6:.6g} MHz"
    if tgt == "pm":
        return f"{v:.4g} deg"
    return f"{v:.6g}"


def ranges_out(ranges, write_ranges) -> pathlib.Path:
    """The ranges file a tightening run writes and its module pins: --write-ranges, else
    <ranges without .toml>.tight.toml beside the given one (the `analog` wrapper computes the
    same default, to check the module against the file that was proved)."""
    src = pathlib.Path(ranges)
    return pathlib.Path(write_ranges) if write_ranges else src.with_name(src.stem + ".tight.toml")


def run(a) -> int:
    """`prove --tighten`. Exit 0 with a module written (possibly at the file's own bound when
    nothing higher closes), 1 when even the file's bound does not close, 3 when the sampled
    worst case violates the file's bound."""
    from . import falsify, prove
    t_start = time.time()
    budget = a.budget if a.budget is not None else DEFAULT_BUDGET
    try:
        net, rg = prove.load_inputs(a.netlist, a.ranges)
        tgt = target_of(rg, a.tighten_item)
    except (TightenError, prove.NetlistError, ValueError) as e:
        return prove.fail([str(e)])
    src = pathlib.Path(a.ranges)
    P = ranges_out(a.ranges, a.write_ranges)
    if P.resolve() == src.resolve():
        return prove.fail(["--write-ranges must differ from the input ranges file (the input "
                           "is never overwritten)"])
    table, key, _, unit = TARGETS[tgt]
    text0 = src.read_text(encoding="utf-8")
    L = file_bound(rg, tgt)
    t0 = time.time()
    w = sampled_worst(net, rg, tgt)
    t_fals = time.time() - t0
    print(f"tighten: [{table}] {key}: file bound {fmt(L, tgt)}; sampled worst case "
          f"{fmt(w.value, tgt)} (float, not proven; {w.samples} samples + {w.steps} descent "
          f"steps, {t_fals:.1f} s)")
    if not math.isfinite(w.value):
        return prove.fail(["the float model gives no finite value of the item at any sample"])
    if w.value < float(L):
        print(f"tighten: VIOLATED: sampled {fmt(w.value, tgt)} < file bound {fmt(L, tgt)} at "
              f"p = {falsify.point_text(w.names, w.p)}")
        return falsify.EXIT_VIOLATED
    Y = Fraction(w.value)
    out_name = pathlib.Path(a.out).name
    work_ctx = tempfile.TemporaryDirectory() if not a.work else None
    work = a.work or work_ctx.name
    probes, best, best_text, best_mod = [], None, None, None
    k = 0

    def remaining():
        return budget - (time.time() - t_start)

    def try_bound(q):
        nonlocal k, best, best_text, best_mod
        k += 1
        note = (f"tightened by prove --tighten from {toml_number(L)}; sampled worst case "
                f"{w.value:.6g} (float, not proven)") if q != L else "bound as in the input"
        try:
            txt = rewrite(text0, table, key, toml_number(q), note)
            ranges.parse(txt, str(P))
        except (TightenError, ranges.RangesError) as e:
            raise TightenError(f"cannot write bound {q}: {e}")
        pr, mod = probe(a, P, txt, out_name, os.path.join(work, f"p{k:02d}"), remaining(),
                        a.verbose)
        pr.bound = q
        probes.append(pr)
        print(f"tighten: probe {k}: {key} = {toml_number(q)}: "
              + (f"closed, {pr.leaves} leaves, {pr.seconds:.1f} s" if pr.ok
                 else f"not closed in {pr.seconds:.1f} s ({pr.why})"))
        if pr.ok and (best is None or q > best):
            best, best_text, best_mod = q, txt, os.path.join(work, f"best_{out_name}")
            shutil.copyfile(mod, best_mod)
        return pr.ok

    try:
        try:
            if not try_bound(L):
                raise _NoBase()
            lo, hi = L, Y
            while remaining() > 0:
                mid = round_down((lo + hi) / 2, tgt)
                if mid <= lo or mid >= hi or (hi - lo) < Y * Fraction(5, 1000):
                    break
                if try_bound(mid):
                    lo = mid
                else:
                    hi = mid
        except _NoBase:
            pass
        except TightenError as e:
            return prove.fail([str(e)])
        if best is None:
            if P.exists():
                P.unlink()
            return prove.fail([f"not even the file's bound {fmt(L, tgt)} closed within the "
                               f"budget ({budget:.0f} s); no module written"])
        P.write_text(best_text, encoding="utf-8")
        out = pathlib.Path(a.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(best_mod, out)
        acc = [p for p in probes if p.ok and p.bound == best][0]
        print(f"tighten: wrote {out} and {P} ({key} = {toml_number(best)}); total "
              f"{time.time() - t_start:.1f} s of a {budget:.0f} s budget")
        print(f"proven >= {fmt(best, tgt)} (integer check passed; Lean not run here: "
              f"{acc.leaves} leaves); sampled worst case {fmt(w.value, tgt)} (float, not "
              f"proven); ratio {float(best) / w.value:.4f}")
        return 0
    finally:
        if work_ctx:
            work_ctx.cleanup()
