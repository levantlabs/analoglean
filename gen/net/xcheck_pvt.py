"""ngspice cross-check of a PVT-box module against the foundry library (evidence about the PDK).

EVIDENCE, NOT PROOF. The theorem of a `device_model = "fitpvt"` module is checked by Lean; this
step does not check it and cannot replace that check. It asks whether the foundry's process
Monte Carlo model, simulated by ngspice, behaves as the theorem's hypothesis and conclusion
say at sampled points of the box. A failure refutes the evidence for the PDK (or the module);
a pass is a finite sample, never a proof.

Input: the committed Lean module only; the search's JSON is not used. Its header names the
netlist, ranges and fit file with their sha256 (refused if a file hashes otherwise); its `spec`
carries the claim windows, its `cert`/`gcert` literal the leaves. The module's text is then
compared with those files, refused on any difference: its `netlist`, `ranges` and `spec` against
the files' canonical form (lean_emit.round_trip), its `gainSpec` against [spec.gain], and its
fit table against the fit file (prove_fitpvt.second_reader). The fit file's polynomials, windows
and bands are therefore the ones the theorem states.

Points (seeded, recorded in the output): process points of the box (vertices, face/edge points
with 1-3 coordinates at +-1, Gaussian draws of every Monte Carlo variable clipped to the box and
to +-3 sigma), the dropped variables uniform or at their +-3 sigma signs, each at two
temperatures (one end of the range and one uniform), each with every current source at both
ends of its range and every ranged voltage source uniform. Full mode then adds one point inside
every leaf of the certificate that no drawn point reaches, so every leaf is visited at least once;
fast mode (for acceptance) does not, and its output says how many leaves it never visits. The
output states the seed, the points drawn per kind and the number of visits per leaf.

A sharded module (`prove --shard K`) is read from its final module, Base and Part files (see
`Module`).

Simulation: the library's `.lib mc` construction with every AGAUSS replaced by the drawn value
(`mc_mm_switch = mc_pr_switch = 0`, one `.param` per critical.spice variable, then
montecarlo.spice), from the library under $PDK_ROOT whose files must hash to the fit file's
[library]. ngspice runs single-threaded, at most 3 processes, at nice 19.

Checks at each point:
- the simulated node voltages lie in the claim windows and in the tube of the point's leaf of
  the certificate (`c0 + S (p - p0, theta - theta0) +- w`);
- every MOS bias lies in its card's fit window at the point, and the simulated drain current,
  gm, gds and gmbs lie within the fit's bands of the fitted polynomial at that bias;
- gain modules: the simulated loop or transfer gain (central difference, signed as stated)
  meets the bound.

An operating point counts as not simulated when ngspice fell back to its transient op, aborted
or printed an error for it, or printed a non-finite or missing value (each op has its own marked
segment of ngspice's unbuffered output).

Exit 0: every point simulated and inside. 1: a violation. 2: cannot run (missing PDK, library
hash mismatch, ngspice missing, an input hash mismatch) or a point that could not be simulated.

    python -m gen.net.xcheck_pvt MODULE.lean [--mode fast|full] [--seed N] [--jobs J]
"""
import argparse
import hashlib
import itertools
import math
import multiprocessing as mp
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import urllib.parse
from fractions import Fraction

import numpy as np

from . import check, lean_emit, netlist, ranges, vectors

DEFAULT_SEED = 20261220                  # not one of the fit file's [seeds]
MODES = {"fast": (16, 16, 32), "full": (100, 100, 300)}   # process points: vertex, face, gauss
# each process point is simulated at 2 temperatures x 2^(current sources) settings
SIM_PREFIX = "sky130_fd_pr__"                          # the Sky130 devices are subcircuits
DELTA = 1e-3                                            # central-difference step (V or µA)
MAX_JOBS = 3
SPICEINIT = "set ngbehavior=hsa\nset skywaterpdk\nset ng_nomodcheck\nset num_threads=1\n"
BANNER = ("ngspice cross-check of a PVT-box module: EVIDENCE about the PDK, not a proof; the "
          "theorem is checked by Lean")


class CannotRun(Exception):
    """A condition that makes the cross-check impossible (exit 2)."""


# ---------------------------------------------------------------- the module and its inputs
def _hdr(text, label):
    m = re.search(rf"^{label}: (\S+) sha256 ([0-9a-f]{{64}})$", text, re.M)
    if not m:
        raise CannotRun(f"the module header has no `{label}:` line")
    return urllib.parse.unquote(m.group(1)), m.group(2)


def _path(p):
    return p if os.path.isabs(p) else os.path.join(vectors.ROOT, p)


def _sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _lean_string(text, name):
    m = re.search(rf'^def {name} : String := "((?:[^"\\]|\\.)*)"', text, re.M | re.S)
    if not m:
        return None
    s, out, i = m.group(1), [], 0
    while i < len(s):
        if s[i] == "\\":
            nx = s[i + 1]
            if nx == "x":
                out.append(chr(int(s[i + 2:i + 4], 16)))
                i += 4
                continue
            out.append({"n": "\n", "t": "\t"}.get(nx, nx))
            i += 2
            continue
        out.append(s[i])
        i += 1
    return "".join(out)


def _inputs(text):
    """{(what): (path, sha256)} of a module header's netlist, ranges and fit file lines."""
    m = re.search(r"fit file (\S+) sha256 ([0-9a-f]{64})", text)
    if not m:
        raise CannotRun("the module header names no PVT-box fit file")
    return {"netlist": _hdr(text, "netlist"), "ranges": _hdr(text, "ranges"),
            "fit file": (urllib.parse.unquote(m.group(1)), m.group(2))}


def _imported(root, text):
    """[(module name, file)] of the `import AnalogLeanCerts.…` lines of `text`, the files resolved
    under `root`, the AnalogLeanCerts directory (the final module's directory: AnalogLeanCerts/
    X.lean imports AnalogLeanCerts.X.Part0 at AnalogLeanCerts/X/Part0.lean)."""
    out = []
    for name in re.findall(r"^import (AnalogLeanCerts\.\S+)$", text, re.M):
        out.append((name, os.path.join(root, *name.split(".")[1:]) + ".lean"))
    return out


def _skeleton(expr, parts):
    """The plain-data tree of a sharded final module's `def tree` expression, `ptree_i` replaced by
    the parsed part i; raises CannotRun on anything else."""
    toks = re.findall(r"\(|\)|[^\s()]+", expr)
    pos = [0]

    def take():
        if pos[0] >= len(toks):
            raise CannotRun("the final module's `tree` ends early")
        pos[0] += 1
        return toks[pos[0] - 1]

    def tree():
        t = take()
        if t == "(":
            h = take()
            if h in ("NetCheck.GTree.split", "NetCheck.Tree.split"):
                dim = int(take())
                if take() != "(":
                    raise CannotRun("the final module's `tree`: cut not parenthesised")
                cut = int(take())
                if take() != ")":
                    raise CannotRun("the final module's `tree`: cut not parenthesised")
                lo, hi = tree(), tree()
                out = ("split", dim, cut, lo, hi)
            else:
                pos[0] -= 1
                out = tree()
            if take() != ")":
                raise CannotRun("the final module's `tree`: unbalanced parentheses")
            return out
        m = re.fullmatch(r"ptree_(\d+)", t)
        if not m or int(m.group(1)) not in parts:
            raise CannotRun(f"the final module's `tree` names {t!r}, not an imported part")
        return parts.pop(int(m.group(1)))

    out = tree()
    if pos[0] != len(toks):
        raise CannotRun("the final module's `tree` has trailing text")
    if parts:
        raise CannotRun(f"parts {sorted(parts)} are imported but not in the final module's `tree`")
    return out


def count_leaves(t):
    return 1 if t[0] == "leaf" else count_leaves(t[3]) + count_leaves(t[4])


class Module:
    """The inputs of a PVT-box module, read from its text and hash-checked. A sharded module
    (`prove --shard K`: final module, Base, Part<i>) is read from all its files: the skeleton
    `tree` of the final module with every `ptree_i` replaced by the parsed `part_i` literal of
    Part<i>, and the inputs (netlist, ranges, spec, gainSpec, fit table) from Base; every file's
    header must name the same input files with the same sha256."""

    def __init__(self, path):
        self.path = path
        text = open(path, encoding="utf-8").read()
        self.text = text
        ins = _inputs(text)
        for what, (p, h) in ins.items():
            if not os.path.exists(_path(p)):
                raise CannotRun(f"the module's {what} {p} does not exist")
            if _sha(_path(p)) != h:
                raise CannotRun(f"the module's {what} {p} does not hash to its header's sha256")
        net_p, rg_p, fit_p = (ins[k][0] for k in ("netlist", "ranges", "fit file"))
        self.rg = ranges.load(_path(rg_p))
        if self.rg.device_model != "fitpvt":
            raise CannotRun("not a PVT-box module (device_model is not fitpvt)")
        self.net = netlist.load(_path(net_p), models=self.rg.models)
        self.fit_path = _path(fit_p)
        with open(_path(fit_p), "rb") as f:
            self.fit = tomllib.load(f, parse_float=Fraction)
        g, c = _lean_string(text, "gcert"), _lean_string(text, "cert")
        self.files = [path]
        if g is not None or c is not None:
            base = text
            self.tree = vectors.parse_gain_text(g) if g is not None else vectors.parse_lean_text(c)
            self.gain = g is not None
            if self.tree is None:
                raise CannotRun("the module's certificate literal does not parse")
            self.shards = 0
        else:
            base, self.tree, self.gain = self._sharded(path, text, ins)
        self.claim = lean_emit.read_claim(base)
        bind = lean_emit.round_trip(self.net, self.rg, lean_emit.read_claim_raw(base), base)
        gm = lean_emit.gain_mismatch(self.net, self.rg, base)
        bind += [gm] if gm else []
        from . import prove_fitpvt
        bind += prove_fitpvt.second_reader(base, self.fit_path, [e.name for e in self.net.mos],
                                           self.rg)
        if bind:
            raise CannotRun("the module's netlist, ranges, gainSpec or fit table differ from its "
                            "input files: " + "; ".join(map(str, bind[:5])))
        if self.gain != (self.rg.gain is not None):
            raise CannotRun("the module's certificate kind does not match its ranges' [spec.gain]")
        self.root = check.root_box(self.net, self.rg)
        self.leaves = leaf_boxes(self.tree, self.root)

    def _sharded(self, path, text, ins):
        sk = re.search(r"^def tree : NetCheck\.(G?)Tree :=\s*\n(.*?)(?=^theorem |^def |\Z)", text,
                       re.M | re.S)
        if not sk:
            raise CannotRun("the module has no `cert`/`gcert` literal and no sharded `tree`")
        gain = sk.group(1) == "G"
        parts, base_files = {}, set()
        for name, f in _imported(os.path.dirname(path), text):
            if not re.search(r"\.Part\d+$", name):
                continue
            if not os.path.exists(f):
                raise CannotRun(f"the part {name} is imported but {f} does not exist")
            pt = open(f, encoding="utf-8").read()
            if _inputs(pt) != ins:
                raise CannotRun(f"the part {name} names other input files than the final module")
            m = re.search(r"^def part_(\d+) : String := ", pt, re.M)
            lit = _lean_string(pt, f"part_{m.group(1)}") if m else None
            if lit is None:
                raise CannotRun(f"the part {name} has no `part_i` literal")
            t = (vectors.parse_gain_text if gain else vectors.parse_lean_text)(lit)
            if t is None:
                raise CannotRun(f"the part {name}'s literal does not parse")
            parts[int(m.group(1))] = t
            self.files.append(f)
            base_files |= {b for n, b in _imported(os.path.dirname(path), pt) if n.endswith(".Base")}
        if not parts:
            raise CannotRun("the sharded module imports no parts")
        if len(base_files) != 1:
            raise CannotRun("the parts do not import exactly one Base module")
        bf = base_files.pop()
        if not os.path.exists(bf):
            raise CannotRun(f"the Base module {bf} does not exist")
        base = open(bf, encoding="utf-8").read()
        if _inputs(base) != ins:
            raise CannotRun("the Base module names other input files than the final module")
        self.files.append(bf)
        self.shards = len(parts)
        tree = _skeleton(sk.group(2), parts)
        m = re.search(r"^role: final of \S+ \((\d+) parts, (\d+) leaves\)$", text, re.M)
        if m and (int(m.group(1)), int(m.group(2))) != (self.shards, count_leaves(tree)):
            raise CannotRun(f"the final module's role line says {m.group(1)} parts and "
                            f"{m.group(2)} leaves; the files give {self.shards} and "
                            f"{count_leaves(tree)}")
        return base, tree, gain


def leaf_boxes(tree, root):
    """[(box, leaf)] in tree order (a leaf's index in this list is its number in the output)."""
    out, stack = [], [(tree, list(root))]
    while stack:
        t, box = stack.pop()
        if t[0] == "leaf":
            out.append((box, t))
            continue
        lo, hi = box[t[1]]
        b_hi = list(box)
        b_hi[t[1]] = (t[2], hi)
        b_lo = list(box)
        b_lo[t[1]] = (lo, t[2])
        stack += [(t[4], b_hi), (t[3], b_lo)]
    return out


# ---------------------------------------------------------------- the fitted polynomials
def _f(x):
    return float(Fraction(str(x)) if not isinstance(x, Fraction) else x)


class Fits:
    """The fit file's coordinate polynomials, evaluated in floats (each card's centre, window,
    current and partials at a parameter point and bias)."""

    def __init__(self, fit, rg):
        self.t = fit
        lo, hi = (float(Fraction(*x)) for x in (rg.t_lo, rg.t_hi))
        self.tmid, self.thalf = (lo + hi) / 2, (hi - lo) / 2

    def _s(self, F, T_K, x):
        return [(T_K - self.tmid) / self.thalf if c == "T" else x[c] for c in F["coords"]]

    @staticmethod
    def _cp(q, s):
        return sum(_f(c) * math.prod(s[i] ** k for i, k in enumerate(e)) for e, c in q)

    def eval(self, name, T_K, x, u):
        """(in_window_excess, (I, gm, gds, gmb), eps): the largest |u_k - c_k| / h_k (window when
        <= 1), the polynomial's current (µA) and partials (µS) at bias u = (vgs, vds, vbs)
        NMOS-normalised, and the bands."""
        F = self.t["device"][name]
        s = self._s(F, T_K, x)
        c = [self._cp(F[k], s) for k in ("g0", "d0", "b0")]
        h = [_f(v) for v in F["half"]]
        xb = [u[k] - c[k] for k in range(3)]
        exc = max(abs(xb[k]) / h[k] for k in range(3))
        I, g = 0.0, [0.0, 0.0, 0.0]
        for e, q in F["terms"]:
            a = self._cp(q, s)
            I += a * math.prod(xb[k] ** e[k] for k in range(3))
            for j in range(3):
                if e[j]:
                    g[j] += a * e[j] * math.prod(xb[k] ** (e[k] - (k == j)) for k in range(3))
        return exc, (I, g[0], g[1], g[2]), [_f(v) for v in F["eps"]]


# ---------------------------------------------------------------- points
def draw_points(mod, mode, seed):
    """[(kind, {variable: value}, {coordinate: x}, [T °C], [{source: value}])]: process points
    with their temperatures and source settings."""
    t, rg = mod.fit, mod.rg
    rng = np.random.default_rng(seed)
    co = {k: c for k, c in t["coords"].items() if isinstance(c, dict)}
    names = list(co)
    sig = {k: _f(c["sigma"]) for k, c in co.items()}
    dropped = list(t["coords"].get("dropped", []))
    lib = os.path.join(os.environ.get("PDK_ROOT", ""), _libkey(t, "critical.spice"))
    allvars = mc_variables(lib) if os.path.exists(lib) else {}
    sig.update({k: v for k, v in allvars.items() if k not in sig})
    n_v, n_f, n_g = MODES[mode]
    tlo, thi = (float(Fraction(*x) - Fraction(27315, 100)) for x in (rg.t_lo, rg.t_hi))
    src = list(rg.sources)
    isrc = [s for s in src if s not in mod_exts(t)
            and any(e.name == s and e.kind == "I" for e in mod.net.elements)]
    vsrc = [s for s in src if s not in mod_exts(t) and s not in isrc]

    def rngf(a, b):
        return float(rng.uniform(a, b))

    def settings():
        out = []
        for ends in itertools.product((0, 1), repeat=len(isrc)):
            st = {}
            for s, b in zip(isrc, ends):
                lo, hi = (float(Fraction(*v)) for v in rg.sources[s])
                st[s] = hi if b else lo
            for s in vsrc:
                lo, hi = (float(Fraction(*v)) for v in rg.sources[s])
                st[s] = lo if lo == hi else rngf(lo, hi)
            out.append(st)
        return out

    def temps():                         # rounded once: simulated and checked at the same T
        return [round(tlo if rng.integers(2) == 0 else thi, 3), round(rngf(tlo, thi), 3)]

    pts = []
    for kind, n in (("vertex", n_v), ("face", n_f), ("gauss", n_g)):
        for _ in range(n):
            if kind == "vertex":
                x = {k: float(rng.choice((-1.0, 1.0))) for k in names}
            elif kind == "face":
                x = {k: rngf(-1, 1) for k in names}
                for k in rng.choice(names, size=int(rng.integers(1, 4)), replace=False):
                    x[k] = float(rng.choice((-1.0, 1.0)))
            else:
                x = {k: float(np.clip(rng.standard_normal() / 3, -1, 1)) for k in names}
            vals = {k: x[k] * 3 * sig[k] for k in names}
            for d in dropped:
                if d in sig:
                    vals[d] = (float(rng.choice((-3.0, 3.0))) if kind == "vertex" else
                               float(np.clip(rng.standard_normal(), -3, 3)) if kind == "gauss"
                               else rngf(-3, 3)) * sig[d]
            if kind == "gauss":
                for v, s in allvars.items():
                    if v not in vals:
                        vals[v] = float(np.clip(rng.standard_normal(), -3, 3)) * s
            pts.append((kind, vals, x, temps(), settings()))
    if mode == "full":                   # one point inside every leaf the draws above miss
        leaves = leaf_boxes(mod.tree, mod.root)
        ix = {id(lf): i for i, (_, lf) in enumerate(leaves)}
        seen = {ix[id(locate(mod, x, T, st)[3])] for _, _, x, ts, ss in pts for T in ts
                for st in ss}
        ext_key = {c["external"]: k for k, c in co.items()}
        D = check.D
        for i, (box, lf) in enumerate(leaves):
            if i in seen:
                continue
            for _ in range(50):
                v = {nm: rngf(lo + (hi - lo) / 100, hi - (hi - lo) / 100) / D if hi > lo else lo / D
                     for nm, (lo, hi) in zip(rg.param_names, box)}
                x = {ext_key[e]: v[e] for e in ext_key}
                T = round(v["T"] - 273.15, 3)
                st = {s: v[s] for s in isrc + vsrc}
                if locate(mod, x, T, st)[3] is lf:
                    break
            else:
                raise CannotRun(f"no point found inside leaf {i}")
            vals = {k: x[k] * 3 * sig[k] for k in names}
            for d in dropped:
                if d in sig:
                    vals[d] = rngf(-3, 3) * sig[d]
            pts.append(("leaf", vals, x, [T], [st]))
    return pts


def mod_exts(t):
    return {c["external"] for c in t["coords"].values() if isinstance(c, dict)}


def _libkey(t, base):
    for k in t["library"]:
        if os.path.basename(k) == base:
            return k
    raise CannotRun(f"the fit file's [library] lists no {base}")


def mc_variables(critical):
    """{variable: sigma} of critical.spice's `0.0 + MC_PR_SWITCH*AGAUSS(0, sigma, 1)` lines."""
    out = {}
    for ln in open(critical):
        m = re.match(r"\.param\s+(\w+)\s*=\s*0\.0\s*\+\s*MC_PR_SWITCH\*AGAUSS\(0,([0-9.]+),1\)",
                     ln, re.I)
        if m:
            out[m.group(1)] = float(m.group(2))
    return out


# ---------------------------------------------------------------- the simulator
def pdk_files(t):
    """{basename: path} of the fit file's library under $PDK_ROOT, each hashing to the fit file;
    raises CannotRun otherwise."""
    root = os.environ.get("PDK_ROOT")
    if not root or not os.path.isdir(root):
        raise CannotRun("PDK_ROOT is not set or not a directory (the foundry library is needed)")
    out = {}
    for k, h in t["library"].items():
        p = os.path.join(root, k)
        if not os.path.exists(p):
            raise CannotRun(f"the library file {k} is missing under PDK_ROOT")
        if _sha(p) != h:
            raise CannotRun(f"the library file {k} under PDK_ROOT does not hash to the fit file's")
        out[os.path.basename(k)] = p
    return out


def _ngspice():
    from . import spicecheck
    exe = spicecheck.ngspice_path()
    if exe is None:
        raise CannotRun("ngspice not found (NGSPICE or PATH)")
    return exe


class Ngspice:
    """Runs the module's deck on the foundry process Monte Carlo model at fixed variable values."""

    def __init__(self, mod):
        self.files = pdk_files(mod.fit)
        self.exe = _ngspice()
        self.stdbuf = shutil.which("stdbuf")
        if self.stdbuf is None:
            raise CannotRun("stdbuf not found (coreutils; keeps ngspice's warnings in order)")
        self.vars = list(mc_variables(self.files["critical.spice"]))
        self.net, self.rg, self.gain = mod.net, mod.rg, mod.rg.gain
        with open(mod.net.path, encoding="utf-8") as f:
            self.lines = self._x(f.read())

    def _x(self, text):
        out = []
        for line in text.splitlines():
            t = line.split()
            if t and t[0][0] in "mM" and len(t) >= 6:
                out.append(" ".join(["X" + t[0][1:]] + t[1:5] + [SIM_PREFIX + t[5]] + t[6:]))
            elif t and t[0].lower() == ".end":
                continue
            else:
                out.append(line)
        return out

    def _head(self, vals):
        L = ["* xcheck_pvt", ".param mc_mm_switch=0", ".param mc_pr_switch=0"]
        L += [f".param {v}={vals.get(v, 0.0):.12g}" for v in self.vars]
        L.append(f'.include "{self.files["montecarlo.spice"]}"')
        return L

    def _alters(self, st):
        return [f"alter {s} = {v * 1e-6 if self.net.element(s).kind == 'I' else v:.15g}"
                for s, v in st.items()]

    def _inst(self, e):
        return f"@m.x{e.name[1:].lower()}.m{SIM_PREFIX}{e.model}".lower()

    def _run(self, deck):
        """ngspice's merged, unbuffered stdout and stderr (so each warning stays next to the
        operating point it belongs to); raises on a non-zero exit."""
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, ".spiceinit"), "w") as f:
                f.write(SPICEINIT)
            with open(os.path.join(d, "d.sp"), "w") as f:
                f.write(deck)
            r = subprocess.run([self.stdbuf, "-o0", "-e0", self.exe, "-b", "d.sp"], cwd=d,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                               timeout=900, env={**os.environ, "OMP_NUM_THREADS": "1"})
        if r.returncode != 0:
            raise RuntimeError(f"ngspice exit {r.returncode}: {r.stdout.strip()[-300:]}")
        return r.stdout

    def run(self, vals, temps, sets):
        """{(T, j): {"V": {node: V}, "dev": {name: (I µA, gm, gds, gmbs µS)}, "gain": float}};
        a missing key is a point ngspice did not simulate."""
        unknown = sorted(set(vals) - set(self.vars))
        if unknown:
            raise CannotRun(f"variables not in critical.spice: {', '.join(unknown)}")
        nodes = [nd.lower() for nd in self.net.nodes]
        ctl = []
        for T in temps:
            ctl.append(f"option temp={T:.6g}")
            for j, st in enumerate(sets):
                ctl += self._alters(st) + [f"echo XCB OP {T:.6g} {j}", "destroy all", "op",
                                           f"echo XCOP {T:.6g} {j} "
                                           + " ".join(f"$&v({nd})" for nd in nodes)]
                for e in self.net.mos:
                    q = self._inst(e)
                    ctl.append(f"echo XCDV {T:.6g} {j} {e.name} $&{q}[id] $&{q}[gm] $&{q}[gds] "
                               f"$&{q}[gmbs]")
        out = self._run("\n".join(self._head(vals) + self.lines + [".control"] + ctl
                                  + ["quit", ".endc", ".end"]))
        res = parse_ops(out, self.net.nodes, [e.name for e in self.net.mos])
        if self.gain is not None:
            self._gains(vals, temps, sets, res)
        return res

    def _gains(self, vals, temps, sets, res):
        g = self.gain
        ctl, lines = [], self.lines
        if g.kind == "loop":
            e = self.net.element(g.dev)
            gate = e.terminals[1].lower()
            lines = []
            for line in self.lines:
                t = line.split()
                if t and t[0].lower() == ("x" + g.dev[1:]).lower():
                    t[2] = "xcbrk"
                    line = " ".join(t)
                lines.append(line)
            lines.append("vxcbrk xcbrk 0 0")
        for T in temps:
            ctl.append(f"option temp={T:.6g}")
            for j, st in enumerate(sets):
                r = res.get((float(f"{T:.6g}"), j))
                if r is None:
                    continue
                for tag, d in (("XCP", DELTA), ("XCM", -DELTA)):
                    pre = [f"echo XCB {tag} {T:.6g} {j}", "destroy all", "op"]
                    if g.kind == "loop":
                        vg = r["V"][self.net.element(g.dev).terminals[1]]
                        ctl += self._alters(st) + [f"alter vxcbrk = {vg + d:.15g}"] + pre + \
                            [f"echo {tag} {T:.6g} {j} $&v({gate})"]
                    else:
                        q = dict(st)
                        q[g.src] = st[g.src] + d
                        ctl += self._alters(q) + pre + [f"echo {tag} {T:.6g} {j} "
                                                        f"$&v({g.out.lower()})"]
        out = self._run("\n".join(self._head(vals) + lines + [".control"] + ctl
                                  + ["quit", ".endc", ".end"]))
        for key, d in parse_gains(out).items():
            if key in res:
                res[key]["gain"] = -d if g.kind == "loop" else d


# An operating point is not simulated when its segment (from its `echo XCB` marker to the next)
# shows any of these: ngspice's last-resort transient op (the solution of a pseudo-transient
# run, not a converged DC point; spicecheck refuses it too), an abort, an error.
FAILED = re.compile(r"(?i)transient op|aborted|\berror\b|timestep too small|no convergence")


def _segments(out):
    """{(tag, T, j): (lines, failed)} of the `echo XCB tag T j` segments."""
    seg, cur = {}, None
    for line in out.splitlines():
        m = re.match(r"^XCB (\S+) (\S+) (\d+)$", line)
        if m:
            cur = (m.group(1), float(m.group(2)), int(m.group(3)))
            seg[cur] = ([], False)
            continue
        if cur is not None:
            ls, bad = seg[cur]
            seg[cur] = (ls + [line], bad or bool(FAILED.search(line)))
    return seg


def _nums(toks):
    try:
        v = [float(t) for t in toks]
    except ValueError:
        return None
    return v if all(math.isfinite(x) for x in v) else None


def parse_ops(out, nodes, mos):
    """{(T, j): {"V", "dev"}} of the operating points whose segment did not fail and printed every
    node voltage and every device's four values as finite numbers."""
    res = {}
    for (tag, T, j), (ls, bad) in _segments(out).items():
        if tag != "OP" or bad:
            continue
        V, dev = None, {}
        for line in ls:
            t = line.split()
            if t[:1] == ["XCOP"] and len(t) == 3 + len(nodes):
                v = _nums(t[3:])
                V = dict(zip(nodes, v)) if v else None
            elif t[:1] == ["XCDV"] and len(t) == 8 and t[3] in mos:
                a = _nums(t[4:])
                if a:
                    dev[t[3]] = (abs(a[0]) * 1e6, a[1] * 1e6, a[2] * 1e6, a[3] * 1e6)
        if V is not None and len(dev) == len(mos):
            res[(T, j)] = {"V": V, "dev": dev}
    return res


def parse_gains(out):
    """{(T, j): d v / d (break or source)} by central difference, from segments that did not
    fail."""
    val = {}
    for (tag, T, j), (ls, bad) in _segments(out).items():
        if tag not in ("XCP", "XCM") or bad:
            continue
        for line in ls:
            t = line.split()
            if t[:1] == [tag] and len(t) == 4:
                v = _nums(t[3:])
                if v:
                    val[(tag, T, j)] = v[0]
    return {(T, j): (val[("XCP", T, j)] - val[("XCM", T, j)]) / (2 * DELTA)
            for (tag, T, j) in val if tag == "XCP" and ("XCM", T, j) in val}


# ---------------------------------------------------------------- the checks
def _leaf(tree, root, q):
    box = list(root)
    t = tree
    while t[0] == "split":
        dim, cut = t[1], t[2]
        lo, hi = box[dim]
        if q[dim] <= cut:
            box[dim] = (lo, cut)
            t = t[3]
        else:
            box[dim] = (cut, hi)
            t = t[4]
    return box, t


def locate(mod, x, T_C, st):
    """(p floats, q fixed ints, leaf box, leaf) of a point (coordinates x, T in °C, source
    settings); box and leaf None when the point is outside the ranges' box."""
    D = check.D
    val = {"T": T_C + 273.15, **st}
    val.update({c["external"]: x[k] for k, c in mod.fit["coords"].items() if isinstance(c, dict)})
    p = [val.get(nm, (lo + hi) / 2 / D) for nm, (lo, hi) in zip(mod.rg.param_names, mod.root)]
    q = [int(round(v * D)) for v in p]
    if any(not lo <= qi <= hi for qi, (lo, hi) in zip(q, mod.root)):
        return p, q, None, None
    box, lf = _leaf(mod.tree, mod.root, q)
    return p, q, box, lf


def point_checks(mod, fits, x, T_C, st, r):
    """[(name, value, bound, upper)] at one simulated point."""
    net, rg = mod.net, mod.rg
    T_K = T_C + 273.15
    D = check.D
    items = []
    p, q, box, lf = locate(mod, x, T_C, st)
    if lf is None:
        return [("point inside the ranges' box", 1.0, 0.0, True)]
    c0 = np.array(lf[1], float) / D
    S = np.array(lf[2], float) / D
    w = np.array(lf[4], float) / D
    p0 = np.array([check.centre(lo, hi)[0] for lo, hi in box], float) / D
    jT = rg.param_names.index("T")
    t0 = check.from_ratio_dn(*rg.t0)
    th_lo, th_hi = check.theta_bounds(box[jT][0], box[jT][1], t0)
    th0 = check.centre(th_lo, th_hi)[0] / D
    th = (float(Fraction(*rg.t0)) / T_K) ** 1.5
    cen = c0 + S[:, :-1] @ (np.array(p) - p0) + S[:, -1] * (th - th0)
    V = r["V"]
    for i, nd in enumerate(net.nodes):
        lo, hi = (float(v) for v in mod.claim.windows[nd])
        items.append((f"{nd} in its claim window", max(lo - V[nd], V[nd] - hi), 0.0, True))
        items.append((f"{nd} in its leaf's tube", abs(V[nd] - cen[i]) / w[i], 1.0, True))
    Vall = dict(V)
    Vall["0"] = 0.0
    for e in net.elements:
        if e.kind == "V":
            Vall[e.terminals[0]] = st.get(e.name, float(Fraction(*e.value)))
    for e in net.mos:
        d, g, s, b = (Vall[t] for t in e.terminals)
        sg = 1.0 if e.pol == "n" else -1.0
        u = (sg * (g - s), sg * (d - s), sg * (b - s))
        exc, poly, eps = fits.eval(e.name, T_K, x, u)
        items.append((f"{e.name} bias in its fit window", exc, 1.0, True))
        sim = r["dev"].get(e.name)
        if sim is None:
            items.append((f"{e.name} device values simulated", 1.0, 0.0, True))
            continue
        for k, nmq in enumerate(("I", "gm", "gds", "gmb")):
            items.append((f"{e.name} {nmq} within its band", abs(sim[k] - poly[k]) / eps[k]
                          if eps[k] > 0 else (0.0 if sim[k] == poly[k] else math.inf), 1.0, True))
    if rg.gain is not None:
        from . import numgain
        items.append(("gain meets the bound", numgain.signed(rg.gain, r["gain"]),
                      float(Fraction(*rg.gain.min)), False))
    return items


def _job(args):
    sim, vals, temps, sets = args
    try:
        os.nice(19 - os.nice(0))
    except OSError:
        pass
    try:
        return sim.run(vals, temps, sets), None
    except Exception as e:               # an ngspice failure: the points are unsimulated
        return {}, f"{type(e).__name__}: {e}"


def run(mod, mode="fast", seed=DEFAULT_SEED, jobs=MAX_JOBS, sim=None, log=print):
    """Exit code (0, 1, 2) of the cross-check of module `mod`; `sim` (tests) replaces ngspice."""
    log(BANNER + ".")
    log(f"module {mod.path}: {'gain' if mod.gain else 'DC'} certificate; fit file sha256 "
        f"{_sha(mod.fit_path)}")
    if sim is None:
        sim = Ngspice(mod)
        log(f"library: PDK_ROOT {os.environ['PDK_ROOT']}, {len(sim.files)} files hash to the fit "
            f"file's [library]; {len(sim.vars)} Monte Carlo variables from critical.spice")
    fits = Fits(mod.fit, mod.rg)
    pts = draw_points(mod, mode, seed)
    work = [(sim, vals, temps, sets) for _, vals, _, temps, sets in pts]
    jobs = max(1, min(jobs, MAX_JOBS))
    if jobs > 1:
        with mp.get_context("fork").Pool(jobs) as pool:
            outs = pool.map(_job, work)
    else:
        outs = [_job(w) for w in work]
    leaves = leaf_boxes(mod.tree, mod.root)
    ix = {id(lf): i for i, (_, lf) in enumerate(leaves)}
    visits = [0] * len(leaves)
    n_ok, unsim, bad, worst = 0, [], [], {}
    for (kind, vals, x, temps, sets), (res, err) in zip(pts, outs):
        for T in temps:
            for j, st in enumerate(sets):
                lf = locate(mod, x, T, st)[3]
                if lf is not None:
                    visits[ix[id(lf)]] += 1
                r = res.get((float(f"{T:.6g}"), j))
                if r is None or (mod.rg.gain is not None and "gain" not in r):
                    unsim.append(f"{kind} point at T {T:.3f} C, {st}: not simulated"
                                 + (f" ({err})" if err else ""))
                    continue
                n_ok += 1
                for nm, v, bd, up in point_checks(mod, fits, x, T, st, r):
                    key = nm.split(" ", 1)[1] if nm.split(" ", 1)[0] in {
                        e.name for e in mod.net.elements} | set(mod.net.nodes) else nm
                    worst[key] = max(worst.get(key, -math.inf), v) if up else \
                        min(worst.get(key, math.inf), v)
                    if (v > bd) if up else (v < bd):
                        bad.append(f"{nm}: {v:.6g} {'>' if up else '<'} {bd:g} ({kind} point, "
                                   f"leaf {ix.get(id(lf), 'none')}, T {T:.3f} C, {st})")
    kinds = {}
    for kind, _, _, temps, sets in pts:
        a = kinds.setdefault(kind, [0, 0])
        a[0] += 1
        a[1] += len(temps) * len(sets)
    log(f"mode {mode}, seed {seed} (rerun with --seed {seed} for the same points)")
    log("points drawn: " + "; ".join(
        f"{k} {a[0]} process points, {a[1]} operating points" for k, a in kinds.items())
        + " (vertex/face/gauss: one end and one random temperature x both ends of each current "
        "source; leaf: one point inside a leaf no other point reaches)")
    seen = sum(1 for v in visits if v)
    vs = sorted(v for v in visits if v)
    log(f"leaves: {len(leaves)}"
        + (f" in {mod.shards} parts" if getattr(mod, "shards", 0) else "")
        + f"; {seen} visited by at least one operating point"
        + (f" (visits per visited leaf: min {vs[0]}, median {vs[len(vs) // 2]}, max {vs[-1]})"
           if vs else "")
        + (f"; {len(leaves) - seen} leaves NEVER VISITED: this run says nothing about them"
           + (" (full mode visits every leaf)" if mode != "full" else "")
           if seen < len(leaves) else "; every leaf visited"))
    log(f"result counts: {n_ok} simulated operating points, {len(unsim)} not simulated, "
        f"{len(bad)} violations")
    for k in sorted(worst):
        log(f"  worst {k}: {worst[k]:.4g}")
    for b in bad[:30]:
        log(f"  VIOLATION {b}")
    for u in unsim[:10]:
        log(f"  NOT SIMULATED {u}")
    if unsim:
        log("result: CANNOT CONCLUDE (points not simulated); evidence only, not a proof")
        return 2
    log("result: " + ("VIOLATED (the PDK evidence is refuted at the points above)" if bad else
                      "no violation at the sampled points (evidence only, not a proof)"))
    return 1 if bad else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("module")
    ap.add_argument("--mode", choices=sorted(MODES), default="fast")
    ap.add_argument("--seed", type=int, default=DEFAULT_SEED)
    ap.add_argument("--jobs", type=int, default=MAX_JOBS)
    a = ap.parse_args(argv)
    try:
        if not os.path.isdir(os.environ.get("PDK_ROOT") or "/nonexistent"):
            raise CannotRun("PDK_ROOT is not set or not a directory (the foundry library is "
                            "needed)")
        mod = Module(a.module)
        return run(mod, a.mode, a.seed, a.jobs)
    except CannotRun as e:
        print(BANNER + ".")
        print(f"result: CANNOT RUN: {e}")
        return 2
    except Exception as e:               # anything else is a failure to run, never a pass
        print(BANNER + ".")
        print(f"result: CANNOT RUN: {type(e).__name__}: {e}")
        return 2


if __name__ == "__main__":
    sys.exit(main())
