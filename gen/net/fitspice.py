"""Sky130 ngspice cross-check of a fitted deck (spec §18.7; the falsifier's step for
`device_model = "fit"`).

The fitted theorem quantifies over every device family meeting the fit table's bands; the
simulator model the fit file was made from (its `model_lib`, relative to $PDK_ROOT, `corner`,
`temp_c`, `sim_prefix`) is
the family the theorem is meant to describe. This step runs that model in ngspice on the deck
itself at parameter points of the ranges (every corner of the ranged sources, the midpoint and
random points; the process values and the temperature are points in a fitted ranges file) and
evaluates the theorem's spec items there:

- every MOS card's bias (NMOS-normalised `(vgs, vds, vbs)`) lies in its fit window (closed);
  value = the largest |u_k − centre_k| / half_k over the three coordinates, bound 1;
- [spec.gain]: the gain (signed as stated) >= min. A loop gain is minus the derivative of the
  gate node's voltage in the test voltage of the netlist broken at the gate (`Netlist.breakAt`),
  a transfer gain the derivative of the output node's voltage in the source's value; both by a
  central difference of two operating points (step `DELTA`) in one ngspice run.

The deck is the ORIGINAL deck text with every MOS card `M<name> d g s b <model> W= L=` written
as `X<name> d g s b <sim_prefix><model> W= L=` (the Sky130 devices are subcircuits), `.lib
<model_lib> <corner>`, `.temp <temp_c>`, and a control block that sets the ranged sources with
`alter` per point. A measurement, not a proof: it can refute the fitted claim for the simulator
model (VIOLATED), never establish it.
"""
import itertools
import os
import re
import subprocess
import tempfile
import tomllib
from fractions import Fraction

import numpy as np

DELTA = 1e-3                     # V (loop) or the source's unit (transfer), central difference
SPICEINIT = "set ngbehavior=hsa\nset skywaterpdk\nset ng_nomodcheck\n"


class FitSpiceError(Exception):
    pass


PDK_ROOT_VAR = "PDK_ROOT"


def model_lib_path(t, env=None, verify=True):
    """The simulator model library of fit file `t`: its `model_lib`, a path relative to the
    directory named by the environment variable PDK_ROOT (the directory that holds `sky130A`).
    The library is not part of this repository and its location differs per machine, so the fit
    file never names a machine path; an absolute `model_lib`, an unset PDK_ROOT or a missing
    file is an error that says what to set. With `verify`, the library actually under PDK_ROOT
    must have the fit file's `model_sha256` (`library_sha256`), else it is an error: another
    sky130A would silently change what the cross-check simulates."""
    env = os.environ if env is None else env
    rel = str(t["model_lib"])
    if os.path.isabs(rel):
        raise FitSpiceError(f"the fit file's model_lib {rel!r} is an absolute path: write it "
                            f"relative to ${PDK_ROOT_VAR} (e.g. sky130A/libs.tech/ngspice/"
                            "sky130.lib.spice)")
    root = env.get(PDK_ROOT_VAR)
    if not root:
        raise FitSpiceError(f"{PDK_ROOT_VAR} is not set: the fit file's model_lib ({rel}) is "
                            f"relative to it; export {PDK_ROOT_VAR}=<the directory that contains "
                            f"{rel.split('/')[0]}> (the PDK is not part of this repository)")
    # ngspice runs in a temporary directory, so a relative PDK_ROOT is resolved against the
    # caller's directory here; the deck quotes the path (it may contain spaces), so a double
    # quote in it cannot be written.
    path = os.path.join(os.path.abspath(root), rel)
    if '"' in path:
        raise FitSpiceError(f"the model library path {path!r} contains a double quote, which "
                            "ngspice's .lib line cannot carry")
    if not os.path.isfile(path):
        raise FitSpiceError(f"the model library {path} does not exist ({PDK_ROOT_VAR}={root}, "
                            f"model_lib = {rel})")
    if verify and "model_sha256" in t:
        got = library_sha256(os.path.abspath(root), rel, str(t["corner"]))
        if got != str(t["model_sha256"]):
            raise FitSpiceError(f"the model library under {PDK_ROOT_VAR}={root} is not the one "
                                f"the fit file records: tree sha256 {got[:12]}, fit file "
                                f"{str(t['model_sha256'])[:12]} (library_sha256: model_lib, "
                                f"corner {t['corner']} and every file they include)")
    return path


_INCLUDE = re.compile(r'\.include\s+"?([^"\s]+)"?', re.I)
_LIBREF = re.compile(r'\.lib\s+"?([^"\s]+)"?\s+(\S+)', re.I)


def library_files(lib, corner):
    """The files ngspice reads for `.lib <lib> <corner>`: `lib`, then every file reached through
    `.include <file>` and `.lib <file> <section>` lines of the sections read (a `.lib <file>
    <section>` reads only that section, `.lib <name>` … `.endl`), paths relative to the including
    file's directory; each file once, in the order first reached."""
    seen, done = [], set()

    def section(path, sec):
        out, on = [], sec is None
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                s = line.strip()
                low = s.lower()
                if sec is not None:
                    if re.match(r"\.lib\s+" + re.escape(sec) + r"\s*$", low):
                        on = True
                        continue
                    if on and low.startswith(".endl"):
                        on = False
                        continue
                if on:
                    out.append(s)
        return out

    def walk(path, sec):
        n = os.path.normpath(path)
        if n not in seen:
            seen.append(n)
        if (n, sec) in done:
            return
        done.add((n, sec))
        for s in section(n, sec):
            m = _INCLUDE.match(s)
            if m:
                walk(os.path.join(os.path.dirname(n), m.group(1)), None)
                continue
            m = _LIBREF.match(s)
            if m:
                walk(os.path.join(os.path.dirname(n), m.group(1)), m.group(2).lower())

    walk(lib, corner.lower())
    return seen


def library_sha256(root, rel, corner):
    """Tree hash of the simulator model library a fit file names, independent of where the PDK
    is installed: sha256 of the lines `<sha256 of the file>  <path relative to root>\n` (as
    `sha256sum` prints them), sorted by path, over `library_files` of `root/rel` at `corner`."""
    import hashlib
    root = os.path.abspath(root)
    lines = []
    for f in library_files(os.path.join(root, rel), corner):
        with open(f, "rb") as fh:
            lines.append((os.path.relpath(f, root), hashlib.sha256(fh.read()).hexdigest()))
    return hashlib.sha256("".join(f"{h}  {r}\n" for r, h in sorted(lines)).encode()).hexdigest()


COMMITTED_FIT = "specs/net/ota5_unity_fit_tt27.toml"


def pdk_problem(fit=None, env=None):
    """'' when the Sky130 library the committed fit file names is present under PDK_ROOT with
    the recorded tree hash, else why not (acceptance's preflight, scripts/check_skips.py)."""
    import pathlib
    path = pathlib.Path(fit or pathlib.Path(__file__).resolve().parents[2] / COMMITTED_FIT)
    try:
        with open(path, "rb") as f:
            t = tomllib.load(f)
        model_lib_path(t, env)
    except (OSError, FitSpiceError) as e:
        return str(e)
    return ""


def lib_line(t, env=None):
    """The deck's `.lib` line for fit file `t`: the library path in double quotes, so a path
    containing spaces reaches ngspice whole."""
    return f'.lib "{model_lib_path(t, env)}" {t["corner"]}'


def fit_file():
    path = os.environ.get("FIT_TOML")
    if not path:
        raise FitSpiceError("FIT_TOML is not set")
    with open(path, "rb") as f:
        return path, tomllib.load(f, parse_float=Fraction)


def ngspice():
    from . import spicecheck
    return spicecheck.ngspice_path()


def _mos_x(text, prefix):
    out = []
    for line in text.splitlines():
        t = line.split()
        if t and t[0][0] in "mM" and len(t) >= 6:
            out.append(" ".join(["X" + t[0][1:]] + t[1:5] + [prefix + t[5]] + t[6:]))
        elif t and t[0].lower() == ".end":
            continue
        else:
            out.append(line)
    return out


def _broken(lines, dev, gate):
    """The deck lines with `dev`'s gate on the new node fsbrk, driven by vfsbrk."""
    out = []
    for line in lines:
        t = line.split()
        if t and t[0].upper() == "X" + dev[1:].upper() and t[0][0] in "xX":
            t[2] = "fsbrk"
            line = " ".join(t)
        out.append(line)
    return out + ["vfsbrk fsbrk 0 0"]


def points(rg, n_random=16, seed=7):
    """[{source: value in deck units}]: every corner of the ranged sources, the midpoint,
    random points."""
    names = list(rg.sources)
    lo = [float(Fraction(*rg.sources[s][0])) for s in names]
    hi = [float(Fraction(*rg.sources[s][1])) for s in names]
    pts = [dict(zip(names, (h if b else l for b, l, h in zip(bits, lo, hi))))
           for bits in itertools.product((0, 1), repeat=len(names))]
    pts.append({s: (l + h) / 2 for s, l, h in zip(names, lo, hi)})
    rng = np.random.default_rng(seed)
    pts += [{s: float(rng.uniform(l, h)) for s, l, h in zip(names, lo, hi)}
            for _ in range(n_random)]
    return pts


def _alters(net, p):
    out = []
    for s, v in p.items():
        e = net.element(s)
        out.append(f"alter {s} = {v * 1e-6 if e.kind == 'I' else v:.15g}")
    return out


def _run(deck, exe, timeout=600):
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, ".spiceinit"), "w").write(SPICEINIT)
        open(os.path.join(d, "d.sp"), "w").write(deck)
        r = subprocess.run([exe, "-b", "d.sp"], cwd=d, capture_output=True, text=True,
                           timeout=timeout)
    out = r.stdout + r.stderr
    if r.returncode != 0 or re.search(r"(?i)\berror\b", out):
        raise FitSpiceError("ngspice failed: " + out.strip()[-300:])
    return out


def _blocks(out, tag):
    """{index: {lowercase name: value}} of the `echo <tag> <i>` blocks."""
    res, cur = {}, None
    for line in out.splitlines():
        m = re.match(r"^\s*(FS[A-Z]+) (\d+)\s*$", line)       # every block marker
        if m:
            cur = res.setdefault(int(m.group(2)), {}) if m.group(1) == tag else None
            continue
        m = re.match(r"^\s*v\(([^)]+)\)\s*=\s*(\S+)", line)
        if m and cur is not None:
            cur[m.group(1).lower()] = float(m.group(2))
    return res


def check(net, rg, n_random=16, log=None, nodes_out=False):
    """[(point, [(item name, value, bound, upper)])] at every point, from the Sky130 model the
    fit file names."""
    path, t = fit_file()
    exe = ngspice()
    if exe is None:
        raise FitSpiceError("ngspice not found (NGSPICE or PATH)")
    prefix = str(t["sim_prefix"])
    head = [f"* fitspice: {os.path.basename(net.path)} on {t['corner']}",
            lib_line(t), f".temp {float(t['temp_c'])}"]
    with open(net.path, encoding="utf-8") as f:
        lines = _mos_x(f.read(), prefix)
    pts = points(rg, n_random)
    nodes = [nd.lower() for nd in net.nodes]
    pr = "print " + " ".join(f"v({nd})" for nd in nodes)
    ctl = []
    for i, p in enumerate(pts):
        ctl += _alters(net, p) + ["op", f"echo FSOP {i}", pr]
    out = _run("\n".join(head + lines + [".control"] + ctl + ["quit", ".endc", ".end"]), exe)
    ops = _blocks(out, "FSOP")
    if len(ops) != len(pts):
        raise FitSpiceError(f"ngspice printed {len(ops)} of {len(pts)} operating points")
    g = rg.gain
    gains = {}
    if g is not None:
        if g.kind == "loop":
            gate = net.element(g.dev).terminals[1]
            bl = _broken(lines, g.dev, gate)
            ctl = []
            for i, p in enumerate(pts):
                vg = ops[i][gate.lower()]
                for tag, d in (("FSP", DELTA), ("FSM", -DELTA)):
                    ctl += _alters(net, p) + [f"alter vfsbrk = {vg + d:.15g}", "op",
                                              f"echo {tag} {i}", f"print v({gate.lower()})"]
            out = _run("\n".join(head + bl + [".control"] + ctl + ["quit", ".endc", ".end"]),
                       exe)
            pp, mm = _blocks(out, "FSP"), _blocks(out, "FSM")
            for i in range(len(pts)):
                gains[i] = -(pp[i][gate.lower()] - mm[i][gate.lower()]) / (2 * DELTA)
        else:
            o = g.out.lower()
            ctl = []
            for i, p in enumerate(pts):
                for tag, d in (("FSP", DELTA), ("FSM", -DELTA)):
                    q = dict(p)
                    q[g.src] = p[g.src] + d
                    ctl += _alters(net, q) + ["op", f"echo {tag} {i}", f"print v({o})"]
            out = _run("\n".join(head + lines + [".control"] + ctl + ["quit", ".endc", ".end"]),
                       exe)
            pp, mm = _blocks(out, "FSP"), _blocks(out, "FSM")
            for i in range(len(pts)):
                gains[i] = (pp[i][o] - mm[i][o]) / (2 * DELTA)
    res = []
    for i, p in enumerate(pts):
        V = {nd: ops[i][nd.lower()] for nd in net.nodes}
        V["0"] = 0.0
        for s, v in p.items():
            e = net.element(s)
            if e.kind == "V":
                V[e.terminals[0]] = v
        for e in net.elements:            # unranged rails: their deck values
            if e.kind == "V" and e.terminals[0] not in V:
                V[e.terminals[0]] = float(Fraction(*e.value))
        items = []
        for e in net.mos:
            d, gg, s, b = (V[x] for x in e.terminals)
            sg = 1.0 if e.pol == "n" else -1.0
            u = (sg * (gg - s), sg * (d - s), sg * (b - s))
            F = t["device"][e.name]
            c, h = F["centre"], F.get("half", t["half"])
            ex = max(abs(u[k] - float(c[k])) / float(h[k]) for k in range(3))
            items.append((f"{e.name} bias in its fit window (Sky130 ngspice)", ex, 1.0, True))
        if g is not None:
            from . import numgain
            val = numgain.signed(g, gains[i])
            nm = "loop gain" if g.kind == "loop" else "gain"
            items.append((f"{nm} (Sky130 ngspice)", val, float(Fraction(*g.min)), False))
        res.append((p, items, {nd: V[nd] for nd in net.nodes}) if nodes_out else (p, items))
    if log:
        its_all = [it for r in res for it in r[1]]
        worst_w = max(v for n, v, b, up in its_all if up)
        line = (f"Sky130 ngspice cross-check ({t['corner']}, {t['temp_c']} C): {len(pts)} points; "
                f"largest window excursion {worst_w:.3f} of the half-width")
        if g is not None:
            line += f"; smallest gain {min(v for n, v, b, up in its_all if not up):.4g}"
        log(line)
    return res


def main(net, rg, args) -> int:
    """`cli spicecheck` of a fitted module (`--lean`): at every point the Sky130 operating
    point lies in the module's node windows, every bias in its fit window, and the gain meets
    gainSpec.min. Exit 0, 1 on a violation, 2 when it cannot run (ngspice, the model library)."""
    from . import lean_emit
    if not getattr(args, "lean", None):
        print("spicecheck: --lean FILE (the generated theorem) is required")
        return 2
    text = open(args.lean, encoding="utf-8").read()
    why = lean_emit.input_mismatch(text, net.path, rg.path)
    if why:
        print(f"spicecheck: {why}")
        return 1
    claim = lean_emit.read_claim(text)
    win = {nd: tuple(float(Fraction(x) if not isinstance(x, tuple) else Fraction(*x)) for x in claim.windows[nd]) for nd in net.nodes}
    try:
        res = check(net, rg, log=print, nodes_out=True)
    except FitSpiceError as e:
        print(f"spicecheck: {e}")
        return 2
    bad = []
    for p, its, V in res:
        for nd, (lo, hi) in win.items():
            if not lo <= V[nd] <= hi:
                bad.append(f"{nd} = {V[nd]:.6g} V outside the proven window [{lo}, {hi}] at {p}")
        for nm, val, bd, up in its:
            if (val > bd) if up else (val < bd):
                bad.append(f"{nm} = {val:.6g} vs {'<=' if up else '>='} {bd} at {p}")
    slack = min(min(V[nd] - lo, hi - V[nd]) for _, _, V in res for nd, (lo, hi) in win.items())
    print(f"spicecheck (fit): {len(res)} points, Sky130 node voltages in the proven windows "
          f"(smallest slack {1e3 * slack:.3f} mV)" if not bad else
          f"spicecheck (fit): {len(bad)} violations")
    for b in bad[:20]:
        print(f"  {b}")
    return 1 if bad else 0
