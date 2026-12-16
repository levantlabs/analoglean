"""Lean source for a circuit's inputs, and the reverse reader used for the round trip.

Writers (netlist, ranges, spec values) are the ones of `vectors.py` (`lean_inputs`,
`lean_spec`, `to_lean_text`); this module adds the exact-decimal helper, the canonical SPICE
form of a circuit, a reader of the emitted Lean text, and the comparison of both.

Canonical form (one text, every number exact): MOS `M<name> d g s b <n|p> W=<W·m> L=<L>`,
`R<name> a b <ohms>`, `I<name> a b <µA | [lo,hi]>`, then the voltage sources
`V<name> <node> 0 <V | [lo,hi]>`, `.tech <n|p> lambda0 kappa`, `.t0`, `.process`, `.temp`,
`.spec` and the node windows and radii. A source named in the ranges file shows its range, not
the nominal value written in the deck (the deck value is not part of the theorem).
"""
import re
from fractions import Fraction


def decimal(q) -> str:
    """A Fraction (or (num, den)) as an exact plain decimal; non-terminating is an error."""
    q = Fraction(*q) if isinstance(q, tuple) else Fraction(q)
    den = q.denominator
    d2 = den
    a = b = 0
    while d2 % 2 == 0:
        d2 //= 2
        a += 1
    while d2 % 5 == 0:
        d2 //= 5
        b += 1
    if d2 != 1:
        raise ValueError(f"{q} has no finite decimal form")
    k = max(a, b)
    n = q.numerator * 10 ** k // den
    sign, n = ("-" if n < 0 else ""), abs(n)
    if k == 0:
        return f"{sign}{n}"
    s = f"{n:0{k + 1}d}"
    out = f"{sign}{s[:-k]}.{s[-k:]}".rstrip("0")
    return out[:-1] if out.endswith(".") else out


def qs(q) -> str:
    """Exact rational text: decimal when finite, else n/d."""
    q = Fraction(*q) if isinstance(q, tuple) else Fraction(q)
    try:
        return decimal(q)
    except ValueError:
        return f"{q.numerator}/{q.denominator}"


# ---------------------------------------------------------------- canonical form

def _print(P) -> str:
    """P: dict with nodes, elems, vsrcs, tech, t0, process, temp, spec (all plain data)."""
    out = []
    for e in P["elems"]:
        out.append(" ".join(e))
    for v in P["vsrcs"]:
        out.append(" ".join(v))
    out.extend(P["tail"])
    return "\n".join(out) + "\n"


def _val(v) -> str:
    return v if isinstance(v, str) else qs(v)


def from_objects(net, rg, claim) -> str:
    """Canonical text of a loaded netlist, ranges and claim (never touches Lean text)."""
    elems, vsrcs = [], []

    def src(e):
        if e.name in rg.sources:
            lo, hi = rg.sources[e.name]
            return f"[{qs(lo)},{qs(hi)}]"
        return qs(e.value)

    for e in net.elements:
        if e.kind == "M":
            w = Fraction(*e.wl) * Fraction(*e.l)
            elems.append((e.name, *e.terminals, e.pol, f"W={qs(w)}", f"L={qs(e.l)}"))
        elif e.kind == "R":
            elems.append((e.name, *e.terminals, qs(Fraction(10 ** 6) / Fraction(*e.value))))
        elif e.kind == "I":
            elems.append((e.name, *e.terminals, src(e)))
        elif e.kind == "C":
            elems.append((e.name, *e.terminals, qs(e.value)))
        elif e.kind == "D":             # `.diode` lines below (spec §17.1)
            continue
        else:
            vsrcs.append((e.name, e.terminals[0], "0", src(e)))
    def lam_text(pol):
        name = rg.lambda_name(pol)
        if name is None:
            return rg.process[pol]["lambda0"]
        lo, hi = rg.sources[name]
        return f"[{qs(lo)},{qs(hi)}]"

    ov = {pol: tuple(Fraction(*rg.process[pol].get(k, (0, 1))) for k in ("cgso", "cgdo", "cox"))
          for pol in "np"}

    def mp_text(pol):
        out = []
        for i in range(len(getattr(rg, "model_params", {}).get(pol) or [])):
            kind, v = rg.model_param(pol, i)
            if kind == "q":
                out.append(qs(v))
            else:
                lo, hi = rg.sources[v]
                out.append(f"[{qs(lo)},{qs(hi)}]")
        return out

    dio = []
    if net.diodes:                  # spec §17.1: [lnIs, xn, c, ceg, lnA] per D card, deck order
        from .check import diode_constants
        for e, xn, c, ceg, lnA, ln in diode_constants(net, rg):
            if isinstance(ln, str):
                lo, hi = rg.sources[ln]
                lt = f"[{qs(lo)},{qs(hi)}]"
            else:
                lt = qs(ln)
            dio.append(f".diode {e.name} {e.terminals[0]} {e.terminals[1]} {lt} {qs(xn)} "
                       f"{qs(c)} {qs(ceg)} {qs(lnA)}")
    return _tail(elems, vsrcs, rg, net.nodes, claim, {
        pol: (lam_text(pol), rg.process[pol]["kappa"]) for pol in "np"},
        {pol: [rg.process[pol][k] for k in ("mucox", "vt0", "eta")] for pol in "np"}, ov,
        {pol: mp_text(pol) for pol in "np"}, dio)


def _tail(elems, vsrcs, rg, nodes, claim, tech, proc, ov=None, mp=None, dio=()):
    tail = list(dio) + [f".nodes {' '.join(nodes)}"]
    for pol in "np":
        lam = tech[pol][0]
        tail.append(f".tech {pol} {lam if isinstance(lam, str) else qs(lam)} {qs(tech[pol][1])}")
        tail.append(f".process {pol} " + " ".join(f"[{qs(a)},{qs(b)}]" for a, b in proc[pol]))
        so, do, cx = ((ov or {}).get(pol, (0, 0, 0)) + (0,))[:3]
        if so or do:                     # overlap capacitances (F/µm), only when nonzero
            tail.append(f".overlap {pol} {qs(so)} {qs(do)}")
        if cx:                           # S2 gate-oxide capacitance (F/µm²), only when nonzero
            tail.append(f".cox {pol} {qs(cx)}")
        if (mp or {}).get(pol):          # the device model's parameters (spec §5.4), if any
            tail.append(f".model {pol} " + " ".join(mp[pol]))
    tail.append(f".t0 {qs(rg.t0)}")
    tail.append(f".temp [{qs(rg.t_lo)},{qs(rg.t_hi)}]")
    tail.append(f".spec {qs(rg.margin)} {qs(rg.d_min)} " + " ".join(rg.triode_by_design))
    for nd in nodes:
        lo, hi = claim.windows[nd]
        tail.append(f".window {nd} [{qs(lo)},{qs(hi)}] {qs(claim.isolation[nd])}")
    return _print({"elems": elems, "vsrcs": vsrcs, "tail": tail})


# ---------------------------------------------------------------- reader of the emitted Lean

class LeanReadError(ValueError):
    pass


RAT = r"\((-?\d+) / (\d+) : Rat\)"
RATN = r"\(-?\d+ / \d+ : Rat\)"
STR = r'"((?:[^"\\]|\\.)*)"'
TAG = r'(?:\.level1t|\(\.named "(?:[^"\\]|\\.)*"\))'   # a MOS card's model tag


def _unq(s):
    return re.sub(r"\\(.)", lambda m: {"n": "\n", "t": "\t", "r": "\r"}.get(m.group(1), m.group(1)), s)


def _rat(tok):
    m = re.fullmatch(RAT, tok.strip())
    if not m:
        raise LeanReadError(f"not a rational literal: {tok!r}")
    return Fraction(int(m.group(1)), int(m.group(2)))


def _field(text, name):
    m = re.search(rf"^  {name} := (.*?)(?=^  \w+ :=|^\S|\Z)", text, re.S | re.M)
    if not m:
        raise LeanReadError(f"field {name} not found")
    return m.group(1).strip()


def _rats(s):
    return [Fraction(int(a), int(b)) for a, b in re.findall(RAT, s)]


def _ivs(s):
    xs = _rats(s)
    return [(xs[i], xs[i + 1]) for i in range(0, len(xs), 2)]


def _split_top(s):
    """Split the inside of a Lean list at top-level commas."""
    parts, depth, cur, instr = [], 0, [], False
    i = 0
    while i < len(s):
        ch = s[i]
        if instr:
            cur.append(ch)
            if ch == "\\":
                i += 1
                cur.append(s[i])
            elif ch == '"':
                instr = False
        elif ch == '"':
            instr = True
            cur.append(ch)
        elif ch in "([⟨{":
            depth += 1
            cur.append(ch)
        elif ch in ")]⟩}":
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
        i += 1
    if "".join(cur).strip():
        parts.append("".join(cur).strip())
    return parts


def _list_body(s):
    s = s.strip()
    if not (s.startswith("[") and s.endswith("]")):
        raise LeanReadError(f"not a list: {s[:40]!r}")
    return s[1:-1]


def read_lean(text, claim_names=None) -> str:
    """Canonical text of the `netlist`, `ranges` and `spec` values in emitted Lean source."""
    nl = re.search(r"^def netlist : NetCheck\.Netlist (\d+) (\d+) (\d+) where\n(.*?)(?=^def |\Z)",
                   text, re.S | re.M)
    rgm = re.search(r"^def ranges : NetCheck\.Ranges (\d+) where\n(.*?)(?=^def |\Z)", text,
                    re.S | re.M)
    spm = re.search(r"^def spec : NetCheck\.Spec (\d+) where\n(.*?)(?=^def |^theorem |\Z)", text,
                    re.S | re.M)
    if not (nl and rgm and spm):
        raise LeanReadError("netlist, ranges or spec definition not found")
    n, r, nx = map(int, nl.groups()[:3])
    body = nl.group(4)
    nodes = [_unq(x) for x in re.findall(STR, _field(body, "nodeNames"))]
    if len(nodes) != n:
        raise LeanReadError("node name count differs from the declared n")
    rg_body = rgm.group(2)
    ext = _ivs(_field(rg_body, "ext"))
    if len(ext) != nx or int(rgm.group(1)) != nx:
        raise LeanReadError("external range count differs from nx")
    rail_items = _split_top(_list_body(_field(body, "rails")))
    if len(rail_items) != r:
        raise LeanReadError("rail count differs from r")
    rails = []
    for it in rail_items:
        m = re.fullmatch(rf"⟨{STR}, {STR}, (.*)⟩", it)
        if not m:
            raise LeanReadError(f"bad rail {it!r}")
        rails.append((_unq(m.group(1)), _unq(m.group(2)), m.group(3)))

    def srcval(s):
        m = re.fullmatch(r"\(\.ext (\d+)\)", s)
        if m:
            lo, hi = ext[int(m.group(1))]
            return f"[{qs(lo)},{qs(hi)}]"
        m = re.fullmatch(r"\(\.const (.*)\)", s)
        if m:
            return qs(_rat(m.group(1)))
        raise LeanReadError(f"bad source value {s!r}")

    def node(s):
        s = s.strip()
        if s == ".gnd":
            return "0"
        m = re.fullmatch(r"\(\.(free|rail) (\d+)\)", s)
        if not m:
            raise LeanReadError(f"bad node {s!r}")
        return nodes[int(m.group(2))] if m.group(1) == "free" else rails[int(m.group(2))][0]

    elems = []
    for it in _split_top(_list_body(_field(body, "elems"))):
        m = re.fullmatch(rf"\.mos {STR} {TAG} \.([np]) (\.gnd|\(\.(?:free|rail) \d+\)) (\.gnd|\(\.(?:free|rail) \d+\)) "
                         rf"(\.gnd|\(\.(?:free|rail) \d+\)) (\.gnd|\(\.(?:free|rail) \d+\)) ({RATN}) ({RATN})", it)
        if m:
            nm, pol, d, g, s, b = m.groups()[:6]
            wl, l = _rat(m.group(7)), _rat(m.group(8))
            elems.append((_unq(nm), node(d), node(g), node(s), node(b), pol,
                          f"W={qs(wl * l)}", f"L={qs(l)}"))
            continue
        m = re.fullmatch(rf"\.res {STR} (\.gnd|\(\.(?:free|rail) \d+\)) (\.gnd|\(\.(?:free|rail) \d+\)) ({RATN})", it)
        if m:
            elems.append((_unq(m.group(1)), node(m.group(2)), node(m.group(3)),
                          qs(Fraction(10 ** 6) / _rat(m.group(4)))))
            continue
        m = re.fullmatch(rf"\.cap {STR} (\.gnd|\(\.(?:free|rail) \d+\)) (\.gnd|\(\.(?:free|rail) \d+\)) ({RATN})", it)
        if m:
            elems.append((_unq(m.group(1)), node(m.group(2)), node(m.group(3)),
                          qs(_rat(m.group(4)))))
            continue
        m = re.fullmatch(rf"\.isrc {STR} (\.gnd|\(\.(?:free|rail) \d+\)) (\.gnd|\(\.(?:free|rail) \d+\)) (\(.*\))", it)
        if m:
            elems.append((_unq(m.group(1)), node(m.group(2)), node(m.group(3)),
                          srcval(m.group(4))))
            continue
        raise LeanReadError(f"unreadable element {it[:80]!r}")
    vsrcs = [(src, nm, "0", srcval(v)) for nm, src, v in rails]

    def tech(f):
        """(lambda0 as canonical text: a number or [lo,hi] for `.ext k`, kappa)."""
        s = _field(body, f).split("--")[0].strip()
        m = re.fullmatch(r"⟨(\(\.(?:const|ext) .*?\)), (.*)⟩", s)
        if not m:
            raise LeanReadError(f"unreadable {f} {s[:80]!r}")
        k = _rats(m.group(2))
        if len(k) != 1:
            raise LeanReadError(f"unreadable kappa in {f}")
        return (srcval(m.group(1)), k[0])

    procs = {}
    for pol, f in (("n", "nmos"), ("p", "pmos")):
        procs[pol] = _ivs(_field(rg_body, f))
    T = _ivs(_field(rg_body, "T"))[0]
    sp = spm.group(2)
    wins = _ivs(_field(sp, "windows"))
    rads = _rats(_field(sp, "rads"))
    tbd = [_unq(x) for x in re.findall(STR, _field(sp, "triodeByDesign"))]
    if len(wins) != n or len(rads) != n:
        raise LeanReadError("spec window or radius count differs from n")

    class R:           # the few fields `_tail` reads
        t0 = _rat(_field(body, "T0"))
        t_lo, t_hi = T
        margin = _rat(_field(sp, "margin"))
        d_min = _rat(_field(sp, "dMin"))
        triode_by_design = tbd

    class C:
        windows = {nd: wins[i] for i, nd in enumerate(nodes)}
        isolation = {nd: rads[i] for i, nd in enumerate(nodes)}

    ov = {}
    for pol, f in (("n", "ovN"), ("p", "ovP")):
        if re.search(rf"^  {f} :=", body, re.M):
            s = _field(body, f)
            m = re.fullmatch(rf"⟨({RATN}), ({RATN})⟩", s)
            if not m:
                raise LeanReadError(f"unreadable {f} {s[:80]!r}")
            ov[pol] = (_rat(m.group(1)), _rat(m.group(2)))
    for pol, f in (("n", "coxN"), ("p", "coxP")):
        if re.search(rf"^  {f} :=", body, re.M):
            ov[pol] = ov.get(pol, (Fraction(0), Fraction(0)))[:2] + (_rat(_field(body, f)),)
    mp = {}
    for pol, f in (("n", "modelN"), ("p", "modelP")):
        if re.search(rf"^  {f} :=", body, re.M):
            s = _field(body, f).strip()
            items = re.findall(rf"\(\.const {RATN}\)|\(\.ext \d+\)", s)
            if s != "[" + ", ".join(items) + "]":
                raise LeanReadError(f"unreadable {f} {s[:80]!r}")
            mp[pol] = [srcval(x) for x in items]
    dio = []
    if re.search(r"^  diodes :=", body, re.M):
        for it in _split_top(_list_body(_field(body, "diodes"))):
            m = re.fullmatch(rf"\{{ name := {STR}, a := (\.gnd|\(\.(?:free|rail) \d+\)), "
                             rf"b := (\.gnd|\(\.(?:free|rail) \d+\)),\s*vals := \[(.*)\] \}}",
                             it, re.S)
            if not m:
                raise LeanReadError(f"unreadable diode {it[:80]!r}")
            vals = _split_top(m.group(4))
            if len(vals) != 5:
                raise LeanReadError(f"diode {_unq(m.group(1))}: {len(vals)} values, not 5")
            vs = [srcval(" ".join(v.split())) for v in vals]
            dio.append(f".diode {_unq(m.group(1))} {node(m.group(2))} {node(m.group(3))} "
                       + " ".join(vs))
    return _tail(elems, vsrcs, R, nodes, C, {"n": tech("techN"), "p": tech("techP")}, procs, ov,
                 mp, dio)


def read_claim(text):
    """The windows and radii of the emitted `spec` as a claim object (Fractions)."""
    spm = re.search(r"^def spec : NetCheck\.Spec (\d+) where\n(.*?)(?=^def |^theorem |\Z)", text,
                    re.S | re.M)
    nl = re.search(r"^def netlist : NetCheck\.Netlist \d+ \d+ \d+ where\n(.*?)(?=^def |\Z)", text,
                   re.S | re.M)
    if not (spm and nl):
        raise LeanReadError("netlist or spec definition not found")
    nodes = [_unq(x) for x in re.findall(STR, _field(nl.group(1), "nodeNames"))]
    wins = _ivs(_field(spm.group(2), "windows"))
    rads = _rats(_field(spm.group(2), "rads"))
    if not len(nodes) == len(wins) == len(rads):
        raise LeanReadError("spec window or radius count differs from n")
    return _Frac(nodes, wins, rads)


def input_mismatch(text, netlist_path, ranges_path):
    """None if the files hash to the netlist and ranges SHA-256 recorded in the header of a
    generated module, else a one-line reason (a cross-check against a theorem must use the
    theorem's own inputs)."""
    import hashlib
    bad = []
    for label, path in (("netlist", netlist_path), ("ranges", ranges_path)):
        m = re.search(rf"^{label}: (\S+) sha256 ([0-9a-f]{{64}})$", text, re.M)
        if not m:
            return f"no `{label}:` line in the generated file's header"
        with open(path, "rb") as fh:
            got = hashlib.sha256(fh.read()).hexdigest()
        if got != m.group(2):
            bad.append(f"{label} {path} is not the theorem's input {m.group(1)} "
                       f"(sha256 {got[:12]} vs {m.group(2)[:12]})")
    return "; ".join(bad) or None


def read_spec_bounds(text):
    """(margin, dMin, triode-by-design names) of the emitted `spec`, exact."""
    spm = re.search(r"^def spec : NetCheck\.Spec (\d+) where\n(.*?)(?=^def |^theorem |\Z)", text,
                    re.S | re.M)
    if not spm:
        raise LeanReadError("spec definition not found")
    return (_rat(_field(spm.group(2), "margin")), _rat(_field(spm.group(2), "dMin")),
            [_unq(x) for x in re.findall(STR, _field(spm.group(2), "triodeByDesign"))])


class _Frac:
    def __init__(self, nodes, wins, rads):
        self.windows = dict(zip(nodes, wins))
        self.isolation = dict(zip(nodes, rads))


def read_claim_raw(text):
    """The emitted `spec` windows and radii as a `check.Claim`, the numerators and denominators
    exactly as written (so the file can be regenerated byte for byte)."""
    from . import check
    c = read_claim(text)          # shape and node names
    spm = re.search(r"^def spec : NetCheck\.Spec (\d+) where\n(.*?)(?=^def |^theorem |\Z)", text,
                    re.S | re.M)
    pairs = lambda f: [(int(a), int(b)) for a, b in re.findall(RAT, _field(spm.group(2), f))]
    wp, rp = pairs("windows"), pairs("rads")
    nodes = list(c.windows)
    return check.Claim(windows={nd: (wp[2 * i], wp[2 * i + 1]) for i, nd in enumerate(nodes)},
                       isolation={nd: rp[i] for i, nd in enumerate(nodes)})


def to_check_claim(c):
    """`check.Claim` (pairs (num, den)) from a Fraction claim."""
    from . import check
    pr = lambda q: (q.numerator, q.denominator)
    return check.Claim(windows={k: (pr(v[0]), pr(v[1])) for k, v in c.windows.items()},
                       isolation={k: pr(v) for k, v in c.isolation.items()})


def round_trip(net, rg, claim, lean_text) -> list:
    """Differences (one line each) between the canonical form of the input and the canonical
    form read back from the emitted Lean text; empty when they agree."""
    a = from_objects(net, rg, _Claim(claim)).splitlines()
    try:
        b = read_lean(lean_text).splitlines()
    except LeanReadError as e:
        return [f"emitted Lean text unreadable: {e}"]
    diffs = [f"input: {x}  |  Lean: {y}" for x, y in zip(a, b) if x != y]
    if len(a) != len(b):
        diffs.append(f"input has {len(a)} canonical lines, Lean value has {len(b)}")
    return diffs


class _Claim:
    """Claim windows/radii as Fractions (`check.Claim` holds (num, den) pairs)."""

    def __init__(self, c):
        fr = lambda p: Fraction(*p)
        self.windows = {k: (fr(v[0]), fr(v[1])) for k, v in c.windows.items()}
        self.isolation = {k: fr(v) for k, v in c.isolation.items()}


def read_gain(text):
    """The emitted `gainSpec` of a gain module (spec §9): dict with kind ('loop' | 'transfer'),
    dev (loop), src_index and out_index (transfer; indices into the external parameters and the
    nodes), inverting (bool), min (Fraction). None if the module has no `gainSpec`."""
    m = re.search(r"^def gainSpec : NetCheck\.GainSpec (\d+) where\n(.*?)(?=^def |^theorem |"
                  r"^/-|\Z)", text, re.S | re.M)
    if not m:
        return None
    body = m.group(2)
    kind = re.search(r"^  kind := \.(loop|transfer) ([^\n]*?)(?:\s+--[^\n]*)?$", body, re.M)
    inv = re.search(r"^  inverting := (true|false)\s*$", body, re.M)
    mn = re.search(r"^  min := " + RAT + r"\s*$", body, re.M)
    if not (kind and inv and mn):
        raise LeanReadError("gainSpec fields kind, inverting, min not found")
    out = {"inverting": inv.group(1) == "true",
           "min": Fraction(int(mn.group(1)), int(mn.group(2)))}
    if kind.group(1) == "loop":
        s = re.fullmatch(STR, kind.group(2).strip())
        if not s:
            raise LeanReadError("gainSpec: loop device name unreadable")
        out.update(kind="loop", dev=_unq(s.group(1)))
    else:
        a = kind.group(2).split()
        if len(a) != 2 or not all(x.isdigit() for x in a):
            raise LeanReadError("gainSpec: transfer indices unreadable")
        out.update(kind="transfer", src_index=int(a[0]), out_index=int(a[1]))
    return out


def gain_mismatch(net, rg, text):
    """'' if the emitted gainSpec equals the ranges file's [spec.gain] (names resolved with the
    netlist's node order and the ranges' source order), else a reason."""
    g = rg.gain
    try:
        r = read_gain(text)
    except LeanReadError as e:
        return str(e)
    if r is None:
        return "no gainSpec in the module" if g is not None else ""
    if g is None:
        return "the module has a gainSpec but the ranges file has no [spec.gain]"
    want = {"kind": g.kind, "inverting": g.inverting, "min": Fraction(*g.min)}
    if g.kind == "loop":
        want["dev"] = g.dev
    else:
        want.update(src_index=list(rg.sources).index(g.src), out_index=net.nodes.index(g.out))
    return "" if r == want else f"gainSpec {r} differs from [spec.gain] {want}"


def read_solve(text):
    """The emitted `solveSpec` of a forced module: dict free_index, ref_index, node_index (ints),
    lo, hi, offset_max (Fractions); None if the module has none."""
    m = re.search(r"^def solveSpec : NetCheck\.SolveSpec (\d+) where\n(.*?)(?=^def |^theorem |"
                  r"^/-|\Z)", text, re.S | re.M)
    if not m:
        return None
    body = m.group(2)
    out = {}
    for key, field_ in (("free_index", "free"), ("ref_index", "ref"), ("node_index", "node")):
        f = re.search(rf"^  {field_} := (\d+)(?:\s+--[^\n]*)?$", body, re.M)
        if not f:
            raise LeanReadError(f"solveSpec: {field_} unreadable")
        out[key] = int(f.group(1))
    for key, field_ in (("lo", "lo"), ("hi", "hi"), ("offset_max", "offsetMax")):
        f = re.search(rf"^  {field_} := " + RAT + r"\s*$", body, re.M)
        if not f:
            raise LeanReadError(f"solveSpec: {field_} unreadable")
        out[key] = Fraction(int(f.group(1)), int(f.group(2)))
    return out


def solve_mismatch(net, rg, text):
    """'' if the emitted solveSpec equals the ranges file's [solve] (indices resolved with the
    ranges' source order and the netlist's node order), else a reason."""
    s = rg.solve
    try:
        r = read_solve(text)
    except LeanReadError as e:
        return str(e)
    if r is None:
        return "no solveSpec in the module" if s is not None else ""
    if s is None:
        return "the module has a solveSpec but the ranges file has no [solve]"
    names = list(rg.sources)
    want = {"free_index": names.index(s.free), "ref_index": names.index(s.ref),
            "node_index": net.nodes.index(s.node), "lo": Fraction(*s.lo),
            "hi": Fraction(*s.hi), "offset_max": Fraction(*s.offset_max)}
    return "" if r == want else f"solveSpec {r} differs from [solve] {want}"


def read_ugf(text):
    """The emitted `ugfSpec` of a UGF module (spec §13): f in Hz as a Fraction; None if the
    module has no `ugfSpec`."""
    m = re.search(r"^def ugfSpec : NetCheck\.UgfSpec := ⟨" + RAT + r"⟩\s*$", text, re.M)
    if m:
        return Fraction(int(m.group(1)), int(m.group(2)))
    if re.search(r"^def ugfSpec\b", text, re.M):
        raise LeanReadError("ugfSpec unreadable")
    return None


def read_ugf_dev(text):
    """The break device named in the UGF theorem's conclusion (`Net.MeetsUGF netlist p v
    "<dev>" …`, `Net.MeetsUGF2` for S2, or `Net.MeetsUGFM <model>` over a device model), or
    None."""
    m = re.search(r"Net\.MeetsUGF(?:2M " + _ID + " " + _ID + "|2|M " + _ID + r")? netlist p v "
                  + STR, text)
    return _unq(m.group(1)) if m else None


def read_pm(text):
    """The emitted `pmSpec` of a PM module (spec §13.11): (t, f or None) as Fractions, f given
    either as a literal or as `ugfSpec.f`; None if the module has no `pmSpec`."""
    m = re.search(r"^def pmSpec : NetCheck\.PMSpec := ⟨" + RAT + r", (none|some ugfSpec\.f|some "
                  + RAT + r")⟩\s*$", text, re.M)
    if m:
        t = Fraction(int(m.group(1)), int(m.group(2)))
        if m.group(3) == "none":
            return t, None
        if m.group(3) == "some ugfSpec.f":
            f = read_ugf(text)
            if f is None:
                raise LeanReadError("pmSpec names ugfSpec.f but there is no ugfSpec")
            return t, f
        return t, Fraction(int(m.group(4)), int(m.group(5)))
    if re.search(r"^def pmSpec\b", text, re.M):
        raise LeanReadError("pmSpec unreadable")
    return None


# a dotted Lean name (a model or capacitance model in a statement)
_ID = r"[A-Za-z0-9_.]+"


def read_pm_dev(text):
    """The break device named in the PM theorem's conclusion (`Net.MeetsPM2 netlist p v
    "<dev>" …`, or `Net.MeetsPMDeg2` in a crossover module), or None."""
    m = re.search(r"Net\.MeetsPM(?:Deg)?2(?:M " + _ID + " " + _ID + r")? netlist p v " + STR,
                  text)
    return _unq(m.group(1)) if m else None


def read_x(text):
    """The emitted `xSpec` of a crossover module (spec §13.13): (fhi, θ, [u…]) as Fractions, or
    None if the module has no `xSpec`."""
    m = re.search(r"^def xSpec : NetCheck\.XSpec := ⟨" + RAT + ", " + RAT + r", \[(.*)\]⟩\s*$",
                  text, re.M)
    if m:
        us = [Fraction(int(a), int(b)) for a, b in re.findall(RAT, m.group(5))]
        return (Fraction(int(m.group(1)), int(m.group(2))),
                Fraction(int(m.group(3)), int(m.group(4))), us)
    if re.search(r"^def xSpec\b", text, re.M):
        raise LeanReadError("xSpec unreadable")
    return None


def xover_mismatch(net, rg, text):
    """'' if the emitted xSpec (fhi, θ, witnesses) and the break device of `MeetsXover2` equal the
    ranges file's [spec.xover] (θ its [spec.pm] min_deg)."""
    try:
        x = read_x(text)
    except LeanReadError as e:
        return str(e)
    xo = getattr(rg, "xover", None)
    if xo is None:
        return "" if x is None else "the module has an xSpec but the ranges file no [spec.xover]"
    if x is None:
        return "the ranges file has [spec.xover] but the module has no xSpec"
    fhi, deg, us = x
    if fhi != Fraction(*xo.fhi) or deg != Fraction(*xo.deg) or us != [Fraction(*u) for u in xo.us]:
        return f"xSpec ({fhi}, {deg}, {us}) differs from the ranges file's {xo}"
    m = re.search(r"Net\.MeetsXover2(?:M " + _ID + " " + _ID + r")? netlist p v " + STR, text)
    if m is None or _unq(m.group(1)) != xo.dev:
        return f"the crossover theorem names break device {m and _unq(m.group(1))!r}, the ranges file {xo.dev!r}"
    return ""


def pm_mismatch(net, rg, text):
    """'' if the emitted pmSpec (t, and f when combined) and break device equal the ranges
    file's [spec.pm] (and [spec.ugf])."""
    try:
        pm = read_pm(text)
    except LeanReadError as e:
        return str(e)
    if rg.pm is None:
        return "" if pm is None else "the module has a pmSpec but the ranges file no [spec.pm]"
    if pm is None:
        return "the ranges file has [spec.pm] but the module has no pmSpec"
    t, f = pm
    if t != Fraction(*rg.pm.t):
        return f"pmSpec.t {t} differs from the ranges file's t {Fraction(*rg.pm.t)}"
    want_f = None if rg.ugf is None else Fraction(*rg.ugf.f)
    if f != want_f:
        return f"pmSpec.f {f} differs from the ranges file's {want_f}"
    dev = read_pm_dev(text)
    if dev != rg.pm.dev:
        return f"the PM theorem names break device {dev!r}, the ranges file {rg.pm.dev!r}"
    return ""


def ugf_mismatch(net, rg, text):
    """'' if the emitted ugfSpec and break device equal the ranges file's [spec.ugf]."""
    try:
        f = read_ugf(text)
    except LeanReadError as e:
        return str(e)
    u = rg.ugf
    if u is None:
        return "" if f is None else "the module has a ugfSpec but the ranges file no [spec.ugf]"
    if f is None:
        return "the ranges file has [spec.ugf] but the module has no ugfSpec"
    if f != Fraction(*u.f):
        return f"ugfSpec.f {f} differs from the ranges file's min_hz {Fraction(*u.f)}"
    dev = read_ugf_dev(text)
    if dev != u.dev:
        return f"the UGF theorem names break device {dev!r}, the ranges file {u.dev!r}"
    return ""

