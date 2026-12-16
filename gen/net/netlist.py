"""SPICE netlist loader for the netlist checker.

Supported cards (one per line, `*` comments, `.end`, `+` continuation lines):
  M<name> d g s b <model> W=<µm> L=<µm> [m=<int>]
  R<name> a b <ohms>
  V<name> a 0 <volts>          (negative terminal must be ground)
  I<name> a b <amps>           (current flows from a through the source into b)
  C<name> a b <farads>         (between any two distinct nodes; open circuit at DC)
  V<name> p n <volts>          with n not ground: a floating voltage source, V(p) − V(n) = volts
  G<name> o+ o− c+ c− <siemens> a VCCS: gm·(V(c+) − V(c−)) flows from o+ through it into o−
  D<name> a k <model> [<area>] a junction diode, anode a, cathode k (spec §17); its law's
                               parameters are the ranges file's [diodes.<model>]; area a plain
                               positive number (default 1). Python reference DC check only:
                               `checker_support` refuses it on every other path
Floating V and G cards are read and solved by the float model (numeric.py; `cli sample`), not
yet by the checker: `checker_support` names them and `prove`, `states`, `dead`, `search`,
`check`, `claim` refuse such a deck. A floating V source makes one of its terminals dependent
(`Netlist.deps`): its voltage is its base's plus or minus the source
value, it is no unknown, and the current into it counts in its base's KCL row (absorbed when
the base is ground or a rail). A loop of voltage sources is rejected.
R, V, I and C values may carry SPICE suffixes (f p n u m k meg g t; case-insensitive). W=, L=
and m= take plain numbers: W and L in micrometres (sky130 convention); a suffix is rejected.
Ground is `0`. Node and element names keep the spelling of the deck (it is the spelling of the
Lean names and of the ranges file's keys), and two element names or two node names that differ
only in case are rejected (SPICE would read them as one). The element letter may be either case.

Numbers are kept as exact ratios (num, den) of ints. Units after loading: µA, V, µS, and F for
a capacitor. A capacitor takes no part in the DC problem and does not count for the floating
rule: a node needs a conducting terminal and two non-capacitor elements, as without capacitors.
"""
import hashlib
import pathlib
import re
from dataclasses import dataclass, field
from fractions import Fraction

DEFAULT_MODELS = {"nfet_01v8": "n", "pfet_01v8": "p"}
SUFFIX = {"f": Fraction(1, 10**15), "p": Fraction(1, 10**12), "n": Fraction(1, 10**9),
          "u": Fraction(1, 10**6), "m": Fraction(1, 10**3), "k": Fraction(10**3),
          "meg": Fraction(10**6), "g": Fraction(10**9), "t": Fraction(10**12)}
GROUND = "0"


class NetlistError(Exception):
    """Unsupported or malformed netlist; `element` names the offending card."""

    def __init__(self, element: str, message: str):
        self.element = element
        self.message = message
        super().__init__(f"{element}: {message}")


@dataclass(frozen=True)
class Element:
    name: str
    kind: str                       # 'M', 'R', 'V', 'I', 'C'; 'VF' floating V; 'G' VCCS; 'D'
    terminals: tuple                # M: (d, g, s, b); R, V, I: (a, b); G: (o+, o−, c+, c−)
    model: str = ""
    pol: str = ""                   # 'n' or 'p' for M
    wl: tuple = (0, 1)              # W·m/L as (num, den)
    l: tuple = (0, 1)               # L in µm as (num, den)
    value: tuple = (0, 1)           # R: conductance in µS; V, VF: volts; I: µA; G: µS; D: area


@dataclass
class Netlist:
    path: str
    sha256: str
    elements: list
    nodes: list                     # unknown node voltages, in order of first appearance
    fixed: dict = field(default_factory=dict)   # node -> name of the V source holding it
    deps: dict = field(default_factory=dict)    # node -> (base node, VF name, ±1): V = V(base) ± v

    def element(self, name: str) -> Element:
        for e in self.elements:
            if e.name == name:
                return e
        raise KeyError(name)

    @property
    def mos(self):
        return [e for e in self.elements if e.kind == "M"]

    @property
    def diodes(self):
        """The D elements in deck order (spec §17: the netlist's diode list)."""
        return [e for e in self.elements if e.kind == "D"]


def ratio(q: Fraction) -> tuple:
    return (q.numerator, q.denominator)


def parse_number(tok: str, element: str) -> Fraction:
    m = re.fullmatch(r"([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)([a-zA-Z]*)", tok)
    if not m:
        raise NetlistError(element, f"cannot read number {tok!r}")
    v = Fraction(m.group(1))
    suf = m.group(2).lower()
    if suf:
        # one scale suffix, optionally followed by unit letters (1kOhm); `mil` (25.4e-6 in
        # SPICE) is not implemented and must not be read as milli
        if suf.startswith("mil"):
            raise NetlistError(element, f"unit suffix 'mil' in {tok!r} is not supported")
        key = "meg" if suf.startswith("meg") else suf[0]
        if key not in SUFFIX:
            raise NetlistError(element, f"unknown unit suffix in {tok!r}")
        v *= SUFFIX[key]
    return v


def _lines(text: str):
    out = []
    for raw in text.splitlines():
        line = raw.split(";")[0].strip()
        if not line or line.startswith("*"):
            continue
        if line.startswith("+") and out:
            out[-1] += " " + line[1:].strip()
            continue
        out.append(line)
    return out


# MOS geometry (W, L before the multiplier m, in µm): a plausible range, so a deck written in
# metres (W=8e-6) or with a typo is refused instead of describing a different circuit
GEOM_UM = (Fraction(1, 20), Fraction(1000))


def geometry_ok(name, w, l, whole_width=False):
    """W and L in the plausible range GEOM_UM (µm); `whole_width`: w may be W·m (the canonical
    text merges the multiplier), so only its lower end is checked."""
    for k, v in (("W", w), ("L", l)):
        hi = None if (k == "W" and whole_width) else GEOM_UM[1]
        if v < GEOM_UM[0] or (hi is not None and v > hi):
            raise NetlistError(name, f"{k}={float(v):g} is outside {float(GEOM_UM[0]):g}–"
                               f"{float(GEOM_UM[1]):g} µm (W and L are in micrometres: W=8 "
                               "means 8 µm, not 8 m)")


def deck_body(text: str) -> list:
    """The element lines of a deck (comments and blank lines dropped, continuations joined):
    the first line must be a comment (ngspice reads it as the title and drops it); the deck
    ends at an exact `.end` line, if any (case-insensitive; `.endc`, `.ends` do not end it), after
    which only blank and comment lines may follow; no other dot card (a
    `.control` block in a deck would run commands, `shell` included, in ngspice)."""
    first = text.splitlines()[0] if text.splitlines() else ""
    if not first.lstrip().startswith("*"):
        raise NetlistError("title", "the first line of the deck must be a comment (`* …`): "
                           "ngspice reads it as the title and drops it")
    lines = _lines(text)
    end = next((i for i, ln in enumerate(lines) if ln.startswith(".")), None)
    if end is None:                       # no .end: the deck is every line
        return lines
    if lines[end].lower() != ".end":
        raise NetlistError(lines[end].split()[0], "dot cards other than a final .end are not "
                           "supported (no .subckt, .param, .model, .include, .control)")
    if lines[end + 1:]:
        raise NetlistError(lines[end + 1].split()[0], "text after .end (only blank and "
                           "comment lines may follow it)")
    return lines[:end]


def parse(text: str, path: str = "<string>", models=None) -> Netlist:
    """The deck's elements. The first line is a title (ngspice drops it) and must be a comment;
    the deck ends with an exact `.end` line (case-insensitive) after which only blank and
    comment lines may follow; no other dot card. Element names, and node names, are
    case-insensitive in SPICE, so two that differ only by case are refused; ground is `0`
    (a node named gnd is refused: ngspice reads it as ground, this reader would not)."""
    models = dict(DEFAULT_MODELS if models is None else models)
    elements = []
    names = set()
    for line in deck_body(text):
        tok = line.split()
        name = tok[0]
        if name.lower() in {x.lower() for x in names}:
            raise NetlistError(name, "duplicate element name (SPICE names are case-insensitive)")
        names.add(name)
        kind = name[0].upper()
        if kind == "M":
            if len(tok) < 6:
                raise NetlistError(name, "MOS card needs d g s b model W= L=")
            d, g, s, b, model = tok[1:6]
            if model not in models:
                raise NetlistError(name, f"unknown model {model!r} (known: {sorted(models)})")
            kw = {}
            for t in tok[6:]:
                if "=" not in t:
                    raise NetlistError(name, f"unexpected token {t!r}")
                k, v = t.split("=", 1)
                if not re.fullmatch(r"[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?", v):
                    raise NetlistError(name, f"{k}={v}: geometry and m take plain numbers "
                                       "(W, L in micrometres, no unit suffix)")
                kw[k.lower()] = parse_number(v, name)
            if "w" not in kw or "l" not in kw:
                raise NetlistError(name, "W= and L= are required")
            mult = kw.pop("m", Fraction(1))
            if set(kw) - {"w", "l"}:
                raise NetlistError(name, f"unsupported parameters {sorted(set(kw) - {'w', 'l'})}")
            if kw["w"] <= 0 or kw["l"] <= 0 or mult <= 0 or mult.denominator != 1:
                raise NetlistError(name, "W, L must be positive and m a positive integer")
            geometry_ok(name, kw["w"], kw["l"], whole_width=True)
            elements.append(Element(name, "M", (d, g, s, b), model, models[model],
                                    ratio(kw["w"] * mult / kw["l"]), ratio(kw["l"])))
        elif kind == "G":
            if len(tok) != 6:
                raise NetlistError(name, "G card needs o+ o− c+ c− and one transconductance")
            o1, o2, c1, c2 = tok[1:5]
            if o1 == o2:
                raise NetlistError(name, "both output terminals on the same node")
            if c1 == c2:
                raise NetlistError(name, "both control terminals on the same node")
            elements.append(Element(name, "G", (o1, o2, c1, c2),
                                    value=ratio(parse_number(tok[5], name) * 10**6)))   # µS
        elif kind == "D":
            if len(tok) not in (4, 5):
                raise NetlistError(name, "D card needs anode, cathode, model and an optional area")
            a, b, model = tok[1], tok[2], tok[3]
            if a == b:
                raise NetlistError(name, "both terminals on the same node")
            try:
                area = Fraction(tok[4]) if len(tok) == 5 else Fraction(1)
            except (ValueError, ZeroDivisionError):
                raise NetlistError(name, f"area {tok[4]!r} is not a plain number")
            if area <= 0:
                raise NetlistError(name, "area must be positive")
            elements.append(Element(name, "D", (a, b), model=model, value=ratio(area)))
        elif kind in "RVIC":
            if len(tok) != 4:
                raise NetlistError(name, f"{kind} card needs two nodes and one value")
            a, b = tok[1], tok[2]
            v = parse_number(tok[3], name)
            if a == b:
                raise NetlistError(name, "both terminals on the same node")
            if kind == "R":
                if v <= 0:
                    raise NetlistError(name, "resistance must be positive")
                val = Fraction(10**6) / v            # conductance in µS
            elif kind == "C":
                if v <= 0:
                    raise NetlistError(name, "capacitance must be positive")
                val = v                               # F
            elif kind == "V":
                val = v
                if b != GROUND:
                    kind = "VF"                       # floating: V(a) − V(b) = v
            else:
                val = v * 10**6                       # µA
            elements.append(Element(name, kind, (a, b), value=ratio(val)))
        else:
            raise NetlistError(name, f"unsupported element kind {kind!r} (M, R, V, I, C, G, D "
                                     "only)")

    allnodes = {}
    for e in elements:
        for nd in e.terminals:
            if nd.lower() == "gnd":
                raise NetlistError(e.name, f"node {nd}: ground is `0` (ngspice also reads gnd as "
                                   "ground, this reader would not)")
            other = allnodes.setdefault(nd.lower(), nd)
            if other != nd:
                raise NetlistError(e.name, f"nodes {other} and {nd} differ only by case (SPICE "
                                   "node names are case-insensitive)")

    fixed = {}
    for e in elements:
        if e.kind == "V":
            if e.terminals[0] in fixed or e.terminals[0] == GROUND:
                raise NetlistError(e.name, f"node {e.terminals[0]} is already fixed")
            fixed[e.terminals[0]] = e.name

    nodes, touch, conduct = [], {}, {}
    for e in elements:
        if e.kind == "V":
            continue
        cond_terms = (0, 2) if e.kind == "M" else () if e.kind in ("C", "G") else (0, 1)
        terms = e.terminals[:3] if e.kind == "M" else e.terminals
        for i, nd in enumerate(terms):
            if nd == GROUND or nd in fixed:
                continue
            if nd not in touch:
                nodes.append(nd)
                touch[nd] = []
                conduct[nd] = 0
            touch[nd].append(e.name)
            if i in cond_terms:
                conduct[nd] += 1

    for e in elements:
        if e.kind != "M":
            continue
        bulk = e.terminals[3]
        if e.pol == "n" and bulk != GROUND:
            raise NetlistError(e.name, f"NMOS bulk must be at 0, not {bulk}")
        if e.pol == "p" and bulk not in fixed:
            raise NetlistError(e.name, f"PMOS bulk must be a supply node held by a voltage "
                                       f"source, not {bulk}")
        if e.terminals[0] == e.terminals[2]:
            raise NetlistError(e.name, "drain and source on the same node")

    deps = _dependent_nodes(elements, fixed)
    caps = {e.name for e in elements if e.kind == "C"}
    for nd in nodes:
        dc = [x for x in touch[nd] if x not in caps]
        if conduct[nd] == 0 or len(dc) < 2:      # the DC rule; capacitors do not count
            why = (" (capacitors are open circuits at DC)"
                   if any(x in caps for x in touch[nd]) else "")
            raise NetlistError(touch[nd][0], f"node {nd} is floating (connected only to "
                                             f"{', '.join(touch[nd])} with no DC path){why}")
    nodes = [nd for nd in nodes if nd not in deps]
    return Netlist(path=path, sha256=hashlib.sha256(text.encode()).hexdigest(),
                   elements=elements, nodes=nodes, fixed=fixed, deps=deps)


def _dependent_nodes(elements, fixed):
    """{node: (base, VF name, sign)} for the floating V sources, V(node) = V(base) + sign·v.
    The terminal made dependent: `p` unless it is ground, a rail or already dependent, else
    `n`. A loop of voltage sources is rejected."""
    deps = {}

    def root(nd):
        seen = set()
        while nd in deps:
            if nd in seen:
                break
            seen.add(nd)
            nd = deps[nd][0]
        return nd

    def held(nd):
        return nd == GROUND or nd in fixed

    for e in elements:
        if e.kind != "VF":
            continue
        a, b = e.terminals
        if held(a) and held(b):
            raise NetlistError(e.name, f"both terminals ({a}, {b}) are already held by voltage "
                                       "sources")
        if root(a) == root(b):
            raise NetlistError(e.name, "a loop of voltage sources (the source's terminals are "
                                       "already tied by other sources)")
        if not held(a) and a not in deps:
            dep, base, sign = a, b, 1                 # V(a) = V(b) + v
        elif not held(b) and b not in deps:
            dep, base, sign = b, a, -1                # V(b) = V(a) − v
        else:
            raise NetlistError(e.name, "both terminals are already fixed by other voltage "
                                       "sources")
        deps[dep] = (base, e.name, sign)
    return deps


def resolve(net, nd):
    """(root node, [(VF name, sign), ...]): V(nd) = V(root) + Σ sign·v. Root is a free node,
    a rail or ground."""
    chain = []
    while nd in net.deps:
        base, name, sign = net.deps[nd]
        chain.append((name, sign))
        nd = base
    return nd, chain


def checker_support(net, rg=None, reference=False, diodes=False, xvals=False):
    """None when the checker can take the deck and ranges, else the reason (G cards, floating
    V sources are float-model only; ranged element values and vt0 offsets (spec §16) are in the
    Python reference's DC check (`reference=True`: `cli search`, `check`, `claim`); in the Lean
    checker, diodes (spec §17) are in the DC check with extra branches (`diodes=True`: `prove`'s
    DC module of kind `dcx`, level1t only), and ranged values and offsets likewise
    (`xvals=True`, the same `dcx` module)."""
    why = []
    g = [e.name for e in net.elements if e.kind == "G"]
    vf = [e.name for e in net.elements if e.kind == "VF"]
    dio = [e.name for e in net.elements if e.kind == "D"]
    if dio and not (reference or diodes):
        why.append(f"diodes (D cards: {', '.join(dio)}; spec §17, the Python reference's DC "
                   "check only)")
    if g:
        why.append(f"VCCS (G cards: {', '.join(g)})")
    if vf:
        why.append(f"floating voltage sources ({', '.join(vf)})")
    if rg is not None and rg.uses_expressions() and not (reference or xvals):
        why.append("ranged element values or device parameters ([params], [elements], "
                   "[devices])")
    if not why:
        return None
    return ("not yet in the checker: " + "; ".join(why) + ". The float model reads them "
            "(`cli sample`); the checker, the Lean semantics and the proofs do not yet")


def load(path, models=None) -> Netlist:
    p = pathlib.Path(path)
    # bytes decoded without newline translation, so sha256 is the hash of the raw file bytes
    return parse(p.read_bytes().decode("utf-8"), str(p), models)


def spec_signs(net, rg):
    """Front-end rule (`prove`, `tighten` and the `cli` commands, not the
    conformance vectors, which feed such specs to the checker on purpose): the spec values a
    theorem states must mean what they say. margin >= 0 (else vds < vdsat is allowed);
    d_min > 0 (else a device in cutoff meets the overdrive spec); [spec.gain] min > 0 (the
    inverting flag carries the sign); triode_by_design not every MOS. A [states] file states no
    MeetsSpec (spec §14): only margin >= 0 applies there. Raises NetlistError."""
    from fractions import Fraction
    if Fraction(*rg.margin) < 0:
        raise NetlistError("spec.margin", "must not be negative (the theorem would allow "
                           "vds < vdsat, a device out of saturation)")
    if getattr(rg, "states", None) is not None:
        return
    if Fraction(*rg.d_min) <= 0:
        raise NetlistError("spec.d_min", "must be positive (with d_min <= 0 the overdrive spec "
                           "vgs - vt >= d_min admits a device in cutoff)")
    if rg.gain is not None and Fraction(*rg.gain.min) <= 0:
        raise NetlistError("spec.gain.min", "must be positive (use inverting = true for a "
                           "negative gain)")
    mos = [e.name for e in net.elements if e.kind == "M"]
    if mos and set(mos) <= set(rg.triode_by_design):
        raise NetlistError("spec.triode_by_design", "lists every MOS: the theorem would require "
                           "no device to be in saturation")


def validate_ranges(net: Netlist, rg) -> None:
    """The ranges file must fit the netlist: every ranged source is a V or I element, every
    triode-by-design name is a MOS, every model is known (checked by `parse`)."""
    kinds = {e.name: e.kind for e in net.elements}
    for name in rg.sources:
        if (name in getattr(rg, "lambdas", {}).values() or name in getattr(rg, "vars", ())
                or name in getattr(rg, "model_exts", {}).values()
                or name.startswith("lnis_")):
            continue                     # a ranged lambda0, model parameter or variable
        if kinds.get(name) not in ("V", "I", "VF"):
            raise NetlistError(name, "ranged in the ranges file but not a V or I element")
    for e in net.elements:
        if e.kind == "D" and e.model not in getattr(rg, "diodes", {}):
            raise NetlistError(e.name, f"diode model {e.model!r} has no [diodes.{e.model}] in "
                               "the ranges file")
    off = getattr(rg, "offset", None)
    if off is not None:                  # spec §16.8: DiffWin terminals (diffWinOk)
        rails = {e.terminals[0] for e in net.elements if e.kind == "V"}
        for k in ("a", "b"):
            nd = getattr(off, k)
            if nd not in net.nodes and nd not in rails and nd != GROUND:
                raise NetlistError(f"spec.offset.{k}", f"{nd!r} is not an unknown node, a "
                                   "V-source node or ground")
        if off.a not in net.nodes and off.b not in net.nodes:
            raise NetlistError("spec.offset", "one of a, b must be an unknown node")
    for nd in getattr(rg, "start", {}):
        if nd not in net.nodes:
            raise NetlistError(f"start.{nd}", "not an unknown node of the netlist")
    for name in getattr(rg, "elem_g", {}):
        if kinds.get(name) != "R":
            raise NetlistError(name, "ranged in [elements] but not an R element")
    for dev, _ in getattr(rg, "dev_off", {}):
        if kinds.get(dev) != "M":
            raise NetlistError(dev, "listed in [devices] but not a MOS element")
    for name in rg.triode_by_design:
        if kinds.get(name) != "M":
            raise NetlistError(name, "listed as triode_by_design but not a MOS element")
    for key in ("ugf", "pm"):
        if getattr(rg, key, None) is None:
            continue
        from . import freq
        if all(c == 0 for row in freq.cap_matrix(net, rg) for c in row) and \
                all(freq.cox_of(rg, pol) == 0 for pol in "np"):
            raise NetlistError(f"spec.{key}", "no capacitance in the netlist: the loop gain "
                               "does not depend on frequency")
