"""Deck front end of `prove`: the project's own reader, with silk as an optional second reader.

The `Netlist` always comes from the project's reader (`load_internal`: the card rules of
`adapt`, exact values from the deck tokens, `netlist.parse`). Nothing else is required. When
silk (`silk.codegen.load_spice`) is available, `load_with_report` also reads the deck through
silk and requires agreement (the checks below); when it is not, the cross-check is skipped and
the returned note says so. `load` requires silk.

silk runs in its own interpreter (`gen/net/silk_worker.py`), chosen by
  1. the environment variable SILK_PYTHON (`none`: no silk, as on a machine without it),
  2. the current interpreter, if `silk.codegen` imports there;
no other location is searched (nothing depends on where silk is checked out);
otherwise `NetlistError("silk is not available: ...")` (a skip under
`second_reader="auto"` when SILK_PYTHON is unset).

What silk is the source of: connectivity, W, L, multiplicity m, the values of R, V, I and C
cards. What it is not: process values (they come from the ranges file).

The decks of specs/net use plain SPICE names (`M1 ... nfet_01v8 W= L=`); silk's sky130 catalog
knows only `XM<name> ... sky130_fd_pr__nfet_01v8` cards. `adapt` writes the silk-dialect deck
from the frozen deck (an in-memory/temporary copy; the file is never modified): the `X` prefix,
the model name from `specs/net/models.toml`, and `mult=` next to `m=`. Everything else is
passed to silk unchanged.

MOS card parameters
  taken:    W, L (plain numbers, micrometres), m (positive integer)
  ignored:  AD, AS, PD, PS (junction geometry; the DC model has no junction devices) and
            nf=1 (a single finger; W is the total width either way)
  rejected: every other parameter (nf>1, delvto, sa, sb, ...) and unit suffixes on W, L, m
Rejected at the card, by name: unmapped model, X (subcircuit) cards, dot cards other than .end,
element kinds other than M R V I C, V with its negative terminal off ground (floating), and
what `netlist.parse` rejects on the rebuilt netlist (bulk of an NMOS off 0, of a PMOS off a
fixed node, a floating node, ...). Anything silk reports as lost (`lossy`, dropped fields,
renamed nets, subcircuit definitions) is an error, and silk's W, L, m must equal the deck's (to 1e-9).

silk hands numbers over as floats. The values used are the deck's own tokens, parsed exactly;
silk's float is a cross-check (relative difference > 1e-9 is an error naming the element), and
so are silk's terminals (d g s b / a b), which must equal the deck card's tokens.
"""
import dataclasses
import hashlib
import importlib.util
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import tomllib
from fractions import Fraction

from . import netlist
from .lean_emit import decimal
from .netlist import NetlistError

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
DEFAULT_MODELS = ROOT / "specs" / "net" / "models.toml"
IGNORED_MOS = ("ad", "as", "pd", "ps")
PLAIN = r"[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?"
TIMEOUT_S = 300


def load_models(path=DEFAULT_MODELS) -> dict:
    """{deck model name: {silk, pol, tech}} and the PDK name, from models.toml."""
    data = tomllib.loads(pathlib.Path(path).read_text())
    models = {}
    for name, m in (data.get("models") or {}).items():
        if set(m) != {"silk", "pol", "tech"} or m["pol"] not in ("n", "p") or m["tech"] != m["pol"]:
            raise NetlistError(name, f"{path}: bad models entry {m!r}")
        models[name] = dict(m)
    return {"pdk": (data.get("pdk") or {}).get("name", "sky130"), "models": models}


NO_SILK = "none"     # SILK_PYTHON=none: behave as on a machine without silk


def silk_python() -> str:
    env = os.environ.get("SILK_PYTHON")
    if env == NO_SILK:
        raise NetlistError("silk", f"silk is not available: SILK_PYTHON={NO_SILK} (silk "
                                   "turned off)")
    if env:
        if not os.access(env, os.X_OK):
            raise NetlistError("silk", f"silk is not available: SILK_PYTHON={env} is not "
                                       "an executable")
        return env
    try:
        if importlib.util.find_spec("silk") is not None:
            import silk.codegen  # noqa: F401
            return sys.executable
    except Exception:
        pass
    # silk is not published: no instruction here (a developer with silk sets SILK_PYTHON, as
    # requirements.txt says)
    raise NetlistError("silk", "silk is not available: optional second deck reader, not "
                               "published")


def available() -> bool:
    try:
        silk_python()
        return True
    except NetlistError:
        return False


def adapt(text: str, models: dict):
    """(silk-dialect deck text, deck cards [(name, kind, geometry or None)], ignored).
    `ignored` lists (element, parameter) pairs dropped silently."""
    out, cards, ignored, names = [], [], [], set()
    for line in netlist.deck_body(text):
        tok = line.split()
        name = tok[0]
        kind = name[0].upper()
        if name.lower() in {x.lower() for x in names}:
            raise NetlistError(name, "duplicate element name (SPICE names are case-insensitive)")
        names.add(name)
        if kind == "X":
            raise NetlistError(name, "subcircuit instances are not supported by this front end "
                                     "(flatten the deck first)")
        if kind == "M":
            if len(tok) < 6:
                raise NetlistError(name, "MOS card needs d g s b model W= L=")
            d, g, s, b, model = tok[1:6]
            if model not in models:
                raise NetlistError(name, f"unmapped model {model!r} (specs/net/models.toml "
                                         f"knows {sorted(models)})")
            kw = {}
            for t in tok[6:]:
                if "=" not in t:
                    raise NetlistError(name, f"unexpected token {t!r}")
                k, v = t.split("=", 1)
                k = k.lower()
                if k in IGNORED_MOS:
                    ignored.append((name, k))
                    continue
                if k not in ("w", "l", "m", "nf"):
                    raise NetlistError(name, f"parameter {k}= changes the device and is not "
                                             "modelled")
                if not re.fullmatch(PLAIN, v):
                    raise NetlistError(name, f"{k}={v}: geometry and m take plain numbers "
                                             "(W, L in micrometres, no unit suffix)")
                if k in kw:
                    raise NetlistError(name, f"{k}= given twice")
                kw[k] = Fraction(v)
            if "w" not in kw or "l" not in kw:
                raise NetlistError(name, "W= and L= are required")
            nf = kw.pop("nf", Fraction(1))
            if nf != 1:
                raise NetlistError(name, f"nf={nf}: multi-finger devices are not modelled")
            mult = kw.get("m", Fraction(1))
            if kw["w"] <= 0 or kw["l"] <= 0 or mult <= 0 or mult.denominator != 1:
                raise NetlistError(name, "W, L must be positive and m a positive integer")
            netlist.geometry_ok(name, kw["w"], kw["l"])
            sk = models[model]["silk"]
            extra = f" m={int(mult)} mult={int(mult)}" if mult != 1 else ""
            out.append(f"X{name} {d} {g} {s} {b} {sk} W={tok_val(tok, 'w')} "
                       f"L={tok_val(tok, 'l')}{extra}")
            cards.append((name, "M", (kw["w"], kw["l"], mult), (d, g, s, b), model))
        elif kind in "RVIC":
            if len(tok) != 4:
                raise NetlistError(name, f"{kind} card needs two nodes and one value")
            if tok[1] == tok[2]:
                raise NetlistError(name, "both terminals on the same node")
            if kind == "V" and tok[2] != netlist.GROUND:
                raise NetlistError(name, "floating voltage source: the negative terminal must "
                                         "be at 0")
            out.append(line)
            cards.append((name, kind, (netlist.parse_number(tok[3], name),),
                          (tok[1], tok[2]), None))
        elif kind == "D":
            # spec §17: `D<name> anode cathode <model> [area]`, the model a [diodes.<model>]
            # table of the ranges file (checked by `netlist.validate_ranges`). Read by the
            # project's reader only: silk is not asked about D cards (`load_with_report`)
            if len(tok) not in (4, 5):
                raise NetlistError(name, "D card needs anode, cathode, model and an optional "
                                         "area")
            if tok[1] == tok[2]:
                raise NetlistError(name, "both terminals on the same node")
            if len(tok) == 5 and not re.fullmatch(PLAIN, tok[4]):
                raise NetlistError(name, f"area {tok[4]!r} is not a plain number")
            area = Fraction(tok[4]) if len(tok) == 5 else Fraction(1)
            if area <= 0:
                raise NetlistError(name, "area must be positive")
            cards.append((name, "D", (area,), (tok[1], tok[2]), tok[3]))
        else:
            raise NetlistError(name, f"unsupported element kind {kind!r} (M, R, V, I, C, D only)")
    return "\n".join(out) + "\n.end\n", cards, ignored


def tok_val(tok, key):
    for t in tok[6:]:
        k, v = t.split("=", 1)
        if k.lower() == key:
            return v
    raise KeyError(key)


def run_worker(deck_text: str, pdk: str, python=None) -> dict:
    python = python or silk_python()
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "deck.sp")
        pathlib.Path(p).write_text(deck_text)
        try:
            r = subprocess.run([python, str(HERE / "silk_worker.py"), p, pdk],
                               capture_output=True, text=True, timeout=TIMEOUT_S)
        except subprocess.TimeoutExpired:
            raise NetlistError("silk", f"silk worker timed out after {TIMEOUT_S} s")
    if r.returncode != 0:
        msg = (r.stderr.strip().splitlines() or ["no message"])[-1].replace(d, "<deck>")
        raise NetlistError("silk", msg)
    try:
        doc = json.loads(r.stdout)
    except ValueError as e:
        raise NetlistError("silk", f"silk worker output is not JSON: {e}")
    if not isinstance(doc, dict) or not isinstance(doc.get("elements"), list):
        raise NetlistError("silk", "silk worker output has no element list")
    return doc


REL_TOL = 1e-9


def agrees(x, exact, element, what) -> Fraction:
    """The deck's exact value, after checking that silk's float is the same number (relative
    difference <= 1e-9). silk's float is a cross-check, never the value used."""
    if isinstance(x, bool) or not isinstance(x, (int, float)):
        raise NetlistError(element, f"silk gave {what} = {x!r}, not a number")
    ex = float(exact)
    if abs(float(x) - ex) > REL_TOL * max(abs(ex), 1e-300) and float(x) != ex:
        raise NetlistError(element, f"silk's {what} = {x!r} differs from the deck's {exact}")
    return Fraction(exact)


def import_deck(text: str, models: dict, pdk: str, python=None):
    """(records of silk's elements in deck order, ignored list)."""
    deck, cards, ignored = adapt(text, models)
    doc = run_worker(deck, pdk, python)
    if doc.get("lossy") or doc.get("dropped"):
        raise NetlistError("silk", f"lossy import: silk dropped fields {doc.get('dropped')}")
    if doc.get("net_spellings"):
        raise NetlistError("silk", f"silk respelled nets: {doc['net_spellings']}")
    if doc.get("definitions"):
        raise NetlistError("silk", "silk found subcircuit definitions")
    els = doc["elements"]
    if len(els) != len(cards):
        raise NetlistError("silk", f"deck has {len(cards)} elements, silk returned {len(els)}")
    lines = []
    try:
        for rec, (cname, ckind, vals, terms, dmodel) in zip(els, cards):
            name = rec["name"]
            if ckind == "M":
                name = name[1:] if isinstance(name, str) and name.startswith("X") else name
            if name != cname or rec["kind"] != ckind:
                raise NetlistError(cname, f"silk returned {rec['kind']} {rec['name']!r} "
                                          "in its place")
            nets = rec["nets"]
            if ckind == "M":
                got = tuple(nets[k] for k in "dgsb")
                if got != tuple(terms):
                    raise NetlistError(cname, f"silk's terminals (d g s b) {got} differ from "
                                              f"the deck's {tuple(terms)}")
                w, l, m = (agrees(rec["params"].get(k), v, cname, k)
                           for k, v in zip(("w", "l", "m"), vals))
                lines.append((cname, "M", terms, rec["silk_model"], rec["polarity"], w, l, m))
                continue
            keys = ("p", "n")
            got = tuple(nets[k] for k in keys)
            if got != tuple(terms):
                raise NetlistError(cname, f"silk's terminals {got} differ from the deck's "
                                          f"{tuple(terms)}")
            if ckind == "R":
                val = agrees(rec["value"], vals[0], cname, "resistance")
            elif ckind == "C":
                val = agrees(rec["value"], vals[0], cname, "capacitance")
            else:
                if rec["extra"]:
                    raise NetlistError(cname, f"source has more than a DC value: "
                                              f"{rec['extra']}")
                val = agrees(rec["dc"], vals[0], cname, "dc value")
            lines.append((cname, ckind, terms, val))
    except (KeyError, TypeError, AttributeError, ValueError) as e:
        raise NetlistError("silk", f"malformed silk worker output: {type(e).__name__} {e}")
    return lines, ignored


def _canonical(cards):
    """Canonical SPICE text of the deck cards (W·m as the total width, exact values)."""
    out = []
    for name, kind, vals, terms, model in cards:
        if kind == "M":
            w, l, m = vals
            out.append(f"{name} {' '.join(terms)} {model} W={decimal(w * m)} L={decimal(l)}")
        elif kind == "D":
            out.append(f"{name} {terms[0]} {terms[1]} {model} {decimal(vals[0])}")
        else:
            out.append(f"{name} {terms[0]} {terms[1]} {decimal(vals[0])}")
    return CANON_TITLE + "\n".join(out) + "\n.end\n"


CANON_TITLE = "* canonical form (project reader)\n"


def _build(canon, path, raw, models):
    net = netlist.parse(canon, str(path), models={k: v["pol"] for k, v in models.items()})
    return dataclasses.replace(net, sha256=hashlib.sha256(raw).hexdigest())


def load_internal(path, models_path=DEFAULT_MODELS):
    """(Netlist, ignored) from the project's own reader alone: the card rules of `adapt`
    (the deck language this front end accepts), exact values from the deck tokens, then
    `netlist.parse` on the canonical text. No silk."""
    cfg = load_models(models_path)
    p = pathlib.Path(path)
    raw = p.read_bytes()
    _, cards, ignored = adapt(raw.decode("utf-8"), cfg["models"])
    return _build(_canonical(cards), p, raw, cfg["models"]), ignored


def load(path, pdk=None, models_path=DEFAULT_MODELS, python=None) -> netlist.Netlist:
    """The flattened `Netlist` of a deck, read by the project's reader and cross-checked by
    silk (silk required). `pdk` defaults to models.toml's."""
    return load_with_report(path, pdk, models_path, python, second_reader="require")[0]


SECOND_READER = ("auto", "require", "off")


def load_with_report(path, pdk=None, models_path=DEFAULT_MODELS, python=None,
                     second_reader="auto"):
    """(Netlist, ignored, note). The Netlist always comes from the project's reader
    (`load_internal`); silk is the second reader. `second_reader`:
      auto     run silk when it is available, else skip it (`note` says which). An explicitly
               set SILK_PYTHON that is not an executable is an error, not a skip;
      require  silk must be available and agree;
      off      do not run silk.
    When silk runs, every check of `import_deck` applies and the Netlist rebuilt from silk's
    report must equal the internal one."""
    if second_reader not in SECOND_READER:
        raise ValueError(f"second_reader must be one of {SECOND_READER}")
    net, ignored = load_internal(path, models_path)
    if second_reader == "off":
        return net, ignored, "silk cross-check: off (--second-reader off)"
    if net.diodes:
        if second_reader == "require":
            raise NetlistError("silk", "the second reader does not read D cards (spec §17); "
                                       "use --second-reader auto or off for a deck with diodes")
        return net, ignored, ("silk cross-check: skipped (the deck has D cards, which silk is "
                              "not asked about); the deck was read by the project's reader only")
    if python is None and second_reader == "auto" and \
            os.environ.get("SILK_PYTHON", NO_SILK) in ("", NO_SILK):
        try:
            python = silk_python()
        except NetlistError as e:
            return net, ignored, (f"silk cross-check: skipped ({e.message}); the deck was read "
                                  "by the project's reader only")
    snet, signored = _load_silk(path, pdk, models_path, python)
    if snet != net or signored != ignored:
        raise NetlistError("silk", "the second reader (silk) and the project's reader disagree "
                                   "on the deck")
    return net, ignored, "silk cross-check: passed (second reader agrees)"


def _load_silk(path, pdk, models_path, python):
    """(Netlist, ignored) rebuilt from silk's report of the deck."""
    cfg = load_models(models_path)
    pdk = pdk or cfg["pdk"]
    models = cfg["models"]
    p = pathlib.Path(path)
    raw = p.read_bytes()
    text = raw.decode("utf-8")
    recs, ignored = import_deck(text, models, pdk, python)
    # model of each MOS: the deck's name (silk reports the PDK name; they must agree)
    deck_models = {}
    for line in netlist._lines(text):
        t = line.split()
        if t and t[0][0].upper() == "M":
            deck_models[t[0]] = t[5]
    out = []
    for r in recs:
        if r[1] == "M":
            name, _, terms, silk_model, pol, w, l, m = r
            mdl = deck_models[name]
            if silk_model != models[mdl]["silk"] or pol != models[mdl]["pol"]:
                raise NetlistError(name, f"silk resolved model {mdl!r} to {silk_model!r} "
                                         f"({pol}), models.toml says {models[mdl]['silk']!r} "
                                         f"({models[mdl]['pol']})")
            out.append(f"{name} {' '.join(terms)} {mdl} W={decimal(w * m)} L={decimal(l)}")
        elif r[1] == "R":
            out.append(f"{r[0]} {r[2][0]} {r[2][1]} {decimal(r[3])}")
        else:
            out.append(f"{r[0]} {r[2][0]} {r[2][1]} {decimal(r[3])}")
    canon = CANON_TITLE + "\n".join(out) + "\n.end\n"
    net = netlist.parse(canon, str(p), models={k: v["pol"] for k, v in models.items()})
    return dataclasses.replace(net, sha256=hashlib.sha256(raw).hexdigest()), ignored
