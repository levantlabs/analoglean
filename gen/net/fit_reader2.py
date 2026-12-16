"""Second reader of a fit file (spec §18.7): reads the fit TOML and the emitted module's `fits`
literal with its own code (tomllib and a regex over the Lean text; nothing from
`devmodels/fit.py`, `vectors.py` or `prove.py`) and compares them value by value, and checks the
fit file's binding to the deck (`deck_sha256`; each card's model, polarity, W and L against the
deck's M cards, read here from the deck text). `problems(...)` returns one line per
disagreement."""
import hashlib
import re
import tomllib
from fractions import Fraction

FIELDS = ("g0", "d0", "b0", "hg", "hd", "hb", "c0", "cg", "cd", "cb", "cgg", "cgd", "cdd", "cgb",
          "cdb", "cbb", "epsI", "epsGm", "epsGds", "epsGmb")
KEYS = ("c0", "c_g", "c_d", "c_b", "c_gg", "c_gd", "c_dd", "c_gb", "c_db", "c_bb")


def _deck_cards(deck_text):
    """{name: (model, W, L)} of the deck's M cards (`M<name> d g s b <model> W= L=`)."""
    out = {}
    for line in deck_text.splitlines():
        t = line.split()
        if t and t[0][0] in "mM" and len(t) >= 6:
            kv = dict(x.split("=", 1) for x in t[6:] if "=" in x)
            kv = {k.upper(): v for k, v in kv.items()}
            out[t[0]] = (t[5], Fraction(kv["W"]), Fraction(kv["L"]))
    return out


def _lean_fits(body):
    """{name: [20 Fractions]} of the module's `def fits` literal."""
    m = re.search(r"^def fits : NetCheck\.FitTable := \[(.*?)\]\n\n", body, re.M | re.S)
    if m is None:
        return None
    out = {}
    for e in re.finditer(r'\("([^"]+)", \[\{(.*?)\}\]\)', m.group(1), re.S):
        vals = {}
        for f in re.finditer(r"(\w+) := \((-?\d+) / (\d+) : Rat\)", e.group(2)):
            vals[f.group(1)] = Fraction(int(f.group(2)), int(f.group(3)))
        out[e.group(1)] = [vals.get(k) for k in FIELDS]
    return out


def problems(fit_path, deck_path, pols, body) -> list:
    """`pols`: deck model name -> 'n'/'p' (the ranges file's [models])."""
    raw = open(fit_path, "rb").read()
    t = tomllib.loads(raw.decode("utf-8"), parse_float=Fraction)
    deck = open(deck_path, "rb").read()
    out = []
    if t.get("deck_sha256") != hashlib.sha256(deck).hexdigest():
        out.append(f"fit file {fit_path}: deck_sha256 is not the deck's sha256")
    cards = _deck_cards(deck.decode("utf-8"))
    lean = _lean_fits(body)
    if lean is None:
        return out + ["the module has no `def fits` literal in the generated form"]
    if list(lean) != list(cards):
        out.append(f"fits names {list(lean)} are not the deck's M cards in order {list(cards)}")
    for nm, (model, w, l) in cards.items():
        F = t.get("device", {}).get(nm)
        if F is None:
            out.append(f"{nm}: no [device.{nm}] in the fit file")
            continue
        c = F.get("card", {})
        if (c.get("model"), c.get("pol"), Fraction(c.get("w", -1)), Fraction(c.get("l", -1))) != \
                (model, pols.get(model), w, l):
            out.append(f"{nm}: the fit file's card {c} is not the deck's ({model}, "
                       f"{pols.get(model)}, W={w}, L={l})")
        want = ([Fraction(x) for x in F["centre"]] + [Fraction(x) for x in F.get("half", t["half"])]
                + [Fraction(F[k]) for k in KEYS] + [Fraction(x) for x in F["eps"]])
        got = lean.get(nm)
        if got != want:
            bad = [k for k, a, b in zip(FIELDS, got or [None] * 20, want) if a != b]
            out.append(f"{nm}: the module's window differs from the fit file at {bad}")
    return out
