"""Generator side of the PVT-box fitted kind (trusted text: the Lean
definitions `Coord`, `CPoly`, `FitDataC`, `FitTableC`; spec §18.8; audit rules A1–A12).

This module writes the fit table of a `device_model = "fitpvt"` module and refuses inputs that
break the audit rules the theorem's meaning rests on. The Lean names the statement and the
checker call use are in LEAN_* below; they follow the trusted text and are fixed when the Lean
definitions land."""
import os
from fractions import Fraction

from . import ranges, vectors
from .devmodels import fitpvt as FP

# Lean names (trusted text §2.2–§2.3; confirmed when the definitions land)
LEAN_DATA = "NetCheck.FitDataC"
LEAN_TABLE = "NetCheck.FitTableC"
LEAN_TEMP, LEAN_EXT = ".temp", ".ext"


def coord_rows(rg, F):
    """`coords : List (Coord nx × ℚ × ℚ)` of one fit: (coordinate, mid, half)."""
    srcs = list(rg.sources)
    out = []
    for c in F["coords"]:
        if c == "T":
            out.append((LEAN_TEMP, FP.T_MID, FP.T_HALF))
        else:
            out.append((f"({LEAN_EXT} {srcs.index(FP._T['ext'][c])})", Fraction(0), Fraction(1)))
    return out


def _q(x) -> str:
    x = Fraction(x)
    return vectors.lrat((x.numerator, x.denominator))


def lean_cpoly(q) -> str:
    """A `CPoly` literal. Every exponent list carries its type (`: List Nat`): untyped, Lean
    postpones each one and a table of this size exceeds the default heartbeats."""
    return "[" + ", ".join(f"(([{', '.join(map(str, e))}] : List Nat), {_q(c)})"
                           for e, c in q) + "]"


def fit_key(rg, F):
    """The content of a fit as the Lean value sees it (copies with equal keys share one def)."""
    return (tuple(coord_rows(rg, F)), tuple(F["g0"]), tuple(F["d0"]), tuple(F["b0"]),
            tuple(F["half"]), tuple((e, tuple(q)) for e, q in F["terms"]), tuple(F["eps"]))


def lean_fit_def(name, nx, rg, F, doc="") -> str:
    """The fit's `CPoly` values, one def each (`<name>_g0`, `_d0`, `_b0`, `_t<j>`; a single
    literal of the whole fit exceeds Lean's default recursion depth), then `name` itself."""
    polys = [(f"{name}_{f}", F[f]) for f in ("g0", "d0", "b0")]
    polys += [(f"{name}_t{j}", q) for j, (_, q) in enumerate(F["terms"])]
    pre = "".join(f"def {nm} : NetCheck.CPoly := {lean_cpoly(q)}\n\n" for nm, q in polys)
    co = ", ".join(f"({c}, {_q(m)}, {_q(h)})" for c, m, h in coord_rows(rg, F))
    terms = ",\n    ".join(f"(({e[0]}, {e[1]}, {e[2]}), {name}_t{j})"
                          for j, (e, _) in enumerate(F["terms"]))
    hg, hd, hb = F["half"]
    eI, eGm, eGds, eGmb = F["eps"]
    return (pre + doc + f"def {name} : {LEAN_DATA} {nx} where\n"
            f"  coords := [{co}]\n"
            f"  g0 := {name}_g0\n  d0 := {name}_d0\n  b0 := {name}_b0\n"
            f"  hg := {_q(hg)}\n  hd := {_q(hd)}\n  hb := {_q(hb)}\n"
            f"  terms := [\n    {terms}]\n"
            f"  epsI := {_q(eI)}\n  epsGm := {_q(eGm)}\n  epsGds := {_q(eGds)}\n"
            f"  epsGmb := {_q(eGmb)}\n")


def lean_fits(net, rg) -> str:
    """One `def fitK` per distinct fit (after its `CPoly` defs), then `fits : FitTableC nx`
    naming every MOS card in deck order (one window per name, rule A7)."""
    nx = len(rg.sources)
    defs, names, out = {}, {}, []
    for e in net.mos:
        F = FP._T["dev"][e.name]
        k = fit_key(rg, F)
        if k not in defs:
            defs[k] = f"fit{len(defs)}"
            from .prove import nc
            who = ", ".join(nc(x.name) for x in net.mos
                            if fit_key(rg, FP._T["dev"][x.name]) == k)
            out.append(lean_fit_def(defs[k], nx, rg, F, f"/-- Fit window of {who} (identical "
                                    "entries share this value). -/\n"))
        names[e.name] = defs[k]
    rows = ",\n  ".join(f"({vectors.lstr(e.name)}, [{names[e.name]}])" for e in net.mos)
    out.append(f"def fits : {LEAN_TABLE} {nx} := [\n  {rows}]\n")
    return "\n".join(out)


def problems(net, rg, claim=None) -> list:
    """The generator's refusals (audit rules A5–A8 on the inputs; table conditions §2.2)."""
    out = []
    why = FP.problems(net)
    if why:
        out.append(why)
    names = [e.name for e in net.mos]
    dup = sorted({x for x in names if names.count(x) > 1})
    if dup:
        out.append(f"A7: repeated MOS card names {dup}")
    why = FP.a5_problems(rg)
    if why:
        out.append(why)
    # A6: mid ± half is the ranges' interval of every coordinate
    srcs = list(rg.sources)
    tlo, thi = Fraction(*rg.t_lo), Fraction(*rg.t_hi)
    if (FP.T_MID - FP.T_HALF, FP.T_MID + FP.T_HALF) != (tlo, thi):
        out.append(f"A6: T mid ± half {FP.T_MID - FP.T_HALF}..{FP.T_MID + FP.T_HALF} K is not the "
                   f"ranges' {tlo}..{thi} K")
    for c, ext in FP._T.get("ext", {}).items():
        if ext not in srcs:
            out.append(f"A6: coordinate {c} has no external parameter {ext} in the ranges")
            continue
        lo, hi = rg.sources[ext]
        if (Fraction(*lo), Fraction(*hi)) != (Fraction(-1), Fraction(1)):
            out.append(f"A6: {ext} is ranged {Fraction(*lo)}..{Fraction(*hi)}, not mid 0 ± half 1")
    # A8: no window reaches vds = 0 (d0 affine: its minimum over the box is at a vertex)
    for nm, F in FP._T.get("dev", {}).items():
        dmin = sum((c if not any(e) else -abs(c)) for e, c in F["d0"])
        if not dmin - F["half"][1] > 0:
            out.append(f"A8: {nm}: min over the box of d0 − hd = {float(dmin - F['half'][1]):.4g} "
                       "is not > 0")
    # A7: the loop-break device is one deck device with no parallel copy (breaking one copy's
    # gate would leave the other copy on the loop)
    g = getattr(rg, "gain", None)
    if g is not None and getattr(g, "kind", "") == "loop":
        brk = [e for e in net.mos if e.name == g.dev]
        if not brk:
            out.append(f"A7: the loop-break device {g.dev} is not a MOS of the deck")
        else:
            twins = [e.name for e in net.mos if e.name != g.dev
                     and (e.terminals, e.model) == (brk[0].terminals, brk[0].model)]
            if twins:
                out.append(f"A7: the loop-break device {g.dev} has parallel copies {twins}; "
                           "break a device with m = 1")
    # A5: the card's polarity reads every coordinate of its fit (montecarlo.spice readers as
    # recorded in [coords].read_by, which audit_pvt recomputes from the hashed file)
    for e in net.mos:
        F = FP._T.get("dev", {}).get(e.name)
        if F is None:
            continue
        for c in F["coords"][1:]:
            rb = FP._T["coords"].get(c, {}).get("read_by", "")
            if e.pol not in rb:
                out.append(f"A5: {e.name} ({e.pol} card) reads {c}, which montecarlo.spice reads "
                           f"only for {rb or 'no'} devices")
    # A5 'nowhere else': the kind stamps only MOS fits, resistors, sources and capacitors
    if net.diodes:
        out.append("A5: the deck has diodes (the PVT-box kind stamps none)")
    if rg.uses_expressions():
        out.append("A5: the ranges use expressions, ranged resistors or device offsets (the "
                   "PVT-box kind stamps no resx, vtOff or betaOff)")
    exts = set(FP._T.get("ext", {}).values())
    if exts & set(rg.deck_sources()):
        out.append(f"A5: process externals {sorted(exts & set(rg.deck_sources()))} are deck sources")
    if exts & set(getattr(rg, "lambdas", {}).values()):
        out.append("A5: a process external is a ranged lambda0")
    # A7: no multiplier (the netlist folds m into W/L, so W = 3.5 m = 2 would read as W = 7)
    for nm in _mult_cards(net):
        out.append(f"A7: {nm} has m= on its card; write copies as separate elements")
    # A7: parallel copies (same terminals and model) carry identical fit entries
    groups = {}
    for e in net.mos:
        groups.setdefault((e.terminals, e.model, e.wl, e.l), []).append(e.name)
    for names_ in groups.values():
        keys = {fit_key(rg, FP._T["dev"][x]) for x in names_ if x in FP._T.get("dev", {})}
        if len(keys) > 1:
            out.append(f"A7: copies {', '.join(names_)} have different fit entries")
    # names printed into the module's comments: identifiers only (delta check 1)
    import re
    bad = sorted({x for x in [e.name for e in net.elements] + list(rg.sources)
                  if not re.fullmatch(r"[A-Za-z0-9_]+", x)})
    if bad:
        out.append(f"element or source names {bad} are not [A-Za-z0-9_]+ (the PVT-box kind prints "
                   "them into comments)")
    if claim is not None and any(nd not in claim.isolation for nd in net.nodes):
        out.append("the claim has no radius for some node")
    return out


def _mult_cards(net):
    """Names of MOS cards of the deck text that carry an `m=` token."""
    import re
    out = []
    for line in open(net.path, encoding="utf-8").read().splitlines():
        tok = line.split()
        if tok and tok[0][:1].upper() == "M" and any(re.fullmatch(r"(?i)m=.*", t) for t in tok[1:]):
            out.append(tok[0])
    return out


# ---------------------------------------------------------------- docstring evidence (rule A11)
def fit_toml():
    """The fit file as parsed from the bytes the table was loaded from (hashed at load)."""
    return FP._T["toml"]


def _rs(q: Fraction) -> str:
    """Exact decimal of q, trailing zeros dropped (num/den when q is not a finite decimal)."""
    q = Fraction(q)
    for k in range(0, 19):
        if (q * 10 ** k).denominator == 1:
            v = q * 10 ** k
            sgn, v = ("-" if v < 0 else ""), abs(int(v))
            whole, frac = divmod(v, 10 ** k)
            return f"{sgn}{whole}" + (f".{frac:0{k}d}".rstrip("0") if k else "")
    return f"{q.numerator}/{q.denominator}"


def _range_words(net, rg):
    tlo = Fraction(*rg.t_lo) - ranges.KELVIN
    thi = Fraction(*rg.t_hi) - ranges.KELVIN
    out = [f"T in [{_rs(tlo)}, {_rs(thi)}] °C"]
    exts = set(FP._T["ext"].values())
    for s, (lo, hi) in rg.sources.items():
        if s in exts:
            continue
        lo, hi = Fraction(*lo), Fraction(*hi)
        el = next((x for x in net.elements if x.name == s), None)
        u = {"V": " V", "I": " µA"}.get(el.kind if el is not None else "", "")
        out.append(f"{s} {_rs(lo)}{u}" if lo == hi else f"{s} in [{_rs(lo)}, {_rs(hi)}]{u}")
    return ", ".join(out)


# Text read from the fit file into the docstring (review I2): identifiers and short phrases from
# a fixed alphabet with no '/', so no field can open or close a Lean comment.
_IDENT = r"[A-Za-z0-9_]+"
_PHRASE = r"[A-Za-z0-9_ .,:;=()*+|<>%±σ°'-]+"
_HEX = r"[0-9a-f]{64}"


def text_problems(t) -> list:
    """Type and alphabet of every fit-file field the docstring prints, and the A11 records
    complete (review I2, I3). '' fields, missing keys and empty rows are refused."""
    import re
    out = []

    def num(path, v):
        import math
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            out.append(f"fit file field {path}: not a number ({v!r})")
        elif not math.isfinite(v):
            out.append(f"fit file field {path}: not a finite number ({v!r})")

    def txt(path, v, pat):
        if not isinstance(v, str) or not re.fullmatch(pat, v):
            out.append(f"fit file field {path}: not text of the allowed alphabet ({v!r})")

    def need(tab, path, keys):
        if not isinstance(tab, dict):
            out.append(f"fit file has no table {path} (rule A11)")
            return False
        miss = [k for k in keys if k not in tab]
        if miss:
            out.append(f"fit file {path} lacks {', '.join(miss)} (rule A11)")
        return not miss

    for k in ("ngspice", "band_rule"):
        txt(k, t.get(k), _PHRASE)
    txt("deck_sha256", t.get("deck_sha256"), _HEX)
    lib = t.get("library")
    if not isinstance(lib, dict) or not lib:
        out.append("fit file has no [library] (rule A11)")
    else:
        for k, v in lib.items():
            txt(f"library key {k!r}", os.path.basename(k), r"[A-Za-z0-9_.]+")
            txt(f"library.{os.path.basename(k)}", v, _HEX)
    if need(t.get("mc"), "[mc]", ("variables",)):
        num("mc.variables", t["mc"]["variables"])
    co = t.get("coords", {})
    for k, c in co.items():
        if isinstance(c, dict):
            txt(f"coords key {k!r}", k, _IDENT)
            num(f"coords.{k}.sigma", c.get("sigma"))
            txt(f"coords.{k}.read_by", c.get("read_by"), r"n|p|np")
            txt(f"coords.{k}.external", c.get("external"), _IDENT)
    for key in ("dropped", "inert"):
        v = co.get(key, [])
        if not isinstance(v, list):
            out.append(f"fit file field coords.{key}: not a list")
            continue
        for x in v:
            txt(f"coords.{key}", x, _IDENT)
    if need(t.get("box"), "[box]", ("draws", "inside", "kept")):
        for k in ("draws", "inside", "kept"):
            num(f"box.{k}", t["box"][k])
    cr = t.get("corners")
    if need(cr, "[corners]", ("source", "w_um", "l_um", "temp_c", "bias", "fit_sigma",
                              "fit_vars", "fit_temps_c", "fit_method", "miss_pct",
                              "no_fit_within_pct", "no_fit_within", "explanation", "rows")):
        for k in ("w_um", "l_um", "temp_c", "fit_sigma", "no_fit_within_pct"):
            num(f"corners.{k}", cr[k])
        for k in ("source", "bias", "fit_method", "explanation"):
            txt(f"corners.{k}", cr[k], _PHRASE)
        kept_ = {k for k, c in co.items() if isinstance(c, dict)}
        fv = cr["fit_vars"]
        if not isinstance(fv, list) or not fv:
            out.append("fit file field corners.fit_vars: not a non-empty list (rule A11)")
        else:
            for x in fv:
                txt("corners.fit_vars", x, _IDENT)
            other = [x for x in fv if isinstance(x, str) and x not in kept_
                     and x not in co.get("dropped", [])]
            if other:
                out.append(f"fit file field corners.fit_vars: {other} are neither coordinates nor "
                           "dropped variables")
        ft = cr["fit_temps_c"]
        if not isinstance(ft, list) or not ft:
            out.append("fit file field corners.fit_temps_c: not a non-empty list (rule A11)")
        else:
            for x in ft:
                num("corners.fit_temps_c", x)
        mp = cr["miss_pct"]
        if not isinstance(mp, dict) or set(mp) != {"ss", "ff", "sf", "fs"}:
            out.append("fit file field corners.miss_pct: needs exactly ss, ff, sf, fs (rule A11)")
        else:
            for k, v in mp.items():
                num(f"corners.miss_pct.{k}", v)
        if not isinstance(cr["no_fit_within"], list) or any(
                not isinstance(x, str) or x not in ("ss", "ff", "sf", "fs")
                for x in cr["no_fit_within"]):
            out.append("fit file field corners.no_fit_within: a list of ss, ff, sf, fs")
        rows = cr["rows"]
        if not isinstance(rows, list) or not rows:
            out.append("fit file field corners.rows: empty (rule A11)")
        else:
            for j, r in enumerate(rows):
                if not need(r, f"corners.rows.{j}", ("card", "kind", "n_ua", "n_pct", "p_ua",
                                                     "p_pct")):
                    continue
                txt(f"corners.rows.{j}.card", r["card"], _PHRASE)
                txt(f"corners.rows.{j}.kind", r["kind"], r"corner|mc")
                for k in ("n_ua", "n_pct", "p_ua", "p_pct"):
                    num(f"corners.rows.{j}.{k}", r[k])
            if not any(isinstance(r, dict) and r.get("kind") == "corner" for r in rows):
                out.append("fit file field corners.rows: no corner card (rule A11)")
    return out


def _g(x) -> str:
    """A fit-file number as printed (its TOML value; checked to be a number)."""
    return f"{x:g}" if isinstance(x, float) else str(x)


def evidence_words(t, rg) -> list:
    """The docstring's evidence paragraphs, every figure read from the fit file (rule A11);
    `text_problems(t)` must be empty."""
    srcs = list(rg.sources)
    co = [f"{k} (.ext {srcs.index(c['external'])}; σ {_g(c['sigma'])}; read by "
          f"{' and '.join(c['read_by'])})"
          for k, c in t["coords"].items() if isinstance(c, dict)]
    box, cr = t["box"], t["corners"]
    libs = ", ".join(f"{os.path.basename(k)} {v[:12]}" for k, v in t["library"].items())
    mp = cr["miss_pct"]
    un = [c for c in ("ss", "ff", "sf", "fs") if c in cr["no_fit_within"]]
    fv = cr["fit_vars"]
    nk = sum(1 for x in fv if isinstance(t["coords"].get(x), dict))
    nd = len(fv) - nk
    tl = [_g(x) for x in cr["fit_temps_c"]]
    temps = ", ".join(tl[:-1]) + " and " + tl[-1] if len(tl) > 1 else tl[0]

    def row(r):
        return (f"{r['card']}: n {_g(r['n_ua'])} µA ({r['n_pct']:+.2f} % vs tt), "
                f"p {_g(r['p_ua'])} µA ({r['p_pct']:+.2f} % vs tt)")
    corner_rows = "; ".join(row(r) for r in cr["rows"] if r["kind"] == "corner")
    mc_rows = "; ".join(row(r) for r in cr["rows"] if r["kind"] == "mc")
    kept = box["kept"]
    out = [
        "Process coordinates of the theorem (Lean sees one real number in [-1, 1] per "
        "coordinate, an external parameter; x = value / 3σ of the foundry Monte Carlo "
        f"variable; σ is the AGAUSS σ in critical.spice, in that file's units): "
        f"{', '.join(co)}. Dropped (measured; not coordinates of the theorem; their "
        f"effect enters the bands): {', '.join(t['coords'].get('dropped', [])) or 'none'}. Read "
        "by the model but inert on this deck: "
        f"{', '.join(t['coords'].get('inert', [])) or 'none'}.",
        "Evidence, not proof: the bands are a hypothesis supported by finite sampling. They were "
        f"checked only at finite ngspice samples ({t['ngspice']}; library files {libs}, sha256 "
        "prefixes, full hashes in the fit file) of the foundry Monte Carlo model; they are not "
        "proven bounds. The bands were set from the same samples they are checked against: the "
        f"rule `{t['band_rule']}` takes the maximum over every sample set, the held-out sets "
        "included, so no independent set remains.",
        "The box is a worst-case box, not a probability statement and not a yield figure: of "
        f"{_g(box['draws'])} seeded Gaussian draws of all {_g(t['mc']['variables'])} Monte Carlo "
        f"variables, {_g(box['inside'])} had their {_g(kept)} kept "
        f"coordinate{'s' if kept != 1 else ''} inside the box.",
        "Corner cards are not inside the theorem. A fit of each corner card by the "
        f"{nk} coordinates" + (f" and the {nd} dropped variables" if nd else "") + ", each "
        f"within ±{_g(cr['fit_sigma'])}σ, found by an iterative optimiser from one start "
        f"({cr['fit_method']}; it need not find the best fit) on "
        f"the cards' windows at {temps} °C, misses ss by up to {_g(mp['ss'])} %, ff by up to "
        f"{_g(mp['ff'])} %, sf by up to {_g(mp['sf'])} % and fs by up to {_g(mp['fs'])} % "
        "(maximum over cards and over I, gm, gds, gmb)"
        + (f"; the best fit over the {nk} coordinates alone cannot miss by less than the best fit "
           f"over all {nk + nd}; neither best fit is known." if nd else ".")
        + (f" For {' and '.join(un)} no fit within {_g(cr['no_fit_within_pct'])} % was found "
           "(our threshold; found by that optimiser, not a proof). An explanation, not a "
           "measurement: "
           f"{cr['explanation']}." if un else "")
        + f" Drain current of a single W = {_g(cr['w_um'])} µm, L = {_g(cr['l_um'])} µm device "
        f"at {_g(cr['temp_c'])} °C ({cr['bias']}): {corner_rows}."
        + (f" Monte Carlo rows, not corner cards: {mc_rows}." if mc_rows else ""),
    ]
    return out


# ---------------------------------------------------------------- write-time checks
def banned_words_problems(paras) -> list:
    """Words acceptance refuses in a certificate module (scripts/acceptance.sh,
    certs_no_banned_words; Lean keywords such as `local`, `open`, `prefix`), in the evidence text."""
    import re
    src = open(os.path.join(vectors.ROOT, "scripts", "acceptance.sh"),
               encoding="utf-8").read()
    m = re.search(r'certs_no_banned_words\(\) \{.*?(?:grep -rnwE|word_grep) "([^"]+)"', src, re.S)
    if m is None:
        return ["cannot read the banned-word list of scripts/acceptance.sh"]
    rx = re.compile(r"(?<![A-Za-z0-9_])(?:" + m.group(1) + r")(?![A-Za-z0-9_])")
    hits = sorted({h.group(0) for p in paras for h in rx.finditer(p)})
    return [f"the evidence text contains words acceptance refuses: {hits}"] if hits else []


def write_problems(net, rg, rg_path, claim=None) -> list:
    """Refusals at writing a module (review I3, I4, Q4): the A5-A8 refusals, the fit-file text
    and A11 records, the deck binding, the fit file being the ranges' [fit] file and unchanged
    since it was loaded, and every input inside the repository."""
    import hashlib
    out = problems(net, rg, claim) + text_problems(fit_toml())
    if not out:
        out += banned_words_problems(evidence_words(fit_toml(), rg) + [_range_words(net, rg)])
    path = FP._T["path"]
    root = os.path.realpath(FP.ROOT)
    for what, p in (("deck", net.path), ("ranges", rg_path), ("fit file", path)):
        rp = os.path.realpath(p)
        if os.path.commonpath([rp, root]) != root:
            out.append(f"the {what} {p} is outside the repository {FP.ROOT}")
    if os.path.isabs(rg.fit_file):
        out.append(f"the ranges' [fit] file {rg.fit_file} is not a path from the repository root")
    if os.path.realpath(path) != os.path.realpath(os.path.join(FP.ROOT, rg.fit_file)):
        out.append(f"the loaded fit file {path} is not the ranges file's [fit] file {rg.fit_file}")
    try:
        with open(path, "rb") as f:
            now = hashlib.sha256(f.read()).hexdigest()
    except OSError:
        now = None
    if now != FP._T["sha256"]:
        out.append(f"the fit file {path} changed since it was loaded")
    with open(net.path, "rb") as f:
        dsha = hashlib.sha256(f.read()).hexdigest()
    if fit_toml().get("deck_sha256") != dsha:
        out.append(f"the fit file's deck_sha256 is not the sha256 of {net.path} (the fit was made "
                   "for another deck)")
    return out


# ---------------------------------------------------------------- second reader (review I3)
def second_reader(body, fit_path, names, rg) -> list:
    """Read the written `fits` back from the module text with its own parser and compare every
    value with the fit file read afresh (tomllib, exact decimals): the `fits` rows in deck
    order, and per card coords, g0, d0, b0, half-widths, terms and bands. Independent of the
    writer: no shared code beyond the standard library."""
    import re
    import tomllib
    out = []
    with open(fit_path, "rb") as f:
        t = tomllib.load(f)
    rat = r"\((-?\d+) / (\d+) : Rat\)"

    def q(m):
        return Fraction(int(m[0]), int(m[1]))

    polys = {}
    for m in re.finditer(r"^def (\w+) : NetCheck\.CPoly := \[(.*)\]$", body, re.M):
        polys[m.group(1)] = [(tuple(int(x) for x in e.split(",") if x.strip()), q((a, b)))
                             for e, a, b in re.findall(r"\(\(\[([0-9, ]*)\] : List Nat\), "
                                                       + rat + r"\)", m.group(2))]
    fits = {}
    for m in re.finditer(r"^def (\w+) : NetCheck\.FitDataC \d+ where\n((?:  .*\n)+)", body, re.M):
        fits[m.group(1)] = m.group(2)
    rows = re.search(r"^def fits : NetCheck\.FitTableC \d+ := \[\n((?:  .*\n?)+?)\]", body, re.M)
    if rows is None:
        return ["second reader: no `fits` definition"]
    got = re.findall(r'\("((?:[^"\\]|\\.)*)", \[(\w+)\]\)', rows.group(1))
    if [n for n, _ in got] != list(names):
        out.append(f"second reader: fits names {[n for n, _ in got]} are not the deck's {list(names)}")
    dec = lambda x: Fraction(str(x))
    for nm, d in got:
        F = t["device"].get(nm)
        txt = fits.get(d)
        if F is None or txt is None:
            out.append(f"second reader: {nm}: no fit file entry or no def {d}")
            continue

        def field(k):
            m = re.search(rf"^  {k} := (.*)$", txt, re.M)
            return m.group(1) if m else ""

        def poly(ref):
            return polys.get(ref.strip())

        want = lambda P: [(tuple(e), dec(c)) for e, c in P]
        for k in ("g0", "d0", "b0"):
            if poly(field(k)) != want(F[k]):
                out.append(f"second reader: {nm}: {k} differs from the fit file")
        for k, v in zip(("hg", "hd", "hb"), F["half"]):
            if [q(m) for m in re.findall(rat, field(k))] != [dec(v)]:
                out.append(f"second reader: {nm}: {k} differs from the fit file")
        for k, v in zip(("epsI", "epsGm", "epsGds", "epsGmb"), F["eps"]):
            if [q(m) for m in re.findall(rat, field(k))] != [dec(v)]:
                out.append(f"second reader: {nm}: {k} differs from the fit file")
        tm = re.search(r"^  terms := \[\n((?:    .*\n)+?)  epsI", txt, re.M)
        terms = re.findall(r"\(\((\d+), (\d+), (\d+)\), (\w+)\)", tm.group(1) if tm else "")
        wt = [(tuple(e), want(P)) for e, P in F["terms"]]
        gt = [((int(a), int(b), int(c)), poly(r)) for a, b, c, r in terms]
        if gt != wt:
            out.append(f"second reader: {nm}: terms differ from the fit file")
        cos = re.findall(r"\((\.temp|\(\.ext (\d+)\)), " + rat + ", " + rat + r"\)", field("coords"))
        got_c = [("T" if c == ".temp" else int(k), q((a, b)), q((c2, d2)))
                 for c, k, a, b, c2, d2 in cos]
        want_c = []
        for c in F["coords"]:            # expected from the fit file and the ranges' intervals
            if c == "T":
                lo, hi = Fraction(*rg.t_lo), Fraction(*rg.t_hi)
                want_c.append(("T", (lo + hi) / 2, (hi - lo) / 2))
            else:
                ext = t["coords"][c]["external"]
                lo, hi = (Fraction(*x) for x in rg.sources[ext])
                want_c.append((list(rg.sources).index(ext), (lo + hi) / 2, (hi - lo) / 2))
        if got_c != want_c:
            out.append(f"second reader: {nm}: coords {got_c} are not the fit file's coordinates "
                       f"over the ranges {want_c}")
    return out
