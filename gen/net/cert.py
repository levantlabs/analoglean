"""Certificate reading and the cover check (docs/net-checker-spec.md §7, §8).

The certificate reader is in use; the cover check here (`check_cover`, `check_cover_parallel`)
belongs to the DEPRECATED Python integer checker and decides nothing (pyref.py): `cli check`
sends every leaf to the Lean checker executable (leanexe.cover_for_claim).
Integer-only and independent of the search: this module, check.py, affine.py, fixed.py,
netlist.py, ranges.py and leanexe.py are everything `python -m gen.net.cli check` imports. It imports no float
or numpy code. Every number that reaches the checker from JSON is a decimal string parsed to
an int, or a JSON integer checked with `type(x) is int`; JSON floats, NaN and Infinity are
rejected by the parser.
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import json
import multiprocessing as mp
import os
import re
import time

from . import check
from .fixed import D

FORMAT = "analoglean-net-cert/1"
GAIN_FORMAT = "analoglean-net-gain-cert/1"     # spec §8.3: ranges file with [spec.gain]
FORCED_FORMAT = "analoglean-net-forced-cert/1"  # spec §12.8: ranges file with [solve]


def format_for(rg) -> str:
    if rg.solve is not None:
        return FORCED_FORMAT
    return FORMAT if rg.gain is None else GAIN_FORMAT
HEADER_KEYS = {"format", "D", "q", "eta", "rule", "aux", "quad", "netlist_sha256",
               "ranges_sha256", "params", "nodes", "root", "tree", "search"}
REQUIRED_KEYS = HEADER_KEYS - {"search"}
_DEC = re.compile(r"-?(0|[1-9][0-9]*)")

# Limits (spec §8): a second implementation must stop at the same places.
MAX_DIGITS = 40          # digits per number (decimal string or JSON integer), sign excluded
MAX_JSON_DEPTH = 512     # nesting of arrays/objects in one JSON file
MAX_TREE_DEPTH = 200     # splits on any root-to-leaf path, across part files
MAX_PART_DEPTH = 32      # part files nested inside part files (a part that is already open on
                         # the current path, i.e. a cycle, is rejected regardless)
_TOKENS = re.compile(r'"(?:[^"\\]|\\.)*"|[\[\]{}]')
_PART = re.compile(r"[A-Za-z0-9_.\-]+(/[A-Za-z0-9_.\-]+)*")


class CertError(Exception):
    """Malformed or mismatching certificate (the check fails; nothing is proven)."""


# ------------------------------------------------------------------ strict JSON

def _no_constant(name):
    raise CertError(f"JSON constant {name} is not allowed")


def _no_float(s):
    raise CertError(f"JSON number {s} is not an integer (numbers are decimal strings)")


def _pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise CertError(f"duplicate JSON key {k!r}")
        d[k] = v
    return d


def _int(s):
    if len(s.lstrip("-")) > MAX_DIGITS:
        raise CertError(f"JSON integer with more than {MAX_DIGITS} digits")
    return int(s)


def json_depth(text: str) -> int:
    """Maximum nesting of [ and { outside strings (a bracket inside a string is skipped)."""
    depth = best = 0
    for m in _TOKENS.finditer(text):
        t = m.group()
        if t in "[{":
            depth += 1
            best = max(best, depth)
        elif t in "]}":
            depth -= 1
    return best


def loads(text: str):
    if json_depth(text) > MAX_JSON_DEPTH:
        raise CertError(f"JSON nesting deeper than {MAX_JSON_DEPTH}")
    try:
        return json.loads(text, parse_constant=_no_constant, parse_float=_no_float,
                          parse_int=_int, object_pairs_hook=_pairs)
    except RecursionError:
        raise CertError("JSON nesting too deep") from None


def load_file(path):
    try:
        with open(path, "rb") as f:
            raw = f.read()
        return loads(raw.decode("utf-8"))
    except CertError:
        raise
    except (OSError, UnicodeDecodeError, ValueError) as e:
        raise CertError(f"{path}: cannot read JSON ({e})") from None


def dec(x, what: str) -> int:
    """A decimal string -> int (exactly the pattern -?(0|[1-9][0-9]*))."""
    if type(x) is not str or not _DEC.fullmatch(x):
        raise CertError(f"{what}: expected a decimal integer string, got {x!r:.60}")
    if len(x.lstrip("-")) > MAX_DIGITS:
        raise CertError(f"{what}: more than {MAX_DIGITS} digits")
    return int(x)


def dec_list(xs, n, what):
    if type(xs) is not list or (n is not None and len(xs) != n):
        raise CertError(f"{what}: expected a list of {n} decimal strings")
    return [dec(x, what) for x in xs]


# ------------------------------------------------------------------ header

def is_normative(rule, aux, quad) -> bool:
    return (rule, aux, quad) == check.NORMATIVE


def parse_header(doc, net, rg, allow_non_normative=False) -> check.Settings:
    """Validate every header field (spec §8) and return the Settings it names."""
    if type(doc) is not dict:
        raise CertError("certificate is not a JSON object")
    keys = set(doc)
    if keys - HEADER_KEYS:
        raise CertError(f"unknown header fields {sorted(keys - HEADER_KEYS)}")
    if REQUIRED_KEYS - keys:
        raise CertError(f"missing header fields {sorted(REQUIRED_KEYS - keys)}")
    want = format_for(rg)
    if doc["format"] != want:
        kind = ("with [solve]" if rg.solve is not None else
                f"{'with' if rg.gain is not None else 'without'} [spec.gain]")
        raise CertError(f"format must be {want!r} for this ranges file ({kind})")
    if dec(doc["D"], "D") != D:
        raise CertError(f"D must be {D}")
    for key, const in (("q", check.Q), ("eta", check.ETA)):
        v = doc[key]
        if (type(v) is not list or len(v) != 2 or not all(type(x) is int for x in v)
                or tuple(v) != const):
            raise CertError(f"{key} must be [{const[0]}, {const[1]}] (a constant of the check), "
                            f"got {v!r}")
    if type(doc["rule"]) is not str or doc["rule"] not in check.affine.RULES:
        raise CertError(f"rule must be one of {list(check.affine.RULES)}")
    for key in ("aux", "quad"):
        if type(doc[key]) is not bool:
            raise CertError(f"{key} must be true or false, got {doc[key]!r}")
    for key, want in (("netlist_sha256", net.sha256), ("ranges_sha256", rg.sha256)):
        if type(doc[key]) is not str or doc[key] != want:
            raise CertError(f"{key} differs: the certificate was made for another file")
    if doc["params"] != rg.param_names:
        raise CertError("parameter order differs from the ranges file")
    if doc["nodes"] != net.nodes:
        raise CertError("node order differs from the netlist")
    root = doc["root"]
    if type(root) is not list or len(root) != len(rg.param_names):
        raise CertError("root must list one [lo, hi] per parameter")
    root = [tuple(dec_list(b, 2, "root")) for b in root]
    if root != [tuple(b) for b in check.root_box(net, rg)]:
        raise CertError("root box differs from the ranges file (temperature slice: give the "
                        "same --t-slice as the search)")
    if "search" in doc:
        s = doc["search"]
        if type(s) is not dict or not all(type(v) in (str, int, bool) for v in s.values()):
            raise CertError("search must be an object of strings, integers and booleans")
    st = check.Settings(rule=doc["rule"], aux=doc["aux"], quad=doc["quad"])
    if not is_normative(st.rule, st.aux, st.quad) and not allow_non_normative:
        raise CertError(f"variant rule={st.rule} aux={st.aux} quad={st.quad} is not the normative "
                        "check (spec §10); use --allow-non-normative for measurements")
    return st


# ------------------------------------------------------------------ tree

def tree_from_json(js, path="t"):
    """JSON node -> tree node; leaf entries as ints (shapes are checked by check_leaf)."""
    if type(js) is not dict or len(js) == 0:
        raise CertError(f"{path}: tree node must be a non-empty object")
    keys = set(js)
    if keys == {"leaf"}:
        l = js["leaf"]
        if type(l) is not dict or set(l) - {"gain"} != {"c0", "S", "C", "w", "regions"}:
            raise CertError(f"{path}: leaf must have exactly c0, S, C, w, regions (and gain "
                            "with a gain spec)")
        mat = lambda rows, what: ([dec_list(r, None, what) for r in rows]
                                  if type(rows) is list else _bad(path, what))
        regions = l["regions"]
        if type(regions) is not dict or not all(type(k) is str and type(v) is str
                                                for k, v in regions.items()):
            raise CertError(f"{path}: regions must map device names to strings")
        gd = None
        if "gain" in l:     # spec §9.7; whether it must be present is checked per leaf (§9.6)
            from .gain import GainData
            g = l["gain"]
            if type(g) is not dict or set(g) != {"C", "x", "w"}:
                raise CertError(f"{path}: gain must have exactly C, x, w")
            gd = GainData(C=mat(g["C"], f"{path}.gain.C"), x=dec_list(g["x"], None,
                                                                      f"{path}.gain.x"),
                          w=dec_list(g["w"], None, f"{path}.gain.w"))
        return {"leaf": check.Leaf(box=None, c0=dec_list(l["c0"], None, f"{path}.c0"),
                                   S=mat(l["S"], f"{path}.S"), C=mat(l["C"], f"{path}.C"),
                                   w=dec_list(l["w"], None, f"{path}.w"), regions=dict(regions),
                                   gain=gd)}
    if keys == {"open"}:
        if type(js["open"]) is not list:
            raise CertError(f"{path}: open must be a list")
        return {"open": [tuple(dec_list(b, 2, f"{path}.open")) for b in js["open"]]}
    if keys == {"part"}:
        p = js["part"]
        if (type(p) is not str or not _PART.fullmatch(p)
                or any(c in (".", "..") for c in p.split("/"))):
            raise CertError(f"{path}: part must be a relative path without '.' or '..' parts")
        return {"part": p}
    if keys == {"split", "lo", "hi"}:
        sp = js["split"]
        if type(sp) is not dict or set(sp) != {"param", "at"} or type(sp["param"]) is not str:
            raise CertError(f"{path}: split must have exactly param (string) and at")
        return {"split": {"param": sp["param"], "at": dec(sp["at"], f"{path}.split.at")},
                "lo": tree_from_json(js["lo"], path + "0"),
                "hi": tree_from_json(js["hi"], path + "1")}
    raise CertError(f"{path}: unknown tree node with keys {sorted(keys)}")


def _bad(path, what):
    raise CertError(f"{path}: {what} must be a list of rows")


def tree_to_json(tree):
    if "leaf" in tree:
        lf = tree["leaf"]
        out = {"c0": [str(v) for v in lf.c0], "S": [[str(v) for v in r] for r in lf.S],
               "C": [[str(v) for v in r] for r in lf.C], "w": [str(v) for v in lf.w],
               "regions": lf.regions}
        gd = getattr(lf, "gain", None)
        if gd is not None:
            out["gain"] = {"C": [[str(v) for v in r] for r in gd.C], "x": [str(v) for v in gd.x],
                           "w": [str(v) for v in gd.w]}
        return {"leaf": out}
    if "open" in tree:
        return {"open": [[str(a), str(b)] for a, b in tree["open"]]}
    if "part" in tree:
        return {"part": tree["part"]}
    return {"split": {"param": tree["split"]["param"], "at": str(tree["split"]["at"])},
            "lo": tree_to_json(tree["lo"]), "hi": tree_to_json(tree["hi"])}


def write(path, net, rg, tree, settings=None, extra=None):
    """Write a certificate; part references must already be relative to its directory.
    `extra` (search statistics) is stored with every value as a string, int or bool."""
    st = settings or check.Settings()
    doc = {"format": format_for(rg), "D": str(D), "q": list(check.Q), "eta": list(check.ETA),
           "rule": st.rule, "aux": st.aux, "quad": st.quad,
           "netlist_sha256": net.sha256, "ranges_sha256": rg.sha256,
           "params": rg.param_names, "nodes": net.nodes,
           "root": [[str(a), str(b)] for a, b in check.root_box(net, rg)],
           "tree": tree_to_json(tree)}
    if extra:
        doc["search"] = {k: v if type(v) in (str, int, bool) else str(v) for k, v in extra.items()}
    with open(path, "w") as f:
        json.dump(doc, f)


def read(path, net, rg, allow_non_normative=False):
    """(tree, settings, base): the header validated, the top tree parsed; parts stay
    references (relative to base = the certificate's directory) and are read by the cover
    check."""
    doc = load_file(path)
    st = parse_header(doc, net, rg, allow_non_normative)
    tree = tree_from_json(doc["tree"])
    return tree, st, os.path.dirname(os.path.abspath(path))


# ------------------------------------------------------------------ cover

def iter_leaves(rg, tree, box, path="", base=None, open_parts=()):
    """check.iter_leaves, reading `part` nodes (relative to base) on the way. A part that
    cannot be read or parsed, a part cycle, part nesting deeper than MAX_PART_DEPTH and a path
    with more than MAX_TREE_DEPTH splits each yield (path, None, reason): a failure of the
    cover at that node. `open_parts` are the part files open on the current path."""
    if "part" in tree:
        ref = tree["part"]
        if base is None:
            yield path, None, "part reference without a certificate directory"
            return
        if ref in open_parts:
            yield path, None, f"part {ref}: part cycle (already open on this path)"
            return
        if len(open_parts) >= MAX_PART_DEPTH:
            yield path, None, f"part {ref}: parts nested deeper than {MAX_PART_DEPTH}"
            return
        try:
            sub = tree_from_json(load_file(os.path.join(base, ref)), "t" + path)
        except (CertError, RecursionError) as e:
            yield path, None, f"part {ref}: {e if isinstance(e, CertError) else 'too deep'}"
            return
        yield from iter_leaves(rg, sub, box, path, base, open_parts + (ref,))
        return
    if "split" not in tree:
        yield from check.iter_leaves(rg, tree, box, path)
        return
    if len(path) >= MAX_TREE_DEPTH:
        yield path, None, f"more than {MAX_TREE_DEPTH} splits on one path"
        return
    for p, b, l in check.iter_leaves(rg, {"split": tree["split"], "lo": {"leaf": 0},
                                          "hi": {"leaf": 1}}, box, path):
        if b is None:
            yield p, None, l
            return
        yield from iter_leaves(rg, tree["lo"] if l == 0 else tree["hi"], b, p, base, open_parts)


# ------------------------------------------------------------------ claim (spec §4.4, §8.2)

CLAIM_FORMAT = "analoglean-net-claim/1"
_DECIMAL = re.compile(r"-?(0|[1-9][0-9]*)(\.[0-9]+)?")


def decimal(x, what):
    """An exact decimal string -> (num, 10^k)."""
    if type(x) is not str or not _DECIMAL.fullmatch(x):
        raise CertError(f"{what}: expected an exact decimal string, got {x!r:.60}")
    digits = x.lstrip("-").replace(".", "")
    if len(digits) > MAX_DIGITS:
        raise CertError(f"{what}: more than {MAX_DIGITS} digits")
    k = len(x.split(".")[1]) if "." in x else 0
    return int(x.replace(".", "")), 10 ** k


def read_claim(path, net, rg) -> check.Claim:
    doc = load_file(path)
    if type(doc) is not dict or set(doc) != {"format", "netlist_sha256", "ranges_sha256", "nodes",
                                             "root", "windows", "isolation"}:
        raise CertError("claim: fields must be exactly format, netlist_sha256, ranges_sha256, "
                        "nodes, root, windows, isolation")
    if doc["format"] != CLAIM_FORMAT:
        raise CertError(f"claim: format must be {CLAIM_FORMAT!r}")
    if doc["netlist_sha256"] != net.sha256 or doc["ranges_sha256"] != rg.sha256:
        raise CertError("claim: made for another netlist or ranges file")
    if doc["nodes"] != net.nodes:
        raise CertError("claim: node list differs from the netlist")
    root = doc["root"]
    if (type(root) is not list or len(root) != len(rg.param_names)
            or [tuple(dec_list(b, 2, "claim root")) for b in root]
            != [tuple(b) for b in check.root_box(net, rg)]):
        raise CertError("claim: root box differs (temperature slice?)")
    win, iso = doc["windows"], doc["isolation"]
    wn, iname = check.claim_names(net, rg)
    if type(win) is not dict or type(iso) is not dict or set(win) != set(wn) \
            or set(iso) != set(iname):
        raise CertError("claim: windows and isolation must name exactly the unknown nodes")
    windows = {}
    for nd in wn:
        v = win[nd]
        if type(v) is not list or len(v) != 2:
            raise CertError(f"claim: {nd}: window must be [lo, hi]")
        windows[nd] = (decimal(v[0], f"claim {nd} lo"), decimal(v[1], f"claim {nd} hi"))
    isolation = {nd: decimal(iso[nd], f"claim {nd} radius") for nd in iname}
    claim = check.Claim(windows=windows, isolation=isolation)
    why = check.claim_structure(net, claim, rg)
    if why:
        raise CertError(why)
    return claim


def _dec_str(num: int, k: int) -> str:
    sign, num = ("-" if num < 0 else ""), abs(num)
    return f"{sign}{num // 10**k}.{num % 10**k:0{k}d}"


def claim_from_cover(net, rg, cr: check.CoverResult) -> dict:
    """The claim JSON document of a passing cover (spec §7): windows outward to 0.1 mV,
    radii down to 1 µV."""
    step_w, step_r = D // 10**4, D // 10**6
    windows, isolation = {}, {}
    wn, iname = check.claim_names(net, rg)
    for nd in wn:
        L, H = cr.windows[nd]
        windows[nd] = [_dec_str(L // step_w, 4), _dec_str(-((-H) // step_w), 4)]
    for nd in iname:
        isolation[nd] = _dec_str(cr.isolation[nd] // step_r, 6)
    return {"format": CLAIM_FORMAT, "netlist_sha256": net.sha256, "ranges_sha256": rg.sha256,
            "nodes": net.nodes, "root": [[str(a), str(b)] for a, b in check.root_box(net, rg)],
            "windows": windows, "isolation": isolation}


def write_claim(path, doc):
    with open(path, "w") as f:
        json.dump(doc, f, indent=1)


def _check_items(net, rg, items, settings, cr, claim=None):
    for path, box, leaf in items:
        if box is None:
            cr.ok = False
            cr.failures.append((path, leaf))
            continue
        lf = check.Leaf(box=box, c0=leaf.c0, S=leaf.S, C=leaf.C, w=leaf.w, regions=leaf.regions,
                        gain=leaf.gain)
        res = check.check_leaf(net, rg, lf, settings, claim)
        if not res.ok:
            cr.ok = False
            cr.leaves += 1
            cr.ops += res.ops
            cr.failures.append((path, res.reason))
        else:
            check.merge_leaf_result(cr, res)


@_pyref_entry
def check_cover(net, rg, tree, settings=None, root=None, base=None,
                claim=None) -> check.CoverResult:
    """Sequential cover check (spec §7), part files included; the claim, if given, is
    verified on every leaf (spec §6.8)."""
    from . import routing as _routing
    _routing.require_reference("check_cover")
    cr = check.CoverResult(ok=True)
    if claim is not None and check.spec_signs(net, claim, rg):
        cr.ok = False
        cr.failures.append(("", check.spec_signs(net, claim, rg)))
        return cr
    if getattr(rg, "device_model", "") == "fit":
        from .devmodels import fit as _fit
        why = _fit.cover_problems(net, claim)
        if why:
            cr.ok = False
            cr.failures.append(("", why))
            return cr
    if getattr(rg, "device_model", "") == "fitpvt":     # spec §18.8 item 1
        from .devmodels import fitpvt as _fp
        why = _fp.problems(net)
        if not why and claim is not None and any(nd not in claim.isolation for nd in net.nodes):
            why = "fitpvt: the claim has no radius for some node"
        if why:
            cr.ok = False
            cr.failures.append(("", why))
            return cr
    _check_items(net, rg, iter_leaves(rg, tree, root or check.root_box(net, rg), "", base),
                 settings, cr, claim)
    return cr


def merge_cover(cr: check.CoverResult, r: check.CoverResult):
    cr.ok = cr.ok and r.ok
    cr.failures += r.failures
    cr.leaves += r.leaves
    cr.ops += r.ops
    for nd, (lo, hi) in r.windows.items():
        a, b = cr.windows.get(nd, (lo, hi))
        cr.windows[nd] = (min(a, lo), max(b, hi))
    for d_ in ("isolation", "headroom", "overdrive"):
        tgt = getattr(cr, d_)
        for key, v in getattr(r, d_).items():
            tgt[key] = min(tgt.get(key, v), v)
    if r.gain_bound is not None:
        cr.gain_bound = r.gain_bound if cr.gain_bound is None else min(cr.gain_bound,
                                                                       r.gain_bound)
    if r.offset is not None:
        cr.offset = r.offset if cr.offset is None else (min(cr.offset[0], r.offset[0]),
                                                        max(cr.offset[1], r.offset[1]))


def _task(args):
    net, rg, kind, payload, box, path, settings, base, claim = args
    t = time.process_time()
    cr = check.CoverResult(ok=True)
    items = (iter_leaves(rg, {"part": payload}, box, path, base) if kind == "part" else payload)
    _check_items(net, rg, items, settings, cr, claim)
    return cr, time.process_time() - t


@_pyref_entry
def check_cover_parallel(net, rg, tree, settings=None, jobs=1, base=None, root=None,
                         claim=None):
    """The same check as check_cover, distributed: the main process walks the top of the
    tree with check.iter_leaves (validating splits, computing boxes); each part subtree and
    each slice of top-level leaves is checked by a worker with the box its path gives.
    Returns (CoverResult, cpu seconds of the workers). Equal to check_cover up to the order
    of `failures`."""
    from . import routing as _routing
    _routing.require_reference("check_cover_parallel")
    cr = check.CoverResult(ok=True)
    if claim is not None and check.spec_signs(net, claim, rg):
        cr.ok = False
        cr.failures.append(("", check.spec_signs(net, claim, rg)))
        return cr, 0.0
    if getattr(rg, "device_model", "") == "fit":
        from .devmodels import fit as _fit
        why = _fit.cover_problems(net, claim)
        if why:
            cr.ok = False
            cr.failures.append(("", why))
            return cr, 0.0
    if getattr(rg, "device_model", "") == "fitpvt":     # spec §18.8 item 1
        from .devmodels import fitpvt as _fp
        why = _fp.problems(net)
        if not why and claim is not None and any(nd not in claim.isolation for nd in net.nodes):
            why = "fitpvt: the claim has no radius for some node"
        if why:
            cr.ok = False
            cr.failures.append(("", why))
            return cr, 0.0
    tasks, top = [], []

    def walk(t, box, path):
        if "part" in t:
            tasks.append((net, rg, "part", t["part"], box, path, settings, base, claim))
            return
        if "split" not in t:
            top.extend(check.iter_leaves(rg, t, box, path))
            return
        if len(path) >= MAX_TREE_DEPTH:
            top.append((path, None, f"more than {MAX_TREE_DEPTH} splits on one path"))
            return
        for p, b, l in check.iter_leaves(rg, {"split": t["split"], "lo": {"leaf": 0},
                                              "hi": {"leaf": 1}}, box, path):
            if b is None:
                top.append((p, None, l))
                return
            walk(t["lo"] if l == 0 else t["hi"], b, p)

    walk(tree, root or check.root_box(net, rg), "")
    k = max(1, 4 * jobs)
    for c in range(k):
        if top[c::k]:
            tasks.append((net, rg, "items", top[c::k], None, "", settings, base, claim))
    if jobs > 1:
        with mp.get_context("fork").Pool(jobs) as pool:
            results = pool.map(_task, tasks, chunksize=1)
    else:
        results = [_task(a) for a in tasks]
    cpu = 0.0
    for r, c in results:
        merge_cover(cr, r)
        cpu += c
    return cr, cpu
