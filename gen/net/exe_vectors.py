"""Test vectors of the Lean checker executable's interface (leanexe.py): request streams built
from committed theorem modules, with the reply each request must get.

    python -m gen.net.exe_vectors write OUT.jsonl [MODULE.lean ...]
    python -m gen.net.exe_vectors run VECTORS.jsonl          (needs NETCHECK_EXE)

For each module (default: AnalogLeanCerts/Ota5Unity.lean, DC, and Ota5UnityGain.lean, gain;
also taken: a forced module, kinds forced / nc3, and a fitted-device gain module, kinds
fit-gain / fit-nc2; the kinds are routing.py's):
  1. CIRCUIT: the Python writer's circuit source (leanexe.circuit_source with the module's
     claim). `write` first asserts that every definition in it occurs verbatim in the module,
     so what the executable elaborates is what the theorem states. Expect ok.
  2. CERT with the module's own certificate string: expect ok (the module's `checked` theorem
     is this verdict, proved by native_decide).
  3. LEAF for the first LEAVES leaves, each with its box from the splits: expect ok with 2·n
     window values (every leaf of an accepted certificate passes).
  4. The first leaf with its tube shrunk (w = 1 at every node): expect fail.
  5. CERT with that leaf shrunk inside the whole tree: expect fail.
  6. Malformed LEAF payloads (no "B" line, a box one value short, a truncated leaf text, a
     non-digit token): expect err.
Then the X-path kinds (`x_vectors`): xdc/xnc1, xwdc/xwnc1, xgain/xnc2; and stability
(`stab_vectors`): stab/nc6, with bw/nc7 dispatch and refusals; frequency (`freq_vectors`):
ugf/nc4, ugf2/nc4-2, pm/nc5, pmx/nc5x on the committed modules; states (`states_vectors`):
states2/ns2, states3, confine/ncf, dead, deadx.
The vectors check the parser and the dispatch, not the checker: the verdicts are the module's
own, which `lake build` of the module already establishes."""
import json
import os
import pathlib
import re
import sys

from . import cert as _cert, check, leanexe, lean_emit, netlist, ranges, vectors

ROOT = pathlib.Path(__file__).resolve().parents[2]
DEFAULT = ("AnalogLeanCerts/Ota5Unity.lean", "AnalogLeanCerts/Ota5UnityGain.lean")
LEAVES = 3


def _pin(text, key):
    m = re.search(rf"^{key}: (\S+) sha256", text, re.M)
    if not m:
        raise ValueError(f"module header has no {key} pin")
    from . import header_path
    return ROOT / header_path.decode(m.group(1))


def _cert_string(text):
    m = re.search(r'^def ([gf]?cert) : String := "([^"]*)"', text, re.M)
    if not m:
        raise ValueError("module has no one-line certificate string (sharded modules are not supported)")
    return m.group(1), m.group(2)


def _leaves(plain, box, names, mos, gain):
    """[(box, check.Leaf)] of a plain-data tree in tree order."""
    out = []

    def walk(t, b):
        if t[0] == "split":
            _, dim, cut, lo, hi = t
            b1 = list(b); b1[dim] = (b[dim][0], cut)
            b2 = list(b); b2[dim] = (cut, b[dim][1])
            walk(lo, b1); walk(hi, b2)
            return
        if gain:
            lf = vectors.gain_plain_to_tree(t, names, mos)["leaf"]
        else:
            _, c0, S, C, w, regions = t
            lf = check.Leaf(box=None, c0=c0, S=S, C=C, w=w,
                            regions={nm: vectors.REGION_NAME[x] for nm, x in zip(mos, regions)})
        out.append((list(b), lf))
    walk(plain, box)
    return out


def _shrink(t, gain):
    """The plain tree with its first leaf's tube set to w = 1 everywhere."""
    if t[0] == "split":
        return ("split", t[1], t[2], _shrink(t[3], gain), t[4])
    lst = list(t)
    lst[4] = [1] * len(t[4])
    return tuple(lst)


def _bind_fit(text):
    """A fitted-device module names its fit file in the header: load it as `prove` does."""
    m = re.search(r"fit file (\S+) sha256", text)
    if not m:
        return
    from .devmodels import fit as FM
    FM.use(ROOT / m.group(1))


def module_vectors(path):
    text = pathlib.Path(path).read_text()
    _bind_fit(text)
    rg = ranges.load(_pin(text, "ranges"))
    net = netlist.load(_pin(text, "netlist"), models=rg.models)
    claim = lean_emit.read_claim_raw(text)          # radii in node order, as the module's spec
    if rg.solve is not None:
        from . import forced
        claim = forced.claim_by_unknown(net, rg, claim)
    src = leanexe.circuit_source(net, rg, claim)
    for block in re.split(r"\n\n+", src.strip()):
        if block.strip() and block.strip() not in text:
            raise AssertionError(f"{path}: circuit source block not in the module verbatim:\n"
                                 f"{block[:300]}")
    which, ctext = _cert_string(text)
    gain = which in ("gcert", "fcert")              # NC2 and NC3 share the leaf shape
    kind = leanexe.cert_kind(net, rg)
    if kind[-3:] != {"cert": "nc1", "gcert": "nc2", "fcert": "nc3"}[which]:
        raise AssertionError(f"{path}: the route's CERT kind {kind} does not fit `{which}`")
    names, mos = rg.param_names, [e.name for e in net.mos]
    n, m = len(net.nodes), len(names)
    plain = (vectors.parse_gain_text(ctext, magic=vectors.FMAGIC) if which == "fcert"
             else vectors.parse_gain_text(ctext) if gain else vectors.parse_lean_text(ctext))
    if plain is None:
        raise AssertionError(f"{path}: the module's certificate does not parse in Python")
    root = check.root_box(net, rg)
    leaves = _leaves(plain, root, names, mos, gain)
    name = pathlib.Path(path).stem
    V = [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
         {"module": name, "req": f"CERT {kind}", "payload": ctext, "expect": "ok"}]
    for box, lf in leaves[:LEAVES]:
        k, pl = leanexe.leaf_payload(net, rg, box, lf)
        V.append({"module": name, "req": f"LEAF {k}", "payload": pl, "expect": "ok", "n": n})
    box, lf = leaves[0]
    bad = check.Leaf(box=None, c0=lf.c0, S=lf.S, C=lf.C, w=[1] * n, regions=lf.regions,
                     gain=lf.gain)
    k, pl = leanexe.leaf_payload(net, rg, box, bad)
    V.append({"module": name, "req": f"LEAF {k}", "payload": pl, "expect": "fail"})
    sh = _shrink(plain, gain)
    bad_text = (vectors.encode_gain_plain(sh, n, m, len(mos), magic=vectors.FMAGIC)
                if which == "fcert" else vectors.encode_gain_plain(sh, n, m, len(mos)) if gain
                else vectors.encode_plain(sh, n, m, len(mos)))
    V.append({"module": name, "req": f"CERT {kind}", "payload": bad_text, "expect": "fail"})
    k, pl = leanexe.leaf_payload(net, rg, box, lf)
    first, rest = pl.split("\n", 1)
    for why, p in (("no box line", rest),
                   ("box one value short", " ".join(first.split()[:-1]) + "\n" + rest),
                   ("truncated leaf", first + "\n" + " ".join(rest.split()[:-1])),
                   ("non-digit token", first + "\n" + rest.replace(" ", " x", 1))):
        V.append({"module": name, "req": f"LEAF {k}", "payload": p, "expect": "err",
                  "why": why})
    return V


def _plain_leaves(plain, box):
    """[(box, plain leaf)] of a plain-data tree in tree order."""
    out = []

    def walk(t, b):
        if t[0] == "split":
            _, dim, cut, lo, hi = t
            b1 = list(b); b1[dim] = (b[dim][0], cut)
            b2 = list(b); b2[dim] = (cut, b[dim][1])
            walk(lo, b1); walk(hi, b2)
            return
        out.append((list(b), t))
    walk(plain, box)
    return out


def _tok_leaves(text, box, gain=False, tails=(), k=None):
    """[(box, one-leaf text)] of the first `k` leaves of a certificate text in tree order, by
    tokens: each leaf is "L", the §8.1 leaf (with the §8.4 gain data when `gain`), then for each
    (tag, size) of `tails` the tag and `size` numbers, or a count and that many numbers when
    `size` is None. A one-leaf text is the header and that leaf."""
    toks = text.split()
    n, m, nmos = (int(x) for x in toks[1:4])
    ln = n + n * (m + 1) + n * n + n + nmos + ((n * n + 2 * n) if gain else 0)
    out, pos = [], [4]

    def walk(b):
        if k is not None and len(out) >= k:
            return False
        if toks[pos[0]] == "S":
            dim, cut = int(toks[pos[0] + 1]), int(toks[pos[0] + 2])
            pos[0] += 3
            b1 = list(b); b1[dim] = (b[dim][0], cut)
            b2 = list(b); b2[dim] = (cut, b[dim][1])
            return walk(b1) and walk(b2)
        a = pos[0]
        pos[0] += 1 + ln
        for tag, size in tails:
            assert toks[pos[0]] == tag
            pos[0] += 1 + (size if size is not None else 1 + int(toks[pos[0] + 1]))
        out.append((list(b), " ".join(toks[:4] + toks[a:pos[0]])))
        return True
    walk(box)
    return out


def _module_box(text):
    rg = ranges.load(_pin(text, "ranges"))
    net = netlist.load(_pin(text, "netlist"), models=rg.models)
    return check.root_box(net, rg)


def _box_line(box):
    return "B " + " ".join(f"{int(lo)} {int(hi)}" for lo, hi in box)


def x_vectors():
    """The X-path kinds (spec §16, §17; record level1t): `xdc`/`xnc1` on the committed diode
    module PtatDiode, `xwdc`/`xwnc1` on the difference-window vectors' circuit
    (NetCheckTests/DiffXW.lean, `wins` sent as `diffs`), and `xgain`/`xnc2` on Ota5UnityGain
    (a plain netlist, which the offset gain check accepts as the plain one does)."""
    V = []
    # xdc: the module's netlist, ranges and spec as the circuit
    text = (ROOT / "AnalogLeanCerts/PtatDiode.lean").read_text()
    rg = ranges.load(_pin(text, "ranges"))
    net = netlist.load(_pin(text, "netlist"), models=rg.models)
    src = text[text.index("def netlist"):text.rindex("/--", 0, text.index("def cert"))]
    _, ctext = _cert_string(text)
    n, m, nm = len(net.nodes), len(rg.param_names), len(net.mos)
    plain = vectors.parse_lean_text(ctext)
    lv = _plain_leaves(plain, check.root_box(net, rg))
    name = "PtatDiodeX"
    V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
          {"module": name, "req": "CERT xnc1", "payload": ctext, "expect": "ok"},
          {"module": name, "req": "CERT nc1", "payload": ctext, "expect": "fail",
           "why": "the plain checker refuses diodes"}]
    for box, lf in lv[:LEAVES]:
        V.append({"module": name, "req": "LEAF xdc", "n": n, "expect": "ok",
                  "payload": _box_line(box) + "\n" + vectors.encode_plain(lf, n, m, nm)})
    box, lf = lv[0]
    bad = tuple(lf[:4]) + ([1] * n,) + tuple(lf[5:])
    V.append({"module": name, "req": "LEAF xdc", "expect": "fail",
              "payload": _box_line(box) + "\n" + vectors.encode_plain(bad, n, m, nm)})
    V.append({"module": name, "req": "CERT xnc1", "expect": "fail",
              "payload": vectors.encode_plain(_shrink(plain, False), n, m, nm)})
    V.append({"module": name, "req": "LEAF xwdc", "expect": "err", "why": "no wins",
              "payload": _box_line(box) + "\n" + vectors.encode_plain(lf, n, m, nm)})
    # xwdc: the committed module Ota5UnityMm (its definitions verbatim)
    text = (ROOT / "AnalogLeanCerts/Ota5UnityMm.lean").read_text()
    src, ct = _defs(text, "netlist", "cert"), _str(text, "cert")
    lv = _tok_leaves(ct, _module_box(text), k=LEAVES)
    name = "Ota5UnityMm"
    V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
          {"module": name, "req": "CERT xwnc1", "payload": ct, "expect": "ok"}]
    V += [{"module": name, "req": "LEAF xwdc", "payload": _box_line(b) + "\n" + t, "n": 4,
           "expect": "ok"} for b, t in lv]
    # xwdc: the DiffXW vectors' circuit, window as committed and tightened to 1 mV
    text = (ROOT / "NetCheckTests/DiffXW.lean").read_text()
    src = text[text.index("def netlist"):text.index("example")]
    ctext = re.search(r'^def cert : String := "([^"]*)"', text, re.M).group(1)
    net = netlist.load(ROOT / "specs/net/ota5_unity.sp")
    rg = ranges.load(ROOT / "specs/net/ota5_unity_xw.toml")
    n, m, nm = len(net.nodes), len(rg.param_names), len(net.mos)
    plain = vectors.parse_lean_text(ctext)
    lv = _plain_leaves(plain, check.root_box(net, rg))
    tight = src.replace("(-3 / 100 : Rat), (3 / 100 : Rat)⟩]", "(-1 / 1000 : Rat), (1 / 1000 : Rat)⟩]")
    assert tight != src
    for name, s, exp in (("DiffXW", src, "ok"), ("DiffXWTight", tight, "fail")):
        V += [{"module": name, "req": f"CIRCUIT {name}", "payload": s, "expect": "ok"},
              {"module": name, "req": "CERT xwnc1", "payload": ctext, "expect": exp}]
        for box, lf in lv[:LEAVES]:
            V.append({"module": name, "req": "LEAF xwdc", "expect": exp,
                      **({"n": n} if exp == "ok" else {"why": "window tightened: fail diff"}),
                      "payload": _box_line(box) + "\n" + vectors.encode_plain(lf, n, m, nm)})
    # xgain: Ota5UnityGain's circuit
    text = (ROOT / "AnalogLeanCerts/Ota5UnityGain.lean").read_text()
    rg = ranges.load(_pin(text, "ranges"))
    net = netlist.load(_pin(text, "netlist"), models=rg.models)
    src = leanexe.circuit_source(net, rg, lean_emit.read_claim_raw(text))
    _, ctext = _cert_string(text)
    n, m, nm = len(net.nodes), len(rg.param_names), len(net.mos)
    plain = vectors.parse_gain_text(ctext)
    lv = _plain_leaves(plain, check.root_box(net, rg))
    name = "Ota5UnityGainX"
    V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
          {"module": name, "req": "CERT xnc2", "payload": ctext, "expect": "ok"},
          {"module": name, "req": "CERT xnc2", "expect": "fail",
           "payload": vectors.encode_gain_plain(_shrink(plain, True), n, m, nm)}]
    for box, lf in lv[:LEAVES]:
        V.append({"module": name, "req": "LEAF xgain", "n": n, "expect": "ok",
                  "payload": _box_line(box) + "\n" + vectors.encode_gain_plain(lf, n, m, nm)})
    # xgain with offsets: the committed module Ota5UnitySzg
    text = (ROOT / "AnalogLeanCerts/Ota5UnitySzg.lean").read_text()
    src, ct = _defs(text, "netlist", "gcert"), _str(text, "gcert")
    lv = _tok_leaves(ct, _module_box(text), gain=True, k=LEAVES)
    name = "Ota5UnitySzg"
    V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
          {"module": name, "req": "CERT xnc2", "payload": ct, "expect": "ok"}]
    V += [{"module": name, "req": "LEAF xgain", "payload": _box_line(b) + "\n" + t, "n": 4,
           "expect": "ok"} for b, t in lv]
    return V


def stab_vectors():
    """`stab`/`nc6` (spec §19; record level1t) on the stability vectors' circuit
    (NetCheckTests/StabV.lean: ota5_unity_cl, σ = 10⁸ rad/s) with `sigma` defined beside it;
    `bw`/`nc7` dispatch and refusals only (no NC7 producer exists yet)."""
    from . import stab
    text = (ROOT / "NetCheckTests/StabV.lean").read_text()
    base = text[text.index("def netlist"):text.index("def cert")]
    ctext = re.search(r'^def cert : String := "([^"]*)"', text, re.M).group(1)
    net = netlist.load(ROOT / "specs/net/ota5_unity_cl.sp")
    rg = ranges.load(ROOT / "specs/net/ota5_unity_stab_cox.toml")
    n, m, nm = len(net.nodes), len(rg.param_names), len(net.mos)
    plain, ys = stab.parse_stab_text(ctext)
    paths = []

    def walk(t, path):
        if t[0] == "split":
            walk(t[3], path + "0"); walk(t[4], path + "1")
        else:
            paths.append(path)
    walk(plain, "")
    lv = _plain_leaves(plain, check.root_box(net, rg))

    def one(lf, y):
        toks = vectors.encode_plain(lf, n, m, nm).split()
        return " ".join([stab.SMAGIC] + toks[1:] + ["Y"] + [str(v) for v in (*y.X, *y.LX, *y.LQ)])
    V = []
    name = "StabV"
    V += [{"module": name, "req": f"CIRCUIT {name}", "expect": "ok",
           "payload": base + "def stabSpec : NetCheck.StabSpec := ⟨100000000⟩\n"},
          {"module": name, "req": "CERT nc6", "payload": ctext, "expect": "ok"}]
    for (box, lf), path in list(zip(lv, paths))[:LEAVES]:
        V.append({"module": name, "req": "LEAF stab", "n": n, "expect": "ok",
                  "payload": _box_line(box) + "\n" + one(lf, ys[path])})
    box, lf = lv[0]
    y = ys[paths[0]]
    bad = stab.YData([-y.X[0]] + list(y.X[1:]), y.LX, y.LQ)
    V.append({"module": name, "req": "LEAF stab", "expect": "fail", "why": "X(0,0) negated",
              "payload": _box_line(box) + "\n" + one(lf, bad)})
    V.append({"module": name, "req": "LEAF stab", "expect": "fail", "why": "tube w = 1",
              "payload": _box_line(box) + "\n" + one(tuple(lf[:4]) + ([1] * n,) + tuple(lf[5:]), y)})
    V.append({"module": name, "req": "LEAF stab", "expect": "err", "why": "an NC1 text",
              "payload": _box_line(box) + "\n" + vectors.encode_plain(lf, n, m, nm)})
    V.append({"module": name, "req": "LEAF bw", "expect": "err", "why": "no bwSpec",
              "payload": _box_line(box) + "\n" + one(lf, y)})
    V.append({"module": name, "req": "CERT nc7", "expect": "err", "why": "no bwSpec",
              "payload": ctext})
    name = "StabVHigh"
    V += [{"module": name, "req": f"CIRCUIT {name}", "expect": "ok",
           "payload": base + "def stabSpec : NetCheck.StabSpec := ⟨150000000⟩\n"},
          {"module": name, "req": "CERT nc6", "payload": ctext, "expect": "fail",
           "why": "sigma 1.5e8"}]
    src = base + "def stabSpec : NetCheck.StabSpec := ⟨100000000⟩\n" + (
        "def bwSpec : NetCheck.BWSpec 4 3 := ⟨⟨1, by decide⟩, ⟨2, by decide⟩, 1000000, 1/2, 2⟩\n")
    name = "StabVBW"
    V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
          {"module": name, "req": "CERT nc7", "payload": ctext, "expect": "fail",
           "why": "an NC6 text does not parse as NC7"},
          {"module": name, "req": "LEAF bw", "expect": "err", "why": "an NC6 leaf",
           "payload": _box_line(box) + "\n" + one(lf, y)}]
    # the committed modules Ota5UnityStabCox (nc6) and Ota5UnityBw25Cox (nc7, bw leaves)
    text = (ROOT / "AnalogLeanCerts/Ota5UnityStabCox.lean").read_text()
    name = "Ota5UnityStabCox"
    V += [{"module": name, "req": f"CIRCUIT {name}", "expect": "ok",
           "payload": _defs(text, "netlist", "scert")},
          {"module": name, "req": "CERT nc6", "payload": _str(text, "scert"), "expect": "ok"}]
    text = (ROOT / "AnalogLeanCerts/Ota5UnityBw25Cox.lean").read_text()
    ct = _str(text, "bcert")
    n4 = 4
    lv = _tok_leaves(ct, _module_box(text), tails=(("Y", n4 * (n4 + 1) // 2 + n4 * (n4 - 1)),
                                                   ("W", None), ("U", None)), k=LEAVES)
    name = "Ota5UnityBw25Cox"
    V += [{"module": name, "req": f"CIRCUIT {name}", "expect": "ok",
           "payload": _defs(text, "netlist", "bcert")},
          {"module": name, "req": "CERT nc7", "payload": ct, "expect": "ok"}]
    V += [{"module": name, "req": "LEAF bw", "payload": _box_line(b) + "\n" + t, "n": n4,
           "expect": "ok"} for b, t in lv]
    b, t = lv[0]
    toks = t.split()
    i = toks.index("W")
    noW = " ".join(toks[:i] + ["W", "0"] + toks[i + 2 + int(toks[i + 1]):])
    V.append({"module": name, "req": "LEAF bw", "payload": _box_line(b) + "\n" + noW,
              "expect": "fail", "stage": "bw", "why": "no ω slices"})
    return V


FREQ = (("AnalogLeanCerts/Ota5UnityUgf.lean", "ucert", "nc4", "ugf"),
        ("AnalogLeanCerts/Ota5UnityUgfCox.lean", "ucert", "nc4-2", "ugf2"),
        ("AnalogLeanCerts/Miller2UnityPmCox.lean", "pcert", "nc5", "pm"),
        ("AnalogLeanCerts/Miller2UnityXoverCox.lean", "pcert", "nc5x", "pmx"))


def freq_vectors():
    """The frequency kinds (spec §13; reference checker) on the committed UGF S1/S2, PM and
    crossover modules: the module's definitions as the circuit, its certificate (ok), the first
    leaves (ok), the first leaf with its ω list emptied (fail: stage named by the kind) and with
    its tube shrunk (fail)."""
    from . import freq
    V = []
    for mod, cdef, ckind, lkind in FREQ:
        text = (ROOT / mod).read_text()
        rg = ranges.load(_pin(text, "ranges"))
        net = netlist.load(_pin(text, "netlist"), models=rg.models)
        src = text[text.index("def netlist"):text.rindex("/--", 0, text.index(f"def {cdef}"))]
        ctext = re.search(rf'^def {cdef} : String := "([^"]*)"', text, re.M).group(1)
        n, m, nm = len(net.nodes), len(rg.param_names), len(net.mos)
        pm = cdef == "pcert"
        plain, sl = (freq.parse_pm_text if pm else freq.parse_ugf_text)(ctext)
        paths = []

        def walk(t, path):
            if t[0] == "split":
                walk(t[3], path + "0"); walk(t[4], path + "1")
            else:
                paths.append(path)
        walk(plain, "")
        lv = _plain_leaves(plain, check.root_box(net, rg))

        def one(lf, sls):
            toks = vectors.encode_gain_plain(lf, n, m, nm).split()
            ws, mus = sls if pm else (sls, None)
            out = [freq.PMAGIC if pm else freq.UMAGIC] + toks[1:] + ["W", str(len(ws))] + \
                [str(x) for x in ws]
            if pm:
                out += ["U", str(len(mus))] + [str(x) for x in mus]
            return " ".join(out)
        name = pathlib.Path(mod).stem
        V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
              {"module": name, "req": f"CERT {ckind}", "payload": ctext, "expect": "ok"}]
        for (box, lf), path in list(zip(lv, paths))[:LEAVES]:
            V.append({"module": name, "req": f"LEAF {lkind}", "n": n, "expect": "ok",
                      "payload": _box_line(box) + "\n" + one(lf, sl[path])})
        box, lf = lv[0]
        s0 = sl[paths[0]]
        empty = ([], s0[1]) if pm else []
        V.append({"module": name, "req": f"LEAF {lkind}", "expect": "fail", "why": "no ω slices",
                  "stage": lkind, "payload": _box_line(box) + "\n" + one(lf, empty)})
        shr = tuple(lf[:4]) + ([1] * n,) + tuple(lf[5:])
        V.append({"module": name, "req": f"LEAF {lkind}", "expect": "fail", "why": "tube w = 1",
                  "payload": _box_line(box) + "\n" + one(shr, s0)})
        V.append({"module": name, "req": f"LEAF {lkind}", "expect": "err", "why": "an NC2 text",
                  "payload": _box_line(box) + "\n" + vectors.encode_gain_plain(lf, n, m, nm)})
    return V


def _defs(text, start, stop):
    """The definitions of `text` from `def <start>` up to the docstring or definition before
    `def <stop>`."""
    a = text.index(f"def {start}")
    b = text.index(f"def {stop}")
    d = text.rfind("/--", a, b)
    return text[a:d if d != -1 else b]


def _str(text, name):
    return re.search(rf'^def {name} : String := "([^"]*)"', text, re.M).group(1)


def _bump_first_record(t):
    """The text with the first number after the first "P" moved by 10¹¹ (0.1 V)."""
    toks = t.split(" ")
    i = toks.index("P") + 1
    toks[i] = str(int(toks[i]) + 10 ** 11)
    return " ".join(toks)


def states_vectors():
    """States v2 (`states2`, CERT `ns2`) on BetaMultStartupNom (one parameter leaf), states v3
    (`states3`) and confinement (`confine`, CERT `ncf`) on their vectors' circuits
    (NetCheckTests/States3V.lean, ConfineV.lean: beta_mult_startup_pd nominal, one parameter
    leaf each), dead states (CERT `dead`, `deadx`) on BetaMultDead and PtatDiodeDead. A one-leaf
    certificate's LEAF payload is the root box and the whole text."""
    V = []

    def leaf_box(deck, toml):
        rg = ranges.load(ROOT / toml)
        net = netlist.load(ROOT / deck, models=rg.models)
        return _box_line(check.root_box(net, rg))
    # states v2
    text = (ROOT / "AnalogLeanCerts/BetaMultStartupNom.lean").read_text()
    src, ct = _defs(text, "netlist", "scert"), _str(text, "scert")
    bl = leaf_box("specs/net/beta_mult_startup.sp", "specs/net/beta_mult_startup_nom.toml")
    name = "BetaMultStartupNomS"
    V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
          {"module": name, "req": "CERT ns2", "payload": ct, "expect": "ok"},
          {"module": name, "req": "CERT ns2", "payload": _bump_first_record(ct), "expect": "fail",
           "why": "first record's centre moved 0.1 V"},
          {"module": name, "req": "LEAF states2", "payload": bl + "\n" + ct, "expect": "ok"},
          {"module": name, "req": "LEAF states2", "payload": bl + "\n" + _bump_first_record(ct),
           "expect": "fail", "why": "first record's centre moved 0.1 V"},
          {"module": name, "req": "LEAF states3", "payload": bl + "\n" + ct, "expect": "err",
           "why": "an NS2 text"},
          {"module": name, "req": "LEAF confine", "payload": bl + "\n" + ct, "expect": "err",
           "why": "no region"}]
    # states v3
    text = (ROOT / "NetCheckTests/States3V.lean").read_text()
    src = _defs(text, "netlist", "pbox")
    bl = leaf_box("specs/net/beta_mult_startup_pd.sp", "specs/net/beta_mult_startup_pd_nom.toml")
    name = "States3V"
    V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
          {"module": name, "req": "LEAF states3", "payload": bl + "\n" + _str(text, "cert"),
           "expect": "ok"},
          {"module": name, "req": "LEAF states3", "payload": bl + "\n" + _str(text, "certThin"),
           "expect": "fail", "why": "certThin (the vectors' false case)"}]
    # confinement
    text = (ROOT / "NetCheckTests/ConfineV.lean").read_text()
    src = _defs(text, "netlist", "cert")
    name = "ConfineV"
    V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src, "expect": "ok"},
          {"module": name, "req": "CERT ncf", "payload": _str(text, "cert"), "expect": "ok"},
          {"module": name, "req": "CERT ncf", "payload": _str(text, "tExclToRegion"),
           "expect": "fail"},
          {"module": name, "req": "LEAF confine", "payload": bl + "\n" + _str(text, "cert"),
           "expect": "ok"},
          {"module": name, "req": "LEAF confine", "expect": "fail", "why": "tExclToRegion",
           "payload": bl + "\n" + _str(text, "tExclToRegion")}]
    # dead states: the DC module's circuit plus the dead module's candidate
    for name, dc, dead, kind in (("BetaMultDeadX", "BetaMult", "BetaMultDead", "dead"),
                                 ("PtatDiodeDeadX", "PtatDiode", "PtatDiodeDead", "deadx")):
        t = (ROOT / f"AnalogLeanCerts/{dc}.lean").read_text()
        cert_def = "cert" if "def cert :" in t else "gcert"
        src = _defs(t, "netlist", cert_def)
        cand = re.search(r"^def cand : .*$", (ROOT / f"AnalogLeanCerts/{dead}.lean").read_text(),
                         re.M).group(0)
        bad = re.sub(r"\.ext 0", ".const (1 / 1 : Rat)", cand, count=1)
        assert bad != cand
        V += [{"module": name, "req": f"CIRCUIT {name}", "payload": src + cand + "\n",
               "expect": "ok"},
              {"module": name, "req": f"CERT {kind}", "payload": "", "expect": "ok"}]
        V += [{"module": name + "Bad", "req": f"CIRCUIT {name}Bad", "payload": src + bad + "\n",
               "expect": "ok"},
              {"module": name + "Bad", "req": f"CERT {kind}", "payload": "", "expect": "fail",
               "why": "a rail node set to 1 V in the candidate"}]
    return V


def write(out, modules=DEFAULT, x=True):
    V = []
    for mod in modules:
        V += module_vectors(ROOT / mod if not os.path.isabs(mod) else mod)
    if x:
        V += x_vectors() + stab_vectors() + freq_vectors() + states_vectors()
    with open(out, "w") as f:
        for v in V:
            f.write(json.dumps(v) + "\n")
    return V


def run(path, exe=None, log=print):
    """Send every vector (a new process per module) and compare replies. Returns the number of
    mismatches."""
    import subprocess
    exe = leanexe.exe_path(exe)
    V = [json.loads(x) for x in open(path)]
    bad, proc, cur = 0, None, None
    for v in V:
        if v["module"] != cur:
            if proc:
                proc.stdin.close(); proc.wait()
            proc = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            cur = v["module"]
        data = v["payload"].encode()
        proc.stdin.write(f"{v['req']} {len(data)}\n".encode() + data)
        proc.stdin.flush()
        r = proc.stdout.readline().decode().split()
        got = r[0] if r else "(no reply)"
        ok = got == v["expect"]
        if ok and got == "ok" and "n" in v:
            ok = len(r) == 1 + 2 * v["n"]
        if ok and "stage" in v:
            ok = len(r) > 1 and r[1] == v["stage"]
        if not ok:
            bad += 1
            log(f"MISMATCH {v['module']} {v['req']} {v.get('why', '')}: expected {v['expect']}, "
                f"got {' '.join(r)[:120]}")
            if not r:
                proc = None
                cur = None
    if proc:
        proc.stdin.close(); proc.wait()
    log(f"{len(V)} vectors, {bad} mismatches")
    return bad


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "write":
        V = write(sys.argv[2], sys.argv[3:] or DEFAULT)
        print(f"wrote {len(V)} vectors to {sys.argv[2]}")
    elif len(sys.argv) == 3 and sys.argv[1] == "run":
        sys.exit(1 if run(sys.argv[2]) else 0)
    else:
        print(__doc__)
        sys.exit(2)
