"""Conformance vectors for the Lean checker (`NetCheck`), generated from the Python reference.

  python gen/net/vectors.py arith -o NetCheckTests/Arith.lean

`arith` writes one Lean `example` per case: a `NetCheck` operation of spec §2–§3
(docs/net-checker-spec.md) applied to literal inputs, equal to the value the Python
implementation (`fixed.py`, `affine.py`) computes, closed by kernel evaluation. Parser cases
encode certificate trees with `to_lean_text` (the "Lean certificate text format" of the spec,
§8.1) and decode them with the reference decoder `parse_lean_text`; malformed strings decode to
`none`. The output is deterministic (fixed seed, no paths or times in the file).

Also the certificate writer `to_lean_text(tree, net, rg, base=None)`, used by `prove`.
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import argparse
import os
import random
import sys
from fractions import Fraction

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from net import affine, cert, fixed                 # noqa: E402
    from net.affine import AF, QF                       # noqa: E402
else:
    from . import affine, cert, fixed
    from .affine import AF, QF

D = fixed.D
SEED = 20261209
TACTIC = "decide +kernel"

# ------------------------------------------------------------------ certificate text format

MAGIC = "NC1"
REGION_CODE = {"cutoff": 0, "triode": 1, "sat": 2}
REGION_NAME = {v: k for k, v in REGION_CODE.items()}
WHITESPACE = " \t\n\r"
MAX_DIGITS = cert.MAX_DIGITS            # 40, the reader limits of spec §8
MAX_SPLITS = cert.MAX_TREE_DEPTH        # 200 splits on one root-to-leaf path
MAX_PARTS = cert.MAX_PART_DEPTH         # 32 part files open on one path


class TextError(ValueError):
    """The tree cannot be written in the Lean text format (a node the format has no
    constructor for, or a leaf whose shape does not match the netlist)."""


def encode(tree, param_names, n, mos_names, base=None) -> str:
    """The text of `tree` (a `cert.tree_from_json` tree): header `NC1 n m nmos`, then the tree
    in prefix order. `part` nodes are read relative to `base` (the certificate's directory, for
    parts at any depth) and written in place. Everything the Python cover check counts as a
    failure raises TextError instead of being written: `open` nodes, unknown split parameters,
    wrongly shaped leaves, missing region tags, tags for names that are not MOS devices,
    numbers of more than MAX_DIGITS digits, more
    than MAX_SPLITS splits on a path, parts nested deeper than MAX_PARTS, part cycles and
    unreadable parts."""
    m, nmos = len(param_names), len(mos_names)
    out = [MAGIC, str(n), str(m), str(nmos)]

    def num(x, what):
        if type(x) is not int or len(str(abs(x))) > MAX_DIGITS:
            raise TextError(f"{what}: expected an integer of at most {MAX_DIGITS} digits")
        return str(x)

    def ints(xs, k, what):
        if type(xs) is not list or len(xs) != k:
            raise TextError(f"leaf {what}: expected {k} integers")
        out.extend(num(x, f"leaf {what}") for x in xs)

    def walk(t, splits, parts):
        if "part" in t:
            if base is None:
                raise TextError("part node without a certificate directory")
            ref = t["part"]                     # open parts are compared by reference, as in
            if ref in parts:                    # cert.iter_leaves
                raise TextError(f"part {ref}: cycle")
            if len(parts) >= MAX_PARTS:
                raise TextError(f"part {ref}: parts nested deeper than {MAX_PARTS}")
            try:
                sub = cert.tree_from_json(cert.load_file(os.path.join(base, ref)))
            except (cert.CertError, RecursionError) as e:
                raise TextError(f"part {ref}: {e}") from None
            walk(sub, splits, parts + (ref,))
            return
        if "open" in t:
            raise TextError("open node: the tree does not cover its box")
        if "leaf" in t:
            lf = t["leaf"]
            out.append("L")
            ints(lf.c0, n, "c0")
            if len(lf.S) != n:
                raise TextError("leaf S: wrong number of rows")
            for row in lf.S:
                ints(row, m + 1, "S row")
            if len(lf.C) != n:
                raise TextError("leaf C: wrong number of rows")
            for row in lf.C:
                ints(row, n, "C row")
            ints(lf.w, n, "w")
            for name in mos_names:
                tag = lf.regions.get(name)
                if tag not in REGION_CODE:
                    raise TextError(f"leaf regions: {name}: missing or unknown tag {tag!r}")
                out.append(str(REGION_CODE[tag]))
            unknown = sorted(set(lf.regions) - set(mos_names))
            if unknown:
                raise TextError(f"leaf regions: tags for names that are not MOS devices: "
                                f"{', '.join(map(str, unknown))}")
            return
        sp = t["split"]
        if sp["param"] not in param_names:
            raise TextError(f"split of unknown parameter {sp['param']!r}")
        if splits >= MAX_SPLITS:
            raise TextError(f"more than {MAX_SPLITS} splits on one path")
        out.extend(["S", str(param_names.index(sp["param"])), num(sp["at"], "split point")])
        walk(t["lo"], splits + 1, parts)
        walk(t["hi"], splits + 1, parts)

    walk(tree, 0, ())
    return " ".join(out)


def to_lean_text(tree, net, rg, base=None) -> str:
    """The certificate tree in the Lean text format, for netlist `net` and ranges `rg`
    (parameter order `rg.param_names`, node count `len(net.nodes)`, region tags in the order
    of `net.mos`)."""
    return encode(tree, rg.param_names, len(net.nodes), [e.name for e in net.mos], base)


def _dec(tok, nat=False):
    """A decimal token -?(0|[1-9][0-9]*) of at most MAX_DIGITS digits (no sign when nat) ->
    int, else None."""
    body = tok[1:] if tok.startswith("-") and not nat else tok
    if not body or len(body) > MAX_DIGITS or not all("0" <= ch <= "9" for ch in body):
        return None
    if body[0] == "0" and len(body) > 1:
        return None
    return int(tok)


def parse_lean_text(s: str):
    """Reference decoder of the text format: a tree in the plain-data form
    ('split', dim, cut, lo, hi) | ('leaf', c0, S, C, w, regions) with regions as codes 0/1/2,
    or None if `s` is malformed. Mirrors `NetCheck.parseCert`."""
    toks, cur = [], []
    for ch in s:
        if ch in WHITESPACE:
            if cur:
                toks.append("".join(cur))
                cur = []
        else:
            cur.append(ch)
    if cur:
        toks.append("".join(cur))
    if len(toks) < 4 or toks[0] != MAGIC:
        return None
    dims = [_dec(t, nat=True) for t in toks[1:4]]
    if None in dims:
        return None
    n, m, nmos = dims
    pos = [4]

    def take(k, nat=False):
        if pos[0] + k > len(toks):
            return None
        vals = [_dec(t, nat) for t in toks[pos[0]:pos[0] + k]]
        if None in vals:
            return None
        pos[0] += k
        return vals

    def tree(splits):
        if pos[0] >= len(toks):
            return None
        tok = toks[pos[0]]
        pos[0] += 1
        if tok == "S":
            if splits >= MAX_SPLITS:
                return None
            dim = take(1, nat=True)
            cut = take(1) if dim is not None else None
            if cut is None:
                return None
            lo = tree(splits + 1)
            if lo is None:
                return None
            hi = tree(splits + 1)
            if hi is None:
                return None
            return ("split", dim[0], cut[0], lo, hi)
        if tok == "L":
            c0 = take(n)
            S = [take(m + 1) for _ in range(n)] if c0 is not None else [None]
            if None in S:
                return None
            C = [take(n) for _ in range(n)]
            if None in C:
                return None
            w = take(n)
            regions = take(nmos, nat=True) if w is not None else None
            if regions is None or any(x > 2 for x in regions):
                return None
            return ("leaf", c0, S, C, w, regions)
        return None

    t = tree(0)
    if t is None or pos[0] != len(toks):
        return None
    return t


# ------------------------------------------------------------------ Lean literals

def lint(x: int) -> str:
    """An Int literal usable as a function argument."""
    return f"({x})" if x < 0 else str(x)


def llist(xs) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def lform(A: AF) -> str:
    return f"(⟨{A.c}, {llist(A.a)}, {A.r}⟩ : NetCheck.Form)"


def lqform(Q: QF) -> str:
    return f"(⟨{Q.c}, {llist(Q.a)}, {llist(Q.b)}, {Q.r}⟩ : NetCheck.QForm)"


def lpair(p) -> str:
    return f"(({p[0]} : Int), ({p[1]} : Int))"


def lstr(s: str) -> str:
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\r":
            out.append("\\r")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def ltree(t) -> str:
    if t[0] == "split":
        _, dim, cut, lo, hi = t
        return f"(.split {dim} {lint(cut)} {ltree(lo)} {ltree(hi)})"
    _, c0, S, C, w, regions = t
    rows = lambda M: "[" + ", ".join(llist(r) for r in M) + "]"
    regs = "[" + ", ".join("." + REGION_NAME[x] for x in regions) + "]"
    return f"(.leaf ⟨{llist(c0)}, {rows(S)}, {rows(C)}, {llist(w)}, {regs}⟩)"


def lopt_tree(t) -> str:
    return "none" if t is None else f"some {ltree(t)}"


# ------------------------------------------------------------------ cases

class Cases:
    def __init__(self):
        self.sections = []

    def section(self, title):
        self.sections.append((title, []))

    def add(self, lhs, rhs):
        self.sections[-1][1].append(f"example : {lhs} = {rhs} := by {TACTIC}")

    def count(self):
        return sum(len(c) for _, c in self.sections)


def rnd_int(rng, scale):
    return rng.choice([0, rng.randint(-scale, scale), rng.randint(-scale, scale)])


def rand_form(rng, L, scale=10**12, zero_r=False):
    c = rng.randint(-scale, scale)
    a = [rnd_int(rng, scale // 7) for _ in range(L)]
    r = 0 if zero_r or rng.random() < 0.25 else rng.randint(0, scale // 50)
    return AF(c, a, r)


def rand_qform(rng, L, K, scale=10**12, lin_only=True, zero_r=False):
    nb = K * (K + 1) // 2
    c = rng.randint(-scale, scale)
    a = [rnd_int(rng, scale // 7) if (s < K or lin_only) else 0 for s in range(L)]
    b = [rnd_int(rng, scale // 30) for _ in range(nb)]
    r = 0 if zero_r or rng.random() < 0.25 else rng.randint(0, scale // 50)
    return QF(c, a, b, r)


def fixed_cases(cs, rng):
    cs.section("§2 primitive roundings")
    # rnd: ties go up, negative ties, zero, exact, big
    rnd_in = [(1, 2), (-1, 2), (3, 2), (-3, 2), (5, 10), (-5, 10), (15, 10), (-15, 10),
              (0, 7), (7, 7), (-7, 7), (6, 7), (-6, 7), (1, 3), (-1, 3), (2, 3), (-2, 3),
              (D // 2, D), (-(D // 2), D), (D // 2 - 1, D), (-(D // 2) - 1, D),
              (3 * D + D // 2, D), (-3 * D - D // 2, D), (10**30 + 1, 2 * D),
              (-(10**30) - 1, 2 * D), (D * D + 12345, D), (-(D * D) + 12345, D)]
    for _ in range(8):
        rnd_in.append((rng.randint(-10**26, 10**26), rng.randint(1, 10**13)))
    for num, den in rnd_in:
        cs.add(f"NetCheck.rnd {lint(num)} {lint(den)}", lpair(fixed.rnd(num, den)))
    cd_in = [(0, 5), (10, 5), (-10, 5), (11, 5), (-11, 5), (14, 5), (-14, 5), (1, D),
             (-1, D), (D, D), (-D, D), (D * D + 1, D), (-(D * D) - 1, D)]
    for _ in range(4):
        cd_in.append((rng.randint(-10**26, 10**26), rng.randint(1, 10**13)))
    for a, b in cd_in:
        cs.add(f"NetCheck.ceilDiv {lint(a)} {lint(b)}", lint(fixed.ceil_div(a, b)))
        cs.add(f"NetCheck.floorDiv {lint(a)} {lint(b)}", lint(fixed.floor_div(a, b)))
    for n, d in [(1, 3), (-1, 3), (2, 3), (-2, 3), (0, 1), (27315, 100), (-27315, 100),
                 (1, 7 * 10**13), (-1, 7 * 10**13), (123456789, 1000)]:
        cs.add(f"NetCheck.fromRatioDn {lint(n)} {lint(d)}", lint(fixed.from_ratio_dn(n, d)))
        cs.add(f"NetCheck.fromRatioUp {lint(n)} {lint(d)}", lint(fixed.from_ratio_up(n, d)))
    md_in = [(1, 1), (-1, 1), (D, D), (-D, D), (D + 1, D - 1), (-(D + 1), D - 1),
             (5 * 10**11, 3), (-5 * 10**11, 3), (0, 7)]
    for _ in range(4):
        md_in.append((rng.randint(-10**14, 10**14), rng.randint(-10**14, 10**14)))
    for a, b in md_in:
        cs.add(f"NetCheck.mulDn {lint(a)} {lint(b)}", lint(fixed.mul_dn(a, b)))
        cs.add(f"NetCheck.mulUp {lint(a)} {lint(b)}", lint(fixed.mul_up(a, b)))
    dd_in = [(1, 3), (-1, 3), (1, -3), (-1, -3), (1, 3 * D), (-1, 3 * D), (D, D), (0, -5),
             (7 * D, -2 * D), (-7 * D, 2 * D)]
    for _ in range(4):
        dd_in.append((rng.randint(-10**14, 10**14), rng.choice([-1, 1]) * rng.randint(1, 10**14)))
    for a, b in dd_in:
        cs.add(f"NetCheck.divDn {lint(a)} {lint(b)}", lint(fixed.div_dn(a, b)))
        cs.add(f"NetCheck.divUp {lint(a)} {lint(b)}", lint(fixed.div_up(a, b)))
    sq_in = [0, 1, 2, 3, 4, 5, 8, 9, 10, 15, 16, 17, 10**24 - 1, 10**24, 10**24 + 1]
    for s in (1234567, 10**17 + 3, 3 * 10**33 + 17):
        sq_in += [s * s - 1, s * s, s * s + 1]
    for _ in range(3):
        sq_in.append(rng.randint(0, 10**68))
    import math
    for x in sq_in:
        cs.add(f"NetCheck.isqrt {x}", str(math.isqrt(x)))
        cs.add(f"NetCheck.isqrtUp {x}", str(fixed.isqrt_up(x)))


def form_cases(cs, rng):
    cs.section("§3.1 exact operations")
    for c, L in [(0, 0), (-D, 3), (123456789, 1)]:
        cs.add(f"NetCheck.Form.const {lint(c)} {L}", lform(affine.const(c, L)))
    shapes = [0, 1, 3, 5]
    for L in shapes:
        for _ in range(2):
            A, B = rand_form(rng, L), rand_form(rng, L)
            cs.add(f"NetCheck.Form.add {lform(A)} {lform(B)}", lform(affine.add(A, B)))
            cs.add(f"NetCheck.Form.sub {lform(A)} {lform(B)}", lform(affine.sub(A, B)))
            cs.add(f"NetCheck.Form.neg {lform(A)}", lform(affine.neg(A)))
            k = rng.randint(-10**12, 10**12)
            cs.add(f"NetCheck.Form.addConst {lform(A)} {lint(k)}", lform(affine.add_const(A, k)))
            cs.add(f"NetCheck.Form.lo {lform(A)}", lint(affine.lo(A)))
            cs.add(f"NetCheck.Form.hi {lform(A)}", lint(affine.hi(A)))

    cs.section("§3.2 scale")
    sc = [(1, 2), (-1, 2), (3, 7), (-3, 7), (0, 1), (1, 1), (10**6, 1), (1, 10**6),
          (-27, 2000), (123, 2 * 4000), (5, 10)]
    for num, den in sc:
        L = rng.choice(shapes)
        A = rand_form(rng, L)
        cs.add(f"NetCheck.Form.scale {lform(A)} {lint(num)} {lint(den)}",
               lform(affine.scale(A, num, den)))
    # ties in scale: c·num/den exactly halfway, positive and negative
    for A, num, den in [(AF(1, [3, -3, 0], 0), 1, 2), (AF(-1, [5, -5], 1), 1, 2),
                        (AF(5, [15, -25], 0), 1, 10), (AF(0, [0], 0), 7, 3)]:
        cs.add(f"NetCheck.Form.scale {lform(A)} {lint(num)} {lint(den)}",
               lform(affine.scale(A, num, den)))

    cs.section("§3.3–3.5 products and squares")
    for rule in ("plain", "tight"):
        for L in shapes:
            for _ in range(3):
                A, B = rand_form(rng, L), rand_form(rng, L)
                cs.add(f"NetCheck.Form.mul {lform(A)} {lform(B)} .{rule}",
                       lform(affine.mul(A, B, rule)))
                cs.add(f"NetCheck.Form.sqr {lform(A)} .{rule}", lform(affine.sqr(A, rule)))
        # small values: odd Pp + Pn, ties, zero radii, negative centre with r > 0
        for A, B in [(AF(1, [1, 1], 0), AF(1, [1, -2], 0)), (AF(-3, [1], 1), AF(2, [-1], 0)),
                     (AF(0, [], 0), AF(5, [], 2)), (AF(-D, [D // 2], 3), AF(D, [D // 2], 0)),
                     (AF(-7, [3, 0, -2], 5), AF(-7, [3, 0, -2], 5))]:
            cs.add(f"NetCheck.Form.mul {lform(A)} {lform(B)} .{rule}",
                   lform(affine.mul(A, B, rule)))
            cs.add(f"NetCheck.Form.sqr {lform(A)} .{rule}", lform(affine.sqr(A, rule)))

    cs.section("§3.6 lift")
    for A, Lt, k in [(AF(3, [1, -2], 5), 4, None), (AF(3, [1, -2], 5), 4, 3),
                     (AF(3, [1, -2], 5), 2, None), (AF(-3, [], 0), 3, 0),
                     (AF(-3, [7], 9), 3, 2), (AF(0, [1, 2, 3], 4), 3, 1)]:
        kk = "none" if k is None else f"(some {k})"
        cs.add(f"NetCheck.Form.lift {lform(A)} {Lt} {kk}", lform(affine.lift(A, Lt, k)))


def qform_cases(cs, rng):
    cs.section("§3.8 quadratic forms")
    for K, L in [(1, 1), (2, 2), (2, 4), (3, 3), (3, 5), (4, 4)]:
        nb = K * (K + 1) // 2
        for _ in range(2):
            A, B = rand_qform(rng, L, K), rand_qform(rng, L, K)
            cs.add(f"NetCheck.QForm.add {lqform(A)} {lqform(B)}", lqform(affine.q_add(A, B)))
            cs.add(f"NetCheck.QForm.sub {lqform(A)} {lqform(B)}", lqform(affine.q_sub(A, B)))
            cs.add(f"NetCheck.QForm.neg {lqform(A)}", lqform(affine.q_neg(A)))
            k = rng.randint(-10**12, 10**12)
            cs.add(f"NetCheck.QForm.addConst {lqform(A)} {lint(k)}",
                   lqform(affine.q_add_const(A, k)))
            num, den = rng.choice([(1, 2), (-1, 2), (3, 7), (-27, 2000), (10**6, 1), (0, 1)])
            cs.add(f"NetCheck.QForm.scale {lqform(A)} {lint(num)} {lint(den)}",
                   lqform(affine.q_scale(A, num, den)))
            lo, hi = affine.q_bounds(A, K)
            cs.add(f"NetCheck.QForm.bounds {K} {lqform(A)}", lpair((lo, hi)))
            Lt = L + rng.randint(0, 2)
            kk = rng.choice([None, Lt - 1])
            cs.add(f"NetCheck.QForm.lift {lqform(A)} {Lt} {'none' if kk is None else f'(some {kk})'}",
                   lqform(affine.q_lift(A, Lt, kk)))
            F = rand_form(rng, L)
            cs.add(f"NetCheck.QForm.ofForm {lform(F)} {nb}", lqform(affine.q_from_af(F, nb)))
        # products (operands with no linear-only symbols: length K)
        for _ in range(3):
            A, B = rand_qform(rng, K, K), rand_qform(rng, K, K)
            cs.add(f"NetCheck.QForm.mul {K} {lqform(A)} {lqform(B)}",
                   lqform(affine.q_mul(A, B, K)))
            cs.add(f"NetCheck.QForm.mul {K} {lqform(A)} {lqform(A)}",
                   lqform(affine.q_mul(A, A, K)))
        # a product whose operands are longer than K with zero linear-only entries
        A, B = rand_qform(rng, K, K), rand_qform(rng, K, K)
        A.a += [0, 0]
        B.a += [0, 0]
        cs.add(f"NetCheck.QForm.mul {K} {lqform(A)} {lqform(B)}", lqform(affine.q_mul(A, B, K)))
    # small hand cases: zero radii, negative diagonals, ties
    for A, B, K in [(QF(1, [1], [1], 0), QF(1, [-1], [0], 0), 1),
                    (QF(0, [1, -1], [1, 0, -1], 0), QF(0, [1, 1], [0, 0, 0], 1), 2),
                    (QF(-D, [D // 2, 0], [0, D // 3, 0], 7), QF(D, [0, D // 2], [D // 5, 0, 1], 0), 2)]:
        cs.add(f"NetCheck.QForm.mul {K} {lqform(A)} {lqform(B)}", lqform(affine.q_mul(A, B, K)))
        cs.add(f"NetCheck.QForm.bounds {K} {lqform(A)}", lpair(affine.q_bounds(A, K)))
        cs.add(f"NetCheck.QForm.bounds {K} {lqform(B)}", lpair(affine.q_bounds(B, K)))


class _Leaf:
    def __init__(self, c0, S, C, w, regions):
        self.c0, self.S, self.C, self.w, self.regions = c0, S, C, w, regions


def parser_cases(cs, rng):
    cs.section("Lean certificate text format (spec §8.1)")
    # Kernel evaluation of a String literal costs milliseconds per character (it re-encodes
    # the literal as UTF-8 inside the kernel), so most cases use a small netlist shape.
    def leaf(n, m, mos, big):
        lim = 2 * D if big else 10**4
        return {"leaf": _Leaf(
            c0=[rng.randint(-lim, lim) for _ in range(n)],
            S=[[rnd_int(rng, lim) for _ in range(m + 1)] for _ in range(n)],
            C=[[rnd_int(rng, 5 * lim) for _ in range(n)] for _ in range(n)],
            w=[rng.randint(1, lim) for _ in range(n)],
            regions={name: rng.choice(["cutoff", "triode", "sat"]) for name in reversed(mos)})}

    # one leaf of realistic size (2 nodes, 8 parameters, 3 MOS, 13-digit numbers)
    params8 = ["n.mucox", "n.vt0", "n.eta", "p.mucox", "p.vt0", "p.eta", "T", "VDD"]
    s = encode(leaf(2, 8, ["M1", "M2", "M3"], True), params8, 2, ["M1", "M2", "M3"])
    cs.add(f"NetCheck.parseCert {lstr(s)}", lopt_tree(parse_lean_text(s)))
    params = ["n.mucox", "T"]
    mos = ["M1"]
    n, m = 1, len(params)
    small = lambda: leaf(n, m, mos, False)
    trees = [{"split": {"param": "T", "at": 300 * D}, "lo": small(), "hi": small()},
             {"split": {"param": "T", "at": -5}, "lo": small(),
              "hi": {"split": {"param": "n.mucox", "at": 0}, "lo": small(), "hi": small()}}]
    texts = [encode(t, params, n, mos) for t in trees]
    for s in texts:
        cs.add(f"NetCheck.parseCert {lstr(s)}", lopt_tree(parse_lean_text(s)))
    good = texts[0]
    toks = good.split(" ")
    variants = [
        "",                                             # empty
        "   ",                                          # only whitespace
        MAGIC,                                          # header only
        " ".join(toks[:4]),                             # no tree
        "\n" + good.replace(" ", "\n\t ") + " \r\n",    # other whitespace: accepted
        good + " 0",                                    # trailing data
        good + " L",                                    # trailing node
        " ".join(toks[:-1]),                            # truncated (one tag missing)
        " ".join(toks[:len(toks) // 2]),                # truncated in the middle
        good.replace(" L ", " L x", 1),                 # non-digit glued to a number
        good.replace(" L ", " L 1a ", 1),               # letter inside a number token
        good.replace(" L ", " L +5 ", 1),               # plus sign
        good.replace(" L ", " L 007 ", 1),              # leading zeros
        good.replace(" L ", " L - ", 1),                # bare minus
        good.replace(" L ", " L -0 ", 1),               # -0 (allowed by the decimal pattern)
        good.replace(" L ", " L 1.5 ", 1),              # decimal point
        good.replace(" L ", " L 1e3 ", 1),              # exponent
        "NC2" + good[3:],                               # wrong magic
        good.replace("NC1 1 ", "NC1 -1 ", 1),           # negative dimension
        good.replace("S 1 ", "S -1 ", 1),               # negative split dimension
        good.replace("S 1 ", "X 1 ", 1),                # unknown node marker
        " ".join(toks[:-1] + ["3"]),                    # region tag out of range
        " ".join(toks[:-1] + ["-1"]),                   # negative region tag
        good.replace("NC1 1 2 1", "NC1 1 2 2", 1),      # wrong MOS count: misaligned
        good.replace("NC1 1 2 1", "NC1 1 1 1", 1),      # wrong parameter count: misaligned
        good.replace("NC1 1 2 1", "NC1 2 2 1", 1),      # wrong node count: misaligned
        "NC1 0 0 0 L",                                  # n = m = nmos = 0... m + 1 = 1 S entry per row, n = 0 rows
        "NC1 0 0 0 S 0 1 L L",                          # smallest split
        "NC1 0 0 0 S 0 1 L",                            # split missing its second child
        "NC1 1 0 1 L 5 6 7 8 2",                        # n = 1, m = 0, one tag
        "NC1 1 0 1 L -0 -6 7 8 0",                      # -0 reads as 0
        "NC1 1 0 1 L 5 6 7 8 1 \n",                     # trailing whitespace
        "NC1 1 0 1 L 5 6 7 8 2 L",                      # two trees
        "NC1 1 0 1 L 5 6 7 8 2 ",                  # non-ASCII whitespace is not whitespace
        "NC1 1 0 1 L 5 6 7 8 ２",                        # full-width digit
        f"NC1 1 0 1 L {'9' * 40} -{'9' * 40} 7 8 2",    # 40 digits: accepted
        f"NC1 1 0 1 L {'9' * 41} 6 7 8 2",              # 41 digits
        f"NC1 1 0 1 L 5 -1{'0' * 40} 7 8 2",            # 41 digits after the sign
        f"NC1 1 0 1 L 5 6 7 {'0' * 41} 2",              # leading zeros past the limit
    ]
    for s in variants:
        cs.add(f"NetCheck.parseCert {lstr(s)}", lopt_tree(parse_lean_text(s)))
    # Long inputs, built in Lean from short pieces (a long String literal is slow and deeply
    # recursive in the kernel); compared through `isSome` (a 200-deep tree literal is too).
    split = " S 0 1"
    for pieces in [[("NC1 0 0 0", 1), (split, 200), (" L", 201)],      # 200 splits: accepted
                   [("NC1 0 0 0", 1), (split, 201), (" L", 202)],      # 201 splits on a path
                   [("NC1 0 0 0", 1), (split, 151), (" L", 151),       # 301 splits, at most
                    (split, 150), (" L", 151)]]:                        # 151 on a path: accepted
        text = "".join(p * k for p, k in pieces)
        expr = " ++ ".join(f"(List.replicate {k} {lstr(p)}.toByteArray.data.toList).flatten"
                           for p, k in pieces)
        ok = parse_lean_text(text) is not None
        cs.add(f"(NetCheck.parseBytes ({expr})).isSome", "true" if ok else "false")


HEADER = """/-
Generated by `gen/net/vectors.py arith` from the Python reference (`gen/net/fixed.py`,
`gen/net/affine.py`, the text decoder `parse_lean_text`). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py arith -o NetCheckTests/Arith.lean
Each case is closed by kernel evaluation (`{tactic}`). {count} cases.
-/
import NetCheck
"""


def arith_file() -> str:
    rng = random.Random(SEED)
    cs = Cases()
    fixed_cases(cs, rng)
    form_cases(cs, rng)
    qform_cases(cs, rng)
    parser_cases(cs, rng)
    out = [HEADER.format(tactic=TACTIC, count=cs.count())]
    for title, cases in cs.sections:
        out.append(f"\n/-! ## {title} -/\n")
        out.extend(c + "\n" for c in cases)
    return "".join(out)


# ================================================================== stages and certs
#
# Conformance of the Lean checker (NetCheck/Circuit.lean, Leaf.lean, Cover.lean) with the
# Python reference on real circuits: `stages` compares stage values of single leaves, `certs`
# whole certificates (accepted, and tampered variants rejected). Every expected value and
# verdict is computed by the reference's own functions (check.py, cert.py; stage values by the
# hook `check.leaf_stages`); nothing of the check is re-implemented here.

import subprocess                                       # noqa: E402
import tempfile                                         # noqa: E402

if __package__ in (None, ""):
    from net import check, netlist as _netlist, ranges as _ranges      # noqa: E402
else:
    from . import check, netlist as _netlist, ranges as _ranges

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (Lean namespace, file stem under specs/net or in the work directory)
CIRCUITS = (("Ota", "ota5_unity"), ("Fc", "fc_unity"))
PROCESS_ORDER = ["n.mucox", "n.vt0", "n.eta", "p.mucox", "p.vt0", "p.eta", "T"]

# A variant of ota5_unity that exercises what the frozen circuits do not: resistors (one to a
# free node, one between free nodes), a constant-valued rail and a constant current source.
# Generated into the work directory; not a spec file.
OTAR_SP = """* ota5_unity with resistors and constant sources (conformance variant, gen/net/vectors.py)
M1   A   vcm P   0   nfet_01v8 W=8   L=1
M2   OUT OUT P   0   nfet_01v8 W=8   L=1
M3   A   A   vdd vdd pfet_01v8 W=12  L=1
M4   OUT A   vdd vdd pfet_01v8 W=12  L=1
M5   P   VBN 0   0   nfet_01v8 W=16  L=1
MB1  VBN VBN 0   0   nfet_01v8 W=16  L=1
R1   OUT 0   2meg
R2   A   OUT 4meg
vdd  vdd 0   1.8
vcm  vcm 0   0.9
iref vdd VBN 20u
.end
"""
OTAR_TOML = """[temperature]
lo_c = 0
hi_c = 60
ref_c = 27

[process.n]
mucox = [290, 310]
vt0 = [0.42, 0.43]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.08

[process.p]
mucox = [68, 72]
vt0 = [0.52, 0.53]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.10

[sources.vdd]
value = [1.75, 1.85]

[spec]
margin = 0.02
d_min = 0.02
triode_by_design = []

[models]
nfet_01v8 = { pol = "n" }
pfet_01v8 = { pol = "p" }
"""
VARIANTS = {"otar_unity": (OTAR_SP, OTAR_TOML)}


def _vcm_point_variant():
    """ota5_unity with the source vcm ranged over the point [1, 1]."""
    with open(os.path.join(ROOT, "specs", "net", "ota5_unity.sp"), encoding="utf-8") as f:
        sp = f.read()
    with open(os.path.join(ROOT, "specs", "net", "ota5_unity.toml"), encoding="utf-8") as f:
        toml = f.read()
    old = "value = [0.80, 1.00]      # V, input common mode"
    if old not in toml:
        raise ValueError("ota5_unity.toml: vcm range line not found")
    return sp, toml.replace(old, "value = [1.00, 1.00]")


def circuit_paths(name, work):
    """(netlist, ranges) paths of a frozen circuit (specs/net) or a variant (work dir)."""
    if name == "ota5_vcmpoint" and name not in VARIANTS:
        VARIANTS[name] = _vcm_point_variant()
    if name in VARIANTS:
        d = os.path.join(work, name)
        os.makedirs(d, exist_ok=True)
        sp, toml = VARIANTS[name]
        paths = (os.path.join(d, name + ".sp"), os.path.join(d, name + ".toml"))
        for p, text in zip(paths, (sp, toml)):
            with open(p, "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
        return paths
    stem = name                                   # a ranged-λ0 or second-model ranges file
    for suffix in ("_lam", "_lin", "_off", "_rx", "_bd", "_xw"):
        if name.endswith(suffix):
            stem = name[:-len(suffix)]
    return (os.path.join(ROOT, "specs", "net", stem + ".sp"),
            os.path.join(ROOT, "specs", "net", name + ".toml"))


def load_certified(name, work):
    """(net, rg, tree, base, claim): the circuit and its full-range certificate and claim, from
    work/<name>/cert.json if present, else made there by the reference search with the vector settings
    (`python -m gen.net.pyref_gen.ref_search`, the deprecated reference search, under
    search.vector_settings' values; deterministic)."""
    sp, toml = circuit_paths(name, work)
    d = os.path.join(work, name)
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "cert.json")
    if not os.path.exists(path):
        env = {**os.environ, "SECANT": "0", "REGION_REWIDTH": "0", "GAIN_R_INFL": "1e-7"}
        subprocess.run([sys.executable, "-m", "gen.net.pyref_gen.ref_search", sp, toml, "-o", path],
                       cwd=ROOT, check=True, stdout=subprocess.DEVNULL, timeout=600, env=env)  # vector settings
    rg = _ranges.load(toml)
    net = _netlist.load(sp, models=rg.models)
    _netlist.validate_ranges(net, rg)
    if rg.param_names[:7] != PROCESS_ORDER or rg.param_names[7:] != list(rg.sources):
        raise ValueError(f"{name}: unexpected parameter order {rg.param_names}")
    tree, _, base = cert.read(path, net, rg)
    claim = cert.read_claim(path + ".claim.json", net, rg)
    return net, rg, tree, base, claim


# ------------------------------------------------------------------ Lean values of the inputs

def lrat(x) -> str:
    num, den = x
    return f"({num} / {den} : Rat)"


def lean_elems(net, rg):
    """The deck elements that are Lean `elems`, in order: not V cards (rails), not diodes
    (`diodes`, spec §17.1) and not ranged resistors (`resx`, spec §16.4)."""
    return [e for e in net.elements if e.kind not in ("V", "D")
            and not (e.kind == "R" and e.name in getattr(rg, "elem_g", {}))]


def lpexpr(e, srcs) -> str:
    """`NetCheck.PExpr nx` of a parameter expression (spec §16.1; `pexpr` tuples): a variable is
    `ext k` with k its index in `srcs` (parameter 7 + k)."""
    k = e[0]
    if k == "const":
        q = e[1]
        return f"(.const {lrat((q.numerator, q.denominator))})"
    if k == "var":
        return f"(.ext {srcs.index(e[1])})"
    return f"(.{k} {lpexpr(e[1], srcs)} {lpexpr(e[2], srcs)})"


def lean_inputs(net, rg, diodes=False) -> str:
    """`netlist : NetCheck.Netlist n r nx` and `ranges : NetCheck.Ranges nx` of a circuit.
    Rails are the V sources in netlist order; external parameter k is `rg.sources`' k-th
    source (parameter 7 + k). Diodes (spec §17) are written as `diodes` only when `diodes`
    is set (the vectors of `NetCheck.Dev.checkCertX`, the one check that reads them); otherwise
    a deck with diodes raises, so no other writer drops them."""
    if net.diodes and not diodes:
        raise ValueError("diodes (D cards) are only in the generic DC check with diodes "
                         "(NetCheck.Dev.checkCertX, spec §17)")
    srcs = list(rg.sources)
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    vs = [e for e in net.elements if e.kind == "V"]
    rails = {e.terminals[0]: j for j, e in enumerate(vs)}

    def node(x):
        if x == _netlist.GROUND:
            return ".gnd"
        if x in rails:
            return f"(.rail {rails[x]})"
        return f"(.free {idx[x]})"

    def src(e):
        return f"(.ext {srcs.index(e.name)})" if e.name in rg.sources else f"(.const {lrat(e.value)})"

    from . import devmodels
    tag = devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT)).LEAN_TAG
    elems = []
    for e in net.elements:
        if e.kind == "M":
            d, g, s, b = e.terminals
            elems.append(f".mos {lstr(e.name)} {tag} .{e.pol} {node(d)} {node(g)} {node(s)} "
                         f"{node(b)} {lrat(e.wl)} {lrat(e.l)}")
        elif e.kind == "R" and e.name in getattr(rg, "elem_g", {}):
            continue                     # a ranged resistor: `resx`, not an element (§16.4)
        elif e.kind == "D":
            continue                     # a diode: `diodes`, not an element (§17.1)
        elif e.kind == "R":
            elems.append(f".res {lstr(e.name)} {node(e.terminals[0])} {node(e.terminals[1])} "
                         f"{lrat(e.value)}")
        elif e.kind == "I":
            elems.append(f".isrc {lstr(e.name)} {node(e.terminals[0])} {node(e.terminals[1])} "
                         f"{src(e)}")
        elif e.kind == "C":
            elems.append(f".cap {lstr(e.name)} {node(e.terminals[0])} {node(e.terminals[1])} "
                         f"{lrat(e.value)}")
        elif e.kind != "V":
            raise ValueError(f"{e.name}: unknown element kind {e.kind}")
    def tech(pol):
        """`Tech nx`: lambda0 (a SrcVal: `.const` or, ranged, `.ext k` named in a comment),
        kappa."""
        lam = rg.lambda_name(pol)
        kap = lrat(rg.process[pol]['kappa'])
        if lam is None:
            return f"⟨(.const {lrat(rg.process[pol]['lambda0'])}), {kap}⟩"
        k = srcs.index(lam)
        return f"⟨(.ext {k}), {kap}⟩  -- lambda0 = external parameter {k} ({lam})"
    def ov_lines():
        """`ovN`/`ovP := ⟨cgso, cgdo⟩` (F/µm, spec §13.2), each only when nonzero (the field's
        default is ⟨0, 0⟩, so a netlist without overlaps prints as before)."""
        out = ""
        for pol, f in (("n", "ovN"), ("p", "ovP")):
            so, do = (rg.process[pol].get(k, (0, 1)) for k in ("cgso", "cgdo"))
            if so[0] != 0 or do[0] != 0:
                out += f"  {f} := ⟨{lrat(so)}, {lrat(do)}⟩\n"
        for pol, f in (("n", "coxN"), ("p", "coxP")):     # S2 (§13.10), only when nonzero
            cx = rg.process[pol].get("cox", (0, 1))
            if cx[0] != 0:
                out += f"  {f} := {lrat(cx)}\n"
        for pol, f in (("n", "modelN"), ("p", "modelP")):  # model parameters (§5.4), if any
            vals = getattr(rg, "model_params", {}).get(pol) or []
            if vals:
                items = []
                for i in range(len(vals)):
                    kind, v = rg.model_param(pol, i)
                    items.append(f"(.const {lrat(v)})" if kind == "q"
                                 else f"(.ext {srcs.index(v)})")
                out += f"  {f} := [{', '.join(items)}]\n"
        return out
    def vtoff_line():
        """`vtOff` (spec §16.3), one entry per element (V cards are rails, not elements), only
        when some MOS has an offset that is not the literal 0."""
        return off_line("vtOff", "dvt0")
    def off_line(field, key):
        """`vtOff` / `betaOff`: one entry per element, positional over `elems` (non-MOS
        entries `.const 0`), only when some MOS has a `key` offset that is not the literal 0."""
        offs = {d: x for (d, k), x in getattr(rg, "dev_off", {}).items() if k == key}
        if all(check.is_zero_literal(x) for x in offs.values()):
            return ""
        zero = ("const", Fraction(0))
        es = lean_elems(net, rg)
        ents = [lpexpr(offs.get(e.name, zero) if e.kind == "M" else zero, srcs)
                for e in es]
        return f"  {field} := [" + ", ".join(ents) + "]\n"
    def betaoff_line():
        """`betaOff` (the gain factor µCox·(1 + δβ), spec §16.3)."""
        return off_line("betaOff", "dbeta")
    def resx_line():
        """`resx` (spec §16.4): the ranged resistors in deck order, only when there is one."""
        rs = [e for e in net.elements if e.kind == "R" and e.name in getattr(rg, "elem_g", {})]
        if not rs:
            return ""
        ents = [f"{{ name := {lstr(e.name)}, a := {node(e.terminals[0])}, "
                f"b := {node(e.terminals[1])}, g := {lpexpr(rg.elem_g[e.name], srcs)} }}"
                for e in rs]
        return "  resx := [\n    " + ",\n    ".join(ents) + "]\n"
    def dio_line():
        """`diodes` (spec §17.1): the D cards in deck order, only when there is one."""
        if not net.diodes:
            return ""
        diode_constants = check.diode_constants
        q = lambda f: lrat((f.numerator, f.denominator))
        ents = []
        for e, xn, c, ceg, lnA, ln in diode_constants(net, rg):   # Shockley: [lnIs, xn, c, ceg, lnA]
            lnis = f"(.ext {srcs.index(ln)})" if isinstance(ln, str) else f"(.const {q(ln)})"
            ents.append(f"{{ name := {lstr(e.name)}, a := {node(e.terminals[0])}, "
                        f"b := {node(e.terminals[1])},\n      vals := [{lnis}, (.const {q(xn)}),\n"
                        f"        (.const {q(c)}), (.const {q(ceg)}),\n        (.const {q(lnA)})] }}")
        return "  diodes := [\n    " + ",\n    ".join(ents) + "]\n"
    n, r, nx = len(net.nodes), len(vs), len(srcs)
    rail_l = ", ".join(f"⟨{lstr(e.terminals[0])}, {lstr(e.name)}, {src(e)}⟩" for e in vs)
    return (f"def netlist : NetCheck.Netlist {n} {r} {nx} where\n"
            f"  nodeNames := [{', '.join(lstr(x) for x in net.nodes)}]\n"
            f"  rails := [{rail_l}]\n"
            f"  techN := {tech('n')}\n"
            f"  techP := {tech('p')}\n"
            f"  T0 := {lrat(rg.t0)}\n"
            f"  elems := [\n    " + ",\n    ".join(elems) + "]\n" + ov_lines() + vtoff_line() + betaoff_line() + resx_line() + dio_line() + "\n"
            + lean_ranges("ranges", rg))


def lean_wins(name, net, rg) -> str:
    """`name : List (NetCheck.DiffWin n r)` of [spec.offset] (spec §16.8): one window
    ⟨a, b, −max, max⟩, terminals as in `lean_inputs` (ground, rail j = j-th V source, free i)."""
    o = rg.offset
    vs = [e for e in net.elements if e.kind == "V"]
    rails = {e.terminals[0]: j for j, e in enumerate(vs)}
    idx = {nd: i for i, nd in enumerate(net.nodes)}

    def node(x):
        if x == _netlist.GROUND:
            return ".gnd"
        if x in rails:
            return f".rail {rails[x]}"
        return f".free {idx[x]}"
    y = Fraction(*o.max)
    return (f"/-- The difference window of [spec.offset]: −{float(y):g} V ≤ V({o.a}) − V({o.b}) ≤ "
            f"{float(y):g} V. -/\n"
            f"def {name} : List (NetCheck.DiffWin {len(net.nodes)} {len(vs)}) :=\n"
            f"  [⟨{node(o.a)}, {node(o.b)}, {lrat(o.lo)}, {lrat(o.hi)}⟩]\n")


def lean_ranges(name, rg) -> str:
    """`name : NetCheck.Ranges nx` (external parameter k = `rg.sources`' k-th source)."""
    iv = lambda p: f"⟨{lrat(p[0])}, {lrat(p[1])}⟩"
    proc = lambda pol: ", ".join(iv(rg.process[pol][k]) for k in ("mucox", "vt0", "eta"))
    return (f"def {name} : NetCheck.Ranges {len(rg.sources)} where\n"
            f"  nmos := ⟨{proc('n')}⟩\n"
            f"  pmos := ⟨{proc('p')}⟩\n"
            f"  T := {iv((rg.t_lo, rg.t_hi))}\n"
            f"  ext := [{', '.join(iv(rg.sources[s]) for s in rg.sources)}]\n")


def lean_spec(name, net, rg, claim) -> str:
    """`name : NetCheck.Spec n`: margin, d_min, triode-by-design names and the claim."""
    wins = ", ".join(f"⟨{lrat(claim.windows[nd][0])}, {lrat(claim.windows[nd][1])}⟩"
                     for nd in net.nodes)
    rads = ", ".join(lrat(claim.isolation[nd]) for nd in net.nodes)
    return (f"def {name} : NetCheck.Spec {len(net.nodes)} where\n"
            f"  margin := {lrat(rg.margin)}\n"
            f"  dMin := {lrat(rg.d_min)}\n"
            f"  triodeByDesign := [{', '.join(lstr(x) for x in rg.triode_by_design)}]\n"
            f"  windows := [{wins}]\n"
            f"  rads := [{rads}]\n")


def lbox(box) -> str:
    return "[" + ", ".join(f"({lo}, {hi})" for lo, hi in box) + "]"


def lleaf(lf, mos_names) -> str:
    rows = lambda M: "[" + ", ".join(llist(r) for r in M) + "]"
    regs = "[" + ", ".join("." + lf.regions[nm] for nm in mos_names) + "]"
    return f"⟨{llist(lf.c0)}, {rows(lf.S)}, {rows(lf.C)}, {llist(lf.w)}, {regs}⟩"


# ------------------------------------------------------------------ stage values (reference)

def stage_values(net, rg, leaf):
    """(theta, guard lower bounds, B2, rho2, windows in node order, failed stage) of a leaf, from
    the reference hook `check.leaf_stages` (the helpers `check_leaf` itself calls)."""
    st = check.leaf_stages(net, rg, leaf)
    if "structure" in st:
        raise ValueError(f"structure: {st['structure']}")
    return (st["theta"], [g[3] for g in st["guards"]], st["B2"], st["rho2"],
            [st["windows"][nd] for nd in net.nodes], st["verdict"])


def leaf_items(net, rg, tree, base):
    """(path, box, leaf) of every leaf, from the reference cover walk (cert.iter_leaves)."""
    items = list(cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base))
    for path, box, leaf in items:
        if box is None:
            raise ValueError(f"leaf {path}: {leaf}")
    return [(p, check.Leaf(box=b, c0=l.c0, S=l.S, C=l.C, w=l.w, regions=l.regions))
            for p, b, l in items]


STAGES_HEADER = """/-
Generated by `gen/net/vectors.py stages` from the Python reference (`gen/net/check.py`,
`gen/net/cert.py`). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py stages -o NetCheckTests/Stages.lean
For three leaves of each circuit's full-range certificate (made by the reference search with
its default settings): the θ bounds, every region-guard lower bound, `B2`, `ρ2` and the per-node
tube bounds equal the Lean stage functions, and the leaf passes; for the first leaf with every
tag set to `cutoff` and to `triode` the same stages equal and the leaf fails, as in Python.
Expected values come from the reference hook `check.leaf_stages`. Stage equalities are evaluated with `native_decide` (test library); one `ota5_unity`
leaf is also checked by the kernel (`decide +kernel`).
Circuits: {circuits}.
-/
import NetCheck
"""


def stage_section(ns, name, work, kernel_leaf):
    net, rg, tree, base, claim = load_certified(name, work)
    mos = [e.name for e in net.mos]
    items = leaf_items(net, rg, tree, base)
    out = [f"\n/-! ## {name} ({len(items)} leaves) -/\n\nnamespace NetCheckTests.{ns}\n\n",
           lean_inputs(net, rg), "\n", lean_spec("spec", net, rg, claim), "\n",
           f"example : NetCheck.rootBox ranges = {lbox(check.root_box(net, rg))} := "
           "by native_decide\n"]

    def stage_examples(B, L, leaf, verdict_ok):
        th, guards, B2, rho2, win, failed = stage_values(net, rg, leaf)
        res = check.check_leaf(net, rg, leaf, claim=claim)
        if res.ok != verdict_ok or (verdict_ok and (failed or res.B2 != B2 or res.rho2 != rho2)):
            raise ValueError(f"{name}: leaf_stages and check_leaf disagree")
        wl = "[" + ", ".join(f"({a}, {b})" for a, b in win) + "]"
        return (f"example : NetCheck.leafTheta netlist {B} = ({th[0]}, {th[1]}) := "
                "by native_decide\n"
                f"example : NetCheck.regionGuards {L}.regions "
                f"(NetCheck.circuitForms netlist {B} {L}).dev = {llist(guards)} := "
                "by native_decide\n"
                f"example : NetCheck.boundB netlist {B} {L} = "
                f"[{', '.join(llist(r) for r in B2)}] := by native_decide\n"
                f"example : NetCheck.residualRho netlist {B} {L} = {llist(rho2)} := "
                "by native_decide\n"
                f"example : NetCheck.nodeBounds netlist {B} {L} = {wl} := by native_decide\n"
                f"example : NetCheck.checkLeaf netlist {B} {L} spec = "
                f"{'true' if verdict_ok else 'false'} := by native_decide\n"), res

    picks = sorted({0, len(items) // 2, len(items) - 1})
    for k in picks:
        path, leaf = items[k]
        B, L = f"box{k}", f"leaf{k}"
        out.append(f"\n/-! Leaf {k} (path `{path or 'root'}`) -/\n\n")
        out.append(f"def {B} : NetCheck.Box := {lbox(leaf.box)}\n\n")
        out.append(f"def {L} : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n")
        out.append(stage_examples(B, L, leaf, True)[0])
        if kernel_leaf and k == picks[0]:
            out.append(f"\n/-- The kernel evaluates the whole leaf check. -/\n"
                       f"example : NetCheck.checkLeaf netlist {B} {L} spec = true := "
                       "by decide +kernel\n")
    # every tag cutoff, every tag triode: all stages as in Python, verdict false as in Python
    path, leaf = items[0]
    for tag in ("cutoff", "triode"):
        lf = check.Leaf(box=leaf.box, c0=leaf.c0, S=leaf.S, C=leaf.C, w=leaf.w,
                        regions={nm: tag for nm in mos})
        L = f"leaf0{tag.capitalize()}"
        text, res = stage_examples("box0", L, lf, False)
        out.append(f"\n/-! Leaf {path or 'root'} with every tag `{tag}` "
                   f"(Python: fails at {res.failed}) -/\n\n")
        out.append(f"def {L} : NetCheck.LeafData := {lleaf(lf, mos)}\n\n")
        out.append(text)
    if kernel_leaf:
        out.append(structure_cases(net, rg, leaf, claim))
    out.append(f"\nend NetCheckTests.{ns}\n")
    return "".join(out)


def structure_cases(net, rg, leaf, claim) -> str:
    """Leaf 0 (which passes, above) made to fail the structure stage (spec §4.3) one way at a
    time: `checkLeaf … = false`. Where the reference can represent the change, its
    `check_leaf` must fail at `structure` (asserted). The Lean-only cases are tables the Python
    reference keys by name (spec §4.3, positional tables)."""
    import dataclasses
    mos = [e.name for e in net.mos]
    if not (net.elements[0] is net.mos[0] and len(net.nodes) == 4 and len(rg.sources) == 3
            and sum(e.kind == "V" for e in net.elements) == 2):
        raise ValueError("structure cases are written for ota5_unity (Elem 4 2 3)")
    nd0, ndl = net.nodes[0], net.nodes[-1]
    out = ["\n/-! Structure (spec §4.3): leaf 0 with one defect at a time; `checkLeaf` is false "
           "(the unchanged leaf passes, above) -/\n\n"]

    def py_structure(what, lf=None, nt=None, cl=None):
        res = check.check_leaf(nt or net, rg, lf or leaf, claim=cl or claim)
        if res.failed != "structure":
            raise ValueError(f"structure case {what}: reference fails at {res.failed!r}")
        return res.reason

    def case(name, desc, lean_def, lean_args, why):
        out.append(f"/-- {desc}. " + (f"Reference: structure, {why} -/\n" if why
                                       else "Lean-only (positional table). -/\n"))
        if lean_def:
            out.append(lean_def + "\n")
        out.append(f"example : NetCheck.checkLeaf {lean_args} = false := by native_decide\n\n")

    mk = lambda **kw: check.Leaf(**{**dict(box=leaf.box, c0=leaf.c0, S=leaf.S, C=leaf.C,
                                            w=leaf.w, regions=leaf.regions), **kw})
    lf = mk(w=[0] + list(leaf.w[1:]))
    case("wZero", "w[0] = 0", f"def leafWZero : NetCheck.LeafData := {lleaf(lf, mos)}",
         "netlist box0 leafWZero spec", py_structure("wZero", lf))
    lf = mk(c0=list(leaf.c0[:-1]))
    case("c0Short", "c0 one entry short", f"def leafC0Short : NetCheck.LeafData := {lleaf(lf, mos)}",
         "netlist box0 leafC0Short spec", py_structure("c0Short", lf))
    box = list(leaf.box)
    box[2] = (-1, box[2][1])
    lf = mk(box=box)
    case("etaNeg", "box lower end of n.eta = -1 (fixed point)",
         f"def boxEtaNeg : NetCheck.Box := {lbox(box)}",
         "netlist boxEtaNeg leaf0 spec", py_structure("etaNeg", lf))
    regs = {k: v for k, v in leaf.regions.items() if k != mos[-1]}
    case("tagMissing", f"region tag of {mos[-1]} missing", "",
         "netlist box0 { leaf0 with regions := leaf0.regions.dropLast } spec",
         py_structure("tagMissing", mk(regions=regs)))
    iso = dict(claim.isolation)
    iso[nd0] = (-1, 10**6)
    cl = check.Claim(claim.windows, iso)
    case("radNeg", f"{nd0}: claimed radius -1 µV", lean_spec("specRadNeg", net, rg, cl),
         "netlist box0 leaf0 specRadNeg", py_structure("radNeg", cl=cl))
    wins = dict(claim.windows)
    lo, hi = wins[nd0]
    wins[nd0] = (hi, lo)
    cl = check.Claim(wins, claim.isolation)
    case("windowInverted", f"{nd0}: claimed window with lo > hi",
         lean_spec("specWinInv", net, rg, cl), "netlist box0 leaf0 specWinInv",
         py_structure("windowInverted", cl=cl))
    from fractions import Fraction
    wins = dict(claim.windows)
    lo, hi = wins[nd0]
    lo13 = Fraction(*hi) + Fraction(1, 10**13)
    wins[nd0] = ((lo13.numerator, lo13.denominator), hi)
    cl = check.Claim(wins, claim.isolation)
    case("windowInverted13", f"{nd0}: claimed window with lo = hi + 10^-13",
         lean_spec("specWinInv13", net, rg, cl), "netlist box0 leaf0 specWinInv13",
         py_structure("windowInverted13", cl=cl))
    cl = check.Claim({k: v for k, v in claim.windows.items() if k != ndl}, claim.isolation)
    case("windowsShort", f"no claimed window for {ndl}", "",
         "netlist box0 leaf0 { spec with windows := spec.windows.dropLast }",
         py_structure("windowsShort", cl=cl))
    cl = check.Claim(claim.windows, {k: v for k, v in claim.isolation.items() if k != ndl})
    case("radsShort", f"no claimed radius for {ndl}", "",
         "netlist box0 leaf0 { spec with rads := spec.rads.dropLast }",
         py_structure("radsShort", cl=cl))
    e0 = net.mos[0]
    els = [dataclasses.replace(e, terminals=e.terminals[:3] + (nd0,)) if e is e0 else e
           for e in net.elements]
    case("bulkFree", f"bulk of {e0.name} on the unknown node {nd0}",
         "def bulkFree0 : List (NetCheck.Elem 4 2 3) → List (NetCheck.Elem 4 2 3)\n"
         "  | .mos nm md pol d g s _ wl l :: es => .mos nm md pol d g s (.free 0) wl l :: es\n"
         "  | es => es\n",
         "{ netlist with elems := bulkFree0 netlist.elems } box0 leaf0 spec",
         py_structure("bulkFree", nt=dataclasses.replace(net, elements=els)))
    case("railsShort", "one rail missing from the rails table", "",
         "{ netlist with rails := netlist.rails.dropLast } box0 leaf0 spec", None)
    case("nodeNamesShort", "one name missing from the node names", "",
         "{ netlist with nodeNames := netlist.nodeNames.dropLast } box0 leaf0 spec", None)
    return "".join(out)


STAGE_CIRCUITS = CIRCUITS + (("OtaR", "otar_unity"),)


def stages_file(work) -> str:
    out = [STAGES_HEADER.format(circuits=", ".join(n for _, n in STAGE_CIRCUITS))]
    for ns, name in STAGE_CIRCUITS:
        out.append(stage_section(ns, name, work, kernel_leaf=(name == "ota5_unity")))
    return "".join(out)


# ------------------------------------------------------------------ whole certificates

def encode_plain(t, n, m, nmos) -> str:
    """The text of a plain-data tree (`parse_lean_text`'s output form); for untampered trees
    equal to `to_lean_text`."""
    out = [MAGIC, str(n), str(m), str(nmos)]

    def walk(t):
        if t[0] == "split":
            out.extend(["S", str(t[1]), str(t[2])])
            walk(t[3])
            walk(t[4])
            return
        _, c0, S, C, w, regions = t
        out.append("L")
        out.extend(str(x) for x in c0)
        for row in S:
            out.extend(str(x) for x in row)
        for row in C:
            out.extend(str(x) for x in row)
        out.extend(str(x) for x in w)
        out.extend(str(x) for x in regions)

    walk(t)
    return " ".join(out)


def plain_to_tree(t, param_names, mos_names):
    """A plain-data tree as a reference cover tree (for `cert.check_cover`)."""
    if t[0] == "split":
        name = param_names[t[1]] if t[1] < len(param_names) else f"#{t[1]}"
        return {"split": {"param": name, "at": t[2]},
                "lo": plain_to_tree(t[3], param_names, mos_names),
                "hi": plain_to_tree(t[4], param_names, mos_names)}
    _, c0, S, C, w, regions = t
    return {"leaf": check.Leaf(box=None, c0=c0, S=S, C=C, w=w,
                               regions={nm: REGION_NAME[x] for nm, x in zip(mos_names, regions)})}


@_pyref_entry
def py_verdict(net, rg, text, claim):
    """(ok, reason) of the reference for a certificate text: the reference decoder, then the
    reference cover check with the claim."""
    from . import routing as _routing
    _routing.require_reference("py_verdict")
    t = parse_lean_text(text)
    if t is None:
        return False, "text does not parse (reference decoder)"
    counts = (len(net.nodes), len(rg.param_names), len(net.mos))
    if tuple(int(x) for x in text.split()[1:4]) != counts:
        return False, f"header counts differ from the netlist's (n, m, nmos) = {counts}"
    tree = plain_to_tree(t, rg.param_names, [e.name for e in net.mos])
    res = cert.check_cover(net, rg, tree, claim=claim)
    if res.ok:
        return True, ""
    path, reason = res.failures[0]
    return False, f"leaf {path or 'root'}: {reason}"


def wrap_text(text, width=100) -> str:
    """Break the token stream into lines (newlines are whitespace of the format)."""
    lines, cur = [], []
    size = 0
    for tok in text.split(" "):
        if cur and size + 1 + len(tok) > width:
            lines.append(" ".join(cur))
            cur, size = [], 0
        size += len(tok) + (1 if cur else 0)
        cur.append(tok)
    lines.append(" ".join(cur))
    return "\n".join(lines)


def lean_string(text) -> str:
    """A Lean string literal whose value is `text` (raw newlines are allowed in literals)."""
    return ('"' + text.replace("\\", "\\\\").replace('"', '\\"').replace("\f", "\\x0c")
            + '"')


def _bump(x: int) -> int:
    """`x` with its leading digit changed (one digit)."""
    s = str(abs(x))
    d = "2" if s[0] == "1" else "1"
    v = int(d + s[1:])
    return -v if x < 0 else v


def _leaves(t, acc=None):
    acc = [] if acc is None else acc
    if t[0] == "split":
        _leaves(t[3], acc)
        _leaves(t[4], acc)
    else:
        acc.append(t)
    return acc


def _replace(t, old, new):
    """`t` with the node `old` (by identity) replaced by `new`."""
    if t is old:
        return new
    if t[0] == "split":
        return ("split", t[1], t[2], _replace(t[3], old, new), _replace(t[4], old, new))
    return t


def digit_tamper(net, rg, t, field, claim):
    """The first leaf entry of `field` (c0, S, C, w; prefix order) whose one-digit change the
    reference rejects: (text, description, reason)."""
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    pos = {"c0": 1, "S": 2, "C": 3, "w": 4}[field]
    for li, lf in enumerate(_leaves(t)):
        val = lf[pos]
        flat = [(i, None) for i in range(len(val))] if field in ("c0", "w") else \
            [(i, j) for i in range(len(val)) for j in range(len(val[i]))]
        for i, j in flat:
            old = val[i] if j is None else val[i][j]
            if old == 0:
                continue
            new = _bump(old)
            if j is None:
                nv = list(val)
                nv[i] = new
            else:
                nv = [list(r) for r in val]
                nv[i][j] = new
            nl = lf[:pos] + (nv,) + lf[pos + 1:]
            text = encode_plain(_replace(t, lf, nl), n, m, nmos)
            ok, reason = py_verdict(net, rg, text, claim)
            if not ok:
                where = f"[{i}]" if j is None else f"[{i}][{j}]"
                return text, f"leaf {li}: {field}{where} {old} -> {new}", reason
    raise ValueError(f"no rejected one-digit change of {field}")


def text_tampers(net, rg, t, text, claim):
    """Tampered certificate texts: [(name, description, text, reference reason)]. Each is
    rejected by the reference (asserted)."""
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    out = []
    for field in ("c0", "w", "C", "S"):
        tx, desc, why = digit_tamper(net, rg, t, field, claim)
        out.append((f"digit{field}", desc, tx, why))
    if t[0] != "split":
        raise ValueError("the certificate tree has no split")
    root = check.root_box(net, rg)
    dim = t[1]
    tx = encode_plain(("split", dim, root[dim][1] + 1, t[3], t[4]), n, m, nmos)
    out.append(("splitOutside", f"root split of parameter {dim} moved to hi + 1", tx, None))
    tx = encode_plain(("split", dim, root[dim][1], t[3], t[4]), n, m, nmos)
    out.append(("splitAtHi", f"root split of parameter {dim} moved to hi (not strictly inside)",
                tx, None))
    # a leaf missing from the text: the tree no longer parses
    last = text.rfind(" L ")
    out.append(("leafCut", "the last leaf's tokens deleted", text[:last], None))
    # a split replaced by its lower child: the tree parses, the leaf gets the larger box

    def first_leaf_pair(u):
        if u[0] != "split":
            return None
        if u[3][0] == "leaf" and u[4][0] == "leaf":
            return u
        return first_leaf_pair(u[3]) or first_leaf_pair(u[4])
    sp = first_leaf_pair(t)
    out.append(("leafDropped", "a split of two leaves replaced by its lower leaf",
                encode_plain(_replace(t, sp, sp[3]), n, m, nmos), None))
    lf = _leaves(t)[0]
    regs = list(lf[5])
    regs[0] = 1 if regs[0] == 2 else 2
    out.append(("tag", f"leaf 0: tag of {net.mos[0].name} {REGION_NAME[lf[5][0]]} -> "
                f"{REGION_NAME[regs[0]]}",
                encode_plain(_replace(t, lf, lf[:5] + (regs,)), n, m, nmos), None))
    # a non-digit character in the first number of the first leaf
    i = text.index(" L ") + 3
    j = text.index(" ", i)
    out.append(("nonDigit", "last digit of the first c0 entry replaced by 'x'",
                text[:j - 1] + "x" + text[j:], None))
    out.append(("truncated", "the text cut in half", text[:len(text) // 2], None))
    out.append(("trailing", "one token appended", text + " 0", None))
    extra = encode_plain(_map_leaves(t, lambda lf: lf[:5] + (list(lf[5]) + [2],)),
                         n, m, nmos + 1)
    out.append(("extraTag", "header nmos + 1 and one extra tag per leaf", extra, None))
    res = []
    for name, desc, tx, why in out:
        ok, reason = py_verdict(net, rg, tx, claim)
        if ok:
            raise ValueError(f"tamper {name} is accepted by the reference")
        res.append((name, desc, tx, why or reason))
    return res


def _map_leaves(t, f):
    if t[0] == "split":
        return ("split", t[1], t[2], _map_leaves(t[3], f), _map_leaves(t[4], f))
    return f(t)


def low_digit_tampers(net, rg, t, claim):
    """The last digit of the first nonzero entry of c0, w, C, S of the first leaf changed by
    one: [(name, description, text, reference verdict, reason)]. Differential: the expected
    Lean verdict is the reference's, whatever it is."""
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    lf = _leaves(t)[0]
    out = []
    for field, pos in (("c0", 1), ("w", 4), ("C", 3), ("S", 2)):
        val = lf[pos]
        flat = [(i, None) for i in range(len(val))] if field in ("c0", "w") else \
            [(i, j) for i in range(len(val)) for j in range(len(val[i]))]
        i, j = next((i, j) for i, j in flat if (val[i] if j is None else val[i][j]) != 0)
        old = val[i] if j is None else val[i][j]
        new = old + (1 if old % 10 != 9 else -1) * (1 if old > 0 else -1)
        if j is None:
            nv = list(val)
            nv[i] = new
        else:
            nv = [list(r) for r in val]
            nv[i][j] = new
        tx = encode_plain(_replace(t, lf, lf[:pos] + (nv,) + lf[pos + 1:]), n, m, nmos)
        ok, reason = py_verdict(net, rg, tx, claim)
        where = f"[{i}]" if j is None else f"[{i}][{j}]"
        out.append((f"low{field}", f"leaf 0: {field}{where} {old} -> {new} (last digit)", tx,
                    ok, reason))
    return out


def claim_tampers(net, rg, tree, base, claim):
    """Claims the reference rejects: a window 0.1 mV too tight, a radius 1 µV too large (first
    node): [(name, description, claim, reason)]."""
    from fractions import Fraction
    nd = net.nodes[0]
    (a, b), hi = claim.windows[nd]
    lo = Fraction(a, b) + Fraction(1, 10**4)
    wins = dict(claim.windows)
    wins[nd] = ((lo.numerator, lo.denominator), hi)
    rad = Fraction(*claim.isolation[nd]) + Fraction(1, 10**6)
    isos = dict(claim.isolation)
    isos[nd] = (rad.numerator, rad.denominator)
    out = [("specTight", f"{nd}: window lower end raised by 0.1 mV", check.Claim(wins, claim.isolation)),
           ("specRadius", f"{nd}: isolation radius raised by 1 µV", check.Claim(claim.windows, isos))]
    res = []
    for name, desc, cl in out:
        cr = cert.check_cover(net, rg, tree, base=base, claim=cl)
        if cr.ok:
            raise ValueError(f"claim tamper {name} is accepted by the reference")
        path, reason = cr.failures[0]
        res.append((name, desc, cl, f"leaf {path or 'root'}: {reason}"))
    return res


CERTS_HEADER = """/-
Generated by `gen/net/vectors.py certs` from the Python reference (`gen/net/check.py`,
`gen/net/cert.py`, the text writer `to_lean_text`). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py certs -o NetCheckTests/Certs.lean
Whole certificates: each circuit's full-range certificate (made by the reference search with its
default settings), as one `String` literal in the Lean text format (spec §8.1), is accepted by
`NetCheck.checkCert` with its claim; tampered variants, each rejected by the reference (reason
in the comment), are rejected; one-digit changes of a last digit get the reference's verdict,
whatever it is. Evaluated with `native_decide` (test library). The netlists,
ranges and claims are those of `NetCheckTests/Stages.lean`.
-/
import NetCheckTests.Stages
"""


def spec_sign_cases(net, rg, claim):
    """(name, description, ranges, claim) of specs the spec-sign precondition (spec §7) rejects:
    margin < 0, d_min = 0, one isolation radius 0, every MOS exempt."""
    import dataclasses
    nd0 = net.nodes[0]
    iso = dict(claim.isolation)
    iso[nd0] = (0, 1)
    return [("specMarginNeg", "margin = -1/100", dataclasses.replace(rg, margin=(-1, 100)), claim),
            ("specDMinZero", "d_min = 0", dataclasses.replace(rg, d_min=(0, 1)), claim),
            ("specRadZero", f"the isolation radius of {nd0} = 0", rg,
             check.Claim(windows=dict(claim.windows), isolation=iso)),
            ("specAllExempt", "every MOS in triode_by_design",
             dataclasses.replace(rg, triode_by_design=[e.name for e in net.mos]), claim)]


def cert_section(ns, name, work, tamper_text):
    net, rg, tree, base, claim = load_certified(name, work)
    text = to_lean_text(tree, net, rg, base)
    t = parse_lean_text(text)
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    if t is None or encode_plain(t, n, m, nmos) != text:
        raise ValueError(f"{name}: text does not round-trip")
    ok, reason = py_verdict(net, rg, text, claim)
    full = cert.check_cover(net, rg, tree, base=base, claim=claim)
    if not (ok and full.ok):
        raise ValueError(f"{name}: certificate rejected by the reference: {reason}")
    q = f"NetCheckTests.{ns}"
    check_ = lambda spec, s: f"NetCheck.checkCert {q}.netlist {q}.ranges {spec} {s}"
    out = [f"\n/-! ## {name}: {full.leaves} leaves, {len(text)} characters -/\n\n"
           f"namespace NetCheckTests.Certs.{ns}\n\n"
           f"def cert : String := {lean_string(wrap_text(text))}\n\n"
           f"/-- Accepted (the reference accepts it with this claim). -/\n"
           f"example : {check_(q + '.spec', 'cert')} = true := by native_decide\n"]
    for nm, desc, cl, why in claim_tampers(net, rg, tree, base, claim):
        out.append(f"\n/-- {desc}. Reference: {why} -/\n")
        out.append(lean_spec(nm, net, rg, cl))
        out.append(f"\nexample : {check_(nm, 'cert')} = false := by native_decide\n")
    if tamper_text:
        for nm, desc, rg2, cl2 in spec_sign_cases(net, rg, claim):
            res = cert.check_cover(net, rg2, tree, base=base, claim=cl2)
            if res.ok or not res.failures[0][1].startswith("spec-signs"):
                raise ValueError(f"{name}: spec-sign case {nm} not rejected by the precondition")
            out.append(f"\n/-- Spec signs (§7): {desc}. Reference: {res.failures[0][1]} -/\n")
            out.append(lean_spec(nm, net, rg2, cl2))
            out.append(f"\nexample : {check_(nm, 'cert')} = false := by native_decide\n")
    if tamper_text:
        for nm, desc, tx, why in text_tampers(net, rg, t, text, claim):
            out.append(f"\n/-- {desc}. Reference: {why} -/\n")
            out.append(f"def {nm} : String := {lean_string(wrap_text(tx))}\n\n")
            out.append(f"example : {check_(q + '.spec', nm)} = false := by native_decide\n")
        for nm, desc, tx, ok, why in low_digit_tampers(net, rg, t, claim):
            verdict = "accepts it" if ok else f"rejects it: {why}"
            out.append(f"\n/-- {desc}. Reference {verdict} -/\n")
            out.append(f"def {nm} : String := {lean_string(wrap_text(tx))}\n\n")
            out.append(f"example : {check_(q + '.spec', nm)} = {'true' if ok else 'false'} := "
                       "by native_decide\n")
    out.append(f"\nend NetCheckTests.Certs.{ns}\n")
    return "".join(out)


def cross_section(work) -> str:
    """The ota5_unity certificate against the wrong inputs: the variant circuit otar_unity
    (same node count, fewer parameters; the reference rejects it too), and ranges with one
    external range missing (Lean-only: a positional table)."""
    net, rg, tree, base, claim = load_certified("ota5_unity", work)
    text = to_lean_text(tree, net, rg, base)
    net2, rg2, _, _, claim2 = load_certified("otar_unity", work)
    ok, why = py_verdict(net2, rg2, text, claim2)
    if ok:
        raise ValueError("the reference accepts the ota5 certificate for otar_unity")
    return ("\n/-! ## Wrong inputs -/\n\n"
            f"/-- The ota5_unity certificate for the circuit otar_unity. Reference: {why} -/\n"
            "example : NetCheck.checkCert NetCheckTests.OtaR.netlist NetCheckTests.OtaR.ranges "
            "NetCheckTests.OtaR.spec NetCheckTests.Certs.Ota.cert = false := by native_decide\n\n"
            "/-- The ota5_unity ranges with one external range missing. Lean-only (positional "
            "table). -/\n"
            "example : NetCheck.checkCert NetCheckTests.Ota.netlist "
            "{ NetCheckTests.Ota.ranges with ext := NetCheckTests.Ota.ranges.ext.dropLast } "
            "NetCheckTests.Ota.spec NetCheckTests.Certs.Ota.cert = false := by native_decide\n"
            + range_cases(work))


def range_cases(work) -> str:
    """Ranges with lo > hi by less than the fixed-point step. The variant ota5_vcmpoint
    (ota5_unity with the source vcm ranged over the point [1, 1], certified by the reference
    search) is accepted; the same certificate with vcm over [1 + 10^-13, 1] has the same root
    box but an empty range: the Python ranges loader rejects it (`ranges._pair`), and Lean must
    compare exactly."""
    import dataclasses
    from fractions import Fraction
    net, rg, tree, base, claim = load_certified("ota5_vcmpoint", work)
    text = to_lean_text(tree, net, rg, base)
    ok, why = py_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"ota5_vcmpoint: the reference rejects its certificate: {why}")
    lo, hi = rg.sources["vcm"]
    if lo != hi:
        raise ValueError("ota5_vcmpoint: vcm is not a point range")
    bad = Fraction(*hi) + Fraction(1, 10**13)
    try:
        _ranges._pair([bad, Fraction(*hi)], "sources.vcm.value")
        raise ValueError("the reference ranges loader accepts lo > hi")
    except _ranges.RangesError as e:
        why = str(e)
    srcs = dict(rg.sources)
    srcs["vcm"] = ((bad.numerator, bad.denominator), hi)
    rg_bad = dataclasses.replace(rg, sources=srcs)
    if check.root_box(net, rg_bad) != check.root_box(net, rg):
        raise ValueError("the inverted range changes the root box")
    chk = "NetCheck.checkCert netlist {} spec cert"
    return ("\n/-! ## Ranges with lo > hi by 10^-13 (variant ota5_vcmpoint: vcm over [1, 1]) -/\n\n"
            "namespace NetCheckTests.Certs.VcmPoint\n\n" + lean_inputs(net, rg) + "\n" +
            lean_spec("spec", net, rg, claim) + "\n" +
            f"def cert : String := {lean_string(wrap_text(text))}\n\n"
            "/-- Accepted (the reference accepts it). -/\n"
            f"example : {chk.format('ranges')} = true := by native_decide\n\n" +
            lean_ranges("rangesInverted", rg_bad) +
            "\n/-- vcm over [1 + 10^-13, 1]: same root box, empty range. Reference: the ranges "
            f"loader rejects it ({why}). -/\n"
            f"example : {chk.format('rangesInverted')} = false := by native_decide\n\n"
            "end NetCheckTests.Certs.VcmPoint\n")


def certs_file(work) -> str:
    out = [CERTS_HEADER]
    for ns, name in CIRCUITS:
        out.append(cert_section(ns, name, work, tamper_text=(name == "ota5_unity")))
    out.append(cross_section(work))
    return "".join(out)


# ==================================================================================== gain
# Gain stage (spec §8.4, §9): the Lean text format of a gain certificate (`NC2`), and the
# conformance vectors NetCheckTests/GainStages.lean (`gstages`) and GainCerts.lean (`gcerts`)
# for `NetCheck/Gain.lean`. Every expected value and verdict comes from the reference's own
# functions (gain.gain_stages, check.check_leaf, cert.check_cover); the certificates and gain
# data are made by the reference search (search.build, gain_search.make_gain) in this process
# (jobs = 1: no worker processes).

GMAGIC = "NC2"
FMAGIC = "NC3"      # forced certificate (spec §12.10): the NC2 grammar with its own magic

if __package__ in (None, ""):
    from net import gain as _gain  # noqa: E402
else:
    from . import gain as _gain


class _Lazy:
    """A module imported on first use: the search modules pull in numpy, which the text
    writers here (used by `cli check` through leanexe) must not need."""

    def __init__(self, name):
        self._name = name

    def __getattr__(self, attr):
        import importlib
        pkg = __package__ or "net"
        return getattr(importlib.import_module(f"{pkg}.{self._name}"), attr)


_gain_search, _search = _Lazy("gain_search"), _Lazy("search")


def gain_tree_plain(tree, base=None, open_parts=()):
    """A reference gain cover tree (cert.read; leaves with `.gain`) in the plain-data form
    ('split', dim-name, cut, lo, hi) | ('leaf', Leaf), parts read in place."""
    if "part" in tree:
        ref = tree["part"]
        if base is None or ref in open_parts or len(open_parts) >= MAX_PARTS:
            raise TextError(f"part {ref}: unreadable here")
        sub = cert.tree_from_json(cert.load_file(os.path.join(base, ref)))
        return gain_tree_plain(sub, base, open_parts + (ref,))
    if "open" in tree:
        raise TextError("open node: the tree does not cover its box")
    if "leaf" in tree:
        return ("leaf", tree["leaf"])
    sp = tree["split"]
    return ("split", sp["param"], sp["at"], gain_tree_plain(tree["lo"], base, open_parts),
            gain_tree_plain(tree["hi"], base, open_parts))


def gain_plain(tree, net, rg, base=None):
    """The plain-data gain tree ('split', dim, cut, lo, hi) |
    ('leaf', c0, S, C, w, regions, Cg, xg, wg) with dims and region codes, as
    `parse_gain_text` returns it. Raises TextError where `to_lean_text` would."""
    names, mos = rg.param_names, [e.name for e in net.mos]
    n, m = len(net.nodes), len(names)

    def conv(t, splits):
        if t[0] == "split":
            if t[1] not in names:
                raise TextError(f"split of unknown parameter {t[1]!r}")
            if splits >= MAX_SPLITS:
                raise TextError(f"more than {MAX_SPLITS} splits on one path")
            return ("split", names.index(t[1]), t[2], conv(t[3], splits + 1),
                    conv(t[4], splits + 1))
        lf = t[1]
        g = lf.gain
        if g is None:
            raise TextError("leaf without gain data")
        shape = (len(lf.c0) == n and len(lf.S) == n and all(len(r) == m + 1 for r in lf.S)
                 and len(lf.C) == n and all(len(r) == n for r in lf.C) and len(lf.w) == n
                 and len(g.C) == n and all(len(r) == n for r in g.C) and len(g.x) == n
                 and len(g.w) == n and set(lf.regions) == set(mos)
                 and all(lf.regions[k] in REGION_CODE for k in mos))
        if not shape:
            raise TextError("leaf of the wrong shape")
        return ("leaf", list(lf.c0), [list(r) for r in lf.S], [list(r) for r in lf.C],
                list(lf.w), [REGION_CODE[lf.regions[k]] for k in mos],
                [list(r) for r in g.C], list(g.x), list(g.w))

    return conv(gain_tree_plain(tree, base), 0)


def encode_gain_plain(t, n, m, nmos, magic=GMAGIC) -> str:
    """The `NC2` text (spec §8.4) of a plain-data gain tree (`NC3` with magic=FMAGIC)."""
    out = [magic, str(n), str(m), str(nmos)]

    def num(x):
        if type(x) is not int or len(str(abs(x))) > MAX_DIGITS:
            raise TextError(f"expected an integer of at most {MAX_DIGITS} digits")
        return str(x)

    def walk(t):
        if t[0] == "split":
            out.extend(["S", str(t[1]), num(t[2])])
            walk(t[3])
            walk(t[4])
            return
        _, c0, S, C, w, regions, Cg, xg, wg = t
        out.append("L")
        for part in (c0, *S, *C, w, regions, *Cg, xg, wg):
            out.extend(num(x) for x in part)

    walk(t)
    return " ".join(out)


def to_lean_gain_text(tree, net, rg, base=None) -> str:
    """A gain certificate tree in the Lean text format `NC2` (spec §8.4)."""
    return encode_gain_plain(gain_plain(tree, net, rg, base), len(net.nodes),
                             len(rg.param_names), len(net.mos))


def parse_gain_text(s: str, magic=GMAGIC):
    """Reference decoder of the `NC2` format (mirrors `NetCheck.parseGCert`): the plain-data
    gain tree, or None if `s` is malformed (`NC3` with magic=FMAGIC)."""
    toks = [t for t in "".join(" " if ch in WHITESPACE else ch for ch in s).split(" ") if t]
    if len(toks) < 4 or toks[0] != magic:
        return None
    dims = [_dec(t, nat=True) for t in toks[1:4]]
    if None in dims:
        return None
    n, m, nmos = dims
    pos = [4]

    def take(k, nat=False):
        if pos[0] + k > len(toks):
            return None
        vals = [_dec(t, nat) for t in toks[pos[0]:pos[0] + k]]
        if None in vals:
            return None
        pos[0] += k
        return vals

    def rows(r, c):
        out = []
        for _ in range(r):
            row = take(c)
            if row is None:
                return None
            out.append(row)
        return out

    def tree(splits):
        if pos[0] >= len(toks):
            return None
        tok = toks[pos[0]]
        pos[0] += 1
        if tok == "S":
            if splits >= MAX_SPLITS:
                return None
            dim = take(1, nat=True)
            cut = take(1) if dim is not None else None
            if cut is None:
                return None
            lo = tree(splits + 1)
            hi = tree(splits + 1) if lo is not None else None
            return None if hi is None else ("split", dim[0], cut[0], lo, hi)
        if tok == "L":
            c0 = take(n)
            S = rows(n, m + 1) if c0 is not None else None
            C = rows(n, n) if S is not None else None
            w = take(n) if C is not None else None
            regions = take(nmos, nat=True) if w is not None else None
            if regions is None or any(x > 2 for x in regions):
                return None
            Cg = rows(n, n)
            xg = take(n) if Cg is not None else None
            wg = take(n) if xg is not None else None
            if wg is None:
                return None
            return ("leaf", c0, S, C, w, regions, Cg, xg, wg)
        return None

    t = tree(0)
    if t is None or pos[0] != len(toks):
        return None
    return t


def gain_plain_to_tree(t, param_names, mos_names):
    """A plain-data gain tree as a reference cover tree (for `cert.check_cover`)."""
    if t[0] == "split":
        name = param_names[t[1]] if t[1] < len(param_names) else f"#{t[1]}"
        return {"split": {"param": name, "at": t[2]},
                "lo": gain_plain_to_tree(t[3], param_names, mos_names),
                "hi": gain_plain_to_tree(t[4], param_names, mos_names)}
    _, c0, S, C, w, regions, Cg, xg, wg = t
    return {"leaf": check.Leaf(box=None, c0=c0, S=S, C=C, w=w,
                               regions={nm: REGION_NAME[x] for nm, x in zip(mos_names, regions)},
                               gain=_gain.GainData(C=Cg, x=xg, w=wg))}


def to_lean_forced_text(tree, net, rg, base=None) -> str:
    """A forced certificate tree (spec §12) in the Lean text format `NC3` (spec §12.10)."""
    return encode_gain_plain(gain_plain(tree, net, rg, base), len(net.nodes),
                             len(rg.param_names), len(net.mos), magic=FMAGIC)


def parse_forced_text(s: str):
    """Reference decoder of the `NC3` format: the plain-data tree, or None."""
    return parse_gain_text(s, magic=FMAGIC)


@_pyref_entry
def py_forced_verdict(net, rg, text, claim):
    """py_gain_verdict for an `NC3` text and a ranges file with [solve]."""
    from . import routing as _routing
    _routing.require_reference("py_forced_verdict")
    return py_gain_verdict(net, rg, text, claim, magic=FMAGIC)


@_pyref_entry
def py_gain_verdict(net, rg, text, claim, magic=GMAGIC):
    """(ok, reason) of the reference for a gain certificate text: the reference decoder, then
    the reference cover check with the gain spec of `rg` and the claim."""
    from . import routing as _routing
    _routing.require_reference("py_gain_verdict")
    t = parse_gain_text(text, magic)
    if t is None:
        return False, "text does not parse (reference decoder)"
    counts = (len(net.nodes), len(rg.param_names), len(net.mos))
    if tuple(int(x) for x in text.split()[1:4]) != counts:
        return False, f"header counts differ from the netlist's (n, m, nmos) = {counts}"
    tree = gain_plain_to_tree(t, rg.param_names, [e.name for e in net.mos])
    res = cert.check_cover(net, rg, tree, claim=claim)
    if res.ok:
        return True, ""
    path, reason = res.failures[0]
    return False, f"leaf {path or 'root'}: {reason}"


# (Lean namespace, circuit, ranges file with [spec.gain], temperature slice in °C or None)
GAIN_CIRCUITS = (("Ota", "ota5_unity", "ota5_unity_gain", None),
                 ("Fc", "fc_unity", "fc_unity_gain", (25, 29)))


def load_gain_circuit(name, rgname, t_slice=None, gain_spec=None):
    """(net, rg) of a circuit with the gain ranges file, temperature slice applied; with
    `gain_spec` the [spec.gain] replaced."""
    import dataclasses
    from fractions import Fraction
    rg = _ranges.load(os.path.join(ROOT, "specs", "net", rgname + ".toml"))
    if t_slice:
        lo, hi = (Fraction(v) + _ranges.KELVIN for v in t_slice)
        rg = dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                                 t_hi=(hi.numerator, hi.denominator))
    if gain_spec is not None:
        rg = dataclasses.replace(rg, gain=gain_spec)
    net = _netlist.load(os.path.join(ROOT, "specs", "net", name + ".sp"), models=rg.models)
    _netlist.validate_ranges(net, rg)
    return net, rg


def load_gain_certified(name, rgname, t_slice, work):
    """(net, rg, tree, base, claim, cover result): the gain certificate of the circuit over
    the (sliced) ranges, from work/<rgname>[_slice]/cert.json if present, else made there by
    the reference search (search.build, jobs = 1, default settings; deterministic), and the
    claim of the passing cover (cert.claim_from_cover)."""
    net, rg = load_gain_circuit(name, rgname, t_slice)
    tag = rgname + ("" if not t_slice else f"_{t_slice[0]}_{t_slice[1]}")
    d = os.path.join(work, tag)
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "cert.json")
    if not os.path.exists(path):
        tree, st, _ = _search.build(net, rg, jobs=1, log=lambda s: None,
                                    ckpt_dir=path + ".parts")
        if st.open_boxes:
            raise ValueError(f"{tag}: the search left {st.open_boxes} open boxes")
        _search.write_cert(path, net, rg, tree, check.Settings())
    tree, _, base = cert.read(path, net, rg)
    cr = cert.check_cover(net, rg, tree, base=base)
    if not cr.ok:
        raise ValueError(f"{tag}: the reference rejects its gain certificate: {cr.failures[:1]}")
    cpath = path + ".claim.json"
    if not os.path.exists(cpath):
        cert.write_claim(cpath, cert.claim_from_cover(net, rg, cr))
    claim = cert.read_claim(cpath, net, rg)
    return net, rg, tree, base, claim, cr


def lean_gain(name, net, rg) -> str:
    """`name : NetCheck.GainSpec n` of `rg.gain` (external parameter = index in rg.sources)."""
    g = rg.gain
    n = len(net.nodes)
    if g.kind == "loop":
        kind = f".loop {lstr(g.dev)}"
    else:
        kind = f".transfer {list(rg.sources).index(g.src)} {net.nodes.index(g.out)}"
    return (f"def {name} : NetCheck.GainSpec {n} where\n"
            f"  kind := {kind}\n"
            f"  inverting := {'true' if g.inverting else 'false'}\n"
            f"  min := {lrat(g.min)}\n")


def lgain(gd) -> str:
    return (f"⟨[{', '.join(llist(r) for r in gd.C)}], {llist(gd.x)}, {llist(gd.w)}⟩")


def gain_stage_values(net, rg, leaf):
    """The reference hook `gain.gain_stages`: (Bg2, Rg3, bwg3, gb, verdict)."""
    st = _gain.gain_stages(net, rg, leaf)
    if "structure" in st:
        raise ValueError(f"structure: {st['structure']}")
    return st["Bg2"], st["Rg3"], st["bwg3"], st["gb"], st["verdict"]


def gain_stage_examples(net, rg, gname, B, L, G, leaf, dc_ok=True):
    """Examples: Bg2, Rg3, bwg3 and gb equal the Lean stage functions on the system of the
    spec `gname`, and `checkGainLeaf` gives the reference verdict (the DC part of the leaf is
    accepted by the reference, asserted, so the gain stage decides it)."""
    import dataclasses
    Bg2, Rg3, bwg3, gb, verdict = gain_stage_values(net, rg, leaf)
    if dc_ok and not check.check_leaf(net, dataclasses.replace(rg, gain=None),
                                      dataclasses.replace(leaf, gain=None)).ok:
        raise ValueError("the DC part of the leaf fails")
    if verdict not in ("", "gain-contraction", "gain-enclosure", "gain-min"):
        raise ValueError(f"leaf fails before the gain stage: {verdict}")
    n = len(net.nodes)
    M = f"(NetCheck.gainM netlist {gname} {B} {L})"
    R = f"(NetCheck.gainR netlist {gname} {B} {L})"
    Lt = "(NetCheck.tubeLt netlist)"
    return (f"example : NetCheck.gainBg {n} {Lt} {G} {M} = "
            f"[{', '.join(llist(r) for r in Bg2)}] := by native_decide\n"
            f"example : NetCheck.gainRg {n} {Lt} {G} {M} {R} = {llist(Rg3)} := by native_decide\n"
            f"example : (NetCheck.gainBg {n} {Lt} {G} {M}).map (NetCheck.bw3 · {G}.w) = "
            f"{llist(bwg3)} := by native_decide\n"
            f"example : NetCheck.gainBound (NetCheck.gainSg {gname}) {G}.x {G}.w "
            f"(NetCheck.gainOut netlist {gname}) = {lint(gb)} := by native_decide\n"
            f"example : NetCheck.checkGainLeaf netlist {gname} {B} {L} {G} = "
            f"{'true' if verdict == '' else 'false'} := by native_decide\n"), verdict, gb


GSTAGES_HEADER = """/-
Generated by `gen/net/vectors.py gstages` from the Python reference (`gen/net/gain.py`,
`gen/net/check.py`, `gen/net/search.py`, `gen/net/gain_search.py`). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py gstages -o NetCheckTests/GainStages.lean
Gain stage (spec §9) values of single leaves: `Bg2`, `Rg3`, `Bg2·wg` and the gain bound `gb`
equal the Lean stage functions (`NetCheck/Gain.lean`), and `checkGainLeaf` gives the
reference's verdict. Expected values come from the reference hook `gain.gain_stages`;
certificates and gain data from the reference search, run in this process. Leaves: three of
each circuit's gain certificate ({circuits}); failing variants (min just above the bound, wg
halved, Cg = 0, a leaf of the DC certificate); form 2 (transfer gain) from a rail on a gate
(vcm), a rail on sources and bulks (vdd), a current source (iref), an inverting
common-source stage, a load resistor on the driven rail and a drain on it (source follower),
form-2 leaves failing at contraction and at enclosure; form 1 at a PMOS with a shared gate
node (ota5 M4), passing and failing;
wrongly shaped gain data and an out-of-range source (structure); a singular system (diode-connected NMOS with lambda = 0, broken at its
gate). Evaluated with `native_decide` (test library); one ota5_unity leaf is also checked by
the kernel (`decide +kernel`).
-/
import NetCheck
"""


def _halve_w(gd):
    return _gain.GainData(C=gd.C, x=gd.x, w=[max(1, v // 2) for v in gd.w])


def _zero_C(gd):
    return _gain.GainData(C=[[0] * len(r) for r in gd.C], x=gd.x, w=gd.w)


def gain_stage_section(ns, name, rgname, t_slice, work, extra):
    import dataclasses
    net, rg, tree, base, claim, cr = load_gain_certified(name, rgname, t_slice, work)
    mos = [e.name for e in net.mos]
    items = [(p, check.Leaf(box=b, c0=l.c0, S=l.S, C=l.C, w=l.w, regions=l.regions,
                            gain=l.gain))
             for p, b, l in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base)]
    sl = "" if not t_slice else f", temperature slice {t_slice[0]}–{t_slice[1]} °C"
    out = [f"\n/-! ## {name} with {rgname}.toml{sl} ({len(items)} leaves; gain bound "
           f"{cr.gain_bound}) -/\n\nnamespace NetCheckTests.Gain.{ns}\n\n",
           lean_inputs(net, rg), "\n", lean_spec("spec", net, rg, claim), "\n",
           lean_gain("gain", net, rg), "\n"]
    picks = sorted({0, len(items) // 2, len(items) - 1})
    for k in picks:
        path, leaf = items[k]
        B, L, G = f"box{k}", f"leaf{k}", f"gdata{k}"
        out.append(f"\n/-! Leaf {k} (path `{path or 'root'}`) -/\n\n"
                   f"def {B} : NetCheck.Box := {lbox(leaf.box)}\n\n"
                   f"def {L} : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n"
                   f"def {G} : NetCheck.GainData := {lgain(leaf.gain)}\n\n")
        text, verdict, gb = gain_stage_examples(net, rg, "gain", B, L, G, leaf)
        res = check.check_leaf(net, rg, leaf, claim=claim)
        if verdict or not res.ok or res.gain_bound != gb:
            raise ValueError(f"{name} leaf {k}: gain_stages and check_leaf disagree")
        out.append(text)
        out.append(f"example : NetCheck.checkGLeaf netlist {B} {L} spec gain {G} = true := "
                   "by native_decide\n")
    # failing variants of leaf 0
    path, leaf = items[0]
    _, _, _, gb, _ = gain_stage_values(net, rg, leaf)
    g = rg.gain
    hi_min = (gb + 1, D)
    rg_hi = dataclasses.replace(rg, gain=dataclasses.replace(g, min=hi_min))
    out.append(f"\n/-! Leaf 0 with min = gb + 1/D (just above its bound) -/\n\n"
               + lean_gain("gainAbove", net, rg_hi) + "\n"
               + lean_gain("gainAt", net, dataclasses.replace(
                   rg, gain=dataclasses.replace(g, min=(gb, D)))) + "\n")
    text, verdict, _ = gain_stage_examples(net, rg_hi, "gainAbove", "box0", "leaf0", "gdata0",
                                           leaf)
    if verdict != "gain-min":
        raise ValueError(f"{name}: min above the bound gives {verdict!r}")
    out.append(text)
    out.append("example : NetCheck.checkGainLeaf netlist gainAt box0 leaf0 gdata0 = true := "
               "by native_decide\n")
    for nm, desc, f in (("Half", "wg halved", _halve_w), ("C0", "Cg = 0", _zero_C)):
        lf = dataclasses.replace(leaf, gain=f(leaf.gain))
        G = f"gdata0{nm}"
        st = gain_stage_values(net, rg, lf)
        out.append(f"\n/-! Leaf 0 with {desc} (reference: fails at {st[4]}) -/\n\n"
                   f"def {G} : NetCheck.GainData := {lgain(lf.gain)}\n\n")
        text, verdict, _ = gain_stage_examples(net, rg, "gain", "box0", "leaf0", G, lf)
        if verdict not in ("gain-contraction", "gain-enclosure"):
            raise ValueError(f"{name}: {desc} gives {verdict!r}")
        out.append(text)
    if extra:
        out.append(ota_gain_extras(net, rg, items, mos, work))
    out.append(f"\nend NetCheckTests.Gain.{ns}\n")
    return "".join(out)


def _leaf_with_gain(net, rg, leaf):
    """Gain data for a DC leaf by the reference search's rule (gain_search.make_gain), for the
    gain spec of `rg`."""
    import dataclasses
    ctx = _search.Ctx(net, rg, "tight")
    gd, _ = _gain_search.make_gain(ctx, leaf)
    if gd is None:
        raise ValueError("make_gain found no gain data")
    return dataclasses.replace(leaf, gain=gd)


def ota_gain_extras(net, rg, items, mos, work):
    """ota5_unity: a leaf of the DC certificate (larger boxes) with gain data, which fails the
    gain stage; form 2 on leaf 0's DC data (vcm, vdd, iref -> OUT); the kernel leaf."""
    import dataclasses
    out = []
    # a DC certificate leaf (the DC search's box, larger than the gain search's) with the gain
    # data of a gain-certificate leaf inside it: valid on the small box, not on the large one
    dnet, drg, dtree, dbase, _ = load_certified("ota5_unity", work)
    dleaves = leaf_items(dnet, drg, dtree, dbase)
    inside = lambda a, b: all(blo <= alo and ahi <= bhi for (alo, ahi), (blo, bhi) in zip(a, b))
    pick = None
    for k, (path, lf) in enumerate(dleaves):
        for _, gl in items:
            if gl.box == lf.box or not inside(gl.box, lf.box):
                continue
            cand = dataclasses.replace(lf, gain=gl.gain)
            v = gain_stage_values(net, rg, cand)[4]
            if v in ("gain-contraction", "gain-enclosure"):
                pick = (k, path, cand, v)
                break
        if pick:
            break
    if pick is None:
        raise ValueError("no DC leaf fails the gain enclosure")
    k, path, lf, v = pick
    out.append(f"\n/-! Leaf {k} of the DC certificate (path `{path or 'root'}`, a DC-sized box) "
               f"with the gain data of a gain-certificate leaf inside it (reference: fails at {v}) -/\n\n"
               f"def boxDC : NetCheck.Box := {lbox(lf.box)}\n\n"
               f"def leafDC : NetCheck.LeafData := {lleaf(lf, mos)}\n\n"
               f"def gdataDC : NetCheck.GainData := {lgain(lf.gain)}\n\n")
    out.append(gain_stage_examples(net, rg, "gain", "boxDC", "leafDC", "gdataDC", lf)[0])
    # form 2 on leaf 0
    path, leaf0 = items[0]
    for nm, src in (("Vcm", "vcm"), ("Vdd", "vdd"), ("Iref", "iref")):
        gs = _ranges.GainSpec(kind="transfer", min=(-10**9, 1), src=src, out="OUT")
        rgt = dataclasses.replace(rg, gain=gs)
        lf = _leaf_with_gain(net, rgt, dataclasses.replace(leaf0, gain=None))
        G, gname = f"gdata{nm}", f"gain{nm}"
        out.append(f"\n/-! Form 2: transfer gain {src} -> OUT on leaf 0's DC data -/\n\n"
                   + lean_gain(gname, net, rgt) + "\n"
                   f"def {G} : NetCheck.GainData := {lgain(lf.gain)}\n\n")
        text, verdict, gb = gain_stage_examples(net, rgt, gname, "box0", "leaf0", G, lf)
        if verdict:
            raise ValueError(f"transfer {src}: {verdict}")
        out.append(text)
    # form 1 at a PMOS whose gate node A is shared (M3's gate and drain): loop M4
    gs = _ranges.GainSpec(kind="loop", min=(-10**9, 1), dev="M4")
    rgm = dataclasses.replace(rg, gain=gs)
    lf = _leaf_with_gain(net, rgm, dataclasses.replace(leaf0, gain=None))
    out.append("\n/-! Form 1 broken at the PMOS M4 (gate node A shared with M3) on leaf 0's DC "
               "data -/\n\n" + lean_gain("gainM4", net, rgm) + "\n"
               f"def gdataM4 : NetCheck.GainData := {lgain(lf.gain)}\n\n")
    text, verdict, gb = gain_stage_examples(net, rgm, "gainM4", "box0", "leaf0", "gdataM4", lf)
    if verdict:
        raise ValueError(f"loop M4: {verdict}")
    out.append(text)
    rgm_hi = dataclasses.replace(rg, gain=dataclasses.replace(gs, min=(gb + 1, D)))
    out.append("\n/-- The same with min = gb + 1/D. -/\n" + lean_gain("gainM4Above", net, rgm_hi)
               + "\n")
    text, verdict, _ = gain_stage_examples(net, rgm_hi, "gainM4Above", "box0", "leaf0",
                                           "gdataM4", lf)
    if verdict != "gain-min":
        raise ValueError(f"loop M4 above: {verdict}")
    out.append(text)
    out.append(gain_structure_cases(net, rg, items[0][1]))
    out.append("\n/-- The kernel evaluates the whole leaf check with gain. -/\n"
               "example : NetCheck.checkGLeaf netlist box0 leaf0 spec gain gdata0 = true := "
               "by decide +kernel\n")
    return "".join(out)


def gain_structure_cases(net, rg, leaf) -> str:
    """Leaf 0 with gain data of the wrong shape (the reference fails it at `structure`,
    asserted), and a Lean-only form-2 spec whose parameter index is out of range."""
    import dataclasses
    g = leaf.gain
    cases = [("ShortRow", "Cg row 0 one entry short",
              _gain.GainData(C=[g.C[0][:-1]] + g.C[1:], x=g.x, w=g.w)),
             ("ShortX", "xg one entry short", _gain.GainData(C=g.C, x=g.x[:-1], w=g.w)),
             ("LongW", "wg one entry too many", _gain.GainData(C=g.C, x=g.x, w=g.w + [g.w[0]])),
             ("ExtraRow", "Cg one row too many", _gain.GainData(C=g.C + [g.C[0]], x=g.x, w=g.w)),
             ("ShortW", "wg one entry short", _gain.GainData(C=g.C, x=g.x, w=g.w[:-1])),
             ("EmptyW", "wg empty", _gain.GainData(C=g.C, x=g.x, w=[]))]
    out = ["\n/-! Leaf 0 with gain data of the wrong shape (structure, spec §9.6 item 10) -/\n"]
    for nm, desc, gd in cases:
        res = check.check_leaf(net, rg, dataclasses.replace(leaf, gain=gd))
        if res.failed != "structure":
            raise ValueError(f"shape case {nm}: reference fails at {res.failed!r}")
        out.append(f"\n/-- {desc}. Reference: structure ({res.reason}). -/\n"
                   f"def gdata0{nm} : NetCheck.GainData := {lgain(gd)}\n\n"
                   f"example : NetCheck.checkGainLeaf netlist gain box0 leaf0 gdata0{nm} = false "
                   ":= by native_decide\n")
    nx = len(rg.sources)
    out.append(f"\n/-- Lean-only: a transfer spec from external parameter {nx} (out of range; the "
               "reference names sources, so it has no such spec). -/\n"
               f"def gainNoSrc : NetCheck.GainSpec {len(net.nodes)} where\n"
               f"  kind := .transfer {nx} 0\n  inverting := false\n  min := (-1000 / 1 : Rat)\n\n"
               "example : NetCheck.checkGainLeaf netlist gainNoSrc box0 leaf0 gdataVcm = false := "
               "by native_decide\n")
    return "".join(out)


HAND_SP = {
    "cs": """* common source, resistor load (gen/net/vectors.py gain section)
M1  D  G  0  0  nfet_01v8 W=10 L=1
R1  vdd D 2k
vdd vdd 0 1.8
vg  G   0 0.7
.end
""",
    "sf": """* source follower, resistor load (gen/net/vectors.py gain section)
M1  vdd G  S  0  nfet_01v8 W=10 L=1
R1  S   0  20k
vdd vdd 0 1.8
vg  G   0 1.2
.end
""",
    "diode": """* diode with a current source, lambda 0 (gen/net/vectors.py gain section)
M1  A  A  0  0  nfet_01v8 W=10 L=1
iref vdd A 20u
vdd vdd 0 1.8
.end
"""}
HAND_TOML = """[temperature]
lo_c = -40
hi_c = 125
ref_c = 27
[process.n]
mucox = [270, 330]
vt0 = [0.40, 0.45]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = {lam}
[process.p]
mucox = [63, 77]
vt0 = [0.50, 0.55]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.10
{sources}
[spec]
margin = 0.0
d_min = 0.0
triode_by_design = []
{gain}
[models]
nfet_01v8 = {{ pol = "n" }}
pfet_01v8 = {{ pol = "p" }}
"""
HAND_CASES = {
    "cs": ("0.08", "[sources.vdd]\nvalue = [1.75, 1.85]\n[sources.vg]\nvalue = [0.65, 0.75]",
           '[spec.gain]\nfrom = "vg"\nto = "D"\nmin = 0.5\ninverting = true'),
    "sf": ("0.08", "[sources.vdd]\nvalue = [1.75, 1.85]\n[sources.vg]\nvalue = [1.15, 1.25]",
           '[spec.gain]\nfrom = "vdd"\nto = "S"\nmin = -1000'),
    "diode": ("0", "[sources.vdd]\nvalue = [1.75, 1.85]\n[sources.iref]\nvalue = [19, 21]",
              '[spec.gain]\nbreak = "M1.g"\nmin = -1000')}


def hand_leaf(name, work):
    """(net, rg, leaf): a hand circuit (HAND_SP) and a DC leaf of the reference search on a
    box of 1/32 of each range around the root box's centre."""
    import dataclasses
    d = os.path.join(work, "hand_" + name)
    os.makedirs(d, exist_ok=True)
    lam, sources, gtoml = HAND_CASES[name]
    sp, tm = os.path.join(d, name + ".sp"), os.path.join(d, name + ".toml")
    with open(sp, "w", encoding="utf-8", newline="\n") as f:
        f.write(HAND_SP[name])
    with open(tm, "w", encoding="utf-8", newline="\n") as f:
        f.write(HAND_TOML.format(lam=lam, sources=sources, gain=gtoml))
    rg = _ranges.load(tm)
    net = _netlist.load(sp, models=rg.models)
    _netlist.validate_ranges(net, rg)
    root = check.root_box(net, rg)
    box = [(lo + (hi - lo) // 2 - (hi - lo) // 64, lo + (hi - lo) // 2 + (hi - lo) // 64)
           for lo, hi in root]
    leaf, info = _search.make_leaf(net, dataclasses.replace(rg, gain=None), box)
    if leaf is None:
        raise ValueError(f"hand {name}: no DC leaf ({info.get('status')})")
    return net, rg, leaf


def hand_section(work) -> str:
    import dataclasses
    out = []
    # inverting common source: transfer vg -> D
    net, rg, leaf = hand_leaf("cs", work)
    lf = _leaf_with_gain(net, rg, leaf)
    mos = [e.name for e in net.mos]
    plain = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, inverting=False))
    out.append("\n/-! ## Common source with a 2 kΩ load, transfer gain vg -> D, inverting -/\n\n"
               "namespace NetCheckTests.Gain.Cs\n\n" + lean_inputs(net, rg) + "\n"
               + lean_gain("gain", net, rg) + "\n" + lean_gain("gainPlain", net, plain) + "\n"
               f"def box0 : NetCheck.Box := {lbox(lf.box)}\n\n"
               f"def leaf0 : NetCheck.LeafData := {lleaf(lf, mos)}\n\n"
               f"def gdata0 : NetCheck.GainData := {lgain(lf.gain)}\n\n")
    text, verdict, _ = gain_stage_examples(net, rg, "gain", "box0", "leaf0", "gdata0", lf)
    if verdict:
        raise ValueError(f"cs inverting: {verdict}")
    out.append(text)
    out.append("\n/-- The same data with `inverting = false`: the bound is on g < 0. -/\n")
    text, verdict, _ = gain_stage_examples(net, plain, "gainPlain", "box0", "leaf0", "gdata0", lf)
    if verdict != "gain-min":
        raise ValueError(f"cs not inverting: {verdict}")
    out.append(text)
    gs = _ranges.GainSpec(kind="transfer", min=(-1000, 1), src="vdd", out="D")
    rgv = dataclasses.replace(rg, gain=gs)
    lfv = _leaf_with_gain(net, rgv, leaf)
    out.append("\n/-! Transfer vdd -> D (the load resistor on the driven rail) -/\n\n"
               + lean_gain("gainVdd", net, rgv) + "\n"
               f"def gdataVdd : NetCheck.GainData := {lgain(lfv.gain)}\n\n")
    text, verdict, _ = gain_stage_examples(net, rgv, "gainVdd", "box0", "leaf0", "gdataVdd", lfv)
    if verdict:
        raise ValueError(f"cs vdd: {verdict}")
    out.append(text)
    for nm, desc, f in (("Half", "wg halved", _halve_w), ("C0", "Cg = 0", _zero_C)):
        lfx = dataclasses.replace(lfv, gain=f(lfv.gain))
        G = f"gdataVdd{nm}"
        st = gain_stage_values(net, rgv, lfx)
        out.append(f"\n/-! Transfer vdd -> D with {desc} (reference: fails at {st[4]}) -/\n\n"
                   f"def {G} : NetCheck.GainData := {lgain(lfx.gain)}\n\n")
        text, verdict, _ = gain_stage_examples(net, rgv, "gainVdd", "box0", "leaf0", G, lfx)
        want = "gain-enclosure" if nm == "Half" else "gain-contraction"
        if verdict != want:
            raise ValueError(f"cs vdd {desc}: {verdict!r}, expected {want}")
        out.append(text)
    out.append("\nend NetCheckTests.Gain.Cs\n")
    # source follower: drain on the driven rail vdd
    net, rg, leaf = hand_leaf("sf", work)
    lf = _leaf_with_gain(net, rg, leaf)
    mos = [e.name for e in net.mos]
    out.append("\n/-! ## Source follower with a 20 kΩ load, transfer gain vdd -> S (drain on the "
               "driven rail) -/\n\nnamespace NetCheckTests.Gain.Sf\n\n" + lean_inputs(net, rg) + "\n"
               + lean_gain("gain", net, rg) + "\n"
               f"def box0 : NetCheck.Box := {lbox(lf.box)}\n\n"
               f"def leaf0 : NetCheck.LeafData := {lleaf(lf, mos)}\n\n"
               f"def gdata0 : NetCheck.GainData := {lgain(lf.gain)}\n\n")
    text, verdict, _ = gain_stage_examples(net, rg, "gain", "box0", "leaf0", "gdata0", lf)
    if verdict:
        raise ValueError(f"sf: {verdict}")
    out.append(text)
    out.append("\nend NetCheckTests.Gain.Sf\n")
    # singular: diode-connected NMOS with lambda = 0, gate broken: M = [[0]]
    net, rg, leaf = hand_leaf("diode", work)
    mos = [e.name for e in net.mos]
    rng = random.Random(SEED)
    out.append("\n/-! ## Singular: diode-connected NMOS with lambda = 0 and a current source, "
               "broken at M1.g (M = [[0]] exactly) -/\n\n"
               "namespace NetCheckTests.Gain.Diode\n\n" + lean_inputs(net, rg) + "\n"
               + lean_gain("gain", net, rg) + "\n"
               f"def box0 : NetCheck.Box := {lbox(leaf.box)}\n\n"
               f"def leaf0 : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n")
    for k in range(3):
        gd = _gain.GainData(C=[[rng.randint(-10**16, 10**16)]], x=[rng.randint(-10**16, 10**16)],
                            w=[rng.randint(1, 10**18)])
        lf = dataclasses.replace(leaf, gain=gd)
        st = gain_stage_values(net, rg, lf)
        if st[0] != [[D * D]] or st[4] != "gain-contraction":
            raise ValueError(f"diode: expected Bg2 = [[D²]] and gain-contraction, got {st}")
        out.append(f"def gdata{k} : NetCheck.GainData := {lgain(gd)}\n\n")
        out.append(gain_stage_examples(net, rg, "gain", "box0", "leaf0", f"gdata{k}", lf)[0])
    out.append("\nend NetCheckTests.Gain.Diode\n")
    return "".join(out)


def gain_stages_file(work) -> str:
    out = [GSTAGES_HEADER.replace("{circuits}", ", ".join(
        f"{c}" + ("" if not s else f" {s[0]}–{s[1]} °C") for _, c, _, s in GAIN_CIRCUITS))]
    for ns, name, rgname, t_slice in GAIN_CIRCUITS:
        out.append(gain_stage_section(ns, name, rgname, t_slice, work, extra=(ns == "Ota")))
    out.append(hand_section(work))
    return "".join(out)


GCERTS_HEADER = """/-
Generated by `gen/net/vectors.py gcerts` from the Python reference (`gen/net/gain.py`,
`gen/net/check.py`, `gen/net/cert.py`, the text writer `to_lean_gain_text`). Do not edit;
regenerate with
  .venv/bin/python gen/net/vectors.py gcerts -o NetCheckTests/GainCerts.lean
Whole gain certificates (spec §8.4, text `NC2`) made by the reference search, checked by
`NetCheck.checkGCert` against the netlist, ranges, the claim of the passing cover and the gain
spec: accepted as by the reference; tampered texts and specs rejected as by the reference, each
next to its accepted twin. Uses the inputs of `NetCheckTests/GainStages.lean`.
-/
import NetCheckTests.GainStages
"""

# fields of a plain-data gain leaf: position in the tuple
GLEAF_POS = {"c0": 1, "S": 2, "C": 3, "w": 4, "Cg": 6, "xg": 7, "wg": 8}


def gain_digit_tamper(net, rg, t, field, claim):
    """The first leaf entry of `field` (prefix order) whose one-digit change (leading digit)
    the reference rejects: (text, description, reason)."""
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    pos = GLEAF_POS[field]
    flat_field = field in ("c0", "w", "xg", "wg")
    for li, lf in enumerate(_leaves(t)):
        val = lf[pos]
        flat = [(i, None) for i in range(len(val))] if flat_field else \
            [(i, j) for i in range(len(val)) for j in range(len(val[i]))]
        for i, j in flat:
            old = val[i] if j is None else val[i][j]
            if old == 0:
                continue
            new = _bump(old)
            if j is None:
                nv = list(val)
                nv[i] = new
            else:
                nv = [list(r) for r in val]
                nv[i][j] = new
            nl = lf[:pos] + (nv,) + lf[pos + 1:]
            text = encode_gain_plain(_replace(t, lf, nl), n, m, nmos)
            ok, reason = py_gain_verdict(net, rg, text, claim)
            if not ok:
                where = f"[{i}]" if j is None else f"[{i}][{j}]"
                return text, f"leaf {li}: {field}{where} {old} -> {new}", reason
    raise ValueError(f"no rejected one-digit change of {field}")


def gain_cert_section(ns, name, rgname, t_slice, work, tampers):
    import dataclasses
    net, rg, tree, base, claim, cr = load_gain_certified(name, rgname, t_slice, work)
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    text = to_lean_gain_text(tree, net, rg, base)
    t = parse_gain_text(text)
    if t is None or encode_gain_plain(t, n, m, nmos) != text:
        raise ValueError(f"{name}: gain text does not round-trip")
    ok, why = py_gain_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{name}: the reference rejects the gain text: {why}")
    q = f"NetCheckTests.Gain.{ns}"
    chk = lambda gspec, s: (f"NetCheck.checkGCert {q}.netlist {q}.ranges {q}.spec {gspec} {s}")
    sl = "" if not t_slice else f", temperature slice {t_slice[0]}–{t_slice[1]} °C"
    out = [f"\n/-! ## {name} with {rgname}.toml{sl}: {cr.leaves} leaves, {len(text)} characters, "
           f"gain bound {cr.gain_bound} -/\n\n"
           f"namespace NetCheckTests.GainCerts.{ns}\n\n"
           f"def cert : String := {lean_string(wrap_text(text))}\n\n"
           f"/-- Accepted (the reference accepts it). -/\n"
           f"example : {chk(q + '.gain', 'cert')} = true := by native_decide\n"]
    if not tampers:
        out.append(f"\nend NetCheckTests.GainCerts.{ns}\n")
        return "".join(out)
    # texts the reference rejects
    cases = []
    for field in ("xg", "wg", "Cg", "c0", "w"):
        tx, desc, why = gain_digit_tamper(net, rg, t, field, claim)
        cases.append((f"digit{field.capitalize()}", desc, tx, why))
    lf = _leaves(t)[0]
    wg0 = list(lf[8])
    wg0[0] = 0
    cases.append(("wgZero", "leaf 0: wg[0] -> 0",
                  encode_gain_plain(_replace(t, lf, lf[:8] + (wg0,)), n, m, nmos), None))
    cases.append(("truncated", "the text cut in half", text[:len(text) // 2], None))
    last = text.rfind(" L ")
    cases.append(("leafCut", "the last leaf's tokens deleted", text[:last], None))
    cases.append(("magicDC", "magic NC1 (a DC certificate's) instead of NC2",
                  "NC1" + text[len(GMAGIC):], None))
    for nm, desc, tx, why in cases:
        ok, reason = py_gain_verdict(net, rg, tx, claim)
        if ok:
            raise ValueError(f"gain tamper {nm} is accepted by the reference")
        out.append(f"\n/-- {desc}. Reference: {why or reason} -/\n"
                   f"def {nm} : String := {lean_string(wrap_text(tx))}\n\n"
                   f"example : {chk(q + '.gain', nm)} = false := by native_decide\n")
    out.append("\n/-- The gain text is not a DC certificate (`parseCert` rejects `NC2`). -/\n"
               f"example : NetCheck.checkCert {q}.netlist {q}.ranges {q}.spec cert = false := "
               "by native_decide\n")
    # gain specs the reference rejects, each next to the accepted twin
    g = rg.gain
    gb = cr.gain_bound
    specs = [("gainAtBound", "min = the certificate's gain bound (minimum over leaves)", True,
              dataclasses.replace(g, min=(gb, D))),
             ("gainAboveBound", "min = the gain bound + 1/D", False,
              dataclasses.replace(g, min=(gb + 1, D))),
             ("gainInverted", "inverting flipped", False,
              dataclasses.replace(g, inverting=not g.inverting)),
             ("gainRenamed", f"break device {g.dev} renamed to {g.dev}x", False,
              dataclasses.replace(g, dev=g.dev + "x")),
             ("gainNotMos", "break device iref (a current source)", False,
              dataclasses.replace(g, dev="iref")),
             ("gainRailGate", "break device M1 (gate on the rail vcm)", False,
              dataclasses.replace(g, dev="M1")),
             ("gainMinZero", "min = 0 (spec signs, §7)", False, dataclasses.replace(g, min=(0, 1))),
             ("gainMinNeg", "min = -1 (spec signs, §7)", False, dataclasses.replace(g, min=(-1, 1)))]
    for nm, desc, want, gs in specs:
        rg2 = dataclasses.replace(rg, gain=gs)
        res = cert.check_cover(net, rg2, tree, base=base, claim=claim)
        if res.ok != want:
            raise ValueError(f"gain spec {nm}: reference verdict {res.ok}, expected {want}")
        why = "accepts it" if res.ok else \
            f"rejects it (leaf {res.failures[0][0] or 'root'}: {res.failures[0][1]})"
        out.append(f"\n/-- {desc}. Reference {why}. -/\n" + lean_gain(nm, net, rg2) +
                   f"\nexample : {chk(nm, 'cert')} = {'true' if want else 'false'} := "
                   "by native_decide\n")
    out.append(f"\nend NetCheckTests.GainCerts.{ns}\n")
    return "".join(out)


def gain_certs_file(work) -> str:
    out = [GCERTS_HEADER]
    for ns, name, rgname, t_slice in GAIN_CIRCUITS:
        out.append(gain_cert_section(ns, name, rgname, t_slice, work, tampers=(ns == "Ota")))
    return "".join(out)


# =========================================================================== output-forced
# Output-forced solve (spec §12, gain form 3): conformance vectors NetCheckTests/ForcedStages.lean
# (`fstages`) and ForcedCerts.lean (`fcerts`) for `NetCheck/Forced.lean`. Expected values and
# verdicts from the reference's own functions (check.leaf_stages, check.tube_pass_p with
# forced.offset_form, gain.gain_stages, check.check_leaf, cert.check_cover); certificates from
# the reference search in this process (jobs = 1).

# (Lean namespace, circuit stem, temperature slice in °C or None)
FORCED_CIRCUITS = (("Ota", "ota5_open", None), ("Fc", "fc_open", (25, 26)))


def load_forced_circuit(name, t_slice=None, solve=None, gain_spec=None, rgname=None):
    """(net, rg) of an open-loop circuit (ranges file with [solve]), temperature slice applied;
    `solve` / `gain_spec` replace [solve] / [spec.gain]."""
    import dataclasses
    from fractions import Fraction
    rg = _ranges.load(os.path.join(ROOT, "specs", "net", (rgname or name) + ".toml"))
    if t_slice:
        lo, hi = (Fraction(v) + _ranges.KELVIN for v in t_slice)
        rg = dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                                 t_hi=(hi.numerator, hi.denominator))
    if solve is not None:
        rg = dataclasses.replace(rg, solve=solve)
    if gain_spec is not None:
        rg = dataclasses.replace(rg, gain=gain_spec)
    net = _netlist.load(os.path.join(ROOT, "specs", "net", name + ".sp"), models=rg.models)
    _netlist.validate_ranges(net, rg)
    return net, rg


def load_forced_certified(name, t_slice, work, rgname=None):
    """(net, rg, tree, base, claim, cover result) of the forced certificate of the circuit, from
    work/<name>[_slice]/cert.json if present, else made there by the reference search (jobs = 1;
    deterministic), and the claim of the passing cover."""
    net, rg = load_forced_circuit(name, t_slice, rgname=rgname)
    tag = (rgname or name) + ("" if not t_slice else f"_{t_slice[0]}_{t_slice[1]}")
    d = os.path.join(work, tag)
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "cert.json")
    if not os.path.exists(path):
        tree, st, _ = _search.build(net, rg, jobs=1, log=lambda s: None,
                                    ckpt_dir=path + ".parts")
        if st.open_boxes:
            raise ValueError(f"{tag}: the search left {st.open_boxes} open boxes")
        _search.write_cert(path, net, rg, tree, check.Settings())
    tree, _, base = cert.read(path, net, rg)
    cr = cert.check_cover(net, rg, tree, base=base)
    if not cr.ok:
        raise ValueError(f"{tag}: the reference rejects its forced certificate: "
                         f"{cr.failures[:1]}")
    cpath = path + ".claim.json"
    if not os.path.exists(cpath):
        cert.write_claim(cpath, cert.claim_from_cover(net, rg, cr))
    claim = cert.read_claim(cpath, net, rg)
    return net, rg, tree, base, claim, cr


def lean_solve(name, net, rg) -> str:
    """`name : NetCheck.SolveSpec n` of `rg.solve` (sources by their index in rg.sources)."""
    s = rg.solve
    srcs = list(rg.sources)
    idx = lambda x: srcs.index(x) if x in srcs else len(srcs) + 100
    return (f"def {name} : NetCheck.SolveSpec {len(net.nodes)} where\n"
            f"  free := {idx(s.free)}\n"
            f"  ref := {idx(s.ref)}\n"
            f"  node := {net.nodes.index(s.node)}\n"
            f"  lo := {lrat(s.lo)}\n"
            f"  hi := {lrat(s.hi)}\n"
            f"  offsetMax := {lrat(s.offset_max)}\n")


def lean_forced_spec(name, net, rg, claim) -> str:
    """`name : NetCheck.Spec n` of a forced claim: windows for the nodes, radii by unknown
    index (index o: the free source's radius)."""
    names = check.unknown_names(net, rg)
    wins = ", ".join(f"⟨{lrat(claim.windows[nd][0])}, {lrat(claim.windows[nd][1])}⟩"
                     for nd in net.nodes)
    rads = ", ".join(lrat(claim.isolation[nm]) for nm in names)
    return (f"def {name} : NetCheck.Spec {len(net.nodes)} where\n"
            f"  margin := {lrat(rg.margin)}\n"
            f"  dMin := {lrat(rg.d_min)}\n"
            f"  triodeByDesign := [{', '.join(lstr(x) for x in rg.triode_by_design)}]\n"
            f"  windows := [{wins}]\n"
            f"  rads := [{rads}]\n")


def forced_offset(net, rg, leaf):
    """(lo, hi) of Δ = u − u_ref on the forced tube pass (forced.offset_form)."""
    if __package__ in (None, ""):
        from net import forced as _forced
    else:
        from . import forced as _forced
    st = check.Settings()
    why, syms = check.leaf_structure(net, rg, leaf, st)
    if why:
        raise ValueError(f"structure: {why}")
    N, pr, th = syms
    ar, P, _, _, _ = check.tube_pass_p(net, rg, leaf, st, N, pr, th)
    dlt = _forced.offset_form(ar, rg, P)
    return ar.lo(dlt), ar.hi(dlt)


def forced_stage_examples(net, rg, claim, sname, gname, B, L, G, leaf):
    """Examples: guards, B2 (on J_s), ρ2, node windows, offset, Bg2, Rg3, Bg2·wg, gb equal the
    Lean stage functions; `checkForcedLeaf` gives the reference verdict (check_leaf with the
    claim). Returns (text, verdict)."""
    st = check.leaf_stages(net, rg, leaf)
    if "structure" in st:
        raise ValueError(f"structure: {st['structure']}")
    gs = _gain.gain_stages(net, rg, leaf)
    off = forced_offset(net, rg, leaf)
    res = check.check_leaf(net, rg, leaf, claim=claim)
    if res.ok and (res.offset != off or res.gain_bound != gs["gb"]):
        raise ValueError("check_leaf and the stage hooks disagree")
    n = len(net.nodes)
    wl = "[" + ", ".join(f"({a}, {b})" for a, b in (st["windows"][nd] for nd in net.nodes)) + "]"
    T = f"(NetCheck.fTube netlist {sname} {B} {L})"
    Lt = "(NetCheck.tubeLt netlist)"
    o = net.nodes.index(rg.solve.node)
    text = (f"example : NetCheck.regionGuards {L}.regions {T}.dev = "
            f"{llist([g[3] for g in st['guards']])} := by native_decide\n"
            f"example : NetCheck.fB netlist {sname} {B} {L} = "
            f"[{', '.join(llist(r) for r in st['B2'])}] := by native_decide\n"
            f"example : NetCheck.fRho netlist {sname} {B} {L} = {llist(st['rho2'])} := "
            "by native_decide\n"
            f"example : NetCheck.nodeBoundsOf {T}.X = {wl} := by native_decide\n"
            f"example : ((NetCheck.offsetForm netlist {sname} {B} {L}).lo, "
            f"(NetCheck.offsetForm netlist {sname} {B} {L}).hi) = ({lint(off[0])}, "
            f"{lint(off[1])}) := by native_decide\n"
            f"example : NetCheck.gainBg {n} {Lt} {G} {T}.jac = "
            f"[{', '.join(llist(r) for r in gs['Bg2'])}] := by native_decide\n"
            f"example : NetCheck.gainRg {n} {Lt} {G} {T}.jac (NetCheck.fR netlist {sname} {B} {L})"
            f" = {llist(gs['Rg3'])} := by native_decide\n"
            f"example : (NetCheck.gainBg {n} {Lt} {G} {T}.jac).map (NetCheck.bw3 · {G}.w) = "
            f"{llist(gs['bwg3'])} := by native_decide\n"
            f"example : NetCheck.gainBound (NetCheck.gainSg {gname}) {G}.x {G}.w {o} = "
            f"{lint(gs['gb'])} := by native_decide\n"
            f"example : NetCheck.checkForcedLeaf netlist spec {gname} {sname} {B} {L} {G} = "
            f"{'true' if res.ok else 'false'} := by native_decide\n")
    return text, res.failed


FSTAGES_HEADER = """/-
Generated by `gen/net/vectors.py fstages` from the Python reference (`gen/net/forced.py`,
`gen/net/check.py`, `gen/net/gain.py`, `gen/net/search.py`). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py fstages -o NetCheckTests/ForcedStages.lean
Output-forced solve (spec §12) stage values of single leaves: region-guard lower bounds, `B2`
on the swapped Jacobian `J_s`, `ρ2` of the swapped residual pass, the node windows (node o's is
the box form of the swing), the offset interval, the gain stage's `Bg2`, `Rg3`, `Bg2·wg` and
`gb` equal the Lean stage functions (`NetCheck/Forced.lean`), and `checkForcedLeaf` gives the
reference's verdict (check_leaf with the claim). Expected values from the reference hooks
`check.leaf_stages`, `gain.gain_stages` and `forced.offset_form`; certificates from the
reference search, in this process. Leaves: three of each circuit's forced certificate
({circuits}); failing variants of leaf 0 (offset bound just below the leaf's offset, with its
twin at the bound; min just above the gain bound; DC C = 0; wg halved; Cg = 0). Evaluated with
`native_decide`; one ota5_open leaf is also checked by the kernel (`decide +kernel`).
-/
import NetCheck
"""


def _forced_items(net, rg, tree, base):
    return [(p, check.Leaf(box=b, c0=l.c0, S=l.S, C=l.C, w=l.w, regions=l.regions, gain=l.gain))
            for p, b, l in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base)]


def forced_stage_section(ns, name, t_slice, work, kernel, rgname=None):
    import dataclasses
    net, rg, tree, base, claim, cr = load_forced_certified(name, t_slice, work, rgname)
    mos = [e.name for e in net.mos]
    items = _forced_items(net, rg, tree, base)
    sl = "" if not t_slice else f", temperature slice {t_slice[0]}–{t_slice[1]} °C"
    out = [f"\n/-! ## {name}{sl} ({len(items)} leaves; gain bound {cr.gain_bound}; offset hull "
           f"{cr.offset}) -/\n\nnamespace NetCheckTests.Forced.{ns}\n\n",
           lean_inputs(net, rg), "\n", lean_forced_spec("spec", net, rg, claim), "\n",
           lean_gain("gain", net, rg), "\n", lean_solve("solve", net, rg), "\n",
           f"example : NetCheck.forcedRoot ranges solve = {lbox(check.root_box(net, rg))} := "
           "by native_decide\n"]
    picks = sorted({0, len(items) // 2, len(items) - 1})
    for k in picks:
        path, leaf = items[k]
        B, L, G = f"box{k}", f"leaf{k}", f"gdata{k}"
        out.append(f"\n/-! Leaf {k} (path `{path or 'root'}`) -/\n\n"
                   f"def {B} : NetCheck.Box := {lbox(leaf.box)}\n\n"
                   f"def {L} : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n"
                   f"def {G} : NetCheck.GainData := {lgain(leaf.gain)}\n\n")
        text, verdict = forced_stage_examples(net, rg, claim, "solve", "gain", B, L, G, leaf)
        if verdict:
            raise ValueError(f"{name} leaf {k}: {verdict}")
        out.append(text)
        if kernel and k == picks[0]:
            out.append("\n/-- The kernel evaluates the whole forced leaf check. -/\n"
                       f"example : NetCheck.checkForcedLeaf netlist spec gain solve {B} {L} {G} = "
                       "true := by decide +kernel\n")
    # failing variants of leaf 0
    path, leaf = items[0]
    s, g = rg.solve, rg.gain
    lo, hi = forced_offset(net, rg, leaf)
    m = max(-lo, hi)
    cases = [("solveAt", "offset_max = the leaf's offset bound max(−lo, hi)", "",
              dataclasses.replace(rg, solve=dataclasses.replace(s, offset_max=(m, D)))),
             ("solveBelow", "offset_max = the leaf's offset bound − 1/D", "offset",
              dataclasses.replace(rg, solve=dataclasses.replace(s, offset_max=(m - 1, D))))]
    for nm, desc, want, rg2 in cases:
        out.append(f"\n/-! Leaf 0 with {desc} -/\n\n" + lean_solve(nm, net, rg2) + "\n")
        text, verdict = forced_stage_examples(net, rg2, claim, nm, "gain", "box0", "leaf0",
                                              "gdata0", leaf)
        if verdict != want:
            raise ValueError(f"{name} {nm}: {verdict!r}")
        out.append(text)
    gb = _gain.gain_stages(net, rg, leaf)["gb"]
    rg_hi = dataclasses.replace(rg, gain=dataclasses.replace(g, min=(gb + 1, D)))
    out.append("\n/-! Leaf 0 with min = gb + 1/D -/\n\n" + lean_gain("gainAbove", net, rg_hi)
               + "\n")
    text, verdict = forced_stage_examples(net, rg_hi, claim, "solve", "gainAbove", "box0",
                                          "leaf0", "gdata0", leaf)
    if verdict != "gain-min":
        raise ValueError(f"{name} min above: {verdict!r}")
    out.append(text)
    zero = lambda rows: [[0] * len(r) for r in rows]
    for nm, desc, lf, want in (
            ("C0", "DC C = 0", dataclasses.replace(leaf, C=zero(leaf.C)), ("contraction",)),
            ("GHalf", "wg halved", dataclasses.replace(leaf, gain=_halve_w(leaf.gain)),
             ("gain-enclosure", "gain-contraction")),
            ("G0", "Cg = 0", dataclasses.replace(leaf, gain=_zero_C(leaf.gain)),
             ("gain-contraction",))):
        L, G = f"leaf0{nm}", f"gdata0{nm}"
        text, verdict = forced_stage_examples(net, rg, claim, "solve", "gain", "box0", L, G, lf)
        if verdict not in want:
            raise ValueError(f"{name} {desc}: {verdict!r}")
        out.append(f"\n/-! Leaf 0 with {desc} (reference: fails at {verdict}) -/\n\n"
                   f"def {L} : NetCheck.LeafData := {lleaf(lf, mos)}\n\n"
                   f"def {G} : NetCheck.GainData := {lgain(lf.gain)}\n\n" + text)
    out.append(f"\nend NetCheckTests.Forced.{ns}\n")
    return "".join(out)


def forced_stages_file(work) -> str:
    out = [FSTAGES_HEADER.replace("{circuits}", ", ".join(
        c + ("" if not s else f" {s[0]}–{s[1]} °C") for _, c, s in FORCED_CIRCUITS))]
    for ns, name, t_slice in FORCED_CIRCUITS:
        out.append(forced_stage_section(ns, name, t_slice, work, kernel=(ns == "Ota")))
    return "".join(out)


FCERTS_HEADER = """/-
Generated by `gen/net/vectors.py fcerts` from the Python reference (`gen/net/forced.py`,
`gen/net/check.py`, `gen/net/cert.py`, the text writer `to_lean_forced_text`). Do not edit;
regenerate with
  .venv/bin/python gen/net/vectors.py fcerts -o NetCheckTests/ForcedCerts.lean
Whole forced certificates (spec §12, text `NC3`, §12.10) made by the reference search, checked
by `NetCheck.checkFCert` against the netlist, the ORIGINAL ranges, the claim of the passing
cover, the gain spec and the solve spec: accepted as by the reference; tampered texts and specs
rejected as by the reference (asserted), each next to its accepted twin. Uses the inputs of
`NetCheckTests/ForcedStages.lean`.
-/
import NetCheckTests.ForcedStages
"""


def forced_digit_tamper(net, rg, t, field, claim):
    """The first leaf entry of `field` whose leading-digit change the reference rejects."""
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    pos = GLEAF_POS[field]
    flat_field = field in ("c0", "w", "xg", "wg")
    for li, lf in enumerate(_leaves(t)):
        val = lf[pos]
        flat = [(i, None) for i in range(len(val))] if flat_field else \
            [(i, j) for i in range(len(val)) for j in range(len(val[i]))]
        for i, j in flat:
            old = val[i] if j is None else val[i][j]
            if old == 0:
                continue
            new = _bump(old)
            if j is None:
                nv = list(val)
                nv[i] = new
            else:
                nv = [list(r) for r in val]
                nv[i][j] = new
            text = encode_gain_plain(_replace(t, lf, lf[:pos] + (nv,) + lf[pos + 1:]), n, m,
                                     nmos, magic=FMAGIC)
            ok, reason = py_forced_verdict(net, rg, text, claim)
            if not ok:
                where = f"[{i}]" if j is None else f"[{i}][{j}]"
                return text, f"leaf {li}: {field}{where} {old} -> {new}", reason
    raise ValueError(f"no rejected one-digit change of {field}")


def forced_cert_section(ns, name, t_slice, work, rgname=None):
    import dataclasses
    from fractions import Fraction
    net, rg, tree, base, claim, cr = load_forced_certified(name, t_slice, work, rgname)
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    text = to_lean_forced_text(tree, net, rg, base)
    t = parse_forced_text(text)
    if t is None or encode_gain_plain(t, n, m, nmos, magic=FMAGIC) != text:
        raise ValueError(f"{name}: forced text does not round-trip")
    ok, why = py_forced_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{name}: the reference rejects the forced text: {why}")
    q = f"NetCheckTests.Forced.{ns}"
    chk = lambda rgs, gs, ss, s_: (f"NetCheck.checkFCert {q}.netlist {rgs} {q}.spec {gs} {ss} "
                                   f"{s_}")
    base_chk = lambda s_: chk(f"{q}.ranges", f"{q}.gain", f"{q}.solve", s_)
    out = [f"\n/-! ## {name}: {cr.leaves} leaves, {len(text)} characters, gain bound "
           f"{cr.gain_bound}, offset hull {cr.offset} -/\n\n"
           f"namespace NetCheckTests.ForcedCerts.{ns}\n\n"
           f"def cert : String := {lean_string(wrap_text(text))}\n\n"
           "/-- Accepted (the reference accepts it). -/\n"
           f"example : {base_chk('cert')} = true := by native_decide\n"]
    cases = []
    for field in ("c0", "S", "C", "w", "Cg", "xg", "wg"):
        tx, desc, why = forced_digit_tamper(net, rg, t, field, claim)
        cases.append((f"digit{field.capitalize()}", desc, tx, why))
    cases.append(("truncated", "the text cut in half", text[:len(text) // 2], None))
    cases.append(("magicGain", "magic NC2 (a gain certificate's) instead of NC3",
                  "NC2" + text[len(FMAGIC):], None))
    for nm, desc, tx, why in cases:
        ok, reason = py_forced_verdict(net, rg, tx, claim)
        if ok:
            raise ValueError(f"forced tamper {nm} is accepted by the reference")
        out.append(f"\n/-- {desc}. Reference: {why or reason} -/\n"
                   f"def {nm} : String := {lean_string(wrap_text(tx))}\n\n"
                   f"example : {base_chk(nm)} = false := by native_decide\n")
    out.append("\n/-- The forced text is not a gain certificate (`parseGCert` rejects `NC3`). -/\n"
               f"example : NetCheck.checkGCert {q}.netlist {q}.ranges {q}.spec {q}.gain cert = "
               "false := by native_decide\n")
    # specs: each against the reference (cert.check_cover with the changed spec), with twins
    s, g = rg.solve, rg.gain
    srcs = list(rg.sources)
    olo, ohi = cr.offset
    mx = max(-olo, ohi)
    width = Fraction(*s.hi) - Fraction(*s.lo)
    wide = Fraction(*s.hi) + width / 10
    other = next(nd for nd in net.nodes if nd != s.node)
    solves = [
        ("solveAt", "offset_max = the certificate's offset hull max(−lo, hi)", True,
         dataclasses.replace(s, offset_max=(mx, D))),
        ("solveBelow", "offset_max = the offset hull − 1/D", False,
         dataclasses.replace(s, offset_max=(mx - 1, D))),
        ("solveWide", f"swing hi widened by 10 % of the swing", False,
         dataclasses.replace(s, hi=(wide.numerator, wide.denominator))),
        ("solveLoHi", "lo and hi exchanged (lo > hi)", False,
         dataclasses.replace(s, lo=s.hi, hi=s.lo)),
        ("solveSame", "free = ref", False, dataclasses.replace(s, ref=s.free)),
        ("solveNode", f"forced node {other} (the gain spec still names {s.node})", False,
         dataclasses.replace(s, node=other)),
    ]
    for nm, desc, want, ss in solves:
        rg2 = dataclasses.replace(rg, solve=ss)
        res = cert.check_cover(net, rg2, tree, base=base, claim=claim)
        if res.ok != want:
            raise ValueError(f"solve {nm}: reference verdict {res.ok}, expected {want}")
        why = "accepts it" if res.ok else \
            f"rejects it (leaf {res.failures[0][0] or 'root'}: {res.failures[0][1]})"
        out.append(f"\n/-- {desc}. Reference {why}. -/\n" + lean_solve(nm, net, rg2) +
                   f"\nexample : {chk(q + '.ranges', q + '.gain', nm, 'cert')} = "
                   f"{'true' if want else 'false'} := by native_decide\n")
    gains = [("gainLoop", "gain spec a loop gain (break M2.g)", _ranges.GainSpec(
                 kind="loop", min=g.min, dev="M2")),
             ("gainOther", f"gain spec transfer {g.src} -> {other} (not the forced node)",
              dataclasses.replace(g, out=other)),
             ("gainRef", f"gain spec transfer from {s.ref} (not the free source)",
              dataclasses.replace(g, src=s.ref))]
    for nm, desc, gs in gains:
        rg2 = dataclasses.replace(rg, gain=gs)
        res = cert.check_cover(net, rg2, tree, base=base, claim=claim)
        if res.ok:
            raise ValueError(f"gain {nm}: accepted by the reference")
        out.append(f"\n/-- {desc}. Reference rejects it (leaf {res.failures[0][0] or 'root'}: "
                   f"{res.failures[0][1]}). -/\n" + lean_gain(nm, net, rg2) +
                   f"\nexample : {chk(q + '.ranges', nm, q + '.solve', 'cert')} = false := "
                   "by native_decide\n")
    # the range of free empty (lo > hi) in the ORIGINAL ranges: the box does not use it
    lo_f, hi_f = rg.sources[s.free]
    bad = Fraction(*hi_f) + Fraction(1, 10**13)
    srcs_d = dict(rg.sources)
    srcs_d[s.free] = ((bad.numerator, bad.denominator), hi_f)
    rg_e = dataclasses.replace(rg, sources=srcs_d)
    res = cert.check_cover(net, rg_e, tree, base=base, claim=claim)
    if res.ok:
        raise ValueError("empty range of free: accepted by the reference")
    out.append(f"\n/-- The range of {s.free} empty by 10^-13 in the ranges (the box overwrites "
               f"its coordinate, so only rangesOk sees it). Reference rejects it (leaf "
               f"{res.failures[0][0] or 'root'}: {res.failures[0][1]}). -/\n"
               + lean_ranges("rangesFreeEmpty", rg_e) +
               f"\nexample : {chk('rangesFreeEmpty', q + '.gain', q + '.solve', 'cert')} = false "
               ":= by native_decide\n")
    out.append(f"\nend NetCheckTests.ForcedCerts.{ns}\n")
    return "".join(out)


def forced_certs_file(work) -> str:
    return FCERTS_HEADER + forced_cert_section("Ota", "ota5_open", None, work)


# =================================================================== ranged lambda0 (Stage B)
# Ranged λ0 (spec §4.2, §5.4): conformance vectors NetCheckTests/Lambda.lean (`lambda`) on the
# OTA with lambda0 ranged ±10 % for both polarities: DC stages, whole certificate and tampers;
# loop gain stages and certificate with tampers; forced stages and certificate; and specs that
# name a ranged-λ0 index as gain source, [solve] free or ref, rejected (spec §9.6 item 12,
# §12.2 item 5). Same generators as the frozen-circuit files, fed the `*_lam` ranges files.

LAMBDA_HEADER = """/-
Generated by `gen/net/vectors.py lambda` from the Python reference. Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py lambda -o NetCheckTests/Lambda.lean
Ranged lambda0 (docs/net-checker-spec.md §4.2, §5.4): the OTA with `lambda0` ranged ±10 % for
both polarities (`specs/net/ota5_unity_lam.toml`, `ota5_unity_gain_lam.toml`,
`ota5_open_lam.toml`; external parameters `lambda0_n`, `lambda0_p` after the sources, written
`techN := ⟨(.ext k), κ⟩`). DC, loop-gain and forced stage values and verdicts, whole certificates
with tampered variants, and specs naming a ranged-λ0 index rejected, all as in the reference.
-/
import NetCheck
"""


def lambda_rejections(work) -> str:
    """Gain source, [solve] free and [solve] ref naming a ranged-λ0 index: the reference's
    structure check rejects each (gain.spec_structure, forced.structure) and so do
    `gainSpecOk` / `forcedSpecOk` and the whole leaf checks."""
    import dataclasses
    if __package__ in (None, ""):
        from net import forced as _forced
    else:
        from . import forced as _forced
    out = ["\n/-! ## Specs naming a ranged-λ0 index (rejected) -/\n\n"]
    # loop-gain circuit's DC leaf 0 with a transfer spec from lambda0_n
    net, rg, tree, base, claim, cr = load_gain_certified("ota5_unity", "ota5_unity_gain_lam",
                                                         None, work)
    k = list(rg.sources).index("lambda0_n")
    g_bad = dataclasses.replace(rg.gain, kind="transfer", src="lambda0_n", out="OUT", dev="")
    rg_bad = dataclasses.replace(rg, gain=g_bad)
    why = _gain.spec_structure(net, rg_bad)
    if not why:
        raise ValueError("the reference accepts a transfer gain from lambda0_n")
    items = _forced_items(net, rg, tree, base)      # (path, Leaf with its box and gain data)
    path, leaf = items[0]
    res = check.check_leaf(net, rg_bad, leaf, claim=claim)
    if res.ok or res.failed != "structure":
        raise ValueError(f"lambda gain source: reference verdict {res.failed}")
    q = "NetCheckTests.Gain.Lam"
    out.append(f"namespace NetCheckTests.LambdaReject\n\n"
               f"/-- Transfer gain from external parameter {k} (lambda0_n). Reference: {why} -/\n"
               + lean_gain("gainFromLam", net, rg_bad)
               + f"\nexample : NetCheck.gainSpecOk {q}.netlist gainFromLam = false := "
               "by native_decide\n"
               f"example : NetCheck.checkGLeaf {q}.netlist {q}.box0 {q}.leaf0 {q}.spec "
               f"gainFromLam {q}.gdata0 = false := by native_decide\n")
    # forced: free or ref = lambda0_p
    netf, rgf, treef, basef, claimf, crf = load_forced_certified("ota5_open", None, work,
                                                                 "ota5_open_lam")
    kp = list(rgf.sources).index("lambda0_p")
    itf = _forced_items(netf, rgf, treef, basef)
    _, leaff = itf[0]
    qf = "NetCheckTests.Forced.Lam"
    for nm, field in (("solveFreeLam", "free"), ("solveRefLam", "ref")):
        s2 = dataclasses.replace(rgf.solve, **{field: "lambda0_p"})
        g2 = (dataclasses.replace(rgf.gain, src="lambda0_p") if field == "free" else rgf.gain)
        rg2 = dataclasses.replace(rgf, solve=s2, gain=g2)
        why = _forced.structure(netf, rg2)
        if not why:
            raise ValueError(f"the reference accepts [solve] {field} = lambda0_p")
        res = check.check_leaf(netf, rg2, leaff, claim=claimf)
        if res.ok or res.failed != "structure":
            raise ValueError(f"lambda {field}: reference verdict {res.failed}")
        gname = "gainFromLamP" if field == "free" else f"{qf}.gain"
        if field == "free":
            out.append(f"\n/-- Gain spec of the free = lambda0_p case. -/\n"
                       + lean_gain("gainFromLamP", netf, rg2))
        out.append(f"\n/-- [solve] {field} = external parameter {kp} (lambda0_p). Reference: "
                   f"{why} -/\n" + lean_solve(nm, netf, rg2)
                   + f"\nexample : NetCheck.forcedSpecOk {qf}.netlist {gname} {nm} = false := "
                   "by native_decide\n"
                   f"example : NetCheck.checkForcedLeaf {qf}.netlist {qf}.spec {gname} {nm} "
                   f"{qf}.box0 {qf}.leaf0 {qf}.gdata0 = false := by native_decide\n")
    out.append("\nend NetCheckTests.LambdaReject\n")
    return "".join(out)


def lambda_file(work) -> str:
    out = [LAMBDA_HEADER,
           stage_section("Lam", "ota5_unity_lam", work, kernel_leaf=False),
           cert_section("Lam", "ota5_unity_lam", work, tamper_text=True),
           gain_stage_section("Lam", "ota5_unity", "ota5_unity_gain_lam", None, work, extra=False),
           gain_cert_section("Lam", "ota5_unity", "ota5_unity_gain_lam", None, work, tampers=True),
           forced_stage_section("Lam", "ota5_open", None, work, kernel=False,
                                rgname="ota5_open_lam"),
           forced_cert_section("Lam", "ota5_open", None, work, rgname="ota5_open_lam"),
           lambda_rejections(work)]
    return "".join(out)


# =========================================================================== UGF (frequency S1)
# Spec §13: conformance vectors NetCheckTests/Freq.lean (`freq`) for `NetCheck/Freq.lean`.
# Expected values and verdicts from the reference (gen/net/freq.py: cap_matrix, slices_ok,
# slice_system, gauss_jordan, slice_check, check_ugf_cover, the NC4 text); gain covers from the
# reference search and slice lists from the untrusted producer (freq_search.produce), run in this
# process. Overlap capacitances are the netlist's `ovN`, `ovP` (from the ranges file's
# [process.*] cgso, cgdo); `UgfSpec` is the frequency alone.

_freq, _freq_search = _Lazy("freq"), _Lazy("freq_search")

UGF_CIRCUITS = (("Ota", "ota5_unity_cl", "ota5_unity_ugf", None),
                ("Miller", "miller2_unity", "miller2_unity_ugf", (25, 26)))


def load_ugf_certified(deck, rgname, t_slice, work):
    """(net, rg, tree, slices, claim, cover): the gain cover of the reference search (jobs = 1,
    cached as work/<tag>/cert.json), slice lists by the producer (leaves split where needed),
    and the claim of the passing UGF cover's gain cover."""
    import dataclasses
    from fractions import Fraction
    rg = _ranges.load(os.path.join(ROOT, "specs", "net", rgname + ".toml"))
    if t_slice:
        lo, hi = (Fraction(v) + _ranges.KELVIN for v in t_slice)
        rg = dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                                 t_hi=(hi.numerator, hi.denominator))
    net = _netlist.load(os.path.join(ROOT, "specs", "net", deck + ".sp"), models=rg.models)
    _netlist.validate_ranges(net, rg)
    tag = rgname + ("" if not t_slice else f"_{t_slice[0]}_{t_slice[1]}")
    d = os.path.join(work, tag)
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "cert.json")
    if not os.path.exists(path):
        tree, st, _ = _search.build(net, rg, jobs=1, log=lambda s: None,
                                    ckpt_dir=path + ".parts")
        if st.open_boxes:
            raise ValueError(f"{tag}: the search left {st.open_boxes} open boxes")
        _search.write_cert(path, net, rg, tree, check.Settings())
    tree, _, base = cert.read(path, net, rg)
    tree, slices, stats = _freq_search.produce(net, rg, tree, base, log=lambda s: None)
    if stats["failed"]:
        raise ValueError(f"{tag}: the slice producer failed on {stats['failed']} leaves")
    cr = cert.check_cover(net, rg, tree)
    if not cr.ok:
        raise ValueError(f"{tag}: the reference rejects the gain cover: {cr.failures[:1]}")
    cpath = os.path.join(d, "ugf.claim.json")
    cert.write_claim(cpath, cert.claim_from_cover(net, rg, cr))
    claim = cert.read_claim(cpath, net, rg)
    ok, nl, ns, fails = _freq.check_ugf_cover(net, rg, tree, slices, claim=claim)
    if not ok:
        raise ValueError(f"{tag}: the reference rejects the UGF cover: {fails[:1]}")
    return net, rg, tree, slices, claim, (nl, ns, cr.gain_bound)


@_pyref_entry
def py_pm_verdict(net, rg, text, claim):
    """(ok, reason) of the reference for an NC5 text: decoder, header counts, structure, cover."""
    from . import routing as _routing
    _routing.require_reference("py_pm_verdict")
    p = _freq.parse_pm_text(text)
    if p is None:
        return False, "text does not parse (reference decoder)"
    t, slices = p
    counts = (len(net.nodes), len(rg.param_names), len(net.mos))
    if tuple(int(x) for x in text.split()[1:4]) != counts:
        return False, f"header counts differ from the netlist's (n, m, nmos) = {counts}"
    why = _freq.pm_structure(net, rg)
    if why:
        return False, f"structure: {why}"
    tree = gain_plain_to_tree(t, rg.param_names, [e.name for e in net.mos])
    ok, _, _, fails = _freq.check_pm_cover(net, rg, tree, slices, claim=claim)
    if ok:
        return True, ""
    p_, stage, why = fails[0]
    return False, f"leaf `{p_ or 'root'}`: {stage}: {why}"


def lean_ugf(name, rg) -> str:
    """`name : NetCheck.UgfSpec` (f in Hz; the overlaps are netlist fields)."""
    return f"def {name} : NetCheck.UgfSpec := ⟨{lrat(rg.ugf.f)}⟩\n"


def lean_netlist_as(name, net, rg) -> str:
    """`lean_inputs`' netlist definition alone, renamed `name`."""
    body = lean_inputs(net, rg).split("\n\ndef ranges")[0]
    return body.replace("def netlist :", f"def {name} :", 1) + "\n"


def lrows(M) -> str:
    return "[" + ", ".join(llist(r) for r in M) + "]"


def lratrows(C) -> str:
    return "[" + ", ".join("[" + ", ".join(lrat((c.numerator, c.denominator)) for c in row)
                           + "]" for row in C) + "]"


@_pyref_entry
def py_ugf_verdict(net, rg, text, claim):
    """(ok, reason) of the reference for an NC4 text: decoder, header counts, UGF cover check
    with the claim."""
    from . import routing as _routing
    _routing.require_reference("py_ugf_verdict")
    p = _freq.parse_ugf_text(text)
    if p is None:
        return False, "text does not parse (reference decoder)"
    t, slices = p
    counts = (len(net.nodes), len(rg.param_names), len(net.mos))
    if tuple(int(x) for x in text.split()[1:4]) != counts:
        return False, f"header counts differ from the netlist's (n, m, nmos) = {counts}"
    why = _freq.structure(net, rg)
    if why:
        return False, f"structure: {why}"
    tree = gain_plain_to_tree(t, rg.param_names, [e.name for e in net.mos])
    ok, _, _, fails = _freq.check_ugf_cover(net, rg, tree, slices, claim=claim)
    if ok:
        return True, ""
    path, stage, reason = fails[0]
    return False, f"leaf {path or 'root'}: {stage} ({reason})"


def ugf_slice_examples(net, rg, sysn, leaf, wa, wb):
    """Examples for one slice [wa, wb] of `leaf` (Lean names in `sysn`: M, r, Lt, o, σ, C):
    Ac, K, x̃, B2, R3, u, the |T|² lower bound, the row and UGF verdicts and sliceOk, all equal
    to the reference (freq.slice_system / gauss_jordan / slice_check)."""
    n = len(net.nodes)
    m2 = 2 * n
    sysd = _freq.leaf_system(net, rg, leaf)
    M, r, sigma, o, Lt = sysd
    C = _freq.cap_matrix(net, rg)
    A, b, Nt = _freq.slice_system(M, r, C, n, Lt, wa, wb)
    Ac = [[A[(i, k)].c if (i, k) in A else 0 for k in range(m2)] for i in range(m2)]
    sr = _freq.slice_check(M, r, sigma, o, C, n, Lt, wa, wb)
    Mn, rn, Ln, Cn = sysn
    An = f"(NetCheck.sliceA {n} {Ln} {Mn} {Cn} {wa} {wb})"
    bn = f"(NetCheck.sliceB {Ln} {rn})"
    out = [f"\n/-! Slice [{wa}, {wb}] rad/s (reference: "
           f"{'passes' if sr.ok else 'fails at ' + sr.failed}) -/\n\n",
           f"example : NetCheck.centreMat {m2} {An} = {lrows(Ac)} := by native_decide\n"]
    K = _freq.gauss_jordan(Ac)
    if K is None:
        out.append(f"example : NetCheck.gaussJordan {m2} {lrows(Ac)} = none := by native_decide\n")
    else:
        out.append(f"example : NetCheck.gaussJordan {m2} {lrows(Ac)} = some {lrows(K)} := "
                   "by native_decide\n"
                   f"example : NetCheck.xTilde {m2} {lrows(K)} {bn} = {llist(sr.x)} := "
                   "by native_decide\n"
                   f"example : NetCheck.boundBOf {m2} ({Ln} + 1) {lrows(K)} {An} = {lrows(sr.B2)} := "
                   "by native_decide\n"
                   f"example : NetCheck.gainRg {m2} ({Ln} + 1) ⟨{lrows(K)}, {llist(sr.x)}, []⟩ "
                   f"{An} {bn} = {llist(sr.R3)} := by native_decide\n")
        if sr.u is None:
            out.append(f"example : NetCheck.tubeU {m2} {lrows(sr.B2)} {llist(sr.R3)} = none := "
                       "by native_decide\n")
        else:
            u = sr.u
            rows_ok = sr.failed not in ("freq-contraction", "freq-enclosure")
            xo, xi = sigma * sr.x[o], sigma * sr.x[n + o]
            dr, di = _freq._dist(xo, u[o]), _freq._dist(xi, u[n + o])
            t2 = dr * dr + di * di
            out.append(f"example : NetCheck.tubeU {m2} {lrows(sr.B2)} {llist(sr.R3)} = "
                       f"some {llist(u)} := by native_decide\n"
                       f"example : NetCheck.gainRowsOk {m2} {lrows(sr.B2)} {llist(sr.R3)} "
                       f"{llist(u)} = {'true' if rows_ok else 'false'} := by native_decide\n"
                       f"/-- |T|² lower bound: {t2} (scale D², D² = {D * D}). -/\n"
                       f"example : (fun a c : Int => a * a + c * c) "
                       f"(NetCheck.dist0 {lint(xo)} {u[o]}) (NetCheck.dist0 {lint(xi)} {u[n + o]})"
                       f" = {t2} := by native_decide\n"
                       f"example : NetCheck.ugfOk {n} {o} {lint(sigma)} {llist(sr.x)} {llist(u)} = "
                       f"{'true' if t2 >= D * D else 'false'} := by native_decide\n")
    out.append(f"example : NetCheck.sliceOk {n} {Ln} {o} {lint(sigma)} {Mn} {rn} {Cn} {wa} {wb} = "
               f"{'true' if sr.ok else 'false'} := by native_decide\n")
    return "".join(out), sr


def ugf_unit_cases() -> str:
    """slicesOk and gaussJordan on small hand inputs, expected values from the reference."""
    from fractions import Fraction
    out = ["\n/-! ## Slice lists (§13.3) and the fixed-point Gauss–Jordan (§13.5) on small inputs "
           "-/\n\nnamespace NetCheckTests.Freq.Unit\n\n"]
    f = (18 * 10**6, 1)
    wm = -(-2 * 31416 * f[0] // 10000)              # smallest ω_m with ω_m·10000 ≥ 2·31416·f
    for ws, desc in (([], "empty"), ([wm], "one slice ending at the smallest ω_m"),
                     ([wm - 1], "one slice ending just below"), ([5, 3, wm], "not rising"),
                     ([5, 5, wm], "repeated endpoint"), ([1, 2, wm + 7], "rising, above"),
                     ([0, wm], "first endpoint 0 (ω_0 = 0 is implicit)")):
        ok = _freq.slices_ok(ws, f) == ""
        out.append(f"/-- {desc} -/\nexample : NetCheck.slicesOk {lrat(f)} {llist(ws)} = "
                   f"{'true' if ok else 'false'} := by native_decide\n")
    f2 = (7, 3)
    wm2 = -(-2 * 31416 * f2[0] // (10000 * f2[1]))
    for ws in ([wm2], [wm2 - 1]):
        ok = _freq.slices_ok(ws, f2) == ""
        out.append(f"example : NetCheck.slicesOk {lrat(f2)} {llist(ws)} = "
                   f"{'true' if ok else 'false'} := by native_decide\n")
    rng = random.Random(SEED + 13)
    mats = [[[D, 0], [0, D]], [[2 * D, 4 * D], [D, 2 * D]], [[0, 3 * D], [-5 * D, D]],
            [[0, 0], [0, 0]]]
    for _ in range(4):
        k = rng.choice([2, 3, 4])
        mats.append([[rng.randint(-3 * D, 3 * D) for _ in range(k)] for _ in range(k)])
    for a in mats:
        K = _freq.gauss_jordan(a)
        rhs = "none" if K is None else f"some {lrows(K)}"
        out.append(f"example : NetCheck.gaussJordan {len(a)} {lrows(a)} = {rhs} := "
                   "by native_decide\n")
    out.append("\nend NetCheckTests.Freq.Unit\n")
    return "".join(out)


def ugf_section(ns, deck, rgname, t_slice, work, stages, tampers):
    import dataclasses
    net, rg, tree, slices, claim, (nl, nsl, gb) = load_ugf_certified(deck, rgname, t_slice, work)
    n = len(net.nodes)
    mos = [e.name for e in net.mos]
    items = [(p, dataclasses.replace(l, box=b))
             for p, b, l in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", None)]
    text = _freq.to_lean_ugf_text(tree, slices, net, rg)
    ok, why = py_ugf_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{deck}: the reference rejects its NC4 text: {why}")
    sl = "" if not t_slice else f", temperature slice {t_slice[0]}–{t_slice[1]} °C"
    q = f"NetCheckTests.Freq.{ns}"
    out = [f"\n/-! ## {deck} with {rgname}.toml{sl}: {nl} leaves, {nsl} slices, {len(text)} "
           f"characters, min_hz {rg.ugf.f[0]}/{rg.ugf.f[1]} -/\n\nnamespace {q}\n\n",
           lean_inputs(net, rg), "\n", lean_spec("spec", net, rg, claim), "\n",
           lean_gain("gain", net, rg), "\n", lean_ugf("ugf", rg), "\n",
           f"/-- §13.2: the capacitance matrix (µF), C cards and overlaps. -/\n"
           f"example : NetCheck.capC netlist = {lratrows(_freq.cap_matrix(net, rg))} := "
           "by native_decide\n",
           "example : NetCheck.ugfStructureOk netlist gain ugf = true := by native_decide\n"]
    if stages:
        path, leaf = items[0]
        ws = slices[path]
        M, r, sigma, o, Lt = _freq.leaf_system(net, rg, leaf)
        out.append(f"\n/-! Leaf 0 (path `{path or 'root'}`, {len(ws)} slices) -/\n\n"
                   f"def box0 : NetCheck.Box := {lbox(leaf.box)}\n\n"
                   f"def leaf0 : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n"
                   f"def gdata0 : NetCheck.GainData := {lgain(leaf.gain)}\n\n"
                   "def sysM : List (Nat × Nat × NetCheck.Form) := "
                   "NetCheck.gainM netlist gain box0 leaf0\n"
                   "def sysR : List (Nat × NetCheck.Form) := NetCheck.gainR netlist gain box0 leaf0\n"
                   "def capMat : List (List Rat) := NetCheck.capC netlist\n\n"
                   f"example : NetCheck.tubeLt netlist = {Lt} := by native_decide\n"
                   f"example : NetCheck.gainOut netlist gain = {o} := by native_decide\n"
                   f"example : NetCheck.gainSg gain = {lint(sigma)} := by native_decide\n"
                   f"example : NetCheck.slicesOk ugf.f {llist(ws)} = true := by native_decide\n")
        sysn = ("sysM", "sysR", str(Lt), "capMat")
        ends = [0] + ws
        picks = sorted({0, len(ws) // 2, len(ws) - 1})
        for k in picks:
            txt, sr = ugf_slice_examples(net, rg, sysn, leaf, ends[k], ends[k + 1])
            if not sr.ok:
                raise ValueError(f"{deck}: slice {k} of leaf 0 fails")
            out.append(txt)
        # failing slices: two adjacent slices merged; the whole range as one slice
        merged = None
        for j in range(1, len(ws)):
            sr = _freq.slice_check(M, r, sigma, o, _freq.cap_matrix(net, rg), n, Lt,
                                   ends[j - 1], ends[j + 1])
            if not sr.ok:
                merged = j
                break
        if merged is None:
            raise ValueError(f"{deck}: no merged slice of leaf 0 fails")
        txt, _ = ugf_slice_examples(net, rg, sysn, leaf, ends[merged - 1], ends[merged + 1])
        out.append(txt)
        txt, sr = ugf_slice_examples(net, rg, sysn, leaf, 0, ws[-1])
        if sr.ok:
            raise ValueError(f"{deck}: the whole range as one slice passes")
        out.append(txt)
        lr = _freq.check_ugf_leaf(net, rg, leaf, ws, claim=claim)
        out.append(f"\nexample : NetCheck.checkUgfLeaf netlist gain ugf box0 leaf0 {llist(ws)} = "
                   f"{'true' if lr.ok else 'false'} := by native_decide\n"
                   f"example : NetCheck.checkULeaf netlist box0 leaf0 spec gain ugf gdata0 "
                   f"{llist(ws)} = {'true' if lr.ok else 'false'} := by native_decide\n")
        wsm = ws[:merged - 1] + ws[merged:]          # endpoint ends[merged] removed
        lr = _freq.check_ugf_leaf(net, rg, leaf, wsm, claim=claim)
        out.append(f"/-- Slice endpoint {merged} removed (reference: "
                   f"{lr.failed or 'passes'}). -/\n"
                   f"example : NetCheck.checkULeaf netlist box0 leaf0 spec gain ugf gdata0 "
                   f"{llist(wsm)} = {'true' if lr.ok else 'false'} := by native_decide\n")
    # whole certificate
    chk = lambda U, s, N="netlist": f"NetCheck.checkUCert {N} ranges spec gain {U} {s}"
    out.append(f"\ndef cert : String := {lean_string(wrap_text(text))}\n\n"
               f"/-- Accepted (the reference accepts it). -/\n"
               f"example : {chk('ugf', 'cert')} = true := by native_decide\n")
    if tampers:
        for nm, desc, rg2, cl2 in spec_sign_cases(net, rg, claim):
            ok2, why2 = py_ugf_verdict(net, rg2, text, cl2)
            if ok2 or "spec-signs" not in why2:
                raise ValueError(f"spec-sign case {nm}: reference verdict {ok2} ({why2})")
            out.append(f"\n/-- Spec signs (§7): {desc}. Reference: {why2} -/\n"
                       + lean_spec(nm, net, rg2, cl2) +
                       f"\nexample : NetCheck.checkUCert netlist ranges {nm} gain ugf cert = false "
                       ":= by native_decide\n")
        toks = text.split()
        w = toks.index("W")
        k0 = int(toks[w + 1])
        ws0 = [int(x) for x in toks[w + 2:w + 2 + k0]]
        join = lambda v: " ".join(v)
        cases = []
        # removed last boundary (k − 1): the list ends below 2·3.1416·f
        v = toks[:w + 1] + [str(k0 - 1)] + toks[w + 2:w + 1 + k0] + toks[w + 2 + k0:]
        cases.append(("lastRemoved", "leaf 0: last slice endpoint removed (k − 1)", join(v)))
        # merged slice: an interior endpoint removed (first one whose merge the reference rejects)
        leaf = items[0][1]
        M, r, sigma, o, Lt = _freq.leaf_system(net, rg, leaf)
        Cq = _freq.cap_matrix(net, rg)
        e0 = [0] + ws0
        j = next(j for j in range(1, k0)
                 if not _freq.slice_check(M, r, sigma, o, Cq, n, Lt, e0[j - 1], e0[j + 1]).ok)
        v = toks[:w + 1] + [str(k0 - 1)] + toks[w + 2:w + 1 + j] + toks[w + 2 + j:]
        cases.append(("merged", f"leaf 0: slices {j - 1} and {j} merged (endpoint {j} removed)",
                      join(v)))
        # one endpoint deleted with k kept: the tokens no longer parse as the tree
        v = toks[:w + 2] + toks[w + 3:]
        cases.append(("endpointDropped", "leaf 0: first endpoint deleted, k kept", join(v)))
        v = list(toks)
        v[w + 2] = "0" + v[w + 2]
        cases.append(("leadingZero", "leaf 0: first endpoint with a leading zero (§8.1)", join(v)))
        v = list(toks)
        v[w + 2], v[w + 3] = v[w + 3], v[w + 2]
        cases.append(("swapped", "leaf 0: first two endpoints swapped (not rising)", join(v)))
        cases.append(("magicGain", "magic NC2 (a gain certificate's) instead of NC4",
                      "NC2" + text[len(_freq.UMAGIC):]))
        cases.append(("formFeed", "leaf 0: a form feed (not §8.1 whitespace) before k",
                      join(toks[:w + 1]) + "\f" + join(toks[w + 1:])))
        for nm, desc, tx in cases:
            okt, reason = py_ugf_verdict(net, rg, tx, claim)
            if okt:
                raise ValueError(f"UGF tamper {nm} is accepted by the reference")
            out.append(f"\n/-- {desc}. Reference: {reason} -/\n"
                       f"def {nm} : String := {lean_string(wrap_text(tx))}\n\n"
                       f"example : {chk('ugf', nm)} = false := by native_decide\n")
        # min_hz raised just past leaf 0's last endpoint; at that endpoint's limit it still passes
        fmax = ws0[-1] * 10000 // (2 * 31416)          # leaf 0's ω_m covers f ≤ fmax (Hz)
        allmax = min(s[-1] for s in slices.values()) * 10000 // (2 * 31416)
        for nm, fv, desc in (("ugfAtLimit", (allmax, 1),
                              f"min_hz = {allmax} Hz, the largest every leaf's list covers"),
                             ("ugfRaised", (fmax + 1, 1),
                              f"min_hz = {fmax + 1} Hz, above leaf 0's last endpoint")):
            rg2 = dataclasses.replace(rg, ugf=dataclasses.replace(rg.ugf, f=fv))
            okt, reason = py_ugf_verdict(net, rg2, text, claim)
            if okt != (nm == "ugfAtLimit"):
                raise ValueError(f"{nm}: reference verdict {okt}")
            out.append(f"\n/-- {desc}. Reference: {reason or 'accepts it'} -/\n"
                       + lean_ugf(nm, rg2)
                       + f"\nexample : {chk(nm, 'cert')} = {'true' if okt else 'false'} := "
                       "by native_decide\n")
        # a negative capacitor (structure)
        cap = next(e for e in net.elements if e.kind == "C")
        neg = dataclasses.replace(cap, value=(-cap.value[0], cap.value[1]))
        net2 = dataclasses.replace(net, elements=[neg if e is cap else e for e in net.elements])
        why = _freq.structure(net2, rg)
        okt, reason = py_ugf_verdict(net2, rg, text, claim)
        if not why or okt:
            raise ValueError("a negative capacitor is accepted by the reference")
        out.append(f"\n/-- {cap.name} negated. Reference: {reason} -/\n"
                   + lean_netlist_as("netlistNegC", net2, rg) + "\n"
                   "example : NetCheck.ugfStructureOk netlistNegC gain ugf = false := "
                   "by native_decide\n"
                   f"example : {chk('ugf', 'cert', 'netlistNegC')} = false := by native_decide\n")
        # a negative overlap, min_hz = 0, an inverting gain spec (reference: structure)
        neg_ov = dict(rg.process["n"], cgso=(-rg.process["n"]["cgso"][0], rg.process["n"]["cgso"][1]))
        for rg2 in (dataclasses.replace(rg, process=dict(rg.process, n=neg_ov)),
                    dataclasses.replace(rg, ugf=dataclasses.replace(rg.ugf, f=(0, 1))),
                    dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, inverting=True))):
            if not _freq.structure(net, rg2) or py_ugf_verdict(net, rg2, text, claim)[0]:
                raise ValueError("a structure variant is accepted by the reference")
        rg_negov = dataclasses.replace(rg, process=dict(rg.process, n=neg_ov))
        out.append(f"\n/-- NMOS cgso negated (`ovN`; structure). Reference: "
                   f"{_freq.structure(net, rg_negov)} -/\n"
                   + lean_netlist_as("netlistNegOv", net, rg_negov) +
                   "\nexample : NetCheck.ugfStructureOk netlistNegOv gain ugf = false := "
                   "by native_decide\n"
                   f"example : {chk('ugf', 'cert', 'netlistNegOv')} = false := by native_decide\n"
                   "\n/-- min_hz = 0 (structure). -/\ndef ugfZeroF : NetCheck.UgfSpec := ⟨0⟩\n\n"
                   "example : NetCheck.ugfStructureOk netlist gain ugfZeroF = false := "
                   "by native_decide\n"
                   f"example : {chk('ugfZeroF', 'cert')} = false := by native_decide\n")
        # a negative overlap on a polarity with no device: the field itself is checked (§13.2)
        net_np = dataclasses.replace(net, elements=[e for e in net.elements
                                                    if not (e.kind == "M" and e.pol == "p")])
        neg_p = dict(rg.process["p"], cgdo=(-1, 4 * 10**15))
        rg_np = dataclasses.replace(rg, process=dict(rg.process, p=neg_p))
        if _freq.structure(net_np, rg) or not _freq.structure(net_np, rg_np):
            raise ValueError("overlap field check: reference verdicts unexpected")
        out.append("\n/-- The netlist without its PMOS devices; then with cgdoP negative: no "
                   "device stamps it, the field check rejects it. Reference: "
                   f"{_freq.structure(net_np, rg_np)} -/\n"
                   + lean_netlist_as("netlistNoP", net_np, rg) + "\n"
                   + lean_netlist_as("netlistNoPNeg", net_np, rg_np) +
                   "\nexample : NetCheck.ugfStructureOk netlistNoP gain ugf = true := "
                   "by native_decide\n"
                   "example : NetCheck.ugfStructureOk netlistNoPNeg gain ugf = false := "
                   "by native_decide\n")
        g2 = dataclasses.replace(rg.gain, inverting=True)
        out.append("\n/-- The gain spec inverted (§13.2 needs inverting = false). -/\n"
                   + lean_gain("gainInv", net, dataclasses.replace(rg, gain=g2)) +
                   "\nexample : NetCheck.ugfStructureOk netlist gainInv ugf = false := "
                   "by native_decide\n"
                   "\n/-- The text is not a gain certificate (`parseGCert` rejects `NC4`). -/\n"
                   "example : NetCheck.checkGCert netlist ranges spec gain cert = false := "
                   "by native_decide\n")
    out.append(f"\nend {q}\n")
    return "".join(out)


FREQ_HEADER = """/-
Generated by `gen/net/vectors.py freq` from the Python reference (`gen/net/freq.py`,
`gen/net/check.py`, `gen/net/gain.py`; gain covers by `gen/net/search.py`, slice lists by
`gen/net/freq_search.py`, run in this process). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py freq -o NetCheckTests/Freq.lean
Unity-gain frequency, stage S1 (docs/net-checker-spec.md §13) against
`NetCheck/Freq.lean`: slice-list and Gauss–Jordan unit cases; per slice of one leaf the
capacitance matrix, Ac, K, x̃, B2, R3, the tube u, the |T|² lower bound and the verdicts
(passing slices, a merged slice and the whole range as one slice, failing); whole `NC4`
certificates (ota5_unity_cl with ota5_unity_ugf.toml; miller2_unity with miller2_unity_ugf.toml
over a 1 °C slice) accepted as by the reference; tampered texts (endpoint removed, slices
merged, endpoint dropped, leading zero, swapped, wrong magic), min_hz raised, a negative
capacitor, a negative overlap (also on a polarity without devices), min_hz = 0 and an inverting
gain spec rejected as by the reference. Overlaps are the netlist fields `ovN`, `ovP`; `UgfSpec`
is the frequency alone. Evaluated with `native_decide`.
-/
import NetCheck.Freq
"""


def freq_file(work) -> str:
    out = [FREQ_HEADER, ugf_unit_cases()]
    for ns, deck, rgname, t_slice in UGF_CIRCUITS:
        out.append(ugf_section(ns, deck, rgname, t_slice, work, stages=(ns == "Ota"),
                               tampers=(ns == "Ota")))
    return "".join(out)


# ------------------------------------------------------------------ S2 (Meyer caps, §13.10)

UGF2_CIRCUITS = (("Ota", "ota5_unity_cl", "ota5_unity_ugf_cox", None),
                 ("Miller", "miller2_unity", "miller2_unity_ugf_cox", (25, 26)))


def lregs(tags) -> str:
    return "[" + ", ".join("." + t for t in tags) + "]"


def cap_entries_ref(n, Lt, Cc, Cr, wa, wb):
    """The ωC entries of §13.4/§13.10 in `capEntries`' order (i, then k; (n + i, k, W) then
    (i, n + k, −W)), from freq.slice_system with no M entries."""
    A, _, _ = _freq.slice_system({}, [], Cc, n, Lt, wa, wb, Cr)
    out = []
    for i in range(n):
        for k in range(n):
            if (n + i, k) in A:
                out += [(n + i, k, A[(n + i, k)]), (i, n + k, A[(i, n + k)])]
    return out


def ugf2_slice_examples(net, rg, sysn, leaf, wa, wb, regs=None):
    """S2 examples for one slice [wa, wb] of `leaf` with the caps of `regs` (name -> tag; the
    leaf's own tags if None): Ac, K, x̃, B2, R3, u, the |T|² bound, the verdicts and sliceOk.
    Lean names in `sysn`: M, r, Lt, Cc, Cr."""
    n = len(net.nodes)
    m2 = 2 * n
    M, r, sigma, o, Lt = _freq.leaf_system(net, rg, leaf)
    Cc, Cr = _freq.cap_pair(net, rg, regs if regs is not None else leaf.regions)
    A, b, Nt = _freq.slice_system(M, r, Cc, n, Lt, wa, wb, Cr)
    Ac = [[A[(i, k)].c if (i, k) in A else 0 for k in range(m2)] for i in range(m2)]
    sr = _freq.slice_check(M, r, sigma, o, Cc, n, Lt, wa, wb, Cr)
    Mn, rn, Ln, Cn, Rn = sysn
    An = f"(NetCheck.sliceA2 {n} {Ln} {Mn} {Cn} {Rn} {wa} {wb})"
    bn = f"(NetCheck.sliceB {Ln} {rn})"
    out = [f"\n/-! Slice [{wa}, {wb}] rad/s (reference: "
           f"{'passes' if sr.ok else 'fails at ' + sr.failed}) -/\n\n",
           f"example : NetCheck.centreMat {m2} {An} = {lrows(Ac)} := by native_decide\n"]
    K = _freq.gauss_jordan(Ac)
    if K is not None:
        out.append(f"example : NetCheck.boundBOf {m2} ({Ln} + 1) {lrows(K)} {An} = {lrows(sr.B2)} := "
                   "by native_decide\n"
                   f"example : NetCheck.gainRg {m2} ({Ln} + 1) ⟨{lrows(K)}, {llist(sr.x)}, []⟩ "
                   f"{An} {bn} = {llist(sr.R3)} := by native_decide\n")
        if sr.u is not None:
            out.append(f"example : NetCheck.tubeU {m2} {lrows(sr.B2)} {llist(sr.R3)} = "
                       f"some {llist(sr.u)} := by native_decide\n"
                       f"example : NetCheck.ugfOk {n} {o} {lint(sigma)} {llist(sr.x)} "
                       f"{llist(sr.u)} = {'true' if sr.t2lo is not None and sr.t2lo >= D * D else 'false'}"
                       " := by native_decide\n")
        else:
            out.append(f"example : NetCheck.tubeU {m2} {lrows(sr.B2)} {llist(sr.R3)} = none := "
                       "by native_decide\n")
    out.append(f"example : NetCheck.sliceOk2 {n} {Ln} {o} {lint(sigma)} {Mn} {rn} {Cn} {Rn} {wa} {wb} "
               f"= {'true' if sr.ok else 'false'} := by native_decide\n")
    return "".join(out), sr


def ugf2_section(ns, deck, rgname, t_slice, work, stages, tampers):
    import dataclasses
    from fractions import Fraction
    net, rg, tree, slices, claim, (nl, nsl, gb) = load_ugf_certified(deck, rgname, t_slice, work)
    if not any(_freq.cox_of(rg, pol) for pol in ("n", "p")):
        raise ValueError(f"{rgname}: no cox (an S2 section needs cox > 0)")
    n = len(net.nodes)
    mos = [e.name for e in net.mos]
    items = [(p, dataclasses.replace(l, box=b))
             for p, b, l in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", None)]
    text = _freq.to_lean_ugf_text(tree, slices, net, rg)
    ok, why = py_ugf_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{deck}: the reference rejects its NC4 text: {why}")
    sl = "" if not t_slice else f", temperature slice {t_slice[0]}–{t_slice[1]} °C"
    q = f"NetCheckTests.FreqCox.{ns}"
    out = [f"\n/-! ## {deck} with {rgname}.toml{sl}: {nl} leaves, {nsl} slices, {len(text)} "
           f"characters, min_hz {rg.ugf.f[0]}/{rg.ugf.f[1]} -/\n\nnamespace {q}\n\n",
           lean_inputs(net, rg), "\n", lean_spec("spec", net, rg, claim), "\n",
           lean_gain("gain", net, rg), "\n", lean_ugf("ugf", rg), "\n",
           "example : NetCheck.ugfStructureOk2 netlist gain ugf = true := by native_decide\n"]
    if stages:
        # capCR for uniform and mixed tag lists (§13.10 table), and cox = 0 giving S1's capC
        out.append("\n/-! §13.10: (Cc, Cr) by region tags in netlist MOS order (µF; a = b "
                   "skipped) -/\n\n")
        tag_sets = [("all sat", ["sat"] * len(mos)), ("all triode", ["triode"] * len(mos)),
                    ("all cutoff", ["cutoff"] * len(mos)),
                    ("mixed", [("sat", "triode", "cutoff")[k % 3] for k in range(len(mos))])]
        for desc, tags in tag_sets:
            Cc, Cr = _freq.cap_pair(net, rg, dict(zip(mos, tags)))
            out.append(f"/-- {desc} -/\nexample : NetCheck.capCR netlist {lregs(tags)} = "
                       f"({lratrows(Cc)}, {lratrows(Cr)}) := by native_decide\n")
        rg0 = dataclasses.replace(rg, process={pol: {k: v for k, v in rg.process[pol].items()
                                                     if k != "cox"} for pol in rg.process})
        tags = tag_sets[3][1]
        C0, R0 = _freq.cap_pair(net, rg0, dict(zip(mos, tags)))
        if C0 != _freq.cap_matrix(net, rg0) or any(any(x for x in row) for row in R0):
            raise ValueError("cox = 0 does not give the S1 matrix in the reference")
        out.append("\n/-- The same netlist with cox = 0 (S1): capCR is (capC, 0) whatever the "
                   "tags. -/\n" + lean_netlist_as("netlistS1", net, rg0) +
                   f"\nexample : NetCheck.capCR netlistS1 {lregs(tags)} = "
                   f"(NetCheck.capC netlistS1, {lratrows(R0)}) := by native_decide\n"
                   f"example : NetCheck.capC netlistS1 = {lratrows(C0)} := by native_decide\n")
        # leaf 0: its own tags, then forced triode/cutoff tags (caps only; M, r from the leaf)
        path, leaf = items[0]
        ws = slices[path]
        M, r, sigma, o, Lt = _freq.leaf_system(net, rg, leaf)
        Cc, Cr = _freq.leaf_caps(net, rg, leaf)
        out.append(f"\n/-! Leaf 0 (path `{path or 'root'}`, {len(ws)} slices, tags "
                   f"{[leaf.regions[m] for m in mos]}) -/\n\n"
                   f"def box0 : NetCheck.Box := {lbox(leaf.box)}\n\n"
                   f"def leaf0 : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n"
                   f"def gdata0 : NetCheck.GainData := {lgain(leaf.gain)}\n\n"
                   "def sysM : List (Nat × Nat × NetCheck.Form) := "
                   "NetCheck.gainM netlist gain box0 leaf0\n"
                   "def sysR : List (Nat × NetCheck.Form) := NetCheck.gainR netlist gain box0 leaf0\n"
                   "def capCc : List (List Rat) := (NetCheck.capCR netlist leaf0.regions).1\n"
                   "def capCr : List (List Rat) := (NetCheck.capCR netlist leaf0.regions).2\n\n"
                   f"example : capCc = {lratrows(Cc)} := by native_decide\n"
                   f"example : capCr = {lratrows(Cr)} := by native_decide\n"
                   f"example : NetCheck.tubeLt netlist = {Lt} := by native_decide\n")
        wa, wb = 0, ws[0]
        ents = cap_entries_ref(n, Lt, Cc, Cr, wa, wb)
        wc, wr = Fraction(wa + wb, 2), Fraction(wb - wa, 2)
        out.append(f"\n/-- capEntries2 on slice [{wa}, {wb}]: W as S1, remainder + "
                   "ceilDiv(wb·Cr.num·D, Cr.den). -/\n"
                   f"example : NetCheck.capEntries2 {n} {Lt} capCc capCr {lrat((wc.numerator, wc.denominator))} "
                   f"{lrat((wr.numerator, wr.denominator))} {wb} = "
                   "[" + ", ".join(f"({i}, {k}, {lform(F)})" for i, k, F in ents) + "] := "
                   "by native_decide\n")
        sysn = ("sysM", "sysR", str(Lt), "capCc", "capCr")
        ends = [0] + ws
        for k in sorted({0, len(ws) // 2, len(ws) - 1}):
            txt, sr = ugf2_slice_examples(net, rg, sysn, leaf, ends[k], ends[k + 1])
            if not sr.ok:
                raise ValueError(f"{deck}: slice {k} of leaf 0 fails")
            out.append(txt)
        txt, sr = ugf2_slice_examples(net, rg, sysn, leaf, 0, ws[-1])
        if sr.ok:
            raise ValueError(f"{deck}: the whole range as one slice passes")
        out.append(txt)
        # forced tags: the intervals of triode and cutoff enter the remainder
        for nm, tag in (("Tri", "triode"), ("Cut", "cutoff")):
            tags = [tag] * len(mos)
            regs = dict(zip(mos, tags))
            Cc2, Cr2 = _freq.cap_pair(net, rg, regs)
            out.append(f"\n/-! Leaf 0's M and r with every tag forced to {tag} (caps only) -/\n\n"
                       f"def capCc{nm} : List (List Rat) := (NetCheck.capCR netlist {lregs(tags)}).1\n"
                       f"def capCr{nm} : List (List Rat) := (NetCheck.capCR netlist {lregs(tags)}).2\n")
            e2 = cap_entries_ref(n, Lt, Cc2, Cr2, wa, wb)
            if not any(F.r for _, _, F in e2):
                raise ValueError(f"forced {tag}: no radius remainder in capEntries")
            out.append(f"\n/-- capEntries2 on slice [{wa}, {wb}] with the {tag} intervals (radius "
                       "remainders nonzero). -/\n"
                       f"example : NetCheck.capEntries2 {n} {Lt} capCc{nm} capCr{nm} "
                       f"{lrat((wc.numerator, wc.denominator))} "
                       f"{lrat((wr.numerator, wr.denominator))} {wb} = "
                       "[" + ", ".join(f"({i}, {k}, {lform(F)})" for i, k, F in e2) + "] := "
                       "by native_decide\n")
            for k in sorted({0, len(ws) // 2}):
                txt, _ = ugf2_slice_examples(net, rg, ("sysM", "sysR", str(Lt), f"capCc{nm}",
                                                       f"capCr{nm}"), leaf, ends[k], ends[k + 1],
                                             regs)
                out.append(txt)
        lr = _freq.check_ugf_leaf(net, rg, leaf, ws, claim=claim)
        out.append(f"\nexample : NetCheck.checkUgfLeaf2 netlist gain ugf box0 leaf0 {llist(ws)} = "
                   f"{'true' if lr.ok else 'false'} := by native_decide\n"
                   f"example : NetCheck.checkULeaf2 netlist box0 leaf0 spec gain ugf gdata0 "
                   f"{llist(ws)} = {'true' if lr.ok else 'false'} := by native_decide\n")
    chk = lambda U, s, N="netlist": f"NetCheck.checkUCert2 {N} ranges spec gain {U} {s}"
    out.append(f"\ndef cert : String := {lean_string(wrap_text(text))}\n\n"
               f"/-- Accepted (the reference accepts it). -/\n"
               f"example : {chk('ugf', 'cert')} = true := by native_decide\n")
    if tampers:
        # cox negative (structure); cox scaled up (the slices fail); cox = 0 (S1 caps)
        def with_cox(fn):
            pr = {pol: dict(rg.process[pol]) for pol in rg.process}
            for pol in pr:
                if "cox" in pr[pol]:
                    pr[pol]["cox"] = fn(pr[pol]["cox"])
            return dataclasses.replace(rg, process=pr)
        for nm, rg2, desc in (
                ("netlistNegCox", with_cox(lambda c: (-c[0], c[1])), "cox negated (structure)"),
                ("netlistCox4", with_cox(lambda c: (4 * c[0], c[1])), "cox times 4"),
                ("netlistCox0", with_cox(lambda c: (0, 1)), "cox = 0 (S1 caps)")):
            okt, reason = py_ugf_verdict(net, rg2, text, claim)
            st_ok = _freq.structure(net, rg2) == ""
            if nm != "netlistCox0" and okt:
                raise ValueError(f"S2 tamper {nm} is accepted by the reference")
            out.append(f"\n/-- {desc}. Reference: {reason or 'accepts it'} -/\n"
                       + lean_netlist_as(nm, net, rg2) +
                       f"\nexample : NetCheck.ugfStructureOk2 {nm} gain ugf = "
                       f"{'true' if st_ok else 'false'} := by native_decide\n"
                       f"example : {chk('ugf', 'cert', nm)} = {'true' if okt else 'false'} := "
                       "by native_decide\n")
        # a region tag of leaf 0 flipped in the text (sat -> cutoff on the first MOS)
        toks = text.split()
        Ll = toks.index("L")
        nm_ = len(rg.param_names)
        off = Ll + 1 + n + n * (nm_ + 1) + n * n + n
        if toks[off] not in ("0", "1", "2"):
            raise ValueError(f"unexpected region token {toks[off]}")
        v = list(toks)
        v[off] = "0" if toks[off] != "0" else "2"
        tx = " ".join(v)
        okt, reason = py_ugf_verdict(net, rg, tx, claim)
        if okt:
            raise ValueError("region-flip tamper accepted by the reference")
        out.append(f"\n/-- leaf 0: the first MOS's region tag changed ({toks[off]} -> {v[off]}). "
                   f"Reference: {reason} -/\n"
                   f"def tagFlip : String := {lean_string(wrap_text(tx))}\n\n"
                   f"example : {chk('ugf', 'tagFlip')} = false := by native_decide\n")
    out.append(f"\nend {q}\n")
    return "".join(out)


FREQCOX_HEADER = """/-
Generated by `gen/net/vectors.py freqcox` from the Python reference (`gen/net/freq.py`,
`gen/net/check.py`, `gen/net/gain.py`; gain covers by `gen/net/search.py`, slice lists by
`gen/net/freq_search.py`, run in this process). Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py freqcox -o NetCheckTests/FreqCox.lean
Unity-gain frequency, stage S2 (docs/net-checker-spec.md §13.10: intrinsic Meyer gate
capacitance per region tag, netlist fields `coxN`, `coxP`) against the S2 chain of `NetCheck/Freq.lean`
(2-suffixed names: `ugfStructureOk2`, `capEntries2`, `sliceA2`, `sliceOk2`, `checkUgfLeaf2`,
`checkULeaf2`, `checkUCert2`; S1's functions keep their signatures): `capCR` (centre and radius, µF) for uniform and mixed tag lists and with cox = 0 (equal to S1's
`capC`, radius 0); `capEntries` with the radius remainder; per slice of one leaf Ac, B2, R3, u
and the verdicts with the leaf's own tags and with every tag forced to triode and to cutoff;
whole `NC4` certificates (ota5_unity_cl with ota5_unity_ugf_cox.toml; miller2_unity with
miller2_unity_ugf_cox.toml over a 1 °C slice) accepted as by the reference; cox negated, cox
times 4, cox = 0 and a region tag changed, with the reference's verdicts. Evaluated with
`native_decide`.
-/
import NetCheck.Freq
"""


def freqcox_file(work) -> str:
    out = [FREQCOX_HEADER]
    for ns, deck, rgname, t_slice in UGF2_CIRCUITS:
        out.append(ugf2_section(ns, deck, rgname, t_slice, work, stages=(ns == "Ota"),
                                tampers=(ns == "Ota")))
    return "".join(out)


# ==================================================================== second device model
# The generic checker (`NetCheck.Dev.*`) with the record `NetCheck.Dev.level1lin`: stage values
# of three leaves, the same leaf under `level1t`, the whole certificate under both records and
# tampered texts, all from the reference (`check.leaf_stages`, `check.check_leaf`,
# `cert.check_cover`, dispatching on the ranges file's `device_model`).

DEV_HEADER = """/-
Generated by `gen/net/vectors.py dev` from the Python reference. Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py dev -o NetCheckTests/Dev.lean
The second device model (docs/net-checker-spec.md §5.4, `level1lin`): the OTA with
`specs/net/ota5_unity_lin.toml` (`device_model = "level1lin"`). For three leaves of its
full-range certificate the region-guard lower bounds, `B2`, `ρ2`, the per-node tube bounds and
the verdict of the generic checker with `NetCheck.Dev.level1lin` equal the reference's; the first
leaf under `NetCheck.Dev.level1t` gives the reference's values for the reference law; the whole
certificate passes with `level1lin`, fails with `level1t`, and tampered texts fail, all as in
the reference. The same OTA with the PMOS mobility slope ranged (a ranged model parameter,
`modelP := [(.ext k)]`): stage values of one leaf, the whole certificate, a netlist without the
slope and a tampered text.
-/
import NetCheck
import NetCheck.Dev.DC
import NetCheck.Dev.Gain
import NetCheck.Dev.Level1Lin
"""


def dev_file(work) -> str:
    import dataclasses
    name = "ota5_unity_lin"
    net, rg, tree, base, claim = load_certified(name, work)
    if rg.device_model != "level1lin":
        raise ValueError(f"{name}: device_model is {rg.device_model!r}, not 'level1lin'")
    rg_t = dataclasses.replace(rg, device_model="level1t")
    mos = [e.name for e in net.mos]
    items = leaf_items(net, rg, tree, base)
    lin, ref = "NetCheck.Dev.level1lin", "NetCheck.Dev.level1t"
    out = [DEV_HEADER, f"\n/-! ## {name} ({len(items)} leaves) -/\n\n"
           "namespace NetCheckTests.DevLin\n\n",
           lean_inputs(net, rg), "\n", lean_spec("spec", net, rg, claim), "\n"]

    def stage_examples(rec, rgx, B, L, leaf):
        _, guards, B2, rho2, win, failed = stage_values(net, rgx, leaf)
        res = check.check_leaf(net, rgx, leaf, claim=claim)
        if res.ok != (not failed) and res.failed != "claim":
            raise ValueError(f"{name}: leaf_stages and check_leaf disagree")
        wl = "[" + ", ".join(f"({a}, {b})" for a, b in win) + "]"
        return (f"example : NetCheck.Dev.regionGuards {rec} {L}.regions "
                f"(NetCheck.Dev.circuitForms {rec} netlist {B} {L}).dev = {llist(guards)} := "
                "by native_decide\n"
                f"example : NetCheck.Dev.boundB {rec} netlist {B} {L} = "
                f"[{', '.join(llist(r) for r in B2)}] := by native_decide\n"
                f"example : NetCheck.Dev.residualRho {rec} netlist {B} {L} = {llist(rho2)} := "
                "by native_decide\n"
                f"example : NetCheck.Dev.nodeBounds {rec} netlist {B} {L} = {wl} := "
                "by native_decide\n"
                f"example : NetCheck.Dev.checkLeaf {rec} netlist {B} {L} spec = "
                f"{'true' if res.ok else 'false'} := by native_decide\n"), res

    picks = sorted({0, len(items) // 2, len(items) - 1})
    for k in picks:
        path, leaf = items[k]
        B, L = f"box{k}", f"leaf{k}"
        text_k, res = stage_examples(lin, rg, B, L, leaf)
        if not res.ok:
            raise ValueError(f"{name}: leaf {k} fails the reference: {res.failed}")
        out.append(f"\n/-! Leaf {k} (path `{path or 'root'}`), record `level1lin` -/\n\n")
        out.append(f"def {B} : NetCheck.Box := {lbox(leaf.box)}\n\n")
        out.append(f"def {L} : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n")
        out.append(text_k)
    text_0, res_t = stage_examples(ref, rg_t, "box0", "leaf0", items[0][1])
    out.append(f"\n/-! Leaf 0 with the record `level1t` (the reference law; reference: "
               f"{'passes' if res_t.ok else 'fails at ' + str(res_t.failed)}) -/\n\n")
    out.append(text_0)
    text = to_lean_text(tree, net, rg, base)
    t = parse_lean_text(text)
    ok, why = py_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{name}: certificate rejected by the reference: {why}")
    ok_t, why_t = py_verdict(net, rg_t, text, claim)
    if ok_t:
        raise ValueError(f"{name}: the reference accepts the certificate under level1t")
    chk = lambda rec, sv: f"NetCheck.Dev.checkCert {rec} netlist ranges spec {sv}"
    out.append(f"\n/-! Whole certificate ({len(text)} characters) -/\n\n"
               f"def cert : String := {lean_string(wrap_text(text))}\n\n"
               "/-- Accepted with `level1lin` (the reference accepts it). -/\n"
               f"example : {chk(lin, 'cert')} = true := by native_decide\n\n"
               f"/-- Rejected with `level1t`. Reference: {why_t} -/\n"
               f"example : {chk(ref, 'cert')} = false := by native_decide\n")
    for nm, desc, rg2, cl2 in spec_sign_cases(net, rg, claim):
        ok2, why2 = py_verdict(net, rg2, text, cl2)
        if ok2 or "spec-signs" not in why2:
            raise ValueError(f"spec-sign case {nm}: reference verdict {ok2} ({why2})")
        out.append(f"\n/-- Spec signs (§7): {desc}. Reference: {why2} -/\n"
                   + lean_spec(nm, net, rg2, cl2) +
                   f"\nexample : NetCheck.Dev.checkCert {lin} netlist ranges {nm} cert = false := "
                   "by native_decide\n")
    for nm, desc, tx, why in text_tampers(net, rg, t, text, claim)[:4]:
        out.append(f"\n/-- {desc}. Reference: {why} -/\n")
        out.append(f"def {nm} : String := {lean_string(wrap_text(tx))}\n\n")
        out.append(f"example : {chk(lin, nm)} = false := by native_decide\n")
    out.append("\nend NetCheckTests.DevLin\n")
    out.append(dev_ranged_section(work))
    return "".join(out)


def _lin_ranged_variant():
    """ota5_unity_lin with the PMOS mobility slope ranged (a ranged model parameter, spec §5.4)."""
    with open(os.path.join(ROOT, "specs", "net", "ota5_unity.sp"), encoding="utf-8") as f:
        sp = f.read()
    with open(os.path.join(ROOT, "specs", "net", "ota5_unity_lin.toml"), encoding="utf-8") as f:
        toml = f.read()
    old = "mu_slope = 0.005\n"                  # the [process.p] line (the n line has a comment)
    if toml.count(old) != 1:
        raise ValueError("ota5_unity_lin.toml: the [process.p] mu_slope line not found")
    return sp, toml.replace(old, "mu_slope = [0.004, 0.006]\n")


def dev_ranged_section(work) -> str:
    """The OTA under level1lin with the PMOS slope ranged (external parameter `mu_slope_p`,
    `modelP := [(.ext k)]`): stage values of the first leaf and the whole certificate."""
    name = "ota5_unity_lin_sr"
    if name not in VARIANTS:
        VARIANTS[name] = _lin_ranged_variant()
    net, rg, tree, base, claim = load_certified(name, work)
    if rg.model_param("p", 0)[0] != "ext":
        raise ValueError(f"{name}: the PMOS slope is not ranged")
    mos = [e.name for e in net.mos]
    items = leaf_items(net, rg, tree, base)
    lin = "NetCheck.Dev.level1lin"
    path, leaf = items[0]
    _, guards, B2, rho2, win, failed = stage_values(net, rg, leaf)
    res = check.check_leaf(net, rg, leaf, claim=claim)
    if not res.ok or failed:
        raise ValueError(f"{name}: leaf 0 fails the reference")
    wl = "[" + ", ".join(f"({a}, {b})" for a, b in win) + "]"
    text = to_lean_text(tree, net, rg, base)
    t = parse_lean_text(text)
    ok, why = py_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{name}: certificate rejected by the reference: {why}")
    chk = lambda sv: f"NetCheck.Dev.checkCert {lin} netlist ranges spec {sv}"
    out = [f"\n/-! ## {name}: the PMOS mobility slope ranged ({len(items)} leaves) -/\n\n"
           "namespace NetCheckTests.DevLinRanged\n\n",
           lean_inputs(net, rg), "\n", lean_spec("spec", net, rg, claim), "\n",
           f"def box0 : NetCheck.Box := {lbox(leaf.box)}\n\n",
           f"def leaf0 : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n",
           f"example : NetCheck.Dev.regionGuards {lin} leaf0.regions "
           f"(NetCheck.Dev.circuitForms {lin} netlist box0 leaf0).dev = {llist(guards)} := "
           "by native_decide\n",
           f"example : NetCheck.Dev.boundB {lin} netlist box0 leaf0 = "
           f"[{', '.join(llist(r) for r in B2)}] := by native_decide\n",
           f"example : NetCheck.Dev.residualRho {lin} netlist box0 leaf0 = {llist(rho2)} := "
           "by native_decide\n",
           f"example : NetCheck.Dev.nodeBounds {lin} netlist box0 leaf0 = {wl} := "
           "by native_decide\n",
           f"example : NetCheck.Dev.checkLeaf {lin} netlist box0 leaf0 spec = true := "
           "by native_decide\n\n",
           f"def cert : String := {lean_string(wrap_text(text))}\n\n",
           "/-- Accepted (the reference accepts it). -/\n",
           f"example : {chk('cert')} = true := by native_decide\n",
           "\n/-- The netlist without its PMOS slope: `layoutOk` fails (Lean-only: the reference "
           "has no netlist without it). -/\n",
           f"example : NetCheck.Dev.checkCert {lin} {{ netlist with modelP := [] }} ranges spec "
           "cert = false := by native_decide\n"]
    out.append(dev_model_free_section(net, rg))
    for nm, desc, tx, why in text_tampers(net, rg, t, text, claim)[:1]:
        out.append(f"\n/-- {desc}. Reference: {why} -/\n")
        out.append(f"def {nm} : String := {lean_string(wrap_text(tx))}\n\n")
        out.append(f"example : {chk(nm)} = false := by native_decide\n")
    out.append("\nend NetCheckTests.DevLinRanged\n")
    return "".join(out)


def dev_model_free_section(net, rg) -> str:
    """`modelFree` / `gainModelOk` (spec §5.4) on the netlist with the PMOS slope ranged: a
    transfer gain from the slope's external parameter is refused, one from a deck source is not;
    the reference refuses the same spec (`gain.spec_structure`)."""
    import dataclasses
    sname = rg.model_param("p", 0)[1]
    k = list(rg.sources).index(sname)
    out, lin = [], "NetCheck.Dev.level1lin"
    for nm, src, want in (("gainSlope", sname, "false"), ("gainVcm", "vcm", "true")):
        rgt = dataclasses.replace(rg, gain=_ranges.GainSpec(kind="transfer", min=(1, 1), src=src,
                                                             out="OUT"))
        why = _gain.spec_structure(net, rgt)
        if ("model parameter" in why) != (want == "false"):
            raise ValueError(f"transfer from {src}: the reference says {why!r}")
        out.append(f"\n/-- Transfer gain from `{src}`. Reference: "
                   f"{why or 'the spec fits the netlist'} -/\n"
                   + lean_gain(nm, net, rgt)
                   + f"\nexample : NetCheck.Dev.gainModelOk {lin} netlist {nm} = {want} := "
                   "by decide +kernel\n")
    j = list(rg.sources).index("vcm")
    out.append(f"\nexample : NetCheck.Dev.modelFree {lin} netlist {k} = false := by decide +kernel\n"
               f"example : NetCheck.Dev.modelFree {lin} netlist {j} = true := by decide +kernel\n"
               f"/-- `level1t` reads no model parameter (`nq = 0`). -/\n"
               f"example : NetCheck.Dev.modelFree NetCheck.Dev.level1t netlist {k} = true := "
               "by decide +kernel\n")
    return "".join(out)


# ==================================================================== spec §16 (DC check only)
# vt0 offsets and ranged resistors (`PExpr`, `Netlist.vtOff`, `Netlist.resx`) in the generic DC
# check at `level1t`: stage values of three leaves, the whole certificate, its refusal by the
# original check (`plainVals`), tampered texts and netlists, all from the reference.

RANGED_HEADER = """/-
Generated by `gen/net/vectors.py ranged` from the Python reference. Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py ranged -o NetCheckTests/Ranged.lean
Spec §16 (vt0 offsets, a resistor ranged by its conductance) against the DC check with extra
branches `NetCheck.Dev.checkCertX NetCheck.Dev.level1t` (diodes: `NetCheckTests/
Diode.lean`): the OTA with ±2 mV offsets on M1, M2 (`specs/net/ota5_unity_off.toml`) and the
beta multiplier over 25-30 °C with R1 ±5 % and ±3 mV on M2 (`specs/net/beta_mult_rx.toml`). For
three leaves of each full-range certificate the region-guard lower bounds, `B2`, `ρ2`, the per-node tube bounds and the leaf verdict equal the
reference's; the whole certificate passes `checkCertX` and fails the plain checks
(`Dev.checkCert`, `NetCheck.checkCert`: `plainVals`); tampered texts fail; netlist tampers
(offsets dropped, a nonzero entry at a position that is not a MOS, the ranged resistors replaced
by their deck values) get the reference's verdicts. Evaluated with
`native_decide`.
-/
import NetCheck
import NetCheck.Dev.DCX
import NetCheck.Dev.Level1T
"""

RANGED_CIRCUITS = (("Ota", "ota5_unity_off"), ("Beta", "beta_mult_rx"))


def ranged_section(ns, name, work) -> str:
    import dataclasses
    net, rg, tree, base, claim = load_certified(name, work)
    if check.plain_vals(net, rg) == "":
        raise ValueError(f"{name}: no offset or ranged element")
    mos = [e.name for e in net.mos]
    items = leaf_items(net, rg, tree, base)
    rec = "NetCheck.Dev.level1t"
    q = f"NetCheckTests.Ranged.{ns}"
    out = [f"\n/-! ## {name} ({len(items)} leaves) -/\n\nnamespace {q}\n\n",
           lean_inputs(net, rg, diodes=bool(net.diodes)), "\n",
           lean_spec("spec", net, rg, claim), "\n",
           "example : netlist.plainVals = false := by native_decide\n",
           "example : NetCheck.vtOffOk netlist = true := by native_decide\n"]
    for k in sorted({0, len(items) // 2, len(items) - 1}):
        path, leaf = items[k]
        B, L = f"box{k}", f"leaf{k}"
        _, guards, B2, rho2, win, failed = stage_values(net, rg, leaf)
        res = check.check_leaf(net, rg, leaf, claim=claim)
        if not res.ok or failed:
            raise ValueError(f"{name}: leaf {k} fails the reference: {res.failed}")
        wl = "[" + ", ".join(f"({a}, {b})" for a, b in win) + "]"
        out.append(f"\n/-! Leaf {k} (path `{path or 'root'}`) -/\n\n"
                   f"def {B} : NetCheck.Box := {lbox(leaf.box)}\n\n"
                   f"def {L} : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n"
                   f"example : (let T := NetCheck.Dev.circuitFormsX {rec} netlist {B} {L}; "
                   f"NetCheck.Dev.regionGuards {rec} {L}.regions T.1.dev ++ T.2) = "
                   f"{llist(guards)} := by native_decide\n"
                   f"example : NetCheck.Dev.boundBX {rec} netlist {B} {L} = "
                   f"[{', '.join(llist(r) for r in B2)}] := by native_decide\n"
                   f"example : NetCheck.Dev.residualRhoX {rec} netlist {B} {L} = {llist(rho2)} := "
                   "by native_decide\n"
                   f"example : NetCheck.Dev.nodeBoundsX {rec} netlist {B} {L} = {wl} := "
                   "by native_decide\n"
                   f"example : NetCheck.Dev.checkLeafX {rec} netlist {B} {L} spec = true := "
                   "by native_decide\n")
    text = to_lean_text(tree, net, rg, base)
    t = parse_lean_text(text)
    ok, why = py_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{name}: certificate rejected by the reference: {why}")
    chk = lambda nl, sv: f"NetCheck.Dev.checkCertX {rec} NetCheck.Dev.shockleyDio {nl} ranges spec {sv}"
    out.append(f"\n/-! Whole certificate ({len(text)} characters) -/\n\n"
               f"def cert : String := {lean_string(wrap_text(text))}\n\n"
               "/-- Accepted by the check with extra branches (the reference accepts it). -/\n"
               f"example : {chk('netlist', 'cert')} = true := by native_decide\n\n"
               "/-- Rejected by the plain checks: the netlist is not plain (§16.6). -/\n"
               f"example : NetCheck.Dev.checkCert {rec} netlist ranges spec cert = false := "
               "by native_decide\n"
               "example : NetCheck.checkCert netlist ranges spec cert = false := "
               "by native_decide\n")
    for nm, desc, tx, why in text_tampers(net, rg, t, text, claim)[:3]:
        out.append(f"\n/-- {desc}. Reference: {why} -/\n"
                   f"def {nm} : String := {lean_string(wrap_text(tx))}\n\n"
                   f"example : {chk('netlist', nm)} = false := by native_decide\n")
    # netlist tampers, with the reference's verdict on the same certificate
    tampers = []
    if rg.dev_off:
        tampers.append(("netlistNoOff", dataclasses.replace(rg, dev_off={}),
                        "every vt0 offset dropped"))
    if rg.elem_g:
        tampers.append(("netlistNomR", dataclasses.replace(rg, elem_g={}),
                        "the ranged conductances replaced by the deck's constants"))
    if net.diodes:
        tampers.append(("netlistNoDio", None, "every diode dropped"))
    for nm, rg2, desc in tampers:
        if rg2 is None:                                   # the diodes dropped
            net2 = dataclasses.replace(net, elements=[e for e in net.elements if e.kind != "D"])
            ok2, why2 = py_verdict(net2, rg, text, claim)
            out.append(f"\n/-- {desc}. Reference: {why2 or 'accepts it'} -/\n"
                       f"def {nm} : NetCheck.Netlist {len(net.nodes)} "
                       f"{sum(1 for e in net.elements if e.kind == 'V')} {len(rg.sources)} :=\n"
                       "  { netlist with diodes := [] }\n"
                       f"\nexample : {chk(nm, 'cert')} = {'true' if ok2 else 'false'} := "
                       "by native_decide\n")
            continue
        ok2, why2 = py_verdict(net, rg2, text, claim)
        out.append(f"\n/-- {desc}. Reference: {why2 or 'accepts it'} -/\n"
                   + lean_netlist_as(nm, net, rg2) +
                   f"\nexample : {chk(nm, 'cert')} = {'true' if ok2 else 'false'} := "
                   "by native_decide\n")
    # structure item 13: a vtOff entry at an element that is not a MOS is nonzero, or (no such
    # element) vtOff has one entry more than the elements
    es = lean_elems(net, rg)
    j = next((i for i, e in enumerate(es) if e.kind != "M"), None)
    if j is not None:
        desc = f"a nonzero `vtOff` entry at element {j} ({es[j].name}, not a MOS)"
        expr = (f"(List.range {len(es)}).map fun i => if i = {j} then .const (1 / 1000 : Rat) "
                "else netlist.vtOff.getD i (.const 0)")
    else:
        desc = f"`vtOff` one entry longer than the {len(es)} elements"
        expr = "netlist.vtOff ++ [.const 0]"
    out.append(f"\n/-- Item 13 (§16.6): {desc}; the structure check fails. -/\n"
               f"def netlistBadOff : NetCheck.Netlist {len(net.nodes)} "
               f"{sum(1 for e in net.elements if e.kind == 'V')} {len(rg.sources)} :=\n"
               f"  {{ netlist with vtOff := {expr} }}\n\n"
               "example : NetCheck.vtOffOk netlistBadOff = false := by native_decide\n"
               f"example : {chk('netlistBadOff', 'cert')} = false := by native_decide\n")
    out.append(f"\nend {q}\n")
    return "".join(out)


DIFFXW_HEADER = """/-
Generated by `gen/net/vectors.py diffxw` from the Python reference. Do not edit; regenerate with
  .venv/bin/python gen/net/vectors.py diffxw -o NetCheckTests/DiffXW.lean
Gain-factor offsets (`betaOff`, spec §16.3) and difference windows (spec §16.8) against
`NetCheck.Dev.checkCertXW NetCheck.Dev.level1t NetCheck.Dev.shockleyDio`: the OTA over 25-30 °C
with ±2 mV vt0 offsets and ±0.5 % gain factors on M1, M2 and the window |V(OUT) − V(vcm)| <= 30 mV
(`specs/net/ota5_unity_xw.toml`). For three leaves the window's tube bounds and the leaf verdict
equal the reference's; the whole certificate passes; tampered windows (tightened, empty, a = b,
no free terminal, hi < lo) and netlists (gain factors dropped, a gain factor over 1/2, a nonzero
entry at a non-MOS position) get the reference's verdicts. Evaluated with `native_decide`.
-/
import NetCheck
import NetCheck.Dev.DiffX
import NetCheck.Dev.Level1T
"""


def diffxw_file(work, name="ota5_unity_xw") -> str:
    import dataclasses
    net, rg, tree, base, claim = load_certified(name, work)
    if rg.offset is None or not any(k == "dbeta" for _d, k in rg.dev_off):
        raise ValueError(f"{name}: needs [spec.offset] and a dbeta")
    mos = [e.name for e in net.mos]
    items = leaf_items(net, rg, tree, base)
    rec = "NetCheck.Dev.level1t"
    q = "NetCheckTests.DiffXW"
    n, r, nx = len(net.nodes), sum(1 for e in net.elements if e.kind == "V"), len(rg.sources)
    out = [DIFFXW_HEADER, f"\nnamespace {q}\n\n", lean_inputs(net, rg), "\n",
           lean_spec("spec", net, rg, claim), "\n", lean_wins("wins", net, rg), "\n",
           "example : netlist.plainVals = false := by native_decide\n",
           "example : NetCheck.vtOffOk netlist = true := by native_decide\n",
           "example : NetCheck.betaOffOk netlist ranges = true := by native_decide\n"]
    o = rg.offset
    for k in sorted({0, len(items) // 2, len(items) - 1}):
        path, leaf = items[k]
        B, L = f"box{k}", f"leaf{k}"
        res = check.check_leaf(net, rg, leaf, claim=claim)
        if not res.ok:
            raise ValueError(f"{name}: leaf {k} fails the reference: {res.failed}")
        lo, hi = res.offset
        out.append(f"\n/-! Leaf {k} (path `{path or 'root'}`) -/\n\n"
                   f"def {B} : NetCheck.Box := {lbox(leaf.box)}\n\n"
                   f"def {L} : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n"
                   f"example : (NetCheck.Dev.diffForm netlist {B} {L} (wins.getD 0 "
                   f"⟨.gnd, .gnd, 0, 0⟩)).lo = {lo} := by native_decide\n"
                   f"example : (NetCheck.Dev.diffForm netlist {B} {L} (wins.getD 0 "
                   f"⟨.gnd, .gnd, 0, 0⟩)).hi = {hi} := by native_decide\n"
                   f"example : NetCheck.Dev.checkLeafXW {rec} netlist {B} {L} spec wins = true := "
                   "by native_decide\n")
    text = to_lean_text(tree, net, rg, base)
    ok, why = py_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{name}: certificate rejected by the reference: {why}")
    chk = lambda nl, w: (f"NetCheck.Dev.checkCertXW {rec} NetCheck.Dev.shockleyDio {nl} ranges "
                         f"spec {w} cert")
    out.append(f"\n/-! Whole certificate ({len(text)} characters) -/\n\n"
               f"def cert : String := {lean_string(wrap_text(text))}\n\n"
               "/-- Accepted with the window (the reference accepts it). -/\n"
               f"example : {chk('netlist', 'wins')} = true := by native_decide\n\n")
    # window tampers: the reference's verdict for a tightened window; the cover's refusals
    W = lambda a, b, lo, hi: f"[⟨{a}, {b}, {lrat(lo)}, {lrat(hi)}⟩]"
    from fractions import Fraction as F
    rg_t = dataclasses.replace(rg, offset=dataclasses.replace(o, max=(1, 1000)))
    ok_t, why_t = py_verdict(net, rg_t, text, claim)
    lw = lean_wins("w", net, rg).split(":=\n  ")[1].strip()
    a_t, b_t = lw[2:-2].split(", ")[:2]
    out.append(f"/-- The window tightened to ±1 mV. Reference: {why_t or 'accepts it'} -/\n"
               f"example : {chk('netlist', W(a_t, b_t, (-1, 1000), (1, 1000)))} = "
               f"{'true' if ok_t else 'false'} := by native_decide\n"
               "/-- No window, a = b, no free terminal, hi < lo: refused by the cover check. -/\n"
               f"example : {chk('netlist', '[]')} = false := by native_decide\n"
               f"example : {chk('netlist', W(a_t, a_t, (-3, 100), (3, 100)))} = false := "
               "by native_decide\n"
               f"example : {chk('netlist', W('.gnd', b_t, (-3, 100), (3, 100)))} = false := "
               "by native_decide\n"
               f"example : {chk('netlist', W(a_t, b_t, (3, 100), (-3, 100)))} = false := "
               "by native_decide\n")
    # netlist tampers
    nod = dataclasses.replace(rg, dev_off={kk: v for kk, v in rg.dev_off.items()
                                           if kk[1] != "dbeta"})
    ok2, why2 = py_verdict(net, nod, text, claim)
    out.append(f"\n/-- Every gain factor dropped. Reference: {why2 or 'accepts it'} -/\n"
               + lean_netlist_as("netlistNoBeta", net, nod) +
               f"\nexample : {chk('netlistNoBeta', 'wins')} = {'true' if ok2 else 'false'} := "
               "by native_decide\n")
    es = lean_elems(net, rg)
    j = next(i for i, e in enumerate(es) if e.kind != "M")
    m1 = next(i for i, e in enumerate(es) if e.kind == "M")
    v = rg.param_names.index(next(nm for nm in rg.param_names if nm.endswith(".dbeta"))) - 7
    for nm, desc, expr in (
            ("netlistBetaBig", f"element {m1}'s gain factor `ext {v} * 101` (over 1/2)",
             f"(List.range {len(es)}).map fun i => if i = {m1} then .mul (.ext {v}) "
             f"(.const (101 : Rat)) else netlist.betaOff.getD i (.const 0)"),
            ("netlistBetaNonMos", f"a nonzero `betaOff` entry at element {j} ({es[j].name}, "
             "not a MOS)",
             f"(List.range {len(es)}).map fun i => if i = {j} then .const (1 / 1000 : Rat) "
             "else netlist.betaOff.getD i (.const 0)")):
        out.append(f"\n/-- {desc}: `betaOffOk` fails, so the cover check does. -/\n"
                   f"def {nm} : NetCheck.Netlist {n} {r} {nx} :=\n"
                   f"  {{ netlist with betaOff := {expr} }}\n\n"
                   f"example : NetCheck.betaOffOk {nm} ranges = false := by native_decide\n"
                   f"example : {chk(nm, 'wins')} = false := by native_decide\n")
    # the reference's own refusal of the oversized gain factor (same bound)
    big = dataclasses.replace(rg, sources={**rg.sources, rg.param_names[7 + v]:
                                           ((-51, 100), (51, 100))})
    if check.beta_off_ok(big) == "":
        raise ValueError("reference accepts a gain factor over 1/2")
    out.append(f"\nend {q}\n")
    return "".join(out)


GAINX_HEADER = """/-
Generated by `gen/net/vectors.py gainx` from the Python reference. Do not edit; regenerate with
  .venv/bin/python -m gen.net.vectors gainx -o NetCheckTests/GainX.lean
The gain check with offsets (spec §16.9) `NetCheck.Dev.checkGCertX NetCheck.Dev.level1t` on the
OTA over 25-30 °C with ±2 mV vt0 offsets and ±0.5 % gain factors on M1, M2: the loop gain broken
at M2's gate (`specs/net/ota5_unity_gain_gx.toml`) and the transfer gain vcm -> OUT
(`specs/net/ota5_unity_tf_gx.toml`). For two leaves of each certificate the gain-stage integers
(Bg2, Rg3, bwg3, the bound) equal the reference's on the X system (`gainMX`, `gainRX`); each whole
certificate passes and fails the plain gain check (`plainVals`); the bound raised by 1/D, offsets
dropped, and (transfer) an offset reading the source (`gainOffOk`) get the reference's verdicts.
Evaluated with `native_decide`.
-/
import NetCheck
import NetCheck.Dev.GainX
import NetCheck.Dev.Level1T
"""

GAINX_CIRCUITS = (("Loop", "ota5_unity_gain_gx"), ("Tf", "ota5_unity_tf_gx"))


def gainx_section(ns, rgname, work) -> str:
    import dataclasses
    net, rg, tree, base, claim, cr = load_gain_certified("ota5_unity", rgname, None, work)
    if not rg.dev_off:
        raise ValueError(f"{rgname}: no offsets")
    n, nx = len(net.nodes), len(rg.sources)
    rec = "NetCheck.Dev.level1t"
    q = f"NetCheckTests.GainX.{ns}"
    text = to_lean_gain_text(tree, net, rg, base)
    ok, why = py_gain_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"{rgname}: the reference rejects its gain text: {why}")
    mos = [e.name for e in net.mos]
    out = [f"\n/-! ## {rgname} ({cr.leaves} leaves, gain bound {cr.gain_bound}) -/\n\n"
           f"namespace {q}\n\n", lean_inputs(net, rg), "\n", lean_spec("spec", net, rg, claim),
           "\n", lean_gain("gain", net, rg), "\n",
           "example : netlist.plainVals = false := by native_decide\n"]
    if rg.gain.kind != "loop":
        k = list(rg.sources).index(rg.gain.src)
        out.append(f"example : netlist.offUses {k} = false := by native_decide\n")
    items = list(cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base))
    Lt = "(NetCheck.Dev.tubeLtX netlist)"
    for k in sorted({0, len(items) - 1}):
        path, box, leaf = items[k]
        leaf = dataclasses.replace(leaf, box=box)
        Bg2, Rg3, bwg3, gb, verdict = gain_stage_values(net, rg, leaf)
        if verdict:
            raise ValueError(f"{rgname}: leaf {k} fails the reference: {verdict}")
        B, L, G = f"box{k}", f"leaf{k}", f"gd{k}"
        M = f"(NetCheck.Dev.gainMX {rec} netlist gain {B} {L})"
        R = f"(NetCheck.Dev.gainRX {rec} netlist gain {B} {L})"
        out.append(f"\n/-! Leaf {k} (path `{path or 'root'}`) -/\n\n"
                   f"def {B} : NetCheck.Box := {lbox(box)}\n\n"
                   f"def {L} : NetCheck.LeafData := {lleaf(leaf, mos)}\n\n"
                   f"def {G} : NetCheck.GainData := {lgain(leaf.gain)}\n\n"
                   f"example : NetCheck.gainBg {n} {Lt} {G} {M} = "
                   f"[{', '.join(llist(r) for r in Bg2)}] := by native_decide\n"
                   f"example : NetCheck.gainRg {n} {Lt} {G} {M} {R} = {llist(Rg3)} := "
                   "by native_decide\n"
                   f"example : (NetCheck.gainBg {n} {Lt} {G} {M}).map (NetCheck.bw3 · {G}.w) = "
                   f"{llist(bwg3)} := by native_decide\n"
                   f"example : NetCheck.gainBound (NetCheck.gainSg gain) {G}.x {G}.w "
                   f"(NetCheck.gainOut netlist gain) = {lint(gb)} := by native_decide\n"
                   f"example : NetCheck.Dev.checkGLeafX {rec} netlist {B} {L} spec gain {G} = true "
                   ":= by native_decide\n")
    chk = lambda nl, gs: f"NetCheck.Dev.checkGCertX {rec} {nl} ranges spec {gs} gcert"
    out.append(f"\n/-! Whole certificate ({len(text)} characters) -/\n\n"
               f"def gcert : String := {lean_string(wrap_text(text))}\n\n"
               f"example : {chk('netlist', 'gain')} = true := by native_decide\n"
               "/-- The plain gain check refuses it (`plainVals`). -/\n"
               "example : NetCheck.checkGCert netlist ranges spec gain gcert = false := "
               "by native_decide\n")
    g = rg.gain
    up = dataclasses.replace(g, min=(cr.gain_bound + 1, D))
    rg2 = dataclasses.replace(rg, gain=up)
    res = cert.check_cover(net, rg2, tree, base=base, claim=claim)
    out.append(f"\n/-- min = the gain bound + 1/D. Reference: "
               f"{'accepts' if res.ok else 'rejects'} it. -/\n" + lean_gain("gainUp", net, rg2) +
               f"\nexample : {chk('netlist', 'gainUp')} = {'true' if res.ok else 'false'} := "
               "by native_decide\n")
    nod = dataclasses.replace(rg, dev_off={})
    ok2, why2 = py_gain_verdict(net, nod, text, claim)
    out.append(f"\n/-- Every offset dropped. Reference: {why2 or 'accepts it'} -/\n"
               + lean_netlist_as("netlistNoOff", net, nod) +
               f"\nexample : {chk('netlistNoOff', 'gain')} = {'true' if ok2 else 'false'} := "
               "by native_decide\n")
    if g.kind != "loop":
        k = list(rg.sources).index(g.src)
        es = lean_elems(net, rg)
        m1 = next(i for i, e in enumerate(es) if e.kind == "M")
        out.append(f"\n/-- Element {m1}'s vt0 offset reads the transfer source (`ext {k}`): "
                   "`gainOffOk` fails. -/\n"
                   f"def netlistSrcOff : NetCheck.Netlist {n} "
                   f"{sum(1 for e in net.elements if e.kind == 'V')} {nx} :=\n"
                   f"  {{ netlist with vtOff := (List.range {len(es)}).map fun i => if i = {m1} "
                   f"then .add (netlist.vtOff.getD i (.const 0)) (.mul (.ext {k}) (.const 0)) "
                   "else netlist.vtOff.getD i (.const 0) }\n\n"
                   f"example : netlistSrcOff.offUses {k} = true := by native_decide\n"
                   f"example : {chk('netlistSrcOff', 'gain')} = false := by native_decide\n")
    out.append(f"\nend {q}\n")
    return "".join(out)


def gainx_file(work) -> str:
    return GAINX_HEADER + "".join(gainx_section(ns, nm, work) for ns, nm in GAINX_CIRCUITS)


def ranged_file(work) -> str:
    return RANGED_HEADER + "".join(ranged_section(ns, nm, work) for ns, nm in RANGED_CIRCUITS)


def main(argv=None):
    """Write one vector file; under the search settings the vectors were made with
    (search.vector_settings: the circuit-search defaults changed after they were checked in)."""
    try:
        from net import search as _s
    except ImportError:
        from . import search as _s
    with _s.vector_settings():
        return _main(argv)


def _main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("kind", choices=["arith", "stages", "certs", "gstages", "gcerts", "fstages",
                                     "fcerts", "lambda", "freq", "freqcox", "freqpm", "states",
                                     "states2", "dev", "unary", "ranged", "diffxw", "gainx", "diode", "degrees",
                                     "freqpmx", "devbd", "devgain", "states2bd",
                                     "stateslin", "states3", "confine", "fit", "stab"])
    ap.add_argument("-o", "--output", required=True)
    ap.add_argument("--work", help="stages/certs: directory with (or for) the certificates "
                    "made by the reference search (default: a fresh temporary directory)")
    args = ap.parse_args(argv)
    if args.kind == "arith":
        text = arith_file()
    elif args.kind == "states":           # spec §14; generator in states_vectors.py
        if __package__ in (None, ""):
            from net.pyref_gen import states_vectors
        else:
            from .pyref_gen import states_vectors
        text = states_vectors.states_file()
    elif args.kind == "unary":            # spec §3.9; generator in unary_vectors.py
        if __package__ in (None, ""):
            from net import unary_vectors
        else:
            from . import unary_vectors
        text = unary_vectors.write()
    elif args.kind == "diode":            # spec §17; generator in diode_vectors.py
        if __package__ in (None, ""):
            from net.pyref_gen import diode_vectors
        else:
            from .pyref_gen import diode_vectors
        if args.work:
            text = diode_vectors.diode_file(args.work)
        else:
            with tempfile.TemporaryDirectory() as work:
                text = diode_vectors.diode_file(work)
    elif args.kind == "degrees":          # spec §13.13; generator in degrees_vectors.py
        if __package__ in (None, ""):
            from net import degrees_vectors
        else:
            from . import degrees_vectors
        text = degrees_vectors.write()
    elif args.kind == "states2":          # spec §14.14; generator in states_vectors2.py
        if __package__ in (None, ""):
            from net.pyref_gen import states_vectors2
        else:
            from .pyref_gen import states_vectors2
        text = states_vectors2.states2_file()
    elif args.kind == "states3":          # spec §14.15; generator in states_vectors3.py
        if __package__ in (None, ""):
            from net.pyref_gen import states_vectors3
        else:
            from .pyref_gen import states_vectors3
        text = states_vectors3.states3_file()
    elif args.kind == "confine":          # spec §14.16; generator in confine_vectors.py
        if __package__ in (None, ""):
            from net.pyref_gen import confine_vectors
        else:
            from .pyref_gen import confine_vectors
        text = confine_vectors.confine_file()
    elif args.kind == "stab":             # spec §19; generator in stab_vectors.py
        if __package__ in (None, ""):
            from net.pyref_gen import stab_vectors
        else:
            from .pyref_gen import stab_vectors
        text = stab_vectors.stab_file()
    elif args.kind == "stateslin":        # spec §14.14.10; generator in states_lin_vectors.py
        if __package__ in (None, ""):
            from net.pyref_gen import states_lin_vectors
        else:
            from .pyref_gen import states_lin_vectors
        text = states_lin_vectors.write()
    elif args.kind == "states2bd":        # spec §14.14.9; generator in states_vectors2bd.py
        if __package__ in (None, ""):
            from net.pyref_gen import states_vectors2bd
        else:
            from .pyref_gen import states_vectors2bd
        text = states_vectors2bd.states2bd_file()
    else:
        if args.kind == "freqpm":         # spec §13.11; generator in pm_vectors.py
            if __package__ in (None, ""):
                from net.pyref_gen import pm_vectors
            else:
                from .pyref_gen import pm_vectors
        if args.kind == "devbd":          # spec §5.4, Level1BD; generator in bd_vectors.py
            if __package__ in (None, ""):
                from net.pyref_gen import bd_vectors
            else:
                from .pyref_gen import bd_vectors
        if args.kind == "devgain":        # generator in devgain_vectors.py
            if __package__ in (None, ""):
                from net.pyref_gen import devgain_vectors
            else:
                from .pyref_gen import devgain_vectors
        if args.kind == "fit":            # spec §18; generator in fit_vectors.py
            if __package__ in (None, ""):
                from net.pyref_gen import fit_vectors
            else:
                from .pyref_gen import fit_vectors
        if args.kind == "freqpmx":        # spec §13.13; generator in xover_vectors.py
            if __package__ in (None, ""):
                from net.pyref_gen import xover_vectors
            else:
                from .pyref_gen import xover_vectors
        make = {"stages": stages_file, "certs": certs_file, "gstages": gain_stages_file,
                "gcerts": gain_certs_file, "fstages": forced_stages_file,
                "fcerts": forced_certs_file, "lambda": lambda_file,
                "freq": freq_file, "freqcox": freqcox_file, "dev": dev_file,
                "ranged": ranged_file,
                "diffxw": diffxw_file,
                "gainx": gainx_file,
                "freqpm": (lambda w: pm_vectors.freqpm_file(w)),
                "freqpmx": (lambda w: xover_vectors.freqpmx_file(w)),
                "devbd": (lambda w: bd_vectors.devbd_file(w)),
                "devgain": (lambda w: devgain_vectors.devgain_file(w)),
                "fit": (lambda w: fit_vectors.fit_file(w))}[args.kind]
        if args.work:
            text = make(args.work)
        else:
            with tempfile.TemporaryDirectory() as work:
                text = make(work)
    with open(args.output, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print(f"wrote {args.output}")


if __name__ == "__main__":
    main()
