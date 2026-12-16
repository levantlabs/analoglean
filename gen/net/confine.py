"""Statement values of a confinement module (`cli confine`, Lean `Net.Confined`).

The ranges file's `[confine]` gives the search box (`box = [lo, hi]` for every free node, or
`{node = [lo, hi], ...}`) and the region (`region = {node = [lo, hi], ...}` for the confined
nodes; every other node takes its box interval).

`statement(net, rg)` performs what the Lean check performs before the parameter tree
(`NetCheck.Dev.checkConfG`): the states structure check with the region as the only window
(`States.structOk N R B [Rg]`: lengths, exactness at D, box non-empty, region inside the box)
and `confRgOk` (every region interval has lo <= hi, and the region differs from the box at some
node). The reference checker and producer of the certificate itself are `states_v3`'s.
"""
from fractions import Fraction

from . import states
from .states import StatesError


def statement_values(net, rg):
    """(Bq, Rq): the [confine] box and region as rational pairs in node order (the Lean
    statement values). Raises StatesError on a missing section or bad node names."""
    cf = getattr(rg, "confine", None)
    if cf is None:
        raise StatesError("the ranges file has no [confine] table")
    if cf.region is None:
        raise StatesError("[confine] has slices: a sliced claim (statement_sliced)")
    return _values(net, cf.box, cf.region)


def _values(net, cbox, cregion):
    nodes = list(net.nodes)
    if isinstance(cbox, tuple):
        box = [cbox] * len(nodes)
    else:
        if set(cbox) != set(nodes):
            raise StatesError(f"confine.box must name exactly the free nodes {nodes}, "
                              f"got {sorted(cbox)}")
        box = [cbox[nd] for nd in nodes]
    bad = sorted(set(cregion) - set(nodes))
    if bad:
        raise StatesError(f"confine.region names {bad}, not free nodes of the deck {nodes}")
    region = [cregion.get(nd, b) for nd, b in zip(nodes, box)]
    q = lambda p: (Fraction(p[0]), Fraction(p[1]))                       # noqa: E731
    return [q(b) for b in box], [q(r) for r in region]


def statement(net, rg):
    """(B, Rg) in fixed ints after the Lean pre-tree checks (`structOk` with W = [Rg], then
    `confRgOk`); raises StatesError naming the violated item."""
    Bq, Rq = statement_values(net, rg)
    B, W = states.statement(net, rg, box=Bq, windows=[Rq])
    Rg = W[0]
    nodes = list(net.nodes)
    for i, (lo, hi) in enumerate(Rg):
        if lo > hi:
            raise StatesError(f"confine.region: empty at node {nodes[i]} (confRgOk)")
    if Rg == B:
        raise StatesError("confine.region equals the box at every node: the claim would say "
                          "nothing (confRgOk)")
    return B, Rg


def confined_nodes(net, B, Rg):
    """The nodes where the region is narrower than the box, in node order."""
    return [nd for nd, b, r in zip(net.nodes, B, Rg) if b != r]


# ---------------------------------------------------------------- sliced (Net.ConfinedSliced)

def is_sliced(rg):
    cf = getattr(rg, "confine", None)
    return cf is not None and cf.slices is not None


def _pair(lo, hi):
    lo, hi = Fraction(lo), Fraction(hi)
    return ((lo.numerator, lo.denominator), (hi.numerator, hi.denominator))


def slice_ranges(rg, overrides):
    """The ranges of one slice: `rg` with the overridden parameter ranges (`temperature_c` in
    °C; a parameter name of `rg.param_names` in its own units)."""
    import copy
    import dataclasses
    from .ranges import KELVIN
    rk = dataclasses.replace(rg, process=copy.deepcopy(rg.process), sources=dict(rg.sources))
    for name, (lo, hi) in overrides.items():
        if name == "temperature_c":
            p = _pair(Fraction(lo) + KELVIN, Fraction(hi) + KELVIN)
            rk = dataclasses.replace(rk, t_lo=p[0], t_hi=p[1])
        elif name == "T":
            raise StatesError("slice key 'T': give the temperature as temperature_c (°C)")
        elif name in rk.sources:
            rk.sources[name] = _pair(lo, hi)
        elif name in rg.param_names:
            pol, key = name.split(".")
            rk.process[pol][key] = _pair(lo, hi)
        else:
            raise StatesError(f"slice parameter {name!r} is not a parameter of the ranges "
                              f"({', '.join(['temperature_c'] + [n for n in rg.param_names if n != 'T'])})")
    return rk


def statement_sliced(net, rg):
    """(B, [(rg_k, Rg_k)]): the box and, per slice, its ranges and region in fixed ints, each
    after the checks `Confined` needs (`structOk` with W = [Rg_k] over rg_k, `confRgOk`)."""
    cf = rg.confine
    out, B0 = [], None
    for k, (ov, reg) in enumerate(cf.slices):
        rk = slice_ranges(rg, ov)
        Bq, Rq = _values(net, cf.box, reg)
        try:
            B, W = states.statement(net, rk, box=Bq, windows=[Rq])
        except StatesError as ex:
            raise StatesError(f"slice {k}: {ex}") from None
        Rg = W[0]
        if any(lo > hi for lo, hi in Rg):
            raise StatesError(f"slice {k}: empty region (confRgOk)")
        if Rg == B:
            raise StatesError(f"slice {k}: region equals the box (confRgOk)")
        B0 = B
        out.append((rk, Rg))
    return B0, out


def param_box(rg):
    """The ranges as one rational interval per parameter, in `Ranges.params` order."""
    q = lambda p: Fraction(p[0], p[1]) if isinstance(p, tuple) else Fraction(p)   # noqa: E731
    return [(q(rg.param_range(nm)[0]), q(rg.param_range(nm)[1])) for nm in rg.param_names]


def slice_tree(rg, rgs):
    """A split tree over `rg`'s parameter box whose leaves are the slices exactly (the Lean
    `SliceTree` of `checkSliceCover`): ('leaf', k) or ('split', dim, cut, lo, hi). Raises
    StatesError if the slices are not a guillotine cover of the ranges."""
    boxes = [param_box(r) for r in rgs]

    def go(box, depth):
        if depth > 200:
            raise StatesError("slice tree deeper than 200 splits")
        for k, b in enumerate(boxes):
            if b == box:
                return ("leaf", k)
        live = [b for b in boxes if all(bl < hi and lo < bh or (lo == hi and bl <= lo <= bh)
                                        for (bl, bh), (lo, hi) in zip(b, box))]
        for j, (lo, hi) in enumerate(box):
            cuts = sorted({c for b in live for c in b[j] if lo < c < hi})
            for c in cuts:
                if all(b[j][1] <= c or b[j][0] >= c for b in live):
                    b1 = list(box); b1[j] = (lo, c)
                    b2 = list(box); b2[j] = (c, hi)
                    return ("split", j, c, go(b1, depth + 1), go(b2, depth + 1))
        raise StatesError(f"the slices do not cover the ranges as a split tree (no slice equals "
                          f"the box {[(str(a), str(b)) for a, b in box]} and no cut separates them)")

    return go(param_box(rg), 0)
