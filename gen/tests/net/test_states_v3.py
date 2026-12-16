"""All DC states v3 (docs/net-checker-spec.md §14.15): the integer reference check, its
producer and the NS3 text, on the startup beta multiplier's nominal ranges (one parameter leaf).
Produce + check, text round trip, tampers, parser token ranges, union tags (combination order,
fail-closed flag)."""
import copy
import pathlib

import pytest

from net import check, netlist, ranges, states, states_v3
from net.fixed import D

# DEPRECATED: unit tests of the Python integer checker (user ruling 2026-12-14; docs/usage.md, Exit codes);
# they call the checker directly and decide nothing about a shipped result
pytestmark = pytest.mark.deprecated_pyref

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"


def load(deck, toml):
    rg = ranges.parse((SPECS / toml).read_text())
    net = netlist.load(SPECS / deck, models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


@pytest.fixture(scope="module")
def circ():
    net, rg = load("beta_mult_startup_pd.sp", "beta_mult_startup_pd_nom.toml")
    tree, stats = states_v3.produce(net, rg, time_cap=240)
    return net, rg, tree, stats


def first_leaf(tree):
    while "split" in tree:
        tree = tree["lo"]
    return tree["leaf"]


def walk(t):
    yield t
    if "split" in t:
        yield from walk(t["lo"])
        yield from walk(t["hi"])


def test_produce_and_check(circ):
    net, rg, tree, stats = circ
    assert stats["leaves"] >= 1
    r = states_v3.check_states(net, rg, tree)
    assert r.ok, (r.failed, r.reason)


def test_text_round_trip(circ):
    net, rg, tree, _ = circ
    txt = states_v3.to_text(tree, net, rg)
    assert txt.startswith("NS3 ")
    back = states_v3.from_text(txt, net, rg)
    assert back == tree
    assert states_v3.check_states(net, rg, back).ok


def test_tamper_tube_radius(circ):
    net, rg, tree, _ = circ
    t = copy.deepcopy(tree)
    rec = first_leaf(t)["states"][0]
    rec["w"] = [max(1, v // 1000) for v in rec["w"]]      # tube too thin: self-map or inside fails
    assert not states_v3.check_states(net, rg, t).ok


def test_tamper_exclusion_leaf_to_inside(circ):
    net, rg, tree, _ = circ
    t = copy.deepcopy(tree)
    leaf = first_leaf(t)
    nodes = [x for x in walk(leaf["ttrees"][0]) if any(k in x for k in ("E", "F", "K", "U"))]
    assert nodes
    victim = max(nodes, key=lambda x: len(str(x)))
    victim.clear()
    victim["I"] = 1
    r = states_v3.check_states(net, rg, t)
    assert not r.ok and r.failed == "inside"


def test_tamper_ext_and_window(circ):
    net, rg, tree, _ = circ
    t = copy.deepcopy(tree)
    first_leaf(t)["states"][0]["extLo"] = first_leaf(t)["states"][0]["extLo"][:-1]
    assert states_v3.check_states(net, rg, t).failed == "structure"
    t = copy.deepcopy(tree)
    first_leaf(t)["states"][0]["extHi"][0] = -1                # any sign is well formed
    assert states_v3.check_states(net, rg, t).failed != "structure"
    t = copy.deepcopy(tree)
    rec = first_leaf(t)["states"][0]
    rec["c0"] = [c + 2 * D for c in rec["c0"]]               # centre outside the window
    assert not states_v3.check_states(net, rg, t).ok


def test_parser_token_ranges(circ):
    net, rg, tree, _ = circ
    nm = len(net.mos)
    t = copy.deepcopy(tree)
    leaf = first_leaf(t)
    txt = states_v3.to_text(t, net, rg).split()
    # record tags follow c0, S, C, w of the first record: position after the header and "P"
    n, m = len(net.nodes), len(rg.param_names)
    pos = txt.index("P") + 1 + n + n * (m + 1) + n * n + n
    bad = list(txt); bad[pos] = "3"
    assert states_v3.from_text(" ".join(bad), net, rg) is None
    # exclusion tags 6 and 8 are not tags; 7 (row-local) parses
    ex = [x for x in walk(leaf["ttrees"][0]) if "F" in x or "K" in x or "U" in x]
    if ex:
        for v, ok in ((6, False), (8, False), (7, True)):
            ex[0]["tags"] = [v] * nm
            back = states_v3.from_text(states_v3.to_text(t, net, rg), net, rg)
            assert (back is not None) == ok, v
    assert states_v3.from_text("NS3 1 2", net, rg) is None


def test_union_tags(circ):
    net, rg, tree, _ = circ
    assert states_v3.UNION[3][1] == ("triode", "sat")
    assert states_v3.UNION[4][1] == ("cutoff", "sat")
    assert states_v3.UNION[5][1] == ("cutoff", "triode", "sat")
    t = copy.deepcopy(tree)
    leaf = first_leaf(t)
    ex = [x for x in walk(leaf["atree"]) if "F" in x or "K" in x or "U" in x]
    assert ex
    victim = ex[0]
    # widening a single tag to its union keeps the region true, so the verdict can only stay or
    # fail on a guard / a combination; with the flag off any union tag fails closed
    victim["tags"] = [5] + victim["tags"][1:]
    old = states_v3.ALLOW_UNION
    try:
        states_v3.ALLOW_UNION = False
        r = states_v3.check_states(net, rg, t)
        assert not r.ok and r.failed == "fexcl-structure"
    finally:
        states_v3.ALLOW_UNION = old


def test_union_combinations_count(circ):
    net, rg, tree, _ = circ
    leaf = first_leaf(tree)
    rec = leaf["states"][0]
    box = check.root_box(net, rg)
    B, _ = states.statement(net, rg)
    rg0, _ = states.min_spec(net, rg, B)
    tags = {e.name: rec["regions"][e.name] for e in net.mos}
    names = [e.name for e in net.mos]
    tags[names[0]] = "any"
    tags[names[1]] = "triode|sat"
    rB = [max(1, v) for v in rec["w"]]
    why, Fs = states_v3.box_forms_all(net, rg0, box, rec["c0"], rec["S"], rB, tags, check.Settings())
    # either a guard fails (named) or all 3 x 2 combinations are evaluated
    assert (why == "fexcl-region" and ":" in Fs) or (why == "" and len(Fs) == 6)


def test_slice_order_produces_a_passing_leaf(circ):
    """The producer's slice-and-pin order (untrusted) writes a leaf the same check accepts."""
    net, rg, _, _ = circ
    B, W = states.statement(net, rg)
    rg0, _ = states.min_spec(net, rg, B)
    box = check.root_box(net, rg)
    from net import numeric
    leaf, info = states_v3.build_leaf(net, rg, rg0, box, B, W, check.Settings(),
                                      numeric.Model(net, rg0), order="slice")
    assert leaf is not None, info
    assert states_v3.check_param_leaf(net, rg, rg0, box, leaf, B, W, "", check.Settings()) == ""


def test_quadratic_leaves_text_and_check(circ):
    """FQ/KQ/UQ: a tree whose exclusion leaves are rewritten to their quadratic twins still passes
    where the quadratic test holds, round-trips through NS3, and fails closed on a bad xtag."""
    net, rg, tree, _ = circ
    t = copy.deepcopy(tree)
    leaf = first_leaf(t)
    n = 0
    for x in walk(leaf["atree"]):
        for k in ("F", "K", "U"):
            if k in x and n < 5:
                x[k + "Q"] = x.pop(k)
                n += 1
    assert n
    r = states_v3.check_states(net, rg, t)
    txt = states_v3.to_text(t, net, rg)
    assert any(tok in txt.split() for tok in ("FQ", "KQ", "UQ"))
    assert states_v3.from_text(txt, net, rg) == t
    assert r.ok or r.failed == "fexcl", (r.failed, r.reason)
    bad = txt.replace(" FQ ", " QF ", 1) if " FQ " in txt else txt.replace(" KQ ", " DQ ", 1)
    assert states_v3.from_text(bad, net, rg) is None


def test_row_local_tag(circ):
    """Tag 7: no guards, evaluated as cutoff; the row must be 0 at the device's free drain and
    source; not a union (passes with ALLOW_UNION off)."""
    net, rg, tree, _ = circ
    leaf = first_leaf(tree)
    tags = states_v3.tags_of(net, [7] + [0] * (len(net.mos) - 1))
    assert tags[net.mos[0].name] == states_v3.ROWLOCAL
    assert states_v3.tags_of(net, [6] + [0] * (len(net.mos) - 1)) is None
    old = states_v3.ALLOW_UNION
    try:
        states_v3.ALLOW_UNION = False
        assert states_v3.tags_of(net, [7] * len(net.mos)) is not None
    finally:
        states_v3.ALLOW_UNION = old
    e = net.mos[0]
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    n = len(net.nodes)
    for nd in (e.terminals[0], e.terminals[2]):
        if nd in idx:
            u = states_v3.unit_row(n, idx[nd])
            assert not states_v3.free_row_ok(net, u, tags)
    other = [i for i in range(n) if net.nodes[i] not in (e.terminals[0], e.terminals[2])]
    if other:
        assert states_v3.free_row_ok(net, states_v3.unit_row(n, other[0]), tags)


def test_shift_leaf_round_trip_and_check(circ):
    """An absolute exclusion leaf rewritten to X with the state record itself as the shift record
    (so D 0 and the tracked leaves' rows apply): the check passes, the text round-trips, and an O
    on a non-empty box fails."""
    import numpy as np
    from net import numeric
    net, rg, tree, _ = circ
    t = copy.deepcopy(tree)
    leaf = first_leaf(t)
    B, W = states.statement(net, rg)
    rg0, _ = states.min_spec(net, rg, B)
    box = check.root_box(net, rg)
    L = states_v3.Leaf3(net, rg, rg0, box, B, leaf["states"], check.Settings())
    rec = leaf["states"][0]
    sh = {"c0": list(rec["c0"]), "S": [list(r) for r in rec["S"]]}

    def leaves(x, lo, hi):
        if "split" in x:
            i, c = x["split"]["node"], x["split"]["at"]
            h1 = list(hi); h1[i] = c
            l2 = list(lo); l2[i] = c
            return leaves(x["lo"], lo, h1) + leaves(x["hi"], l2, hi)
        return [(x, lo, hi)]
    al = leaves(leaf["atree"], [b[0] for b in B], [b[1] for b in B])
    node, lo, hi = next(x for x in al if "D" in x[0])
    p0 = np.array([(a + b) // 2 for a, b in box], float) / D
    stree = states_v3.shift_tree(L, list(zip(lo, hi)), sh, numeric.Model(net, rg0), p0, budget=20000)
    node.clear()
    node.update({"X": sh, "stree": stree})
    assert states_v3.check_states(net, rg, t).ok
    txt = states_v3.to_text(t, net, rg)
    assert states_v3.from_text(txt, net, rg) == t
    t2 = copy.deepcopy(t)
    x = next(y for y in walk(first_leaf(t2)["atree"]) if "X" in y)
    st = x["stree"]
    while "split" in st:
        st = st["lo"]
    if "O" not in st:
        st.clear(); st["O"] = 1
        assert not states_v3.check_states(net, rg, t2).ok
