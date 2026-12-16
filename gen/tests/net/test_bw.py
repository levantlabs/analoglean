"""Bandwidth and peaking (spec §20): gen/net/bw.py, the [spec.bw] loader, the emitter."""
import dataclasses
import re
from fractions import Fraction as F

import pytest

from gen.net import bw, cert, check, lean_emit, netlist, ranges, stab, vectors

# DEPRECATED: unit tests of the Python integer checker (user ruling 2026-12-14; docs/usage.md, Exit codes);
# they call the checker directly and decide nothing about a shipped result
pytestmark = pytest.mark.deprecated_pyref

DECK = "specs/net/ota5_unity_cl.sp"
RG = "specs/net/ota5_unity_bw_cox.toml"


def load():
    rg = ranges.load(RG)
    net = netlist.load(DECK, models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


def test_db_ratios():
    assert ranges.db_ratio(F(3), True) == (177, 250)          # ⌈0.70794…·10⁴⌉/10⁴
    assert ranges.db_ratio(F(1), False) == (561, 500)         # ⌊1.12201…·10⁴⌋/10⁴
    assert ranges.db_ratio(F("2.5"), False) == (2667, 2000)
    assert ranges.db_ratio(F(0), True) == (1, 1) == ranges.db_ratio(F(0), False)


def test_loader_refusals(tmp_path):
    base = open(RG).read()
    p = tmp_path / "r.toml"
    p.write_text(base.replace('source = "vcm"', 'source = "vcm"\nextra = 1'))
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))
    p.write_text(base.replace("peak_db = 1 ", "peak_db = -1 "))
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))
    p.write_text(base.replace("[spec.stab]", "[spec.stabx]").replace("sigma_rad_s", "# s"))
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))


def test_cu_cr_matches_lean_hand_values():
    net, rg = load()
    sat = {e.name: "sat" for e in net.mos}
    assert bw.cu_cr(net, rg, sat) == ([F(-1, 500000000), F(-117, 2500000000), 0, 0], [0] * 4)
    assert bw.cu_cr(net, rg, dict(sat, M1="triode")) == (
        [F(-47, 2500000000), F(-103, 2500000000), 0, 0], [F(21, 1250000000), F(7, 1250000000), 0, 0])
    vdd = dataclasses.replace(rg, bw=dataclasses.replace(rg.bw, source="vdd"))
    assert bw.cu_cr(net, vdd, sat) == ([F(-351, 2500000000), 0, 0, 0], [0] * 4)


def _stab_cover():
    body = open("AnalogLeanCerts/Ota5UnityStabCox.lean", encoding="utf-8").read()
    lit = re.search(r'^def scert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    return " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())


def test_leaf0_verdicts_and_nc7_round_trip():
    net, rg = load()
    pt = stab.parse_stab_text(_stab_cover())
    tree = vectors.plain_to_tree(pt[0], rg.param_names, [e.name for e in net.mos])
    path, box, lf = next(cert.iter_leaves(rg, tree, check.root_box(net, rg), "", None))
    leaf = dataclasses.replace(lf, box=box)
    ws, mus = bw.default_slices()
    for b, want in (((13, 10), True), ((11, 10), False)):
        rg2 = dataclasses.replace(rg, bw=dataclasses.replace(rg.bw, b=b))
        r = bw.check_bw_leaf(net, rg2, leaf, pt[1][path], ws, mus)
        assert r.ok == want, r
        assert (r.l0, r.h0) == (908722513928457577534689, 1069347285434048973323410)
    sl = {p: (ws, mus) for p in pt[1]}
    text = bw.to_lean_bw_text(tree, pt[1], sl, net, rg)
    back = bw.parse_bw_text(text)
    assert back is not None and back[2] == sl and back[1] == pt[1]
    assert bw.parse_bw_text(text.replace(" U 1 ", " U 2 ", 1)) is None


def test_structure_refusals():
    net, rg = load()
    assert bw.structure(net, rg) == ""
    for kw, want in (({"source": "nosuch"}, "not a ranged source"),
                     ({"a": (101, 100)}, "0 < a <= 1"), ({"b": (99, 100)}, "b must be"),
                     ({"out": "vdd"}, "not an unknown node")):
        rg2 = dataclasses.replace(rg, bw=dataclasses.replace(rg.bw, **kw))
        assert want in bw.structure(net, rg2), kw
    mx = dataclasses.replace(rg, model_exts={("n", "x"): "iref"},
                             bw=dataclasses.replace(rg.bw, source="iref"))
    assert "model parameter" in bw.structure(net, mx)
