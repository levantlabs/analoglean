"""Output-forced solve, gain form 3 (docs/net-checker-spec.md §12): loader and structure
rejections, the swapped problem against the float model (at the
unity-gain operating point), sampled points inside every visited leaf, mutation controls,
tampers, certificate format, an end-to-end cover; DC and forms 1–2 unchanged.
"""
import dataclasses

import numpy as np
import pytest

from net import cert, check, forced, forced_num, netlist, numeric, numgain, ranges, search, \
    gain_search
from net.fixed import D
from net.ranges import GainSpec, RangesError, SolveSpec

from net_certs import SPECS


def load(name):
    rg = ranges.load(SPECS / f"{name}.toml")
    return netlist.load(SPECS / f"{name}.sp", models=rg.models), rg


@pytest.fixture(scope="module")
def ota():
    return load("ota5_open")


@pytest.fixture(scope="module")
def fc():
    return load("fc_open")


def small_box(net, rg, fct):
    box = []
    for lo, hi in check.root_box(net, rg):
        c, r = (lo + hi) // 2, (hi - lo) // 2
        rr = max(1, int(r * fct))
        box.append((c - rr, c + rr))
    return box


def make_leaf(net, rg, fct):
    ctx = search.Ctx(net, rg, check.DEFAULT_RULE)
    leaf, info = search.try_box(ctx, small_box(net, rg, fct), None)
    assert leaf is not None, info["status"]
    leaf.gain, _ = gain_search.make_gain(ctx, leaf)
    assert leaf.gain is not None
    return leaf


@pytest.fixture(scope="module")
def ota_leaf(ota):
    net, rg = ota
    return make_leaf(net, rg, 1 / 8)


def clone(leaf, **kw):
    d = dict(box=list(leaf.box), c0=list(leaf.c0), S=[list(r) for r in leaf.S],
             C=[list(r) for r in leaf.C], w=list(leaf.w), regions=dict(leaf.regions),
             gain=leaf.gain)
    d.update(kw)
    return check.Leaf(**d)


# ------------------------------------------------------------------ loader, structure

SOLVE = '''
[solve]
free = "vinp"
ref = "vinn"
force = { node = "OUT", value = [0.74, 1.43] }
offset_max = 0.01
'''


def base_text(solve=SOLVE):
    t = (SPECS / "ota5_open.toml").read_text()
    t = t[:t.index("[solve]")]
    return t + solve + '\n[spec.gain]\nfrom = "vinp"\nto = "OUT"\nmin = 68\n'


def test_loader_reads_solve():
    rg = ranges.parse(base_text())
    assert rg.solve == SolveSpec(free="vinp", ref="vinn", node="OUT", lo=(37, 50), hi=(143, 100),
                                 offset_max=(1, 100))
    assert ranges.parse(base_text("")).solve is None


@pytest.mark.parametrize("edit, key", [
    (("offset_max = 0.01", "offset_max = -0.01"), "solve.offset_max"),
    (("[0.74, 1.43]", "[1.43, 0.74]"), "solve.force.value"),
    (('free = "vinp"\n', ""), "solve"),
    (("offset_max = 0.01", "offset_max = 0.01\nextra = 1"), "solve"),
    (('force = { node = "OUT", value = [0.74, 1.43] }', 'force = { node = "OUT" }'),
     "solve.force"),
    (('free = "vinp"', "free = 3"), "solve.free"),
])
def test_loader_rejections(edit, key):
    with pytest.raises(RangesError) as e:
        ranges.parse(base_text(SOLVE.replace(*edit)))
    assert e.value.key == key


def test_structure_accepts_both_circuits(ota, fc):
    for net, rg in (ota, fc):
        assert forced.structure(net, rg) == ""


def with_solve(rg, **kw):
    return dataclasses.replace(rg, solve=dataclasses.replace(rg.solve, **kw))


@pytest.mark.parametrize("change, msg", [
    (dict(free="vdd2"), "free = vdd2 is not a ranged source"),
    (dict(ref="nope"), "ref = nope is not a ranged source"),
    (dict(ref="vinp"), "free and ref must be different"),
    (dict(lo=(2, 1)), "lo > hi"),
    (dict(node="vinn"), "force.node = vinn is not an unknown node"),
    (dict(node="vdd"), "is not an unknown node"),
])
def test_structure_rejections(ota, change, msg):
    net, rg = ota
    assert msg in forced.structure(net, with_solve(rg, **change))


def test_structure_rejects_gain_mismatch_and_fanout(ota):
    net, rg = ota
    for g in (None, GainSpec(kind="transfer", min=(1, 1), src="vinn", out="OUT"),
              GainSpec(kind="transfer", min=(1, 1), src="vinp", out="A"),
              GainSpec(kind="loop", min=(1, 1), dev="M2")):
        why = forced.structure(net, dataclasses.replace(rg, gain=g))
        assert why.startswith("solve:") and "gain" in why
    # the free source's node also drives a second element
    els = list(net.elements)
    m3 = next(i for i, e in enumerate(els) if e.name == "M3")
    els[m3] = dataclasses.replace(els[m3], terminals=("A", "vinp", "vdd", "vdd"))
    net2 = dataclasses.replace(net, elements=els)
    # front-end rules (spec §12.2 F1-F2), not checker verdicts (the Lean checker has neither)
    assert forced.structure(net2, rg) == ""
    assert "exactly one other element (found 2)" in forced.front_end(net2, rg)
    assert "same kind" in forced.front_end(net, with_solve(rg, ref="iref"))
    assert forced.structure(net, with_solve(rg, ref="iref")) == ""
    assert forced.front_end(net, rg) == ""


def test_structure_checks_the_original_ranges(ota):
    """rangesOk on the ORIGINAL ranges: the free source's own (overwritten) range must be
    non-empty."""
    net, rg = ota
    src = dict(rg.sources)
    src["vinp"] = ((1, 1), (9, 10))
    assert "range of vinp is empty" in forced.structure(net, dataclasses.replace(rg, sources=src))


@pytest.mark.deprecated_pyref
def test_structure_is_checked_per_leaf(ota, ota_leaf):
    net, rg = ota
    res = check.check_leaf(net, with_solve(rg, ref="vinp"), ota_leaf)
    assert res.failed == "structure" and "different" in res.reason


def test_root_box_carries_the_swing(ota):
    net, rg = ota
    root = check.root_box(net, rg)
    j = rg.param_names.index("vinp")
    assert root[j] == (740 * 10**9, 1430 * 10**9)
    plain = check.root_box(net, dataclasses.replace(rg, solve=None))
    assert [b for i, b in enumerate(root) if i != j] == [b for i, b in enumerate(plain) if i != j]
    assert plain[j] == (800 * 10**9, 1000 * 10**9)


# ------------------------------------------------------------------ the float model

def test_forced_solve_reproduces_the_unity_operating_point():
    """Design-phase gain study, A(4): force Vo = OUT_u with the inverting input at OUT_u; the solved
    u equals vcm_u and every node equals the unity-gain solution."""
    for c in ("ota5", "fc"):
        un, urg = load(f"{c}_unity")
        on, org = load(f"{c}_open")
        mu = numeric.Model(un, urg)
        fm = forced_num.ForcedModel(on, org)
        for p in numeric.sample_points(urg, 3, seed=2)[:3]:
            x = numeric.solve(un, urg, p, model=mu)
            out = x[mu.idx["OUT"]]
            q = np.array([p[mu.pidx[k]] if k in mu.pidx else 0.0 for k in org.param_names])
            q[fm.pidx["vinn"]] = out
            q[fm.jk] = out                         # Vo = OUT_u
            y = fm.solve(q)
            assert y is not None
            assert abs(y[fm.io] - p[mu.pidx["vcm"]]) < 1e-9
            xf, _ = fm.split(y, q)
            for nd in on.nodes:
                assert abs(xf[fm.idx[nd]] - x[mu.idx[nd]]) < 1e-9, (c, nd)


def test_forced_sample_reproduces_the_probe(ota):
    """Design-phase gain study, A(1): ota5 over PVT x the shrunk swing: min A about 97.12,
    |vid| <= 5.36 mV."""
    net, rg = ota
    s = forced_num.sample(net, rg, 4200, 7)      # all 4096 corners plus random points
    fm = s["model"]
    ok = ~np.isnan(s["Y"][:, 0])
    assert ok.all()
    A = [numgain.transfer_gain(fm.base, x, q, "vinp", "OUT") for x, q in zip(s["X"], s["Q"])]
    off = s["Y"][:, fm.io] - s["P"][:, fm.jref]
    assert 97.0 < min(A) < 97.6 and max(A) < 180.5
    assert np.max(np.abs(off)) < 5.4e-3
    # the output is held: x_o equals Vo exactly
    assert np.array_equal(s["X"][:, fm.io], s["P"][:, fm.jk])


# ------------------------------------------------------------------ the leaf check

@pytest.mark.deprecated_pyref
def test_leaf_passes_and_contains_sampled_points(ota, ota_leaf):
    net, rg = ota
    res = check.check_leaf(net, rg, ota_leaf)
    assert res.ok, res.reason
    fm = forced_num.ForcedModel(net, rg)
    rng = np.random.default_rng(3)
    lo = np.array([a for a, _ in ota_leaf.box]) / D
    hi = np.array([b for _, b in ota_leaf.box]) / D
    yg = None
    for _ in range(40):
        p = lo + rng.random(len(lo)) * (hi - lo)
        y = fm.solve(p, yguess=yg)
        yg = y
        x, q = fm.split(y, p)
        a = numgain.transfer_gain(fm.base, x, q, "vinp", "OUT")
        assert a >= res.gain_bound / D
        off = y[fm.io] - p[fm.jref]
        assert res.offset[0] / D <= off <= res.offset[1] / D
        for i, nd in enumerate(net.nodes):
            L, H = res.windows[nd]
            assert L / D <= x[i] <= H / D
        L, H = res.windows["vinp"]
        assert L / D <= y[fm.io] <= H / D
    # node o's window is the box interval of Vo, exactly
    assert res.windows["OUT"] == ota_leaf.box[rg.param_names.index("vinp")]
    assert set(res.isolation) == {"A", "P", "vinp", "VBN"}


@pytest.mark.deprecated_pyref
def test_leaf_gain_matches_float_gain(fc):
    """On a small box the leaf's gain bound is within a few % of the float gain at its centre."""
    net, rg = fc
    leaf = make_leaf(net, rg, 1 / 32)
    res = check.check_leaf(net, rg, leaf)
    assert res.ok, res.reason
    fm = forced_num.ForcedModel(net, rg)
    p = np.array([check.centre(a, b)[0] for a, b in leaf.box]) / D
    y = fm.solve(p)
    x, q = fm.split(y, p)
    a = numgain.transfer_gain(fm.base, x, q, "vinp", "OUT")
    assert 0.9 * a <= res.gain_bound / D <= a


@pytest.mark.deprecated_pyref
def test_mutation_controls(ota, ota_leaf, monkeypatch):
    """Each of the three exchanges of §12.4–12.7 is load-bearing: undoing one makes the leaf
    fail (the test would pass vacuously if the check ignored them)."""
    net, rg = ota
    assert check.check_leaf(net, rg, ota_leaf).ok
    # (a) inputs not exchanged
    with monkeypatch.context() as m:
        m.setattr(forced, "inputs", lambda ar, net_, rg_, *a: check.make_inputs(ar, net_, rg_,
                                                                                  *a))
        assert not check.check_leaf(net, rg, ota_leaf).ok
    # (b) J not swapped for the DC stages
    with monkeypatch.context() as m:
        m.setattr(forced, "swapped_J", lambda ar, net_, rg_, J, dev: J)
        r = check.check_leaf(net, rg, ota_leaf)
        assert not r.ok and r.failed in ("contraction", "self-map")
    # (c) the gain system on J_s instead of the original J
    from net import gain as gain_mod
    real = gain_mod.gain_system

    def on_js(ar, net_, rg_, X, P, TH, regions, J, dev):
        return real(ar, net_, rg_, X, P, TH, regions, forced.swapped_J(ar, net_, rg_, J, dev),
                    dev)
    with monkeypatch.context() as m:
        m.setattr(gain_mod, "gain_system", on_js)
        r = check.check_leaf(net, rg, ota_leaf)
        assert not r.ok and r.failed.startswith("gain")


@pytest.mark.deprecated_pyref
def test_tampers(ota, ota_leaf):
    net, rg = ota
    o = net.nodes.index("OUT")
    good = check.check_leaf(net, rg, ota_leaf)
    c0 = list(ota_leaf.c0); c0[o] += 10**10                       # u's centre off by 10 mV
    assert not check.check_leaf(net, rg, clone(ota_leaf, c0=c0)).ok
    w = list(ota_leaf.w); w[o] = 1                                # u's tube far too thin
    assert check.check_leaf(net, rg, clone(ota_leaf, w=w)).failed in ("contraction", "self-map")
    # offset bound just below what the leaf proves
    y = max(abs(good.offset[0]), abs(good.offset[1]))
    r = check.check_leaf(net, with_solve(rg, offset_max=(y - 1, D)), ota_leaf)
    assert r.failed == "offset" and "vinp - vinn" in r.reason
    assert check.check_leaf(net, with_solve(rg, offset_max=(y, D)), ota_leaf).ok
    # gain data claiming more than it encloses
    gd = ota_leaf.gain
    x = list(gd.x); x[o] += gd.w[o] * 3
    r = check.check_leaf(net, rg, clone(ota_leaf, gain=dataclasses.replace(gd, x=x)))
    assert r.failed == "gain-enclosure"


@pytest.mark.deprecated_pyref
def test_claim(ota, ota_leaf):
    net, rg = ota
    res = check.check_leaf(net, rg, ota_leaf)
    wins = {nd: ((res.windows[nd][0], D), (res.windows[nd][1], D)) for nd in net.nodes}
    iso = {nd: (v, D) for nd, v in res.isolation.items()}
    claim = check.Claim(windows=wins, isolation=iso)
    assert check.check_leaf(net, rg, ota_leaf, claim=claim).ok
    bad = dict(iso); bad["vinp"] = (iso["vinp"][0] + 1, D)
    r = check.check_leaf(net, rg, ota_leaf, claim=check.Claim(wins, bad))
    assert r.failed == "claim" and r.detail == {"node": "vinp", "claim": "isolation"}
    narrow = dict(wins); narrow["OUT"] = ((wins["OUT"][0][0] + 1, D), wins["OUT"][1])
    r = check.check_leaf(net, rg, ota_leaf, claim=check.Claim(narrow, iso))
    assert r.failed == "claim" and r.detail == {"node": "OUT", "claim": "window"}
    # a DC-shaped claim (radius for OUT, none for vinp) is a structure failure
    dc_iso = {nd: (1, D) for nd in net.nodes}
    r = check.check_leaf(net, rg, ota_leaf, claim=check.Claim(wins, dc_iso))
    assert r.failed == "structure"


# ------------------------------------------------------------------ cover and certificate

@pytest.mark.deprecated_pyref
def test_cover_end_to_end_and_format(ota, tmp_path):
    net, rg = ota
    tree, st, info = search.build(net, rg, jobs=1, time_cap=300, log=lambda s: None,
                                  ckpt_dir=str(tmp_path / "cert.json.parts"))
    assert st.open_boxes == 0
    path = tmp_path / "cert.json"
    search.write_cert(str(path), net, rg, tree)
    doc = cert.load_file(path)
    assert doc["format"] == cert.FORCED_FORMAT
    tree2, sett, base = cert.read(str(path), net, rg)
    cr = cert.check_cover(net, rg, tree2, sett, base=base)
    assert cr.ok and cr.leaves == st.leaves
    assert cr.gain_bound >= 68 * D
    assert -D // 100 <= cr.offset[0] <= cr.offset[1] <= D // 100
    doc_c = cert.claim_from_cover(net, rg, cr)
    assert set(doc_c["windows"]) == set(net.nodes)
    assert set(doc_c["isolation"]) == {"A", "P", "vinp", "VBN"}
    cert.write_claim(tmp_path / "c.json", doc_c)
    claim = cert.read_claim(tmp_path / "c.json", net, rg)
    assert cert.check_cover(net, rg, tree2, sett, base=base, claim=claim).ok
    # formats are not interchangeable
    for other in (dataclasses.replace(rg, solve=None),
                  dataclasses.replace(rg, solve=None, gain=None)):
        with pytest.raises(cert.CertError, match="format must be"):
            cert.parse_header(doc, net, other)


def test_dc_and_gain_paths_unchanged(ota):
    """Without [solve] the hooks are the identity: leaf_inputs is make_inputs, dc_jacobian is J,
    unknown and claim names are the nodes, the formats are the old ones."""
    net, rg = load("ota5_unity")
    assert rg.solve is None
    assert check.unknown_names(net, rg) == net.nodes
    assert check.claim_names(net, rg) == (net.nodes, net.nodes)
    assert cert.format_for(rg) == cert.FORMAT
    assert cert.format_for(ranges.load(SPECS / "ota5_unity_gain.toml")) == cert.GAIN_FORMAT
    sentinel = object()
    assert check.dc_jacobian(None, net, rg, sentinel, None) is sentinel


def test_structure_order_is_the_lean_checkers(ota):
    """rangesOk, lo <= hi, 0 <= offset_max, free != ref, then the rest (spec §12.2): with several
    faults the first in that order is reported."""
    net, rg = ota
    src = dict(rg.sources)
    src["vinp"] = ((1, 1), (9, 10))
    all_bad = dataclasses.replace(with_solve(rg, lo=(2, 1), offset_max=(-1, 1), ref="vinp",
                                             node="vdd"), sources=src)
    assert "range of vinp is empty" in forced.structure(net, all_bad)
    s2 = with_solve(rg, lo=(2, 1), offset_max=(-1, 1), ref="vinp", node="vdd")
    assert "lo > hi" in forced.structure(net, s2)
    s3 = with_solve(rg, offset_max=(-1, 1), ref="vinp", node="vdd")
    assert "offset_max" in forced.structure(net, s3)
    s4 = with_solve(rg, ref="vinp", node="vdd")
    assert "different" in forced.structure(net, s4)
    s5 = with_solve(rg, ref="nope", node="vdd")
    assert "ref = nope" in forced.structure(net, s5)
    assert "force.node" in forced.structure(net, with_solve(rg, node="vdd"))


@pytest.mark.deprecated_pyref
def test_nc3_text_round_trip(ota, tmp_path):
    """NC3 (spec §12.10): written, decoded and checked by the reference; NC2/NC1 magics
    refused; the verdict follows a tamper."""
    from net import vectors
    net, rg = ota
    tree, st, info = search.build(net, rg, jobs=1, time_cap=300, log=lambda s: None,
                                  ckpt_dir=str(tmp_path / "cert.json.parts"))
    path = tmp_path / "cert.json"
    search.write_cert(str(path), net, rg, tree)
    tree2, _, base = cert.read(str(path), net, rg)
    text = vectors.to_lean_forced_text(tree2, net, rg, base)
    assert text.startswith(f"NC3 {len(net.nodes)} {len(rg.param_names)} {len(net.mos)} ")
    assert vectors.parse_forced_text(text) is not None
    assert vectors.parse_gain_text(text) is None
    assert vectors.parse_forced_text("NC2" + text[3:]) is None
    assert vectors.py_forced_verdict(net, rg, text, None) == (True, "")
    # identical payload to the NC2 encoding of the same tree
    assert vectors.to_lean_gain_text(tree2, net, rg, base)[3:] == text[3:]
    toks = text.split()
    i = toks.index("L") + 1          # first leaf's c0_o (u's centre): +10 mV
    o = net.nodes.index("OUT")
    toks[i + o] = str(int(toks[i + o]) + 10**10)
    ok, why = vectors.py_forced_verdict(net, rg, " ".join(toks), None)
    assert not ok
