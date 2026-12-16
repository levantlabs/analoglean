"""Python reference of the UGF check (docs/net-checker-spec.md §13): ranges form, the
capacitance matrix, the fixed-point Gauss–Jordan, slice-list rules, a whole cover with the
slice producer, rejected variants, the NC4 text, and the enclosure against the float model."""
import dataclasses
import math
import pathlib
from fractions import Fraction

import numpy as np
import pytest

from net import cert, check, freq, freq_search, netlist, numeric, numfreq, numgain, ranges, search
from net.fixed import D
from net.ranges import RangesError

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
UGF = (SPECS / "ota5_unity_ugf.toml").read_text()


def parse(text):
    return ranges.parse(text)


@pytest.fixture(scope="module")
def ota(tmp_path_factory):
    """(net, rg, tree, slices) of ota5_unity_cl with ota5_unity_ugf.toml: gain cover by the
    reference search, slices by the producer."""
    rg = ranges.load(SPECS / "ota5_unity_ugf.toml")
    net = netlist.load(SPECS / "ota5_unity_cl.sp", models=rg.models)
    d = tmp_path_factory.mktemp("ugf")
    path = str(d / "cert.json")
    tree, st, _ = search.build(net, rg, jobs=1, log=lambda s: None, ckpt_dir=path + ".parts")
    assert st.open_boxes == 0
    search.write_cert(path, net, rg, tree, check.Settings())
    tree, _, base = cert.read(path, net, rg)
    tree, slices, stats = freq_search.produce(net, rg, tree, base, log=lambda s: None)
    assert stats["failed"] == 0
    return net, rg, tree, slices


# ---------------------------------------------------------------- ranges form

def test_ranges_overlap_caps_and_ugf_spec():
    rg = parse(UGF)
    assert rg.process["n"]["cgso"] == (1, 4 * 10**15) and rg.process["p"]["cgdo"] == (1, 4 * 10**15)
    assert rg.ugf == ranges.UgfSpec(dev="M2", f=(18 * 10**6, 1))
    plain = ranges.load(SPECS / "ota5_unity.toml")
    assert plain.process["n"]["cgso"] == (0, 1) and plain.ugf is None


@pytest.mark.parametrize("edit,key", [
    (lambda t: t.replace("cgso = 0.25e-15           #", "cgso = -0.25e-15           #"),
     "process.n.cgso"),
    (lambda t: t.replace('break = "M2.g"\nmin_hz', 'break = "M1.g"\nmin_hz'), "spec.ugf"),
    (lambda t: t.replace("min_hz = 18e6", "min_hz = 0"), "spec.ugf.min_hz"),
    (lambda t: t.replace("min_hz = 18e6", "max_hz = 18e6"), "spec.ugf"),
    # a misspelt [spec.gain] is now refused by name (ranges.SPEC_KEYS), before [spec.ugf]
    # notices that its gain spec is missing
    (lambda t: t.replace('[spec.gain]', '[spec.gainx]'), "spec.gainx"),
])
def test_ranges_rejections(edit, key):
    t = edit(UGF)
    assert t != UGF
    with pytest.raises(RangesError) as e:
        parse(t)
    assert e.value.key == key


# ---------------------------------------------------------------- inputs and arithmetic

def test_cap_matrix_stamps_cards_and_overlaps():
    rg = ranges.load(SPECS / "ota5_unity_ugf.toml")
    net = netlist.load(SPECS / "ota5_unity_cl.sp", models=rg.models)
    C = freq.cap_matrix(net, rg)
    i = {nd: k for k, nd in enumerate(net.nodes)}
    ov = Fraction(1, 4 * 10**15) * 10**6               # µF per µm
    # OUT: CL 1 pF; M2 (gate OUT, drain OUT, source P, W 8): cgs OUT-P, cgd OUT-OUT (no stamp);
    # M4 (drain OUT, gate A, W 12): cgd A-OUT
    assert C[i["OUT"]][i["OUT"]] == Fraction(1, 10**6) + ov * 8 + ov * 12
    assert C[i["OUT"]][i["A"]] == -ov * 12 == C[i["A"]][i["OUT"]]
    assert all(C[a][b] == C[b][a] for a in range(len(C)) for b in range(len(C)))


def test_gauss_jordan():
    A = [[2 * D, D // 3], [-D, 5 * D]]
    K = freq.gauss_jordan(A)
    prod = [[sum(K[i][k] * A[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    for i in range(2):
        for j in range(2):
            assert abs(prod[i][j] - (D * D if i == j else 0)) <= 10 * D
    assert freq.gauss_jordan([[D, 2 * D], [D, 2 * D]]) is None
    # deterministic: the first largest pivot is taken
    assert freq.gauss_jordan([[D, 0], [-D, D]]) == freq.gauss_jordan([[D, 0], [-D, D]])


@pytest.mark.parametrize("slices,ok", [
    ([10, 20, 10**9], True),                  # 2·3.1416·18e6 = 113,097,600: ω_m ≥ it
    ([10, 20, 113097599], False),
    ([10, 20, 113097600], True),
    ([], False), ([0, 5, 113097600], False), ([20, 10, 113097600], False),
    ([10, 10, 113097600], False), (["10", 113097600], False),
])
def test_slices_ok(slices, ok):
    f = (18 * 10**6, 1)
    assert (freq.slices_ok(slices, f) == "") == ok


# ---------------------------------------------------------------- whole cover

@pytest.mark.deprecated_pyref
def test_cover_passes_and_variants_fail(ota):
    net, rg, tree, slices = ota
    ok, nl, ns, fails = freq.check_ugf_cover(net, rg, tree, slices)
    assert ok and nl == len(slices) and ns == sum(len(s) for s in slices.values()), fails[:2]
    path = sorted(slices)[0]
    leaf = next(dataclasses.replace(l, box=b) for p, b, l in
                cert.iter_leaves(rg, tree, check.root_box(net, rg), "") if p == path)
    s = slices[path]
    # a spec above the sampled UGF: the slice list now ends too low, then a slice fails |T| >= 1
    hi = dataclasses.replace(rg, ugf=ranges.UgfSpec(dev="M2", f=(60 * 10**6, 1)))
    assert freq.check_ugf_leaf(net, hi, leaf, s).failed == "freq-slices"
    longer = s + [freq_search.w_end((60 * 10**6, 1))]
    assert freq.check_ugf_leaf(net, hi, leaf, longer).failed == "freq-ugf"
    # slice lists: missing, not rising, merged into one slice
    assert freq.check_ugf_leaf(net, rg, leaf, None).failed == "freq-slices"
    assert freq.check_ugf_leaf(net, rg, leaf, [s[1], s[0]] + s[2:]).failed == "freq-slices"
    assert freq.check_ugf_leaf(net, rg, leaf, [s[-1]]).failed in (
        "freq-ugf", "freq-enclosure", "freq-contraction", "freq-w")
    # the gain spec is still checked first
    lowg = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, min=(10**6, 1)))
    assert freq.check_ugf_leaf(net, lowg, leaf, s).failed == "gain-min"


def test_enclosure_contains_the_float_loop_gain(ota):
    """At random points of a leaf and random ω of its slices, the float T(jω) (numeric model,
    the definition of AnalogLean/Net/Freq.lean) lies in the slice's integer box."""
    net, rg, tree, slices = ota
    model = numeric.Model(net, rg)
    Cf = np.array([[float(c) for c in row] for row in freq.cap_matrix(net, rg)])
    j = [e.name for e in net.mos].index("M2")
    e = net.mos[j]
    rng = np.random.default_rng(3)
    items = list(cert.iter_leaves(rg, tree, check.root_box(net, rg), ""))
    checked = 0
    for path, box, lf in items[:: max(1, len(items) // 8)]:
        leaf = dataclasses.replace(lf, box=box)
        M, r, sigma, o, Lt = freq.leaf_system(net, rg, leaf)
        ends = [0] + slices[path]
        lo = np.array([b[0] for b in box]) / D
        hi = np.array([b[1] for b in box]) / D
        for k in rng.choice(len(ends) - 1, size=4, replace=False):
            wa, wb = ends[k], ends[k + 1]
            sr = freq.slice_check(M, r, sigma, o, freq.cap_matrix(net, rg), len(net.nodes), Lt,
                                  wa, wb)
            assert sr.ok
            n = len(net.nodes)
            for _ in range(3):
                p = lo + rng.random(len(lo)) * (hi - lo)
                x = numeric.solve(net, rg, p, model=model)
                gm = numgain.gm_of(model, x, p, j)
                b = np.zeros(n)
                for nd, sg in ((e.terminals[0], 1.0), (e.terminals[2], -1.0)):
                    if nd in model.idx:
                        b[model.idx[nd]] += sg * gm
                ig = model.idx[e.terminals[1]]
                J = model.J(x, p)
                J[:, ig] -= b
                w = wa + rng.random() * (wb - wa)
                T = complex(np.linalg.solve(J + 1j * w * Cf, b.astype(complex))[ig])
                tr = (sigma * sr.x[o] - sr.u[o]) / D, (sigma * sr.x[o] + sr.u[o]) / D
                ti = ((sigma * sr.x[n + o] - sr.u[n + o]) / D,
                      (sigma * sr.x[n + o] + sr.u[n + o]) / D)
                assert min(tr) - 1e-9 <= T.real <= max(tr) + 1e-9
                assert min(ti) - 1e-9 <= T.imag <= max(ti) + 1e-9
                checked += 1
    assert checked >= 50


def test_nc4_text_round_trip(ota):
    net, rg, tree, slices = ota
    from net import vectors
    text = freq.to_lean_ugf_text(tree, slices, net, rg)
    assert text.startswith("NC4 ")
    t, s = freq.parse_ugf_text(text)
    assert s == slices
    assert t == vectors.gain_plain(tree, net, rg)
    assert freq.parse_ugf_text(text.replace("NC4", "NC2", 1)) is None
    assert freq.parse_ugf_text(text + " 7") is None
    # numbers follow the NC2 rule (spec §8.1): no leading zeros, no sign
    toks = text.split()
    w = toks.index("W")
    for j, bad in ((1, "0" + toks[1]), (w + 1, "0" + toks[w + 1]), (w + 1, "+" + toks[w + 1]),
                   (w + 2, "-" + toks[w + 2]), (w + 2, "0" + toks[w + 2])):
        v = list(toks)
        v[j] = bad
        assert freq.parse_ugf_text(" ".join(v)) is None, (j, bad)


def test_stages_hook(ota):
    net, rg, tree, slices = ota
    path, box, lf = next(iter(cert.iter_leaves(rg, tree, check.root_box(net, rg), "")))
    st = freq.ugf_stages(net, rg, dataclasses.replace(lf, box=box), 0, slices[path][0])
    assert st["verdict"] == "" and len(st["x"]) == 2 * len(net.nodes) and st["t2lo"] >= D * D
    assert set(st) == {"K", "x", "B2", "R3", "u", "t2lo", "rounds", "verdict"}


# ---------------------------------------------------------------- review fixes

def test_structure_checks_overlap_fields_without_devices():
    rg = ranges.load(SPECS / "ota5_unity_ugf.toml")
    net = netlist.load(SPECS / "ota5_unity_cl.sp", models=rg.models)
    nmos_only = dataclasses.replace(net, elements=[e for e in net.elements
                                                   if not (e.kind == "M" and e.pol == "p")])
    assert freq.structure(nmos_only, rg) == ""
    neg = dataclasses.replace(rg, process=dict(rg.process, p=dict(rg.process["p"],
                                                                  cgdo=(-1, 4 * 10**15))))
    assert "p.cgdo" in freq.structure(nmos_only, neg)


def test_nc4_whitespace_is_the_nc2_set(ota):
    net, rg, tree, slices = ota
    text = freq.to_lean_ugf_text(tree, slices, net, rg)
    for ws in ("\t", "\n", "\r", "  \r\n"):
        assert freq.parse_ugf_text(text.replace(" ", ws, 5)) is not None
    for bad in ("\f", "\v", " "):
        assert freq.parse_ugf_text(text.replace(" ", bad, 1)) is None


def test_front_end_refuses_ugf_without_capacitance():
    rg = ranges.load(SPECS / "ota5_unity_ugf.toml")
    no_ov = dataclasses.replace(rg, process={p: dict(v, cgso=(0, 1), cgdo=(0, 1))
                                             for p, v in rg.process.items()})
    plain = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)       # no C card
    with pytest.raises(netlist.NetlistError) as e:
        netlist.validate_ranges(plain, no_ov)
    assert "no capacitance in the netlist" in str(e.value)
    netlist.validate_ranges(plain, rg)                                     # overlaps suffice
    netlist.validate_ranges(netlist.load(SPECS / "ota5_unity_cl.sp", models=rg.models), no_ov)


# ---------------------------------------------------------------- S2: intrinsic gate caps (§13.10)

COX = (21, 2500 * 10**12)          # 8.4e-15 F/µm²


def _with_cox(rg, cox=COX):
    return dataclasses.replace(rg, process={p: dict(v, cox=cox) for p, v in rg.process.items()})


def test_ranges_cox_key():
    rg = parse(UGF.replace("cgdo = 0.25e-15\n", "cgdo = 0.25e-15\ncox = 8.4e-15\n", 1))
    assert rg.process["n"]["cox"] == COX and rg.process["p"]["cox"] == (0, 1)
    with pytest.raises(RangesError) as e:
        parse(UGF.replace("cgdo = 0.25e-15\n", "cgdo = 0.25e-15\ncox = -1e-15\n", 1))
    assert e.value.key == "process.n.cox"


def test_s2_cap_pair_per_region():
    rg = _with_cox(ranges.load(SPECS / "ota5_unity_ugf.toml"))
    net = netlist.load(SPECS / "ota5_unity_cl.sp", models=rg.models)
    i = {nd: k for k, nd in enumerate(net.nodes)}
    X = Fraction(*COX) * 8 * 1 * 10**6                       # M1: W 8, L 1, in µF
    base = {e.name: "sat" for e in net.mos}
    C1, R1 = freq.cap_pair(net, rg, None)                     # no regions: S1
    assert C1 == freq.cap_matrix(net, rg)
    assert not any(c for row in R1 for c in row)
    Cs, Rs = freq.cap_pair(net, rg, base)
    # M1 (gate vcm, a rail; source P): saturation adds 2/3·X on P's diagonal only
    assert Cs[i["P"]][i["P"]] - C1[i["P"]][i["P"]] >= Fraction(2, 3) * X
    assert not any(c for row in Rs for c in row)
    tri = dict(base, M1="triode")
    Ct, Rt = freq.cap_pair(net, rg, tri)
    # triode: (g, s) centre 7/12 X ± 1/12 X, (g, d) 1/4 X ± 1/4 X (g = vcm, a rail)
    assert Ct[i["P"]][i["P"]] - Cs[i["P"]][i["P"]] == Fraction(7, 12) * X - Fraction(2, 3) * X
    assert Rt[i["P"]][i["P"]] == Fraction(1, 12) * X and Rt[i["A"]][i["A"]] == Fraction(1, 4) * X
    cut = dict(base, M1="cutoff")
    Cu, Ru = freq.cap_pair(net, rg, cut)
    assert Ru[i["P"]][i["P"]] == Fraction(1, 3) * X       # (g, b): both on rails, no stamp
    assert Ru[i["A"]][i["A"]] == 0
    # cox = 0: every region gives S1
    rg0 = _with_cox(rg, (0, 1))
    assert freq.cap_pair(net, rg0, cut) == (C1, R1)


def test_s2_slice_remainder_and_cox_structure(ota):
    net, rg, tree, slices = ota
    rgx = _with_cox(rg)
    path, box, lf = next(iter(cert.iter_leaves(rg, tree, check.root_box(net, rg), "")))
    leaf = dataclasses.replace(lf, box=box)
    M, r, sigma, o, Lt = freq.leaf_system(net, rgx, leaf)
    n = len(net.nodes)
    Cc, _ = freq.leaf_caps(net, rgx, leaf)
    Cr = [[Fraction(0)] * n for _ in range(n)]
    Cr[0][0] = Fraction(1, 3 * 10**9)
    A0, _, _ = freq.slice_system(M, r, Cc, n, Lt, 100, 300)
    A1, _, _ = freq.slice_system(M, r, Cc, n, Lt, 100, 300, Cr)
    assert A1[(n, 0)].r - A0[(n, 0)].r == -(-300 * D // (3 * 10**9))     # ceil(wb·Cr·D)
    assert A1[(0, n)].r == A1[(n, 0)].r
    neg = _with_cox(rg, (-1, 10**15))
    assert "cox" in freq.structure(net, neg)


def test_s2_enclosure_over_the_admissible_box(ota):
    """Capacitances as if a device were in triode / cutoff (so C is an interval; the DC forms
    keep the leaf's own tags): at random points of the leaf, random ω of each slice and random C
    in the box |C − Cc| <= Cr, the float T(jω) lies in the slice's integer box."""
    net, rg, tree, slices = ota
    rgx = _with_cox(rg)
    model = numeric.Model(net, rgx)
    e = net.element("M2")
    rng = np.random.default_rng(5)
    path, box, lf = next(iter(cert.iter_leaves(rg, tree, check.root_box(net, rg), "")))
    n = len(net.nodes)
    checked = 0
    for dev, tag in (("M4", "triode"), ("M3", "cutoff")):
        leaf = dataclasses.replace(lf, box=box)          # DC forms: the leaf's own tags
        Cc, Cr = freq.cap_pair(net, rgx, dict(lf.regions, **{dev: tag}))
        assert any(c for row in Cr for c in row)
        M, r, sigma, o, Lt = freq.leaf_system(net, rgx, leaf)
        Ccf = np.array([[float(c) for c in row] for row in Cc])
        Crf = np.array([[float(c) for c in row] for row in Cr])
        lo = np.array([b[0] for b in box]) / D
        hi = np.array([b[1] for b in box]) / D
        for wa, wb in ((0, 11309), (11309, 31986), (127944, 255888)):
            sr = freq.slice_check(M, r, sigma, o, Cc, n, Lt, wa, wb, Cr)
            if not sr.ok:
                continue
            for _ in range(6):
                p = lo + rng.random(len(lo)) * (hi - lo)
                x = numeric.solve(net, rgx, p, model=model)
                Jp, b, ig = numfreq.loop_system(model, x, p, "M2")
                D_ = rng.uniform(-1, 1, (n, n)) * Crf
                w = wa + rng.random() * (wb - wa)
                T = complex(numfreq.loop_gain_at(Jp, b, ig, Ccf + D_, [w])[0])
                tr = sorted(((sigma * sr.x[o] - sr.u[o]) / D, (sigma * sr.x[o] + sr.u[o]) / D))
                ti = sorted(((sigma * sr.x[n + o] - sr.u[n + o]) / D,
                             (sigma * sr.x[n + o] + sr.u[n + o]) / D))
                assert tr[0] - 1e-9 <= T.real <= tr[1] + 1e-9
                assert ti[0] - 1e-9 <= T.imag <= ti[1] + 1e-9
                checked += 1
    assert checked >= 12


def test_s2_float_meyer_matches_the_intervals():
    for vov, vds in ((0.3, 0.5), (0.3, 0.3), (0.3, 0.1), (0.3, 0.0), (-0.1, 0.2), (-1e7, 0.2)):
        cgs, cgd, cgb = numfreq.meyer(vov, vds, 1.0)
        if vov > 0 and vds >= vov:
            assert (cgs, cgd, cgb) == (2 / 3, 0.0, 0.0)
        elif vov > 0:
            assert 0.5 - 1e-12 <= cgs <= 2 / 3 + 1e-12 and -1e-12 <= cgd <= 0.5 + 1e-12
            assert cgb == 0
        else:
            assert 0 <= cgs <= 2 / 3 and cgd == 0 and 0 <= cgb <= 1


def test_s2_float_meyer_swaps_roles_for_reversed_devices():
    """Normalised vds < 0 (NMOS and PMOS): source and drain trade roles as in chanCur, so the
    gate-to-labelled-drain capacitance is the Meyer Cgs of the swapped device (vsb from the
    labelled drain) and the gate-to-labelled-source one its Cgd."""
    from types import SimpleNamespace as NS
    eta, vt0 = 0.2, 0.4
    devs = [NS(name="MN", pol="n", wl=(4, 1), l=(1, 1)), NS(name="MP", pol="p", wl=(6, 1), l=(2, 1))]
    # normalised biases (vgs, vds, vsb, vov) with vds < 0; vov from the labelled source
    bias = {}
    for d, (vgs, vds, vsb) in zip(devs, ((1.0, -0.5, 0.2), (0.9, -0.3, 0.1))):
        bias[d.name] = (vgs, vds, vsb, vgs - (vt0 + eta * vsb))
    from net import devmodels
    model = NS(eval=lambda x, p, jac=False: (None, None, None, bias), dm=devmodels.level1t,
               vt0=lambda dv, p: vt0, mp=lambda dv, p: (), T0=300.0, jT=1,  # T = T0
               devs=[{"name": "MN", "jeta": 0, "kappa": 0.001},
                     {"name": "MP", "jeta": 0, "kappa": 0.001}])
    net = NS(mos=devs)
    rg = NS(process={"n": {"cox": (1, 10**15)}, "p": {"cox": (2, 10**15)}})
    got = numfreq.device_meyer(net, rg, model, None, [eta, 300.0])
    for d, cox in zip(devs, (1e-15, 2e-15)):
        vgs, vds, vsb, _ = bias[d.name]
        X = cox * (d.wl[0] * d.l[0] ** 2)
        # the swapped device: gate to the labelled drain, vsb from the labelled drain
        vov2 = (vgs - vds) - (vt0 + eta * (vsb + vds))
        cgs2, cgd2, cgb2 = numfreq.meyer(vov2, -vds, X)
        assert got[d.name] == pytest.approx((cgd2, cgs2, cgb2), rel=1e-12, abs=0)
        # roles really traded: the labelled (g, d) entry carries the swapped device's Cgs
        assert got[d.name][1] > got[d.name][0]
        # and the forward evaluation would differ
        assert got[d.name] != pytest.approx(numfreq.meyer(bias[d.name][3], vds, X), rel=1e-6, abs=0)


# ---------------------------------------------------------------- S3 prototype (§13.11)

def test_s3_mu_slice_encloses_the_float_loop_gain(ota):
    """μ slices: at random points of a leaf and random μ in the slice, the float T(j/μ) lies in
    the integer box of the μ system [[C, μM], [−μM, C]]·x = [0; −μ·r]."""
    net, rg, tree, slices = ota
    model = numeric.Model(net, rg)
    rng = np.random.default_rng(11)
    path, box, lf = next(iter(cert.iter_leaves(rg, tree, check.root_box(net, rg), "")))
    leaf = dataclasses.replace(lf, box=box)
    M, r, sigma, o, Lt = freq.leaf_system(net, rg, leaf)
    Cc, Cr = freq.leaf_caps(net, rg, leaf)
    Ccf = np.array([[float(c) for c in row] for row in Cc])
    n = len(net.nodes)
    lo = np.array([b[0] for b in box]) / D
    hi = np.array([b[1] for b in box]) / D
    checked = 0
    for ma, mb in ((0, 100), (100, 400), (400, 2000), (2000, 8000)):    # 1e-15 s units
        sr = freq.pm_slice_check(M, r, sigma, o, Cc, n, Lt, ma, mb, "mu", (1, 1), Cr)
        assert sr.u is not None, sr.failed
        for _ in range(5):
            p = lo + rng.random(len(lo)) * (hi - lo)
            x = numeric.solve(net, rg, p, model=model)
            Jp, b, ig = numfreq.loop_system(model, x, p, "M2")
            mu = (ma + rng.random() * (mb - ma)) * 1e-15
            if mu == 0:
                continue
            T = complex(numfreq.loop_gain_at(Jp, b, ig, Ccf, [1 / mu])[0])
            tr = sorted(((sigma * sr.x[o] - sr.u[o]) / D, (sigma * sr.x[o] + sr.u[o]) / D))
            ti = sorted(((sigma * sr.x[n + o] - sr.u[n + o]) / D,
                         (sigma * sr.x[n + o] + sr.u[n + o]) / D))
            assert tr[0] - 1e-9 <= T.real <= tr[1] + 1e-9
            assert ti[0] - 1e-9 <= T.imag <= ti[1] + 1e-9
            checked += 1
    assert checked >= 15


def test_s3_pm_verdict_and_lists():
    Dd = D
    # |T|² < 1 box: passes whatever t
    assert freq.pm_verdict(1, 0, 1, [Dd // 2, Dd // 2], [1, 1], (100, 1))
    # T ≈ −1 + 0j (no margin): fails for t = 1
    assert not freq.pm_verdict(1, 0, 1, [-Dd, 0], [10, 10], (1, 1))
    # T = −1 + 2j: |arg(−T)| = atan2(2, 1) ≈ 63.4° > 45° (t = 1): passes; t = 3 (71.6°): fails
    x = [-Dd, 2 * Dd]
    assert freq.pm_verdict(1, 0, 1, x, [10, 10], (1, 1))
    assert not freq.pm_verdict(1, 0, 1, x, [10, 10], (3, 1))
    assert freq.pm_slices_ok([10, 20], [10**14]) == ""
    assert "mu_k" in freq.pm_slices_ok([10, 20], [10**13])
    assert "rising" in freq.pm_slices_ok([20, 10], [10**14])


@pytest.mark.deprecated_pyref
def test_s3_pm_producer_cover_rechecks(ota):
    """produce_pm (integer-confirmed slices, splitting where needed) on the OTA at t = 1.54:
    every leaf of the returned tree passes the DC/gain check and every ω and μ slice."""
    net, rg, tree, _ = ota
    t = (77, 50)
    new, sl, st, fails = freq_search.produce_pm(net, rg, tree, t, 63 * 10**9, jobs=1,
                                                log=lambda s: None)
    assert not fails and st["failed"] == 0
    n = len(net.nodes)
    leaves = list(cert.iter_leaves(rg, new, check.root_box(net, rg), ""))
    assert len(leaves) == st["leaves"] and set(sl) == {p for p, _, _ in leaves}
    for path, box, lf in leaves[:8]:
        leaf = dataclasses.replace(lf, box=box)
        assert check.check_leaf(net, rg, leaf).ok
        ws, ms = sl[path]
        assert freq.pm_slices_ok(ws, ms) == ""
        M, r, sigma, o, Lt = freq.leaf_system(net, rg, leaf)
        Cc, Cr = freq.leaf_caps(net, rg, leaf)
        for kind, s in (("omega", ws), ("mu", ms)):
            e = [0] + s
            for a, b in zip(e, e[1:]):
                assert freq.pm_slice_check(M, r, sigma, o, Cc, n, Lt, a, b, kind, t, Cr).ok


def test_s3_split_param_picks_the_only_wide_coordinate(ota):
    """The sensitivity choice bisects a coordinate that has width; with one wide coordinate
    it is that one; a non-slice failure falls back to the widest relative coordinate."""
    net, rg, tree, _ = ota
    root = check.root_box(net, rg)
    model = numeric.Model(net, rg)
    j = rg.param_names.index("T")
    mid = [((a + b) // 2, (a + b) // 2 + 1) for a, b in root]
    box = list(mid); box[j] = root[j]
    assert freq_search._pm_split_param(net, rg, model, box, root, ("omega", 10**8, 2 * 10**8,
                                                                    "pm-verdict")) == j
    assert freq_search._pm_split_param(net, rg, model, box, root, ("structure", 0, 0, "x")) == j
    k = freq_search._pm_split_param(net, rg, model, root, root, ("mu", 100, 200, "pm-verdict"))
    assert 0 <= k < len(root)


# ---------------------------------------------------------------- S3 front end

PM = UGF + '\n[spec.pm]\nbreak = "M2.g"\nmin_deg = 57\n'


def test_s3_ranges_pm_and_t_rounding():
    rg = parse(PM)
    assert rg.pm.dev == "M2" and rg.pm.min_deg == (57, 1)
    tn, td = rg.pm.t
    assert Fraction(tn, td) == Fraction(15399, 10000)        # tan 57° = 1.539864…
    assert math.degrees(math.atan(tn / td)) >= 57
    assert ranges.pm_t(Fraction(30)) == Fraction(5774, 10000)
    assert ranges.pm_t(Fraction(3795, 100)) == Fraction(7799, 10000)
    assert ranges.pm_t(Fraction(45)) == Fraction(10001, 10000)   # the 1e-30 bump (spec §13.11)


@pytest.mark.parametrize("edit,key", [
    (lambda s: s.replace("min_deg = 57", "min_deg = 0"), "spec.pm.min_deg"),
    (lambda s: s.replace("min_deg = 57", "min_deg = 90"), "spec.pm.min_deg"),
    (lambda s: s.replace("min_deg = 57", "min_deg = 57\nt = 2"), "spec.pm"),
    (lambda s: s.replace('[spec.pm]\nbreak = "M2.g"', '[spec.pm]\nbreak = "M1.g"'), "spec.pm"),
    (lambda s: s.replace('[spec.pm]\nbreak = "M2.g"', '[spec.pm]\nbreak = "M2"'), "spec.pm.break"),
])
def test_s3_ranges_pm_rejections(edit, key):
    with pytest.raises(RangesError) as e:
        parse(edit(PM))
    assert e.value.key == key


def test_s3_ranges_pm_needs_gain_min_at_least_one():
    import re
    txt = re.sub(r"(\[spec\.gain\][^\[]*?min = )[0-9.]+", r"\g<1>0.5", PM)
    assert txt != PM
    with pytest.raises(RangesError, match="min >= 1"):
        parse(txt)


@pytest.mark.deprecated_pyref
def test_s3_combined_cover_nc5_and_rejections(ota):
    """UGF + PM on the OTA: produce_pm (UGF prefix ending at the band end), check_pm_cover
    accepts; NC5 round trip; a raised t, a dropped band endpoint and a dropped μ list fail."""
    net, rg0, tree, _ = ota
    rg = dataclasses.replace(rg0, pm=parse(PM).pm)
    assert freq.pm_structure(net, rg) == ""
    new, sl, st, fails = freq_search.produce_pm(net, rg, tree, rg.pm.t, 63 * 10**9, jobs=1,
                                                log=lambda s: None)
    assert not fails
    wend = freq_search.w_end(rg.ugf.f)
    assert all(wend in ws for ws, _ in sl.values())
    ok, nl, ns, fl = freq.check_pm_cover(net, rg, new, sl)
    assert ok, fl[:1]
    text = freq.to_lean_pm_text(new, sl, net, rg)
    t2, sl2 = freq.parse_pm_text(text)
    assert sl2 == sl
    assert freq.parse_pm_text(text.replace(" U ", " W ", 1)) is None
    assert freq.parse_pm_text("NC4" + text[3:]) is None
    path, box, lf = next(iter(cert.iter_leaves(rg, new, check.root_box(net, rg), "")))
    leaf = dataclasses.replace(lf, box=box)
    ws, mus = sl[path]
    assert freq.check_pm_leaf(net, rg, leaf, ws, mus).ok
    hard = dataclasses.replace(rg, pm=dataclasses.replace(rg.pm, t=(100, 1)))   # 89.4°
    assert freq.check_pm_leaf(net, hard, leaf, ws, mus).failed == "pm-verdict"
    k = ws.index(wend)
    r1 = freq.check_pm_leaf(net, rg, leaf, ws[:k] + ws[k + 1:], mus)
    assert not r1.ok                       # the slice across the band end needs the UGF test
    assert freq.check_pm_leaf(net, rg, leaf, ws, []).failed == "pm-slices"
    assert freq.check_pm_leaf(net, rg, leaf, ws, mus[:-1]).failed == "pm-slices"


def test_s3_tube_split_rule_is_default_and_sens_selectable(ota):
    """The PM producer's default split rule is "tube" (dominant node-tube symbol, then the DC
    tube's shrink); the earlier "sens" rule stays selectable; both give a passing OTA cover."""
    net, rg, tree, _ = ota
    assert freq_search.PM_SPLIT == "tube"
    old = freq_search.PM_SPLIT
    try:
        freq_search.PM_SPLIT = "sens"
        _, _, st, fails = freq_search.produce_pm(net, rg, tree, (77, 50), 63 * 10**9, jobs=1,
                                                 log=lambda s: None)
        assert not fails
    finally:
        freq_search.PM_SPLIT = old


def test_s3_rotated_box_encloses_the_rotated_float_loop_gain(ota):
    """§13.11 rotated verdict: the box of T' = (a − jb)·T from the rotated right-hand side
    contains (a − jb)·T(jω) of the float model at random points of the leaf (ω and μ slices)."""
    net, rg, tree, _ = ota
    model = numeric.Model(net, rg)
    rng = np.random.default_rng(5)
    path, box, lf = next(iter(cert.iter_leaves(rg, tree, check.root_box(net, rg), "")))
    leaf = dataclasses.replace(lf, box=box)
    M, r, sigma, o, Lt = freq.leaf_system(net, rg, leaf)
    Cc, Cr = freq.leaf_caps(net, rg, leaf)
    Ccf = np.array([[float(c) for c in row] for row in Cc])
    n = len(net.nodes)
    lo = np.array([b[0] for b in box]) / D
    hi = np.array([b[1] for b in box]) / D
    checked = 0
    for kind, (wa, wb) in (("omega", (10**8, 2 * 10**8)), ("omega", (2 * 10**8, 3 * 10**8)),
                           ("mu", (400, 2000))):
        sysf = freq.slice_system if kind == "omega" else freq.mu_slice_system
        A, bb, Nt = sysf(M, r, Cc, n, Lt, wa, wb, Cr)
        res = freq.enclose(A, bb, Nt, 2 * n)
        assert res.u is not None, res.failed
        bx = freq.rot_box(A, bb, Nt, n, sigma, o, res)
        assert bx is not None
        a, b, lr, hr, li, hi_ = bx
        assert max(abs(a), abs(b)) == freq.ROT_R
        for _ in range(6):
            p = lo + rng.random(len(lo)) * (hi - lo)
            x = numeric.solve(net, rg, p, model=model)
            Jp, bv, ig = numfreq.loop_system(model, x, p, "M2")
            s = wa + rng.random() * (wb - wa)
            w = s if kind == "omega" else 1e15 / s
            T = complex(numfreq.loop_gain_at(Jp, bv, ig, Ccf, [w])[0])
            Tp = complex(a, -b) * T
            assert lr / D - 1e-6 * abs(a) <= Tp.real <= hr / D + 1e-6 * abs(a)
            assert li / D - 1e-6 * abs(a) <= Tp.imag <= hi_ / D + 1e-6 * abs(a)
            checked += 1
    assert checked == 18
