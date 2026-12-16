"""Gain stage (docs/net-checker-spec.md §9): the integer system M, r against an independent float
reference, hand formulas and ngspice; sampled gains inside each leaf's checked bound; tamper,
singular and structure cases; DC-only certificates unchanged.

The float reference is re-derived here from numeric.Model (J and the device partials of
numeric.mos_partials, written separately from check.circuit_forms), with the definition of
`gen/net/numgain.py` (`loop_gain`, `transfer_gain`): loop gain
T = (J'⁻¹·b)_g with J' = J − b·e_gᵀ, b = +gm at the drain, −gm at the source of the break
device; transfer gain x_o with J·x = −∂F/∂u.
"""
import dataclasses
import inspect
import re
import subprocess
import tempfile
import textwrap
import os

import numpy as np
import pytest

from net import affine, cert, check, gain, gain_search, netlist, numeric, ranges, search, \
    spicecheck
from net.affine import AF
from net.fixed import D
from net.ranges import GainSpec

from net_certs import SPECS, load_circuit

RTOL = 1e-9
ATOL = 1e-6


# ------------------------------------------------------------------ helpers

def with_gain(rg, **kw):
    mn = kw.pop("min", (0, 1))
    return dataclasses.replace(rg, gain=GainSpec(min=mn, **kw))


def loop(dev, mn=(0, 1)):
    return dict(kind="loop", dev=dev, min=mn)


def transfer(src, out, mn=(-10**9, 1)):
    return dict(kind="transfer", src=src, out=out, min=mn)


def ref_system(model, net, rg, x, p, th=None):
    """(M, r, σ, o) of the float reference (numpy, natural units)."""
    J = model.J(x, p, th)
    g = rg.gain
    idx = model.idx
    if g.kind == "loop":
        j = [e.name for e in net.mos].index(g.dev)
        e = net.mos[j]
        dv = model.devs[j]
        thv = model.theta(p) if th is None else th
        vgs, vds, vsb = model.bias(dv, x, p)
        _, gm, _, _, _ = numeric.mos_partials(p[dv["jmu"]] * dv["wl"], p[dv["jvt"]], p[dv["jeta"]],
                                              dv["lam"], dv["kappa"], model.T0, thv, p[model.jT],
                                              vgs, vds, vsb)
        b = np.zeros(model.n)
        for nd, sg in ((e.terminals[0], 1.0), (e.terminals[2], -1.0)):
            if nd in idx:
                b[idx[nd]] += sg * gm
        ig = idx[e.terminals[1]]
        Jp = J.copy()
        Jp[:, ig] -= b
        return Jp, -b, -1, ig
    j = model.pidx[g.src]
    h = 1e-5 * max(1.0, abs(p[j]))
    pp, pm = p.copy(), p.copy()
    pp[j] += h
    pm[j] -= h
    dF = (model.F(x, pp, th) - model.F(x, pm, th)) / (2 * h)
    return J, -dF, 1, idx[g.out]


def ref_gain(model, net, rg, x, p, th=None):
    M, r, sg, o = ref_system(model, net, rg, x, p, th)
    return sg * float(np.linalg.solve(M, r)[o])


def point_system(net, rg, p_fx, x_fx, regions, fn=None):
    """gain_system (or a mutant) on the integer tube pass at one point (zero-width box)."""
    fn = fn or gain.gain_system
    box = [(v, v) for v in p_fx]
    m, N, pr, th = check.leaf_symbols(net, rg, box)
    n, nmos = len(net.nodes), len(net.mos)
    S = [[0] * (m + 1) for _ in range(n)]
    ar = check.IntAr(N, "tight", 3 * nmos)
    P, TH, X = check.make_inputs(ar, net, rg, box, x_fx, S, None, pr, th)
    _, J, dev = check.circuit_forms(ar, net, rg, X, P, TH, regions, "J")
    return fn(ar, net, rg, X, P, TH, regions, J, dev)


def val(f):
    rad = sum(abs(v) for v in f.a) + f.r
    return f.c / D, rad / D


def compare_system(net, rg, npts, seed, fn=None, x_mode="random"):
    """Max relative mismatch of the integer M, r against the reference at random points; also
    the number of points where the break device (form 1) was not in cutoff."""
    model = numeric.Model(net, rg)
    rng = np.random.default_rng(seed)
    root = check.root_box(net, rg)
    n = len(net.nodes)
    worst, live = 0.0, 0
    pn, xn = numeric.nominal_solution(model)
    for _ in range(npts):
        p_fx = [lo + int(rng.random() * (hi - lo)) for lo, hi in root]
        p = np.array(p_fx, float) / D
        if x_mode == "solution":
            x = numeric.solve(net, rg, p, model=model)
        else:
            vmax = max(model.supply(p), 1.0)
            x = rng.uniform(-0.1, vmax + 0.1, n)
        x_fx = [int(round(v * D)) for v in x]
        x = np.array(x_fx, float) / D
        _, _, regions, _ = model.eval(x, p)
        M, r, sg, o = point_system(net, rg, p_fx, x_fx, regions, fn)
        Mr, rr, sgr, orr = ref_system(model, net, rg, x, p)
        assert (sg, o) == (sgr, orr)
        if rg.gain.kind == "loop" and regions[rg.gain.dev] != "cutoff":
            live += 1
        for i in range(n):
            c, rad = val(r[i])
            assert rad <= 1e-6 * max(1.0, abs(c)), ("r radius", i, rad)
            worst = max(worst, (abs(c - rr[i]) - ATOL) / max(1.0, abs(rr[i])))
            for k in range(n):
                if (i, k) in M:
                    c, rad = val(M[(i, k)])
                    assert rad <= 1e-6 * max(1.0, abs(c)), ("M radius", i, k, rad)
                else:
                    c = 0.0
                worst = max(worst, (abs(c - Mr[i, k]) - ATOL) / max(1.0, abs(Mr[i, k])))
    return worst, live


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

CS_R = """* common source, resistor load
M1  D  G  0  0  nfet_01v8 W=10 L=1
R1  vdd D 20k
vdd vdd 0 1.8
vg  G   0 0.7
.end
"""
CS_R_SOURCES = "[sources.vdd]\nvalue = [1.75, 1.85]\n[sources.vg]\nvalue = [0.65, 0.75]"

DIODE_I = """* diode-connected NMOS fed by a current source, resistor to the rail
M1  A  A  0  0  nfet_01v8 W=10 L=1
R1  vdd A 200k
iref vdd A 20u
vdd vdd 0 1.8
.end
"""
DIODE_I_SOURCES = "[sources.vdd]\nvalue = [1.75, 1.85]\n[sources.iref]\nvalue = [19, 21]"


def hand(tmp_path, sp, sources, gain_toml="", lam="0.08", name="h"):
    (tmp_path / f"{name}.sp").write_text(sp)
    (tmp_path / f"{name}.toml").write_text(HAND_TOML.format(lam=lam, sources=sources,
                                                            gain=gain_toml))
    rg = ranges.load(tmp_path / f"{name}.toml")
    net = netlist.load(tmp_path / f"{name}.sp", models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


# ------------------------------------------------------------------ the system, pointwise

CASES = [("ota5_unity", loop("M2")), ("fc_unity", loop("M2")),
         ("ota5_unity", loop("M4")), ("ota5_unity", loop("M3")),
         ("ota5_unity", transfer("vcm", "OUT")), ("ota5_unity", transfer("vdd", "OUT")),
         ("ota5_unity", transfer("iref", "OUT")), ("fc_unity", transfer("vdd", "OUT")),
         ("fc_unity", transfer("vcm", "OUT"))]


@pytest.mark.parametrize("circuit,spec", CASES, ids=[f"{c}-{s.get('dev') or s['src']}"
                                                      for c, s in CASES])
def test_gain_system_equals_reference_pointwise(circuit, spec):
    net, rg = load_circuit(circuit)
    rg = with_gain(rg, **spec)
    worst, live = compare_system(net, rg, npts=80, seed=5)
    assert worst <= RTOL, worst
    if spec["kind"] == "loop":
        assert live >= 20, live          # the removed column is non-zero at enough points
    worst, _ = compare_system(net, rg, npts=6, seed=6, x_mode="solution")
    assert worst <= RTOL, worst


def test_gain_system_hand_circuit_pointwise(tmp_path):
    net, rg = hand(tmp_path, CS_R, CS_R_SOURCES)
    for spec in (transfer("vdd", "D"), transfer("vg", "D")):
        worst, _ = compare_system(net, with_gain(rg, **spec), npts=60, seed=2)
        assert worst <= RTOL, (spec, worst)
    net, rg = hand(tmp_path, DIODE_I, DIODE_I_SOURCES, name="d")
    for spec in (loop("M1"), transfer("iref", "A"), transfer("vdd", "A")):
        worst, _ = compare_system(net, with_gain(rg, **spec), npts=60, seed=4)
        assert worst <= RTOL, (spec, worst)


# Mutations of the gain system (gain_system, node_column, broken_netlist) the pointwise
# comparison must catch.
MUTATIONS = {
    "removed_column_sign": ("r = [ar.neg(c) for c in bcol]", "r = list(bcol)"),
    "removes_gds_too": ("terminals=(d_, BRK, s_, b_)", "terminals=(BRK, BRK, s_, b_)"),
    "wrong_node": ("ig = idx[g_]", "ig = idx[e.terminals[2]]"),
    "no_bulk_term": ("(b_, ar.neg(gsb))", "(b_, ar.zero(True))"),
    "bulk_term_sign": ("(b_, ar.neg(gsb))", "(b_, gsb)"),
    "resistor_sign": ("col[idx[b]] = ar.add(col[idx[b]], ar.neg(gf))",
                      "col[idx[b]] = ar.add(col[idx[b]], gf)"),
    "isrc_sign": ("ar.add_const(ar.zero(True), D))", "ar.add_const(ar.zero(True), -D))"),
}
MUTATION_CASES = {
    "removed_column_sign": [("ota5_unity", loop("M2")), ("fc_unity", loop("M2"))],
    "removes_gds_too": [("ota5_unity", loop("M2")), ("fc_unity", loop("M2"))],
    "wrong_node": [("ota5_unity", loop("M2")), ("fc_unity", loop("M2"))],
    "no_bulk_term": [("ota5_unity", transfer("vdd", "OUT")), ("fc_unity", transfer("vdd", "OUT"))],
    "bulk_term_sign": [("ota5_unity", transfer("vdd", "OUT"))],
    "resistor_sign": [("cs_r", transfer("vdd", "D"))],
    "isrc_sign": [("ota5_unity", transfer("iref", "OUT"))],
}


def mutated(name):
    old, new = MUTATIONS[name]
    ns = dict(vars(gain))
    hits = 0
    for f in (gain.broken_netlist, gain.node_column, gain.gain_system):
        src = textwrap.dedent(inspect.getsource(f))
        hits += src.count(old)
        exec(src.replace(old, new), ns)       # all three re-bound in ns, one of them mutated
    assert hits == 1, name
    return ns["gain_system"]


@pytest.mark.parametrize("name,circuit,spec",
                         [(nm, c, s) for nm, cases in sorted(MUTATION_CASES.items())
                          for c, s in cases])
def test_pointwise_test_detects_mutated_system(tmp_path, name, circuit, spec):
    if circuit == "cs_r":
        net, rg = hand(tmp_path, CS_R, CS_R_SOURCES)
    else:
        net, rg = load_circuit(circuit)
    rg = with_gain(rg, **spec)
    fn = mutated(name)                           # raises if the pattern no longer matches
    if name == "wrong_node":
        with pytest.raises(AssertionError):      # (σ, o) differs from the reference's
            compare_system(net, rg, npts=40, seed=3, fn=fn)
        return
    worst, _ = compare_system(net, rg, npts=40, seed=3, fn=fn)
    assert worst > 1e-3, (name, worst)


# ------------------------------------------------------------------ gain values: hand formulas

def hand_point(model, rg, seed):
    rng = np.random.default_rng(seed)
    lo = np.array([ranges.to_float(rg.param_range(n)[0]) for n in rg.param_names])
    hi = np.array([ranges.to_float(rg.param_range(n)[1]) for n in rg.param_names])
    p = lo + rng.random(len(lo)) * (hi - lo)
    p_fx = [int(round(v * D)) for v in p]
    p = np.array(p_fx, float) / D
    x = numeric.gmin_solve(model, p)
    x_fx = [int(round(v * D)) for v in x]
    return p_fx, x_fx, p, np.array(x_fx, float) / D


def int_gain_at(net, rg, p_fx, x_fx, regions):
    """The gain from the integer system's centre values (solved in floats)."""
    M, r, sg, o = point_system(net, rg, p_fx, x_fx, regions)
    n = len(net.nodes)
    Mc = np.zeros((n, n))
    for (i, k), f in M.items():
        Mc[i, k] = f.c / D
    rc = np.array([f.c for f in r], float) / D
    return sg * float(np.linalg.solve(Mc, rc)[o])


def device_partials(model, x, p, name):
    dv = next(d for d in model.devs if d["name"] == name)
    vgs, vds, vsb = model.bias(dv, x, p)
    _, gm, gds, gsb, reg = numeric.mos_partials(p[dv["jmu"]] * dv["wl"], p[dv["jvt"]],
                                                p[dv["jeta"]], dv["lam"], dv["kappa"], model.T0,
                                                model.theta(p), p[model.jT], vgs, vds, vsb)
    return gm, gds, reg


def test_gain_values_match_hand_formulas(tmp_path):
    G = 1e6 / 20e3          # µS
    net, rg = hand(tmp_path, CS_R, CS_R_SOURCES)
    model = numeric.Model(net, rg)
    for seed in range(4):
        p_fx, x_fx, p, x = hand_point(model, rg, seed)
        _, _, regions, _ = model.eval(x, p)
        gm, gds, reg = device_partials(model, x, p, "M1")
        assert reg != "cutoff"
        a = int_gain_at(net, with_gain(rg, **transfer("vg", "D")), p_fx, x_fx, regions)
        assert abs(a / (-gm / (gds + G)) - 1) < 1e-9
        a = int_gain_at(net, with_gain(rg, **transfer("vdd", "D")), p_fx, x_fx, regions)
        assert abs(a / (G / (gds + G)) - 1) < 1e-9
    G = 1e6 / 200e3
    net, rg = hand(tmp_path, DIODE_I, DIODE_I_SOURCES, name="d")
    model = numeric.Model(net, rg)
    for seed in range(4):
        p_fx, x_fx, p, x = hand_point(model, rg, seed)
        _, _, regions, _ = model.eval(x, p)
        gm, gds, reg = device_partials(model, x, p, "M1")
        assert reg == "sat"
        T = int_gain_at(net, with_gain(rg, **loop("M1")), p_fx, x_fx, regions)
        assert abs(T / (gm / (gds + G)) - 1) < 1e-9          # return ratio of a diode
        a = int_gain_at(net, with_gain(rg, **transfer("iref", "A")), p_fx, x_fx, regions)
        assert abs(a / (1 / (gm + gds + G)) - 1) < 1e-9       # V/µA


# ------------------------------------------------------------------ gain values: ngspice

needs_ngspice = pytest.mark.skipif(spicecheck.ngspice_path() is None,
                                   reason="ngspice not installed")


def run_spice(text):
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "deck.cir")
        with open(f, "w") as fh:
            fh.write(text)
        r = subprocess.run([spicecheck.ngspice_path(), "-b", f], capture_output=True, text=True,
                           timeout=60, cwd=d)
    out = r.stdout + r.stderr
    assert r.returncode == 0 and not re.search(r"(?i)\berror\b", out), out[-1500:]
    return out


def spice_num(out, name):
    m = re.search(r"^\s*" + re.escape(name) + r"\s*=\s*(\S+)", out, re.M | re.I)
    assert m, out[-1500:]
    return float(m.group(1).rstrip(","))


def spice_control(deck, cmds):
    old = "op\nset numdgt=15\nprint all\n"
    assert old in deck
    return deck.replace(old, "set numdgt=15\n" + cmds + "\n")


def spice_loop_gain(sp_text, rg, p, dev):
    """ngspice: Tian's probe in `dev`'s gate wire (spicecheck.probe_text, probe_control: two .ac
    runs at 1 Hz, voltage then current injection, Tian et al. 2001 eq. 30); the real part of T."""
    text, g = spicecheck.probe_text(sp_text, dev)
    d = spice_control(spicecheck.deck(text, rg, p), spicecheck.probe_control(g, "ac lin 1 1 1"))
    (f, T), = spicecheck.probe_rows(run_spice(d))
    return T.real


def spice_tf(sp_text, rg, p, node, src):
    d = spice_control(spicecheck.deck(sp_text, rg, p), f"tf v({node}) {src}\nprint all")
    return spice_num(run_spice(d), "transfer_function")


@needs_ngspice
@pytest.mark.parametrize("circuit", ["ota5_unity", "fc_unity"])
def test_gain_values_match_ngspice(circuit):
    net, rg = load_circuit(circuit)
    model = numeric.Model(net, rg)
    sp_text = (SPECS / f"{circuit}.sp").read_text()
    pts = spicecheck.points(rg)[::11][:3]
    for label, p in pts:
        p_fx = [int(round(v * D)) for v in p]
        p = np.array(p_fx, float) / D
        x = numeric.solve(net, rg, p, model=model)
        x_fx = [int(round(v * D)) for v in x]
        x = np.array(x_fx, float) / D
        _, _, regions, _ = model.eval(x, p)
        T = int_gain_at(net, with_gain(rg, **loop("M2")), p_fx, x_fx, regions)
        Ts = spice_loop_gain(sp_text, rg, p, "M2")
        assert abs(Ts / T - 1) < 1e-6, (label, T, Ts)       # measured 1e-9 / 4e-8 (PHI)
        a = int_gain_at(net, with_gain(rg, **transfer("vcm", "OUT")), p_fx, x_fx, regions)
        tf = spice_tf(sp_text, rg, p, "OUT", "vcm")
        assert abs(tf - a) < 1e-8, (label, a, tf)


# ------------------------------------------------------------------ leaf level

def _build(tmp, name, t_slice=None, rg_name=None):
    net, rg = load_circuit(name, t_slice)
    rg2 = ranges.load(SPECS / f"{rg_name or name + '_gain'}.toml")
    rg = dataclasses.replace(rg2, t_lo=rg.t_lo, t_hi=rg.t_hi)
    path = tmp / f"{name}.json"
    tree, st, info = search.build(net, rg, jobs=1, log=lambda s: None,
                                  ckpt_dir=str(path) + ".parts")
    assert st.open_boxes == 0
    search.write_cert(path, net, rg, tree, check.Settings())
    return dict(net=net, rg=rg, path=path, leaves=st.leaves)


@pytest.fixture(scope="module")
def ota5_gain(tmp_path_factory):
    return _build(tmp_path_factory.mktemp("ota5g"), "ota5_unity")


@pytest.fixture(scope="module")
def fc_gain_slice(tmp_path_factory):
    return _build(tmp_path_factory.mktemp("fcg"), "fc_unity", (25, 29))


def gain_leaves(c):
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])
    out = []
    for path, box, leaf in cert.iter_leaves(c["rg"], tree, check.root_box(c["net"], c["rg"]),
                                            "", base):
        assert box is not None, leaf
        out.append(check.Leaf(box=box, c0=leaf.c0, S=leaf.S, C=leaf.C, w=leaf.w,
                              regions=leaf.regions, gain=leaf.gain))
    return out


@pytest.mark.deprecated_pyref
def test_gain_certificate_passes_and_reports_the_bound(ota5_gain):
    c = ota5_gain
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])
    res = cert.check_cover(c["net"], c["rg"], tree, st, base=base)
    assert res.ok, res.failures[:3]
    lv = gain_leaves(c)
    gbs = [check.check_leaf(c["net"], c["rg"], lf).gain_bound for lf in lv]
    assert res.gain_bound == min(gbs) and res.gain_bound * 1 >= 65 * D
    # the stage hook agrees with check_leaf
    for lf in lv[:5]:
        s = gain.gain_stages(c["net"], c["rg"], lf)
        r = check.check_leaf(c["net"], c["rg"], lf)
        assert s["verdict"] == "" and s["gb"] == r.gain_bound
        n = len(c["net"].nodes)
        assert all(s["bwg3"][i] * 10 <= 9 * lf.gain.w[i] * D * D for i in range(n))
        assert all(s["bwg3"][i] + s["Rg3"][i] <= lf.gain.w[i] * D * D for i in range(n))


def sample_gain_vs_bound(c, nleaves, npts, seed):
    """Every leaf's integer gain bound is <= the float gain at sampled points of its box."""
    net, rg = c["net"], c["rg"]
    model = numeric.Model(net, rg)
    rng = np.random.default_rng(seed)
    lv = gain_leaves(c)
    res = [(check.check_leaf(net, rg, lf).gain_bound, k) for k, lf in enumerate(lv)]
    res.sort()
    pick = [k for _, k in res[:nleaves // 2]]
    rest = [k for _, k in res[nleaves // 2:]]
    pick += list(rng.choice(rest, min(len(rest), nleaves - len(pick)), replace=False))
    worst_ratio, n_checked = np.inf, 0
    for k in pick:
        lf = lv[k]
        gb = check.check_leaf(net, rg, lf).gain_bound
        assert gb is not None
        lo = np.array([a for a, _ in lf.box], float) / D
        hi = np.array([b for _, b in lf.box], float) / D
        p0 = np.array([check.centre(a, b)[0] for a, b in lf.box], float) / D
        Sf = np.array(lf.S, float) / D
        for _ in range(npts):
            p = lo + rng.random(len(lo)) * (hi - lo)
            xg = np.array(lf.c0, float) / D + Sf[:, :-1] @ (p - p0)
            x = numeric.newton(model, xg, p)
            assert x is not None
            T = ref_gain(model, net, rg, x, p)
            assert gb / D <= T * (1 + 1e-9), (k, gb / D, T)
            worst_ratio = min(worst_ratio, T / (gb / D))
            n_checked += 1
    return n_checked, worst_ratio


@pytest.mark.deprecated_pyref
def test_integer_bound_below_sampled_gain_ota5(ota5_gain):
    n, ratio = sample_gain_vs_bound(ota5_gain, 20, 50, 7)
    assert n == 1000 and ratio >= 1.0


@pytest.mark.deprecated_pyref
def test_integer_bound_below_sampled_gain_fc(fc_gain_slice):
    n, ratio = sample_gain_vs_bound(fc_gain_slice, min(20, fc_gain_slice["leaves"]), 50, 8)
    assert n >= 300 and ratio >= 1.0


def bump(v, pos, delta):
    """v with the decimal digit at position `pos` (0 = most significant) changed by delta."""
    s = str(abs(v))
    d = (int(s[pos]) + delta) % 10
    s = s[:pos] + str(d) + s[pos + 1:]
    return (-1 if v < 0 else 1) * int(s)


def min_leaf(c):
    lv = gain_leaves(c)
    return min(lv, key=lambda lf: check.check_leaf(c["net"], c["rg"], lf).gain_bound)


@pytest.mark.deprecated_pyref
def test_tampered_gain_data_fails(ota5_gain):
    c = ota5_gain
    net, rg = c["net"], c["rg"]
    lf = min_leaf(c)
    assert check.check_leaf(net, rg, lf).ok
    o = net.nodes.index("OUT")
    gd = lf.gain

    def tampered(**kw):
        g2 = gain.GainData(C=[list(r) for r in gd.C], x=list(gd.x), w=list(gd.w))
        for k, f in kw.items():
            f(g2)
        return check.check_leaf(net, rg, dataclasses.replace(lf, gain=g2))

    r = tampered(x=lambda g: g.x.__setitem__(o, bump(g.x[o], 0, 1)))
    assert not r.ok and r.failed.startswith("gain"), r.failed
    r = tampered(x=lambda g: g.x.__setitem__(o, bump(g.x[o], 2, 1)))
    assert not r.ok and r.failed.startswith("gain"), r.failed
    r = tampered(w=lambda g: g.w.__setitem__(o, bump(g.w[o], 0, -1) if str(g.w[o])[0] != "1"
                                             else g.w[o] // 2))
    assert not r.ok and r.failed == "gain-enclosure", r.failed
    big = max(range(len(gd.C[o])), key=lambda k: abs(gd.C[o][k]))
    r = tampered(C=lambda g: g.C[o].__setitem__(big, bump(g.C[o][big], 0, 1)))
    assert not r.ok and r.failed in ("gain-contraction", "gain-enclosure"), r.failed
    r = tampered(C=lambda g: [row.__setitem__(k, 0) for row in g.C for k in range(len(row))])
    assert not r.ok and r.failed == "gain-contraction", r.failed


@pytest.mark.deprecated_pyref
def test_stage_hook_on_failing_leaves(ota5_gain):
    c = ota5_gain
    net, rg = c["net"], c["rg"]
    lf = min_leaf(c)
    o = net.nodes.index("OUT")
    gd = lf.gain
    for g2, stage in ((gain.GainData(C=gd.C, x=gd.x, w=[v // 2 for v in gd.w]), None),
                      (gain.GainData(C=[[0] * len(r) for r in gd.C], x=gd.x, w=gd.w),
                       "gain-contraction")):
        bad = dataclasses.replace(lf, gain=g2)
        s = gain.gain_stages(net, rg, bad)
        r = check.check_leaf(net, rg, bad)
        assert not r.ok and s["verdict"] == r.failed and r.failed.startswith("gain")
        if stage:
            assert r.failed == stage
        assert s["gb"] == -g2.x[o] - g2.w[o]
        n = len(net.nodes)
        assert len(s["Bg2"]) == n and len(s["Rg3"]) == n and len(s["bwg3"]) == n
        # the failing comparison is visible in the hook's values
        i = r.detail["node"]
        assert (s["bwg3"][i] * 10 > 9 * g2.w[i] * D * D
                or s["bwg3"][i] + s["Rg3"][i] > g2.w[i] * D * D)
    zero = gain.gain_stages(net, rg, dataclasses.replace(
        lf, gain=gain.GainData(C=[[0] * len(r) for r in gd.C], x=gd.x, w=gd.w)))
    assert zero["Bg2"] == [[D * D if i == k else 0 for k in range(len(net.nodes))]
                           for i in range(len(net.nodes))]


def broken_bounds(net, rg, leaf):
    """Bg2, Rg3 of the definition of record (M = J pass of breakAt(N, dev), spec §9.3) and of
    the equivalent construction M = J with sub/add of the lifted gm (same r)."""
    st = check.Settings()
    why, (N, pr, th) = check.leaf_structure(net, rg, leaf, st)
    assert not why
    ar, X, J, dev = check.tube_pass(net, rg, leaf, st, N, pr, th)
    M, r, sg, o = gain.leaf_system(net, rg, leaf, ar, J, dev, pr, th)
    a = gain.gain_bounds(M, r, leaf.gain, len(net.nodes), ar.Nt)
    j = [e.name for e in net.mos].index(rg.gain.dev)
    e = net.mos[j]
    d_, g_, s_, _ = e.terminals
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    gm = gain.lifted_partials(ar, net, dev, j, e.name)[0]
    M2 = dict(J)
    if d_ in idx:
        M2[(idx[d_], idx[g_])] = ar.sub(J[(idx[d_], idx[g_])], gm)
    if s_ in idx:
        M2[(idx[s_], idx[g_])] = ar.add(J[(idx[s_], idx[g_])], gm)
    b = gain.gain_bounds(M2, r, leaf.gain, len(net.nodes), ar.Nt)
    assert r[idx[d_]].c == -gm.c and r[idx[d_]].a == [-v for v in gm.a]
    return a, b


@pytest.mark.parametrize("which", ["ota5", "fc"])
def test_broken_netlist_assembly_gives_the_same_integers(which, ota5_gain, fc_gain_slice):
    c = ota5_gain if which == "ota5" else fc_gain_slice
    for lf in gain_leaves(c)[:4]:
        a, b = broken_bounds(c["net"], c["rg"], lf)
        assert a == b


@pytest.mark.deprecated_pyref
def test_min_just_above_the_proven_bound_fails(ota5_gain):
    c = ota5_gain
    net, rg = c["net"], c["rg"]
    lv = gain_leaves(c)
    gbs = [check.check_leaf(net, rg, lf).gain_bound for lf in lv]
    lo = min(gbs)
    k = gbs.index(lo)
    k2 = gbs.index(max(gbs))
    at = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, min=(lo, D)))
    above = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, min=(lo + 1, D)))
    assert check.check_leaf(net, at, lv[k]).ok
    r = check.check_leaf(net, above, lv[k])
    assert not r.ok and r.failed == "gain-min", r.failed
    assert check.check_leaf(net, above, lv[k2]).ok
    tree, st, base = cert.read(c["path"], net, rg)
    res = cert.check_cover(net, above, tree, st, base=base)
    assert not res.ok and len(res.failures) == gbs.count(lo)


def test_singular_enclosure_always_fails():
    # synthetic: M = [[0 ± 1]] contains the singular matrix 0; every Cg, xg, wg must fail
    M = {(0, 0): AF(0, [D], 0)}
    r = [AF(D, [0], 0)]
    rng = np.random.default_rng(1)
    for _ in range(200):
        C = [[int(rng.integers(-10**14, 10**14))]]
        gd = gain.GainData(C=C, x=[int(rng.integers(-10**14, 10**14))],
                           w=[int(rng.integers(1, 10**16))])
        res = gain.compare(M, r, 1, 0, gd, (-10**9, 1), 1, 1)
        assert res.failed == "gain-contraction", (C, res.failed)
    # 2x2 enclosure containing a singular matrix: [[1, 1], [1, 1 ± 0.1]]
    M = {(0, 0): AF(D, [0], 0), (0, 1): AF(D, [0], 0), (1, 0): AF(D, [0], 0),
         (1, 1): AF(D, [D // 10], 0)}
    r = [AF(D, [0], 0), AF(0, [0], 0)]
    for _ in range(200):
        C = [[int(v) for v in rng.integers(-10**14, 10**14, 2)] for _ in range(2)]
        gd = gain.GainData(C=C, x=[0, 0], w=[int(v) for v in rng.integers(1, 10**16, 2)])
        assert gain.compare(M, r, 1, 0, gd, (-10**9, 1), 2, 1).failed == "gain-contraction"
    # the nearly singular but regular [[1, 1], [1, 1.2 ± 0.1]] passes with good data
    M[(1, 1)] = AF(12 * D // 10, [D // 10], 0)
    A = np.array([[1, 1], [1, 1.2]])
    Ci = [[int(round(v * D)) for v in row] for row in np.linalg.inv(A)]
    x = np.linalg.solve(A, [1, 0])
    # B = [[0, .5], [0, .5]], R = [2.5, 2.5]: the least weights are [5, 5]
    gd = gain.GainData(C=Ci, x=[int(round(v * D)) for v in x], w=[6 * D, 6 * D])
    res = gain.compare(M, r, 1, 0, gd, (-10**9, 1), 2, 1)
    assert res.failed == "", res.reason


@pytest.mark.deprecated_pyref
def test_singular_circuit_leaf_fails(tmp_path):
    # diode-connected NMOS with λ = 0 fed by a current source: breaking its gate leaves
    # M = [[gds]] = [[0]] exactly (the resistor is absent): every gain data must fail
    sp = """* diode with a current source, lambda 0
M1  A  A  0  0  nfet_01v8 W=10 L=1
iref vdd A 20u
vdd vdd 0 1.8
.end
"""
    net, rg = hand(tmp_path, sp, DIODE_I_SOURCES, lam="0",
                   gain_toml='[spec.gain]\nbreak = "M1.g"\nmin = -1000')
    root = check.root_box(net, rg)
    box = [(lo + (hi - lo) // 2 - (hi - lo) // 64, lo + (hi - lo) // 2 + (hi - lo) // 64)
           for lo, hi in root]
    leaf, info = search.make_leaf(net, dataclasses.replace(rg, gain=None), box)
    assert leaf is not None
    rng = np.random.default_rng(2)
    for _ in range(50):
        gd = gain.GainData(C=[[int(rng.integers(-10**16, 10**16))]],
                           x=[int(rng.integers(-10**16, 10**16))],
                           w=[int(rng.integers(1, 10**18))])
        r = check.check_leaf(net, rg, dataclasses.replace(leaf, gain=gd))
        assert r.failed == "gain-contraction", r.failed
    s = gain.gain_stages(net, rg, dataclasses.replace(leaf, gain=gd))
    assert s["Bg2"] == [[D * D]]
    # the search does not produce data for it
    ctx = search.Ctx(net, rg, "tight")
    assert gain_search.make_gain(ctx, leaf)[0] is None


# ------------------------------------------------------------------ structure

def first_leaf(c):
    return gain_leaves(c)[0]


@pytest.mark.parametrize("spec,why", [
    (loop("M9"), "not an element"),
    (loop("vdd"), "not a MOS"),
    (loop("M1"), "not an unknown node"),           # M1's gate is on vcm (a source node)
    (loop("M3"), None),                            # gate A unknown: structure passes
    (transfer("vdd0", "OUT"), "not a ranged source"),
    (transfer("vcm", "vdd"), "not an unknown node"),
    (transfer("vcm", "OUT", (1, 0)), "rational"),
])
@pytest.mark.deprecated_pyref
def test_gain_spec_structure(ota5_gain, spec, why):
    c = ota5_gain
    rg = with_gain(c["rg"], **spec)
    r = check.check_leaf(c["net"], rg, first_leaf(c))
    if why is None:
        assert r.failed != "structure", r.reason
    else:
        assert r.failed == "structure" and why in r.reason, r.reason
        assert gain.spec_structure(c["net"], rg)


@pytest.mark.deprecated_pyref
def test_gain_data_structure(ota5_gain):
    c = ota5_gain
    net, rg = c["net"], c["rg"]
    lf = first_leaf(c)
    n = len(net.nodes)
    gd = lf.gain
    cases = [
        (None, "no gain data"),
        (gain.GainData(C=gd.C[:-1], x=gd.x, w=gd.w), "wrong shape"),
        (gain.GainData(C=[r[:-1] for r in gd.C], x=gd.x, w=gd.w), "wrong shape"),
        (gain.GainData(C=gd.C, x=gd.x + [0], w=gd.w), "wrong shape"),
        (gain.GainData(C=gd.C, x=gd.x, w=gd.w[:-1]), "wrong shape"),
        (gain.GainData(C=gd.C, x=[float(v) for v in gd.x], w=gd.w), "wrong shape"),
        (gain.GainData(C=gd.C, x=gd.x, w=[0] + gd.w[1:]), "positive"),
        (gain.GainData(C=gd.C, x=gd.x, w=[-1] * n), "positive"),
    ]
    for g, why in cases:
        r = check.check_leaf(net, rg, dataclasses.replace(lf, gain=g))
        assert r.failed == "structure" and why in r.reason, (why, r.reason)
    # gain data without a gain spec
    r = check.check_leaf(net, dataclasses.replace(rg, gain=None), lf)
    assert r.failed == "structure" and "no [spec.gain]" in r.reason


@pytest.mark.parametrize("body,key", [
    ('break = "M2.g"', "spec.gain"),
    ('min = 3', "spec.gain"),
    ('break = "M2.d"\nmin = 3', "spec.gain.break"),
    ('break = ".g"\nmin = 3', "spec.gain.break"),
    ('break = "M2.g"\nmin = "3"', "spec.gain.min"),
    ('break = "M2.g"\nmin = 3\ninverting = "yes"', "spec.gain.inverting"),
    ('from = "vcm"\nto = "OUT"\nmin = 3\ninverting = 1', "spec.gain.inverting"),
    ('break = "M2.g"\nmin = true', "spec.gain.min"),
    ('break = "M2.g"\nfrom = "vcm"\nmin = 3', "spec.gain"),
    ('from = "vcm"\nmin = 3', "spec.gain"),
    ('from = "vcm"\nto = 3\nmin = 3', "spec.gain.to"),
    ('break = "M2.g"\nmin = 3\nmax = 4', "spec.gain"),
])
def test_gain_spec_parse_errors(body, key):
    base = (SPECS / "ota5_unity.toml").read_text()
    with pytest.raises(ranges.RangesError) as e:
        ranges.parse(base + "\n[spec.gain]\n" + body + "\n")
    assert e.value.key == key


def test_gain_spec_parse():
    base = (SPECS / "ota5_unity.toml").read_text()
    rg = ranges.parse(base + '\n[spec.gain]\nbreak = "M2.g"\nmin = 65.25\n')
    assert rg.gain == GainSpec(kind="loop", min=(261, 4), dev="M2")
    rg = ranges.parse(base + '\n[spec.gain]\nfrom = "vcm"\nto = "OUT"\nmin = -2\n')
    assert rg.gain == GainSpec(kind="transfer", min=(-2, 1), src="vcm", out="OUT")
    rg = ranges.parse(base + '\n[spec.gain]\nfrom = "vcm"\nto = "OUT"\nmin = 20\n'
                      'inverting = true\n')
    assert rg.gain == GainSpec(kind="transfer", min=(20, 1), src="vcm", out="OUT",
                               inverting=True)
    assert ranges.parse(base).gain is None


# ------------------------------------------------------------------ certificates

def test_gain_json_roundtrip_and_strict_keys(ota5_gain):
    c = ota5_gain
    doc = cert.load_file(c["path"])
    leaves = []

    def walk(t):
        if "leaf" in t:
            leaves.append(t["leaf"])
        for k in ("lo", "hi"):
            if k in t:
                walk(t[k])
    walk(doc["tree"])
    for part in sorted((c["path"].parent / (c["path"].name + ".parts")).glob("*.json")):
        walk(cert.load_file(part))
    assert leaves and all(set(l["gain"]) == {"C", "x", "w"} for l in leaves)
    lf = dict(leaves[0])
    t = cert.tree_from_json({"leaf": lf})
    assert cert.tree_to_json(t) == {"leaf": lf}
    with pytest.raises(cert.CertError):
        cert.tree_from_json({"leaf": dict(lf, gain=dict(lf["gain"], v=["1"]))})
    with pytest.raises(cert.CertError):
        cert.tree_from_json({"leaf": dict(lf, gain=dict(lf["gain"], x=[1.5]))})


@pytest.mark.deprecated_pyref
def test_dc_only_leaf_json_has_no_gain_key():
    net, rg = load_circuit("ota5_unity")
    root = check.root_box(net, rg)
    box = [(lo + (hi - lo) // 2 - (hi - lo) // 16, lo + (hi - lo) // 2 + (hi - lo) // 16)
           for lo, hi in root]
    leaf, _ = search.make_leaf(net, rg, box)
    assert leaf is not None and leaf.gain is None
    js = cert.tree_to_json({"leaf": leaf})
    assert set(js["leaf"]) == {"c0", "S", "C", "w", "regions"}
    r = check.check_leaf(net, rg, leaf)
    assert r.ok and r.gain_bound is None
    assert "gain" not in json_text(net, rg, {"leaf": leaf})


def json_text(net, rg, tree):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "c.json")
        cert.write(p, net, rg, tree)
        return open(p).read()


@pytest.mark.deprecated_pyref
def test_inverting_flips_the_bounded_quantity(ota5_gain):
    c = ota5_gain
    net, rg = c["net"], c["rg"]
    lf = min_leaf(c)
    o = net.nodes.index("OUT")
    T_lo = check.check_leaf(net, rg, lf).gain_bound          # lower bound of T = −x_g
    inv = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, inverting=True,
                                                           min=(-10**6, 1)))
    r = check.check_leaf(net, inv, lf)
    assert r.ok and r.gain_bound == lf.gain.x[o] - lf.gain.w[o]       # bound of −T
    assert r.gain_bound <= -T_lo - 2 * lf.gain.w[o] + 1               # −T ≥ … is weaker
    s = gain.gain_stages(net, inv, lf)
    assert s["gb"] == r.gain_bound and s["verdict"] == ""
    # −T ≥ −1 is false for T ≈ 100: must fail
    inv1 = dataclasses.replace(inv, gain=dataclasses.replace(inv.gain, min=(-1, 1)))
    assert check.check_leaf(net, inv1, lf).failed == "gain-min"


@pytest.mark.deprecated_pyref
def test_inverting_transfer_hand_circuit(tmp_path):
    # common source: g = −gm/(gds+G) < 0; with inverting the bound is on −g > 0
    # 2 kΩ load keeps M1 saturated (with 20 kΩ it is in triode and fails the DC spec)
    net, rg = hand(tmp_path, CS_R.replace("20k", "2k"), CS_R_SOURCES,
                   gain_toml='[spec.gain]\nfrom = "vg"\nto = "D"\nmin = 0.5\ninverting = true')
    assert rg.gain.inverting
    model = numeric.Model(net, rg)
    root = check.root_box(net, rg)
    box = [(lo + (hi - lo) // 2 - (hi - lo) // 64, lo + (hi - lo) // 2 + (hi - lo) // 64)
           for lo, hi in root]
    leaf, info = search.make_leaf(net, dataclasses.replace(rg, gain=None), box)
    assert leaf is not None, info.get("status")
    ctx = search.Ctx(net, rg, "tight")
    gd, pred = gain_search.make_gain(ctx, leaf)
    assert gd is not None and pred > 0.5
    r = check.check_leaf(net, rg, dataclasses.replace(leaf, gain=gd))
    assert r.ok, r.reason
    p = np.array([check.centre(a, b)[0] for a, b in box], float) / D
    x = numeric.solve(net, rg, p, model=model)
    g = ref_gain(model, net, dataclasses.replace(rg, gain=dataclasses.replace(
        rg.gain, inverting=False)), x, p)
    assert g < 0 and r.gain_bound / D <= -g
    plain = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, inverting=False))
    assert check.check_leaf(net, plain, dataclasses.replace(leaf, gain=gd)).failed == "gain-min"


def test_gain_certificate_format(ota5_gain):
    c = ota5_gain
    doc = cert.load_file(c["path"])
    assert doc["format"] == cert.GAIN_FORMAT
    net, rg = c["net"], c["rg"]
    with pytest.raises(cert.CertError):
        cert.parse_header(dict(doc, format=cert.FORMAT), net, rg)
    with pytest.raises(cert.CertError):           # a gain certificate is not a DC certificate
        cert.parse_header(doc, net, dataclasses.replace(rg, gain=None))
    net0, rg0 = load_circuit("ota5_unity")
    assert '"format": "analoglean-net-cert/1"' in json_text(net0, rg0, {"open": [[1, 2]]})
