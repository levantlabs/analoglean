"""Two-sided pointwise test of the checker's device formulas (check.circuit_forms).

At a single point (a box of zero width, so every form is the point value up to rounding),
the checker's F and every Jacobian entry must EQUAL numeric.Model's F and J (written
separately: numeric.mos_current / mos_partials) to a tight relative tolerance. Random node
voltages in [−0.1, vdd + 0.1] reach saturation, triode and cutoff for NMOS and PMOS, and the
diode-connected devices. The control test applies mutations to the checker's
device code (check.circuit_forms, and the reference law's integer block
devmodels.level1t.int_block) and asserts that this comparison
fails for each of them. The independent side stays numeric.Model with the float `partials`.
"""
import inspect
import textwrap
import types

import numpy as np
import pytest

from net import check, devmodels, netlist, numeric, ranges
from net.devmodels import level1t
from net.fixed import D

from net_certs import SPECS, load_circuit

RTOL = 1e-9
ATOL = 1e-6            # µA or µS: fixed-point rounding (1e-12 V) times gains up to ~1e5 µA/V²


def form_value(f):
    """(centre, radius) in plain units of an AF or QF form."""
    rad = sum(abs(v) for v in f.a) + f.r + (sum(abs(v) for v in f.b) if hasattr(f, "b") else 0)
    return f.c / D, rad / D


def point_forms(forms_fn, net, rg, p_fx, x_fx, regions):
    """F (quadratic backend, as the residual pass) and J (affine tight+aux, as the tube pass)
    from `forms_fn` at the point p, x (fixed ints)."""
    box = [(v, v) for v in p_fx]
    m, N, pr, th = check.leaf_symbols(net, rg, box)
    n, nmos = len(net.nodes), len(net.mos)
    S = [[0] * (m + 1) for _ in range(n)]
    out = {}
    for want, ar in (("F", check.QIntAr(m + 1, nmos)), ("J", check.IntAr(N, "tight", 3 * nmos))):
        P, TH, X = check.make_inputs(ar, net, rg, box, x_fx, S, None, pr, th)
        F, J, _ = forms_fn(ar, net, rg, X, P, TH, regions, want)
        out[want] = F if want == "F" else J
    return out["F"], out["J"]


def random_points(net, rg, rng, count):
    root = check.root_box(net, rg)
    jvdd = rg.param_names.index("vdd")
    for _ in range(count):
        p_fx = [lo + int(rng.random() * (hi - lo)) for lo, hi in root]
        vdd = p_fx[jvdd] / D
        x = rng.uniform(-0.1, vdd + 0.1, len(net.nodes))
        yield p_fx, [int(round(v * D)) for v in x]


def compare(forms_fn, net, rg, npts, seed):
    """Max relative mismatch between the checker's forms and the independent model, and the
    (polarity, region) pairs seen."""
    model = numeric.Model(net, rg)
    rng = np.random.default_rng(seed)
    n = len(net.nodes)
    worst, seen = 0.0, set()
    for p_fx, x_fx in random_points(net, rg, rng, npts):
        p = np.array(p_fx, float) / D
        x = np.array(x_fx, float) / D
        Fm, Jm, regions, _ = model.eval(x, p)
        for e in net.mos:
            seen.add((e.pol, regions[e.name], e.terminals[0] == e.terminals[1]))
        F, J, = point_forms(forms_fn, net, rg, p_fx, x_fx, regions)
        for i in range(n):
            c, r = form_value(F[i])
            assert r <= 1e-6 * max(1.0, abs(c)), ("F radius", i, r)
            worst = max(worst, (abs(c - Fm[i]) - ATOL) / max(1.0, abs(Fm[i])))
            for k in range(n):
                if (i, k) in J:
                    c, r = form_value(J[(i, k)])
                    assert r <= 1e-6 * max(1.0, abs(c)), ("J radius", i, k, r)
                else:
                    c = 0.0
                worst = max(worst, (abs(c - Jm[i, k]) - ATOL) / max(1.0, abs(Jm[i, k])))
    return worst, seen


def load_lam(circuit):
    """The circuit with lambda0 ranged ±10 % for both polarities (specs/net/<circuit>_lam.toml)."""
    rg = ranges.load(SPECS / f"{circuit}_lam.toml")
    assert set(rg.lambdas) == {"n", "p"}
    return netlist.load(SPECS / f"{circuit}.sp", models=rg.models), rg


CIRCUITS = ["ota5_unity", "fc_unity", "ota5_unity_lam", "fc_unity_lam"]


def load_any(circuit):
    return load_lam(circuit[:-4]) if circuit.endswith("_lam") else load_circuit(circuit)


@pytest.mark.parametrize("circuit", CIRCUITS)
def test_checker_forms_equal_independent_model_pointwise(circuit):
    net, rg = load_any(circuit)
    worst, seen = compare(check.circuit_forms, net, rg, npts=150, seed=11)
    assert worst <= RTOL, worst
    regs = {(pol, reg) for pol, reg, _ in seen}
    for pol in "np":
        for reg in ("sat", "triode", "cutoff"):
            assert (pol, reg) in regs, (pol, reg)
    diode_regs = {reg for _, reg, diode in seen if diode}
    assert {"sat", "cutoff"} <= diode_regs        # a diode is never in triode (vds = vgs > d)


# The review's mutations of check.circuit_forms (sat gds ×2, ×1.3, = 0; gm ×1.1; gsb = 0;
# λ ×2 in the current), plus two in the triode branch.
MUTATIONS = {
    "gds_sat_x2": ("ar.scale(e2, lam[0], 2 * lam[1])", "ar.scale(e2, lam[0], lam[1])"),
    "gds_sat_x1.3": ("ar.scale(e2, lam[0], 2 * lam[1])",
                     "ar.scale(e2, 13 * lam[0], 20 * lam[1])"),
    "gds_sat_0": ("ar.scale(e2, lam[0], 2 * lam[1])", "ar.scale(e2, 0, 2 * lam[1])"),
    "gm_x1.1": ("gm = ar.mul(ar.mul(k, d), s)", "gm = ar.scale(ar.mul(ar.mul(k, d), s), 11, 10)"),
    "gsb_0": ('return gm, gds, ar.neg(ar.mul(dv["eta"], gm))',
              'return gm, gds, ar.scale(ar.neg(ar.mul(dv["eta"], gm)), 0, 1)'),
    "I_lam_x2": ("lamf = lambda A: ar.scale(A, lam[0], lam[1])",
                 "lamf = lambda A: ar.scale(A, 2 * lam[0], lam[1])"),
    "triode_gm_no_s": ("gm = ar.mul(ar.mul(k, vds), s)", "gm = ar.mul(k, vds)"),
    "triode_I_half": ("q = ar.sub(ar.mul(d, vds), ar.scale(ar.sqr(vds), 1, 2))",
                      "q = ar.sub(ar.mul(d, vds), ar.scale(ar.sqr(vds), 1, 4))"),
}


# The ranged-λ0 path (spec §5.4): Λ with L inverted, lam ×2, sat gds without the 1/2.
MUTATIONS_LAM = {
    "lam_L_inverted": ("LAM = ar.scale(P[rg.lambda_name(pol)], e.l[1], e.l[0])",
                       "LAM = ar.scale(P[rg.lambda_name(pol)], e.l[0], e.l[1])"),
    "lam_x2": ("lamf = lambda A: ar.mul(A, LAM)", "lamf = lambda A: ar.scale(ar.mul(A, LAM), 2, 1)"),
    "gds_sat_lam_no_half": ("else ar.scale(lamf(e2), 1, 2))", "else lamf(e2))"),
    "lam_ignored": ("lamf = lambda A: ar.mul(A, LAM)",
                    "lamf = lambda A: ar.mul(A, ar.scale(LAM, 0, 1))"),
}


def mutated(name):
    """A `circuit_forms` with the mutation applied, wherever the mutated text lives: in
    check.circuit_forms itself, or in the level1t integer block that it calls."""
    old, new = {**MUTATIONS, **MUTATIONS_LAM}[name]
    hits = [(fn, mod) for fn, mod in ((check.circuit_forms, check), (level1t.int_block, level1t))
            if textwrap.dedent(inspect.getsource(fn)).count(old) == 1]
    assert len(hits) == 1, name
    fn, mod = hits[0]
    ns = dict(vars(mod))
    exec(textwrap.dedent(inspect.getsource(fn)).replace(old, new), ns)
    if fn is check.circuit_forms:
        return ns["circuit_forms"]
    fake = types.SimpleNamespace(**{k: v for k, v in vars(level1t).items()
                                    if not k.startswith("__")})
    fake.int_block = ns["int_block"]

    def forms(*args):
        saved = devmodels.MODELS[level1t.NAME]
        devmodels.MODELS[level1t.NAME] = fake
        try:
            return check.circuit_forms(*args)
        finally:
            devmodels.MODELS[level1t.NAME] = saved
    return forms


@pytest.mark.parametrize("name", sorted(MUTATIONS))
@pytest.mark.parametrize("circuit", ["ota5_unity", "fc_unity"])
def test_pointwise_test_detects_mutated_forms(circuit, name):
    net, rg = load_circuit(circuit)
    worst, _ = compare(mutated(name), net, rg, npts=60, seed=3)
    assert worst > 1e-3, (name, worst)       # measured: >= 0.09 for every mutation


@pytest.mark.parametrize("name", sorted(MUTATIONS_LAM))
@pytest.mark.parametrize("circuit", ["ota5_unity", "fc_unity"])
def test_pointwise_test_detects_mutated_ranged_lambda(circuit, name):
    net, rg = load_lam(circuit)
    if name == "lam_L_inverted" and all(e.l[0] == e.l[1] for e in net.mos):
        pytest.skip("every L is 1 µm here: L and 1/L coincide (fc_unity has L = 0.5 µm)")
    worst, _ = compare(mutated(name), net, rg, npts=60, seed=3)
    assert worst > 1e-3, (name, worst)
