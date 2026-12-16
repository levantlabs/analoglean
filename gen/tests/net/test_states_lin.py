"""States v2 (docs/net-checker-spec.md §14.14.10) over the second device model `level1lin`: the
model's hooks (leaf numbers, corner current, slopes) against the float law, produce + check of the
CMOS latch (narrowed ranges), the emitted module's statement and audit kind `states2_level1lin`,
the float cross-check, and v1 refusing the model."""
import importlib.util
import pathlib
import random

import pytest

from net import (devmodels, states, states_emit, states_lin, states_num, states_search,
                 states_v2)
from net.fixed import D

# DEPRECATED: unit tests of the Python integer checker (user ruling 2026-12-14; docs/usage.md, Exit codes);
# they call the checker directly and decide nothing about a shipped result
pytestmark = pytest.mark.deprecated_pyref

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"

_spec = importlib.util.spec_from_file_location("ca", ROOT / "scripts" / "check_cert_axioms.py")
ca = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ca)


def _narrow(tmp_path):
    from net.pyref_gen.states_lin_vectors import lin_toml
    p = tmp_path / "cmos_latch_lin.toml"
    p.write_text(lin_toml())
    return p


@pytest.fixture(scope="module")
def circ(tmp_path_factory):
    p = _narrow(tmp_path_factory.mktemp("lin"))
    net, rg = states_search.load(str(SPECS / "cmos_latch.sp"), str(p))
    tree, _ = states_v2.produce(net, rg, time_cap=120)
    return net, rg, tree, p


def test_model_has_states_functions():
    dm = devmodels.level1lin
    assert dm.LEAN_STATES_RECORD == "NetCheck.Dev.level1linS"
    assert dm.LEAN_STATES_CONTRACT == "NetSound.States.level1linContractS"
    assert dm.LEAN_STATES_IMPORTS == ["NetCheck.Dev.Level1LinS",
                                      "AnalogLean.Net.Dev.Level1LinStates"]
    assert dm.STATES_V2 is states_lin and states_lin.KEYS == ("s",)
    for f in ("leaf", "ok", "corner", "mvt_slopes"):
        assert callable(getattr(states_lin, f))


def test_produce_and_check(circ):
    net, rg, tree, _ = circ
    r = states_v2.check_states(net, rg, tree)
    assert r.ok, (r.failed, r.reason)


def test_leaf_numbers_use_the_mobility_slope(circ):
    """k = µCox·W/L·f with f = 1 − s·(T − T0) bracketed on the leaf (s ranged for NMOS)."""
    net, rg, _, _ = circ
    from net import check
    box = check.root_box(net, rg)
    ln = states.LeafNums(net, rg, box)
    names = rg.param_names
    T = box[names.index("T")]
    t0 = check.from_ratio_dn(*rg.t0)
    for dv in ln.dev:
        fL, fH = dv["f"]
        sl = (0.004, 0.006) if dv["e"].pol == "n" else (0.005, 0.005)
        f = [1 - a * (t - t0) / D for a in sl for t in T]
        assert fL / D <= min(f) and max(f) <= fH / D
        assert fH - fL <= (max(f) - min(f)) * D + 2
        mu = box[names.index(f"{dv['e'].pol}.mucox")]
        wn, wd = dv["e"].wl
        assert dv["k"][0] <= mu[0] * wn * fL / (wd * D) and mu[1] * wn * fH / (wd * D) <= dv["k"][1]
    assert all(dv["fns"] is states_lin for dv in ln.dev)


def test_corner_and_slopes_contain_the_law(circ):
    """At random points of random terminal boxes the float law's current lies in the corner
    interval and its partials in the slope intervals (orientation hull)."""
    net, rg, _, _ = circ
    from net import check
    box = check.root_box(net, rg)
    ln = states.LeafNums(net, rg, box)
    rnd = random.Random(3)
    U = lambda iv: rnd.uniform(iv[0], iv[1]) / D
    for dv in ln.dev:
        for _ in range(300):
            ivs = []
            for _ in range(4):
                a = rnd.uniform(-0.2, 1.9)
                ivs.append((round(a * D), round((a + rnd.uniform(0, 0.3)) * D)))
            d, g, s, b = ivs
            lo, hi = states.corner_nmos(dv, d, g, s, b)
            sl = states.mvt_slopes(dv, d, g, s, b)
            k, lam, vt, eta, K = (U(dv[f]) for f in ("k", "lam", "vt", "eta", "K"))
            for _ in range(5):
                vd, vg, vs, vb = (rnd.uniform(x[0], x[1]) / D for x in ivs)

                def cur(vd, vg, vs):
                    x = vd - vs
                    src = vs if x >= 0 else vd
                    a = vg - src - (vt + eta * (src - vb)) + K
                    xa = abs(x)
                    pa = max(a, 0)
                    i = k / 2 * (pa ** 2 - max(a - xa, 0) ** 2) + k / 2 * lam * pa ** 2 * max(xa - a, 0)
                    return i if x >= 0 else -i
                i = cur(vd, vg, vs)
                assert lo / D - 1e-6 <= i <= hi / D + 1e-6
                if sl is not None:
                    h = 1e-7
                    for j, args in enumerate(((vd + h, vg, vs), (vd, vg + h, vs), (vd, vg, vs + h))):
                        der = (cur(*args) - i) / h
                        tol = 1e-9 + 1e-5 * abs(der)
                        assert sl[j][0] / D - tol <= der <= sl[j][1] / D + tol


def test_module_statement_and_audit_kind(circ, tmp_path):
    net, rg, tree, p = circ
    B, W = states.statement(net, rg)
    text = states_v2.to_text(tree, net, rg)
    mod = states_emit.module("CmosLatchStatesLinX", str(SPECS / "cmos_latch.sp"), str(p), net, rg,
                             B, W, text, True)
    assert "import NetCheck.Dev.Level1LinS\nimport AnalogLean.Net.Dev.Level1LinStates\n" in mod
    assert ("theorem schecked : NetCheck.Dev.checkSCert2G NetCheck.Dev.level1linS netlist ranges "
            "box windows scert = true") in mod
    assert ("NetSound.States.checkSCert2G_soundM NetSound.States.level1linContractS netlist ranges "
            "box windows scert schecked") in mod
    assert "Net.AllStatesM Net.Dev.Level1Lin.model netlist ranges" in mod
    assert "Net.IsDCSolutionM Net.Dev.Level1Lin.model netlist p v" in mod
    assert ca.kind_of(mod) == "states2_level1lin"
    assert ca.shape_problems("CmosLatchStatesLinX", mod, "states2_level1lin") == []
    other = mod.replace("NetCheck.Dev.level1linS", "NetCheck.Dev.level9S")
    assert ca.kind_of(other) == "states2"
    assert ca.shape_problems("CmosLatchStatesLinX", other, "states2") != []


def test_float_cross_check(circ):
    net, rg, _, _ = circ
    B, W = states.statement(net, rg)
    ok, lines = states_num.check(net, rg, B, W, n=60, seed=2)
    assert ok, lines


def test_v1_refuses_the_model(circ):
    net, rg, _, _ = circ
    r = states.check_states(net, rg, {})
    assert not r.ok and r.failed == "structure" and "Level1T-only" in r.reason


def test_a_model_without_states_functions_is_refused(circ, monkeypatch):
    _, _, _, p = circ
    monkeypatch.delattr(devmodels.level1lin, "STATES_V2")
    with pytest.raises(states_search.ranges.RangesError, match="all-states checks"):
        states_search.load(str(SPECS / "cmos_latch.sp"), str(p))
