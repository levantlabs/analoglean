import dataclasses
import random
from fractions import Fraction

import pytest

from conftest import DEFAULT_CONFIG
import fcconfig
import fcenv
import fcnum
import models


@pytest.fixture(scope="module")
def cfg():
    return fcconfig.load(str(DEFAULT_CONFIG))


@pytest.fixture(scope="module")
def prov(cfg):
    return fcenv.evaluate(cfg)


def test_default_config_is_provable(cfg, prov):
    for name in fcconfig.DEVICES:
        assert prov.min_slack[name] >= 0, name
    assert prov.gain >= cfg.gain_min
    assert prov.gain_ref >= prov.gain
    assert prov.ok, [c.name for c in prov.failed()]


def test_theta_and_d_bounds_are_verified(cfg, prov):
    T0, Tlo, Thi = cfg.temperature.ref, cfg.temperature.lo, cfg.temperature.hi
    assert prov.thLo ** 2 * Thi ** 3 <= T0 ** 3 <= prov.thHi ** 2 * Tlo ** 3
    consts = models.get(cfg.model).envelope_constants(cfg, "M1")
    dLo, dHi = prov.d["M1"]
    assert 2 * consts.iHi <= consts.kLo * dHi ** 2
    assert consts.kHi * dLo ** 2 <= 2 * consts.iLo
    assert all(isinstance(x, Fraction) for x in (dLo, dHi, prov.gain, prov.gain_ref))


def test_envelope_is_pessimistic_against_true_model(cfg, prov):
    model = models.get(cfg.model)
    rng = random.Random(2026)
    margin = float(cfg.region.margin)
    slack = {n: float(prov.min_slack[n]) for n in fcconfig.DEVICES}
    gain = float(prov.gain)
    for k in range(2000):
        s = fcnum.draw_sample(cfg, model, rng, corner=(k % 2 == 0))
        op = fcnum.operating_point(model, s)
        assert op is not None, s
        head = fcnum.headroom(model, s, op, margin)
        for n in fcconfig.DEVICES:
            assert head[n] >= slack[n] - 1e-12, (n, head[n], slack[n], s)
        assert all(fcnum.region_ok(model, s, op, margin).values())
        g = fcnum.gain(fcnum.small_signals(model, s, op))
        assert g >= gain, (g, gain, s)


def test_fixed_bias_voltages_lose_a_device(cfg):
    lo2, hi2, _ = cfg.bias.vb2
    lo3, hi3, _ = cfg.bias.vb3
    flat = dataclasses.replace(cfg, bias=dataclasses.replace(
        cfg.bias, vb2=(lo2, hi2, Fraction(0)), vb3=(lo3, hi3, Fraction(0))))
    prov = fcenv.evaluate(flat)
    assert min(prov.min_slack.values()) < 0
    assert not prov.ok


def test_two_argument_provable_reports_reference_gain(cfg, prov):
    consts = {n: models.get(cfg.model).envelope_constants(cfg, n) for n in fcconfig.DEVICES}
    p = fcenv.provable(cfg, consts)
    assert p.gain == prov.gain
    assert p.gain_ref == prov.gain_ref > p.gain


def _float_gain(cfg):
    """Largest provable gain from the unrounded gain formulas of the math reference, in floating
    point (reference model, theta at the temperature ends)."""
    model = models.get(cfg.model)
    t = cfg.temperature
    thLo = model.theta(float(t.ref), float(t.hi))
    vddHi = float(cfg.supply.vdd[1])
    c = {}
    for n in fcconfig.DEVICES:
        r = cfg.device_ranges(n)
        c[n] = dict(a=2 * float(r.k0[0]) * thLo, iLo=float(r.i[0]), iHi=float(r.i[1]),
                    rHi=float(r.lam[1]), eLo=float(r.eta[0]))
    c1, c3, c5, c7, c9 = (c[n] for n in ("M1", "M3", "M5", "M7", "M9"))
    gH = c1["rHi"] * c1["iHi"] + c3["rHi"] * c3["iHi"]
    gm1L = (c1["a"] * c1["iLo"]) ** 0.5
    XLo = (1 + c5["eLo"]) * (c5["a"] * c5["iLo"]) ** 0.5
    GupHi = c5["rHi"] * c5["iHi"] ** 0.5 * gH / ((1 + c5["eLo"]) * c5["a"] ** 0.5)
    GdnHi = c7["rHi"] * c7["iHi"] ** 0.5 * c9["rHi"] * c9["iHi"] / ((1 + c7["eLo"]) * c7["a"] ** 0.5)
    GmLo = gm1L * XLo / (XLo + gH)
    return GmLo / (float(cfg.load.gl[1]) + GupHi + GdnHi)


def test_provable_gain_matches_float_formulas(cfg, prov):
    g = _float_gain(cfg)
    assert float(prov.gain) <= g
    assert float(prov.gain) >= 0.99 * g


def test_gain_blocks_hold_on_sampled_true_model(cfg, prov):
    model = models.get(cfg.model)
    rng = random.Random(7)
    B = {k: float(v) for k, v in prov.blocks.items()}
    for k in range(2000):
        s = fcnum.draw_sample(cfg, model, rng, corner=(k % 2 == 0))
        op = fcnum.operating_point(model, s)
        assert op is not None
        ss = fcnum.small_signals(model, s, op)
        X = ss["gm5"] + ss["gmb5"] + ss["gds5"]
        Y = ss["gm7"] + ss["gmb7"] + ss["gds7"] + ss["gds9"]
        g = ss["gds1"] + ss["gds3"]
        assert ss["gds5"] * g <= B["GupHi"] * (X + g), s
        assert ss["gds7"] * ss["gds9"] <= B["GdnHi"] * Y, s
        assert B["GmLo"] * (X + g) <= ss["gm1"] * X, s
