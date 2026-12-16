import dataclasses
import random
import re
import subprocess
import sys
from fractions import Fraction

import pytest

import fcconfig
from conftest import GEN, ROOT
from models import level1t, mobdeg
from models.mobdeg import Params

P = Params(k0=15000.0, vt0=0.42, lam=0.16, eta=0.2, theta_mob=0.3, kappa=0.001, T0=300.15)
# in saturation at both TEMPS (vdsat between about 0.13 V and 0.35 V, below vds)
SAT_BIASES = [(0.6, 0.5, 0.0), (0.75, 0.45, 0.4), (0.85, 1.2, 0.8)]
TRIODE_BIASES = [(0.9, 0.1, 0.0), (1.1, 0.3, 0.5)]
TEMPS = [250.0, 380.0]
MOBDEG_CONFIG = ROOT / "specs" / "folded_cascode_mobdeg.toml"


def fd(f, x, i, h=1e-6):
    xp = list(x); xm = list(x)
    xp[i] += h; xm[i] -= h
    return (f(tuple(xp)) - f(tuple(xm))) / (2 * h)


@pytest.mark.parametrize("T", TEMPS)
@pytest.mark.parametrize("bias", SAT_BIASES + TRIODE_BIASES)
def test_small_signal_matches_finite_differences(T, bias):
    if bias in SAT_BIASES:
        assert 0 < mobdeg.vdsat(P, T, bias) < bias[1]
    f = lambda b: mobdeg.current(P, T, b)
    gm, gds, gmb = mobdeg.small_signal(P, T, bias)
    for got, want in [(gm, fd(f, bias, 0)), (gds, fd(f, bias, 1)), (gmb, -fd(f, bias, 2))]:
        assert got == pytest.approx(want, rel=1e-6)


@pytest.mark.parametrize("T", TEMPS)
@pytest.mark.parametrize("bias", SAT_BIASES)
def test_saturation_identities(T, bias):
    """gds·(1 + lam·vds) = lam·I and gmb = eta·gm on the saturation branch."""
    assert 0 < mobdeg.vdsat(P, T, bias) < bias[1]
    I = mobdeg.current(P, T, bias)
    gm, gds, gmb = mobdeg.small_signal(P, T, bias)
    assert gds * (1 + P.lam * bias[1]) == pytest.approx(P.lam * I, rel=1e-12)
    assert gmb == pytest.approx(P.eta * gm, rel=1e-12)


def test_current_continuous_at_vdsat():
    T = 330.0
    vgs, vsb = 0.7, 0.3
    d = mobdeg.vdsat(P, T, (vgs, 0.0, vsb))
    assert d > 0
    below = mobdeg.current(P, T, (vgs, d - 1e-12, vsb))
    at = mobdeg.current(P, T, (vgs, d, vsb))
    above = mobdeg.current(P, T, (vgs, d + 1e-12, vsb))
    assert below == pytest.approx(at, rel=1e-9)
    assert above == pytest.approx(at, rel=1e-9)


def test_cutoff_is_zero():
    assert mobdeg.current(P, 300.15, (0.1, 0.5, 0.0)) == 0.0


def test_mobility_degradation_lowers_current():
    b = (0.8, 0.9, 0.1)
    p0 = dataclasses.replace(P, theta_mob=0.0)
    assert mobdeg.current(P, 300.15, b) < mobdeg.current(p0, 300.15, b)


@pytest.mark.parametrize("T", TEMPS)
@pytest.mark.parametrize("I,vds,vsb", [(90.0, 0.5, 0.0), (110.0, 0.9, 0.6), (200.0, 0.4, 0.2)])
def test_solve_vgs_inverts_current(T, I, vds, vsb):
    vgs = mobdeg.solve_vgs(P, T, I, vds, vsb)
    assert mobdeg.current(P, T, (vgs, vds, vsb)) == pytest.approx(I, rel=1e-12)
    assert mobdeg.vdsat(P, T, (vgs, vds, vsb)) > 0


# ---------------------------------------------------------------- theta_mob = 0 is level1t

def _l1(p: Params) -> level1t.Params:
    return level1t.Params(k0=p.k0, vt0=p.vt0, lam=p.lam, eta=p.eta, kappa=p.kappa, T0=p.T0)


@pytest.mark.parametrize("T", TEMPS + [300.15])
@pytest.mark.parametrize("bias", SAT_BIASES + TRIODE_BIASES + [(0.1, 0.5, 0.0)])
def test_zero_theta_mob_equals_level1t(T, bias):
    p0 = dataclasses.replace(P, theta_mob=0.0)
    assert mobdeg.current(p0, T, bias) == pytest.approx(level1t.current(_l1(p0), T, bias),
                                                        rel=1e-14, abs=1e-12)
    for a, b in zip(mobdeg.small_signal(p0, T, bias), level1t.small_signal(_l1(p0), T, bias)):
        assert a == pytest.approx(b, rel=1e-14, abs=1e-12)
    assert mobdeg.vdsat(p0, T, bias) == level1t.vdsat(_l1(p0), T, bias)
    if mobdeg.vdsat(p0, T, bias) > 0:
        assert mobdeg.solve_vgs(p0, T, 100.0, bias[1], bias[2]) == pytest.approx(
            level1t.solve_vgs(_l1(p0), T, 100.0, bias[1], bias[2]), rel=1e-14)


def _zero_theta_cfg():
    cfg = fcconfig.load(MOBDEG_CONFIG)
    proc = {pol: dataclasses.replace(pr, theta_mob=(Fraction(0), Fraction(0)))
            for pol, pr in cfg.process.items()}
    return dataclasses.replace(cfg, process=proc)


def test_zero_theta_mob_envelope_equals_level1t():
    cfg = _zero_theta_cfg()
    for n in fcconfig.DEVICES:
        a = mobdeg.envelope_constants(cfg, n)
        b = level1t.envelope_constants(cfg, n)
        assert a == b


# ---------------------------------------------------------------- envelope vs true model

def test_config_loads_theta_mob():
    cfg = fcconfig.load(MOBDEG_CONFIG)
    assert cfg.model == "mobdeg"
    for pol in fcconfig.POLARITIES:
        assert cfg.process[pol].theta_mob == (Fraction(1, 5), Fraction(2, 5))
    assert cfg.device_ranges("M1").theta_mob == (Fraction(1, 5), Fraction(2, 5))


def test_default_config_theta_mob_is_zero():
    cfg = fcconfig.load(ROOT / "specs" / "folded_cascode.toml")
    assert cfg.process["n"].theta_mob == (0, 0)


def test_fits_conditions_hold_and_dmax_bounds_d():
    cfg = fcconfig.load(MOBDEG_CONFIG)
    der = mobdeg.derived(cfg)
    assert not [c for c in mobdeg.fits_conditions(cfg, der.consts) if not c.ok]
    for n in fcconfig.DEVICES:
        r, c = cfg.device_ranges(n), der.consts[n]
        dMax = mobdeg.dmax(cfg, n, (c.thLo, c.thHi))
        # the static d bound the generator derives lies below dMax
        assert der.d[n][1] <= dMax * Fraction(1001, 1000)
        assert 2 * r.i[1] * (1 + r.theta_mob[1] * dMax) <= r.k0[0] * c.thLo * dMax * dMax


def test_envelope_holds_on_sampled_true_model():
    """Static and small-signal envelope relations at random saturated biases in the region."""
    cfg = fcconfig.load(MOBDEG_CONFIG)
    rng = random.Random(7)
    t = cfg.temperature
    checked = 0
    for n in fcconfig.DEVICES:
        c = mobdeg.envelope_constants(cfg, n)
        r = cfg.device_ranges(n)
        for k in range(400):
            corner = k % 2 == 0
            draw = (lambda lo, hi: float(lo if rng.random() < 0.5 else hi)) if corner \
                else (lambda lo, hi: rng.uniform(float(lo), float(hi)))
            T = draw(t.lo, t.hi)
            p = mobdeg.sample_params(cfg, n, draw)
            I = draw(*r.i)
            vsb = rng.uniform(0, float(c.vsbHi))
            vds = rng.uniform(0.5, float(c.vdsHi) - 1e-9)
            vgs = mobdeg.solve_vgs(p, T, I, vds, vsb)
            b = (vgs, vds, vsb)
            d = mobdeg.vdsat(p, T, b)
            if not d + float(c.margin) < vds:
                continue
            gm, gds, gmb = mobdeg.small_signal(p, T, b)
            tol = 1 + 1e-9
            assert float(c.kLo) * d * d <= 2 * I * tol
            assert 2 * I <= float(c.kHi) * d * d * tol
            assert float(c.a) * I <= gm * gm * tol
            assert gm * gm <= float(c.b) * I * tol
            assert float(c.rLo) * I <= gds * tol
            assert gds <= float(c.rHi) * I * tol
            assert float(c.eLo) * gm <= gmb * tol and gmb <= float(c.eHi) * gm * tol
            vtlo = float(c.vt_lo(T)) + float(c.vtSlopeLo) * vsb
            vthi = float(c.vt_hi(T)) + float(c.vtSlopeHi) * vsb
            assert vtlo - 1e-12 <= vgs - d <= vthi + 1e-12
            checked += 1
    assert checked >= 2000, checked


def test_witness_satisfies_hyp():
    cfg = fcconfig.load(MOBDEG_CONFIG)
    w = mobdeg.witness(cfg)
    assert w["ok"], w.get("reason")
    assert w["lean"].startswith("FCMobDeg.witness_at_ref ranges side")


def test_lean_config_mentions_dmax_and_theta_mob():
    cfg = fcconfig.load(MOBDEG_CONFIG)
    s = mobdeg.lean_config(cfg)
    assert "thetaMobLo" in s and "thetaMobHi" in s and "dMax" in s


def test_committed_generated_file_is_current_and_clean():
    gen_file = ROOT / "AnalogLean" / "Gen" / "FoldedCascodeMobDeg.lean"
    r = subprocess.run([sys.executable, str(GEN / "instance.py"), "--check", str(MOBDEG_CONFIG),
                        str(gen_file)], capture_output=True, text=True, cwd=ROOT)
    assert r.returncode == 0, r.stdout + r.stderr
    text = gen_file.read_text()
    assert "import AnalogLean.FC.MobDeg" in text and "namespace FoldedCascodeMobDeg" in text
    assert "theorem witness : FCMobDeg.Witness ranges :=" in text
    for banned in ("sorry", "axiom", "native_decide"):
        assert banned not in text


@pytest.mark.parametrize("pol", fcconfig.POLARITIES)
def test_mobdeg_config_requires_theta_mob(tmp_path, pol):
    text = MOBDEG_CONFIG.read_text()
    head, sep, tail = text.partition(f"[process.{pol}]")
    tail, n = re.subn(r"^theta_mob = .*\n", "", tail, count=1, flags=re.M)
    assert sep and n == 1
    path = tmp_path / "cfg.toml"
    path.write_text(head + sep + tail)
    with pytest.raises(fcconfig.ConfigError) as e:
        fcconfig.load(path)
    assert e.value.key == f"process.{pol}.theta_mob"
