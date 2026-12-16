"""Crossover bracket and phase margin in degrees (spec §13.13): `degrees.deg_ok` and its
witnesses, the `[spec.xover]` front end, and the tail rule on the committed Miller2UnityPmCox
certificate."""
import dataclasses
import pathlib
import random
import re
from fractions import Fraction as F

import mpmath
import pytest

from gen.net import degrees, freq, lean_emit, prove, ranges, vectors

ROOT = pathlib.Path(__file__).resolve().parents[3]
DECK = ROOT / "specs/net/miller2_unity.sp"
XRG = ROOT / "specs/net/miller2_unity_xover_cox.toml"


def _true_ok(t, theta):
    with mpmath.workdps(40):
        return mpmath.mpf(theta.numerator) / theta.denominator * mpmath.pi / 180 <= \
            mpmath.atan(mpmath.mpf(t.numerator) / t.denominator)


def test_deg_ok_thirty_degrees():
    t = F(2887, 5000)                    # arctan t = 30.0021°
    us = degrees.deg_witness(t)
    assert len(us) == 3 and all(0 <= u < 1 for u in us)
    assert degrees.deg_ok(t, F(30), us)
    assert degrees.deg_ok(t, F(30002, 1000), us)
    assert not degrees.deg_ok(t, F(30003, 1000), us)        # above arctan t: must fail


def test_deg_ok_rejects_bad_witnesses_and_theta():
    t = F(2887, 5000)
    us = degrees.deg_witness(t)
    assert not degrees.deg_ok(t, F(0), us)
    assert not degrees.deg_ok(t, F(-1), us)
    assert not degrees.deg_ok(t, F(30), [F(1)] + us[1:])          # u ≥ 1
    assert not degrees.deg_ok(t, F(30), [us[0] + F(1, 10**6)] + us[1:])   # halving too big
    assert not degrees.deg_ok(t, F(30), [F(-1, 10)] + us[1:])      # u < 0
    # no halving: P(t) alone (looser, still sound)
    assert degrees.deg_ok(F(1, 10), F(5), [])
    assert not degrees.deg_ok(F(1, 10), F(6), [])
    assert degrees.series(F(-3)) > 0 and not degrees.deg_ok(F(-3), F(1), [])


def test_deg_ok_is_sound_on_random_inputs():
    rnd = random.Random(7)
    hits = 0
    for _ in range(400):
        t = F(rnd.randint(-10**6, 10**6), rnd.choice([10, 1000, 10**4, 10**6]))
        theta = F(rnd.randint(1, 8999), 100)
        us = degrees.deg_witness(t, rnd.choice([0, 1, 2, 3, 4]))
        if degrees.deg_ok(t, theta, us):
            hits += 1
            assert _true_ok(t, theta), (t, theta, us)
    assert hits > 50


@pytest.mark.parametrize("deg", ["1", "10", "30", "37.95", "45", "60", "85", "89"])
def test_xover_t_tight(deg):
    theta = F(deg)
    t0 = ranges.pm_t(theta)
    t, us = degrees.xover_t(theta, t0)
    assert degrees.deg_ok(t, theta, us) and t >= t0
    assert t - t0 <= F(1, 100)


def test_xover_ranges_and_structure():
    net, rg = prove.load_inputs(str(DECK), str(XRG))[:2]
    xo = rg.xover
    assert xo.dev == "M1" and xo.fhi == (34200000, 1) and xo.deg == (30, 1)
    assert rg.pm.t == (2887, 5000)
    assert freq.pm_structure(net, rg) == ""
    bad = dataclasses.replace(rg, xover=dataclasses.replace(xo, fhi=(12 * 10**6, 1)))
    assert "at least" in freq.pm_structure(net, bad)
    bad = dataclasses.replace(rg, xover=dataclasses.replace(xo, deg=(31, 1)))
    assert "degOk" in freq.pm_structure(net, bad)


@pytest.mark.parametrize("edit, msg", [
    ({"max_hz": 12e6}, "at least"),
    ({"extra": 1}, "keys"),
    ({"break": "M2.g"}, "same break"),
])
def test_xover_front_end_rejects(tmp_path, edit, msg):
    text = XRG.read_text()
    m = re.search(r"\[spec\.xover\][^\n]*\nbreak = \"M1\.g\"\nmax_hz = [^\n]*", text)
    body = {"break": '"M1.g"', "max_hz": "34.2e6"}
    for k, v in edit.items():
        body[k] = f'"{v}"' if isinstance(v, str) else str(v)
    p = tmp_path / "x.toml"
    p.write_text(text[:m.start()] + "[spec.xover]\n" +
                 "".join(f"{k} = {v}\n" for k, v in body.items()) + text[m.end():])
    with pytest.raises(ranges.RangesError, match=msg):
        ranges.load(str(p))


@pytest.mark.deprecated_pyref
def test_tail_rule_on_the_committed_certificate():
    body = (ROOT / "AnalogLeanCerts/Miller2UnityPmCox.lean").read_text()
    lit = re.search(r'^def pcert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    text = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
    net, rg = prove.load_inputs(str(DECK), str(XRG))[:2]
    t_, slices = freq.parse_pm_text(text)
    tree = vectors.gain_plain_to_tree(t_, rg.param_names, [e.name for e in net.mos])
    ok, nl, ns, fails = freq.check_pm_cover(net, rg, tree, slices)
    assert ok and nl == 128 and ns == 7054, fails[:2]
    # 33 MHz is below some leaf's tail start (2.143e8 rad/s ≈ 34.10 MHz · 2·3.1415)
    rg33 = dataclasses.replace(rg, xover=dataclasses.replace(rg.xover, fhi=(33 * 10**6, 1)))
    ok, _, _, fails = freq.check_pm_cover(net, rg33, tree, slices)
    assert not ok and all(f[1] == "xover-tail" for f in fails)


def test_in_tail_and_stop():
    _, rg = prove.load_inputs(str(DECK), str(XRG))[:2]
    s = freq.tail_stop(rg)
    assert s == (2 * 31415 * 34200000) // 10000
    assert not freq.in_tail(rg, s) and freq.in_tail(rg, s + 1)
    assert 2 * 3.1415 * 34.2e6 - 1 < s <= 2 * 3.1415 * 34.2e6


def _audit():
    import importlib.util
    spec = importlib.util.spec_from_file_location("cca", ROOT / "scripts" / "check_cert_axioms.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_committed_pmx2_module_is_current_and_well_formed():
    from gen.net import cli
    path = ROOT / "AnalogLeanCerts" / "Miller2UnityXoverCox.lean"
    if not path.exists():
        pytest.skip("no pmx2 module in this tree")
    assert cli.main(["prove", "--check", str(path)]) == 0
    text = path.read_text()
    m = _audit()
    assert m.kind_of(text) == "pmx2"
    assert m.shape_problems("Miller2UnityXoverCox", text, "pmx2") == []
    assert m.binder_problems("Miller2UnityXoverCox", text) == []
    for words in ("closed-loop stability", "not claimed unique", "ω = ∞", "unsigned",
                  "junction capacitance", "gain margin"):
        assert words in " ".join(text.split())
    net, rg = prove.load_inputs(str(DECK), str(XRG))[:2]
    assert lean_emit.xover_mismatch(net, rg, text) == ""
    bad = text.replace("(34200000 / 1 : Rat), (30 / 1 : Rat)", "(34200000 / 1 : Rat), (31 / 1 : Rat)")
    assert "differs" in lean_emit.xover_mismatch(net, rg, bad)


def test_degrees_vectors_are_current():
    from gen.net import degrees_vectors
    assert (ROOT / "NetCheckTests" / "Degrees.lean").read_text() == degrees_vectors.write()
