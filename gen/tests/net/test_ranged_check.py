"""Spec §16 in the Python reference (DC check only): vt0 offsets and ranged conductances as
`pexpr` expressions over the parameter vector. Python only; the Lean checker does not have them
yet, so nothing here is a theorem."""
import dataclasses
from fractions import Fraction

import numpy as np
import pytest

from net import cert, check, netlist, pexpr, ranges, search, states
from net.fixed import D

from net_certs import SPECS
from test_net_pointwise import compare

OFFS = "\n[devices.M1]\ndvt0 = [-0.005, 0.005]\n\n[devices.M2]\ndvt0 = [-0.005, 0.005]\n"


def load(tmp_path, name, extra, deck=None):
    tm = tmp_path / f"{name}.toml"
    tm.write_text((SPECS / f"{name}.toml").read_text() + extra)
    rg = ranges.load(tm)
    net = netlist.load(SPECS / f"{deck or name}.sp", models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


def test_pform_encloses_the_expression():
    """`pform` of a*b - 3*(a + 0.25) over a in 2 ± 0.1, b in -0.5 ± 0.01 encloses every value."""
    ar = check.IntAr(3, "tight")
    P = {"a": ar.combo(2 * D, [(0, D // 10, D)]), "b": ar.combo(-D // 2, [(1, D // 100, D)])}
    f = check.pform(ar, P, pexpr.parse("a * b - 3 * (a + 0.25)"))
    lo, hi = check.affine.lo(f) / D, check.affine.hi(f) / D
    for a in np.linspace(1.9, 2.1, 5):
        for b in np.linspace(-0.51, -0.49, 5):
            v = a * b - 3 * (a + 0.25)
            assert lo - 1e-12 <= v <= hi + 1e-12
    assert hi - lo < 0.8          # affine: 0.742 against the exact width 0.65


def certificate(tmp_path, toml):
    from net import cli
    out = tmp_path / "c.json"
    assert cli.main(["search", str(SPECS / "ota5_unity.sp"), str(toml), "-o", str(out),
                     "--jobs", "1"]) in (0, None)
    return out


@pytest.mark.deprecated_pyref
def test_zero_offset_literal_changes_nothing(tmp_path):
    """`dvt0 = "0"` evaluates nothing (spec §16.3): same verdict and ops as without it."""
    net, rg0 = load(tmp_path, "ota5_unity", "")
    tree, st, base = cert.read(str(certificate(tmp_path, SPECS / "ota5_unity.toml")), net, rg0, False)
    rgz = dataclasses.replace(rg0, dev_off={("M1", "dvt0"): ("const", Fraction(0))})
    r0 = cert.check_cover(net, rg0, tree, st, base=base)
    rz = cert.check_cover(net, rgz, tree, st, base=base)
    assert r0.ok and rz.ok and r0.ops == rz.ops and r0.windows == rz.windows


@pytest.mark.parametrize("name,extra", [
    ("ota5_unity", OFFS),
    ("beta_mult", "\n[elements]\nR1 = [4370, 4830]\n\n[devices.M2]\ndvt0 = [-0.003, 0.003]\n"),
])
def test_checker_forms_equal_independent_model_pointwise(tmp_path, name, extra):
    """At point boxes the checker's F and J (with offsets and a ranged conductance) equal the
    independent float model's (numeric.Model, which reads the same ranges)."""
    net, rg = load(tmp_path, name, extra)
    if "vdd" not in rg.param_names:
        pytest.skip("no vdd parameter")
    worst, _ = compare(check.circuit_forms, net, rg, npts=60, seed=5)
    assert worst <= 1e-9, worst


def test_pointwise_detects_an_ignored_offset(tmp_path):
    net, rg = load(tmp_path, "ota5_unity", OFFS)
    no_off = dataclasses.replace(rg, dev_off={})
    worst, _ = compare(lambda ar, net_, rg_, *a: check.circuit_forms(ar, net_, no_off, *a),
                       net, rg, npts=40, seed=5)
    assert worst > 1e-4, worst


@pytest.mark.deprecated_pyref
def test_search_and_check_with_offsets(tmp_path):
    """The reference DC cover closes on the OTA with ±5 mV on the input pair (37 leaves
    against 34 without, when written) and verifies its claim; the certificate made without offsets
    fails with an offset range that moves the operating point."""
    net, rg = load(tmp_path, "ota5_unity", OFFS)
    out = certificate(tmp_path, tmp_path / "ota5_unity.toml")
    tree, st, base = cert.read(str(out), net, rg, False)
    claim = cert.read_claim(str(out) + ".claim.json", net, rg)
    res, _ = cert.check_cover_parallel(net, rg, tree, st, 1, base=base, claim=claim)
    assert res.ok, res.failures[:3]
    big = dataclasses.replace(rg, dev_off={("M1", "dvt0"): ("const", Fraction(3, 100))})
    res2, _ = cert.check_cover_parallel(net, big, tree, st, 1, base=base, claim=claim)
    assert not res2.ok


@pytest.mark.deprecated_pyref
def test_structure_and_refusals(tmp_path):
    net, rg = load(tmp_path, "ota5_unity", OFFS)
    assert check.plain_vals(net, rg)
    assert not check.plain_vals(*load(tmp_path, "ota5_unity", ""))
    # a gain spec with offsets: allowed since the gain check with offsets (spec §16.9,
    # `gain_x_vals`); a leaf without gain data is still refused, for that reason
    ng, rgg = load(tmp_path, "ota5_unity_gain", OFFS, deck="ota5_unity")
    leaf = check.Leaf(box=check.root_box(ng, rgg), c0=[0] * len(ng.nodes),
                      S=[[0] * (len(rgg.param_names) + 1) for _ in ng.nodes],
                      C=[[0] * len(ng.nodes) for _ in ng.nodes], w=[1] * len(ng.nodes),
                      regions={e.name: "sat" for e in ng.mos})
    assert check.gain_x_vals(ng, rgg) == ""
    why, _ = check.leaf_structure(ng, rgg, leaf, check.Settings())
    assert why == "the ranges file has [spec.gain] but the leaf has no gain data"
    # states with an offset: structure
    nl, rgl = load(tmp_path, "cmos_latch", "\n[devices.MN1]\ndvt0 = [-0.005, 0.005]\n")
    res = states.check_states(nl, rgl, {"leaves": []})
    assert not res.ok and res.failed == "structure" and "spec §16" in res.reason
