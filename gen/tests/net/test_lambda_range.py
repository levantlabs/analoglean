"""lambda0 as a ranged external parameter (docs/net-checker-spec.md §4.2, §5.4): loader, parameter
order, the constant path unchanged, exclusions from the gain and [solve] specs, float model, and
a search + integer check end to end with ranged lambda0."""
import argparse
import dataclasses

import numpy as np
import pytest

from net import cert, check, forced, gain, netlist, numeric, ranges, search
from net.ranges import GainSpec, RangesError

from net_certs import SPECS

BASE = (SPECS / "ota5_unity.toml").read_text()


def parse(text):
    return ranges.parse(text)


def with_lam(n="0.08", p="0.10", text=BASE):
    t = text.replace("lambda0 = 0.08            # µm/V; lambda = lambda0 / L", f"lambda0 = {n}")
    t = t.replace("lambda0 = 0.10", f"lambda0 = {p}")
    assert t.count("lambda0 =") == 2
    return t


def test_loader_order_and_names():
    rg = parse(with_lam("[0.072, 0.088]", "[0.09, 0.11]"))
    assert rg.param_names[-2:] == ["lambda0_n", "lambda0_p"]
    assert rg.param_names[7:-2] == rg.deck_sources() == ["vdd", "vcm", "iref"]
    assert rg.lambdas == {"n": "lambda0_n", "p": "lambda0_p"}
    assert rg.process["n"]["lambda0"] is None and rg.process["p"]["lambda0"] is None
    assert rg.sources["lambda0_n"] == ((9, 125), (11, 125))
    only_p = parse(with_lam("0.08", "[0.09, 0.11]"))
    assert only_p.param_names[-1] == "lambda0_p" and "lambda0_n" not in only_p.param_names
    assert only_p.process["n"]["lambda0"] == (2, 25)
    assert only_p.lambda_name("n") is None and only_p.lambda_name("p") == "lambda0_p"


def test_point_range_is_the_constant():
    a, b = parse(with_lam("[0.08, 0.08]", "[0.10, 0.10]")), parse(with_lam())
    assert a.lambdas == {} and a.process == b.process and a.param_names == b.param_names
    assert a.sources == b.sources


@pytest.mark.parametrize("bad,key", [
    (with_lam("[0.09, 0.08]"), "process.n.lambda0"),
    (with_lam("[0.08]"), "process.n.lambda0"),
    (with_lam("\"x\""), "process.n.lambda0"),
    (with_lam("-0.08"), "process.n.lambda0"),
    (with_lam("0.08", "[-0.11, -0.09]"), "process.p.lambda0"),
    (with_lam("[-0.088, -0.072]"), "process.n.lambda0"),
    (with_lam("[-0.01, 0.01]"), "process.n.lambda0"),
    (BASE.replace("[sources.iref]", "[sources.lambda0_n]\nvalue = [1, 2]\n\n[sources.iref]"),
     "sources.lambda0_n"),
])
def test_loader_rejections(bad, key):
    with pytest.raises(RangesError) as e:
        parse(bad)
    assert e.value.key == key


def test_constant_path_unchanged():
    """With constant lambda0 the device constants are today's exact λ = λ0/L."""
    rg = ranges.load(SPECS / "ota5_unity.toml")
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    for e in net.mos:
        lam = check.device_constants(net, rg)[e.name][2]
        l0 = rg.process[e.pol]["lambda0"]
        assert lam == (l0[0] * e.l[1], l0[1] * e.l[0])


def lam_circuit(name="ota5_unity"):
    rg = ranges.load(SPECS / f"{name}_lam.toml")
    return netlist.load(SPECS / f"{name}.sp", models=rg.models), rg


def test_ranged_lambda_is_not_a_deck_source():
    net, rg = lam_circuit()
    netlist.validate_ranges(net, rg)        # lambda0_n/p are not V or I elements: allowed
    assert check.device_constants(net, rg)["M1"][2] is None


def test_gain_and_solve_may_not_name_a_lambda():
    net, rg = lam_circuit()
    g = GainSpec(kind="transfer", min=(1, 1), src="lambda0_n", out="OUT")
    assert "not a V or I element" in gain.spec_structure(net, dataclasses.replace(rg, gain=g))
    rgo = ranges.load(SPECS / "ota5_open_lam.toml")
    neto = netlist.load(SPECS / "ota5_open.sp", models=rgo.models)
    assert forced.structure(neto, rgo) == ""
    for k in ("free", "ref"):
        s = dataclasses.replace(rgo.solve, **{k: "lambda0_p"})
        why = forced.structure(neto, dataclasses.replace(rgo, solve=s))
        assert why and "lambda0_p" in why, why


def test_float_model_reads_lambda_from_the_parameters():
    net, rg = lam_circuit()
    m = numeric.Model(net, rg)
    rgc = ranges.load(SPECS / "ota5_unity.toml")
    mc = numeric.Model(net, rgc)
    pn, xn = numeric.nominal_solution(mc)
    p = np.concatenate([pn, [0.08, 0.10]])          # the lambda coordinates at today's values
    F, J, _, _ = m.eval(xn, p)
    Fc, Jc, _, _ = mc.eval(xn, pn)
    assert np.allclose(F, Fc, rtol=1e-12, atol=1e-15) and np.allclose(J, Jc, rtol=1e-12)
    p2 = p.copy()
    p2[-2] = 0.088
    assert not np.allclose(m.eval(xn, p2)[0], F)


@pytest.mark.deprecated_pyref
def test_search_and_integer_check_with_ranged_lambda(tmp_path):
    net, rg = lam_circuit()
    out = tmp_path / "c.json"
    a = argparse.Namespace(out=str(out), log=None, rule=check.DEFAULT_RULE, aux=True, quad=True,
                           target_extra_mv=1.0, no_theta_column=False, time_cap=300,
                           max_depth=40, jobs=1)
    assert search.main(net, rg, a) == 0
    tree, st, base = cert.read(str(out), net, rg)
    res, _ = cert.check_cover_parallel(net, rg, tree, st, 1, base=base)
    assert res.ok and res.leaves >= 34
    root = check.root_box(net, rg)
    assert len(root) == 12 and root[-2] == (72 * 10**9, 88 * 10**9)


def test_corners_move_both_lambdas_together():
    """One corner bit for lambda0_n and lambda0_p together (ngspice points double; the sampling
    corners keep one bit for the pair)."""
    from net import spicecheck
    rg = ranges.load(SPECS / "ota5_unity_lam.toml")
    rgc = ranges.load(SPECS / "ota5_unity.toml")
    pts, ptc = spicecheck.points(rg), spicecheck.points(rgc)
    assert len(pts) == 2 * len(ptc) - 1 == 129          # 4 process corners (skew included)
    jn, jp = rg.param_names.index("lambda0_n"), rg.param_names.index("lambda0_p")
    lo_n, hi_n = (ranges.to_float(v) for v in rg.sources["lambda0_n"])
    lo_p, hi_p = (ranges.to_float(v) for v in rg.sources["lambda0_p"])
    for label, p in pts[1:]:
        up = label.endswith("lambda0=hi")
        assert (p[jn], p[jp]) == ((hi_n, hi_p) if up else (lo_n, lo_p)), label
    # the constant path's points equal the first half of each process block (lambda0 = lo)
    labs = [lab for lab, _ in pts]
    assert [lab for lab, _ in ptc[1:17]] == [lab[:-len(" lambda0=lo")] for lab in labs[1:17]]
    P = numeric.sample_points(rg, 10000, 1)
    corners = P[:2 ** 11]
    assert all((c[jn] == hi_n) == (c[jp] == hi_p) for c in corners)
    assert {c[jn] for c in corners} == {lo_n, hi_n}
    # constant λ0: the corners are today's (one bit per parameter, itertools order)
    import itertools
    lo = np.array([ranges.to_float(rgc.param_range(nm)[0]) for nm in rgc.param_names])
    hi = np.array([ranges.to_float(rgc.param_range(nm)[1]) for nm in rgc.param_names])
    old = [np.where(np.array(b) == 1, hi, lo) for b in itertools.product([0, 1], repeat=len(lo))]
    assert np.array_equal(numeric.sample_points(rgc, 5000, 1)[:len(old)], np.array(old))


def test_prove_emits_ranged_lambda_module(tmp_path, capsys):
    """`prove` writes `.ext k` for a ranged λ0 with the parameter named, says in the docstring
    that the statement covers every λ0 of the range, and `--check` reads it back current; the
    constant modules keep `.const`."""
    from net import prove
    out = tmp_path / "Lam.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity_lam.toml"), "-o",
                       str(out), "--jobs", "1", "--work", str(tmp_path / "w")]) == 0
    text = out.read_text()
    assert "  techN := ⟨(.ext 3), (1 / 1000 : Rat)⟩  -- lambda0 = external parameter 3 " \
           "(lambda0_n)\n" in text
    assert "  techP := ⟨(.ext 4), (1 / 1000 : Rat)⟩" in text
    doc = " ".join(text.split())
    assert "lambda0 in [0.072, 0.088] µm/V (external parameter 3, `lambda0_n`)" in doc
    assert "so this holds for every lambda0 in that range" in doc
    assert "ext := [" in text and text.count("NetCheck.Ranges 5") == 1
    assert prove.lean_comments_ok(text) == ""
    assert prove.main(["--check", str(out)]) == 0
    const = (prove.ROOT / "AnalogLeanCerts" / "Ota5Unity.lean").read_text()
    assert "techN := ⟨(.const (2 / 25 : Rat)), (1 / 1000 : Rat)⟩\n" in const


def test_zero_lambda0_is_allowed():
    """λ = 0 is a legitimate idealisation: lambda0 = 0 and a range starting at 0 load."""
    rg = parse(with_lam("0", "[0, 0.01]"))
    assert rg.process["n"]["lambda0"] == (0, 1)
    assert rg.sources["lambda0_p"] == ((0, 1), (1, 100))


@pytest.mark.parametrize("lam,n,want", [
    (("0.08", "0.10"), 10000, 2 ** 10),          # 7 process + 3 sources
    (("0.08", "0.10"), 1000, 0),                 # corners do not fit
    (("[0.072, 0.088]", "[0.09, 0.11]"), 10000, 2 ** 11),   # one shared lambda bit
])
def test_corner_count_is_the_real_count(lam, n, want):
    rg = parse(with_lam(*lam))
    assert numeric.corner_count(rg, n) == want
    P = numeric.sample_points(rg, n, 1)
    lo = np.array([ranges.to_float(rg.param_range(nm)[0]) for nm in rg.param_names])
    hi = np.array([ranges.to_float(rg.param_range(nm)[1]) for nm in rg.param_names])
    is_corner = [bool(np.all((p == lo) | (p == hi))) for p in P]
    assert sum(is_corner) == want and all(is_corner[:want])


def test_cli_sample_prints_the_real_corner_count(capsys):
    from net import cli
    cli.main(["sample", str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"), "-n",
              "300"])
    assert "300 samples (0 corners)" in capsys.readouterr().out
