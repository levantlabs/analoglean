"""Float-model-only elements and ranged quantities (design notes (B), (C)): G cards, floating V
sources, [params]/[elements]/[devices] in the ranges file. Read by the netlist reader and the
float model (`cli sample`), refused with one clear line by every checker path."""
import pathlib
from fractions import Fraction

import numpy as np
import pytest

from net import cli, netlist, numeric, pexpr, prove, ranges, spicecheck, states_num
from net.netlist import NetlistError

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
needs_ngspice = pytest.mark.skipif(spicecheck.ngspice_path() is None,
                                   reason="ngspice not installed")

GV = """* gv: common source, VCCS feedback into a floating level shifter
M1 OUT IN S 0 nfet_01v8 W=4 L=1
R1 vdd OUT 20k
RS S 0 2k
Vsh IN B 0.2
R2 B 0 50k
G1 vdd B OUT 0 8u
vdd vdd 0 1.8
.end
"""
BASE = (SPECS / "cmos_latch.toml").read_text().split("[sources.vdd]")[0]
GV_TOML = BASE + """[sources.vdd]
value = [1.75, 1.85]

[sources.Vsh]
value = [0.18, 0.22]

[spec]
margin = 0.02
d_min = 0.02
triode_by_design = []

[models]
nfet_01v8 = { pol = "n" }
pfet_01v8 = { pol = "p" }
"""
MM = """
[params]
a = [-0.003, 0.003]

[elements]
R1 = [19000, 21000]

[devices.M1]
dvt0 = "a + 0.001"
"""


def files(tmp_path, deck=GV, toml=GV_TOML):
    sp, tm = tmp_path / "d.sp", tmp_path / "d.toml"
    sp.write_text(deck)
    tm.write_text(toml)
    rg = ranges.load(tm)
    net = netlist.load(sp, models=rg.models)
    netlist.validate_ranges(net, rg)
    return sp, tm, net, rg


# ---------------------------------------------------------------- expressions

def test_pexpr_parse_evaluate_interval():
    e = pexpr.parse("a - 2*(b + 0.5) * c")
    assert pexpr.names(e) == ["a", "b", "c"]
    v = {"a": Fraction(1), "b": Fraction(1, 2), "c": Fraction(3)}
    assert pexpr.evaluate(e, v.get) == 1 - 2 * 1 * 3
    lo, hi = pexpr.interval(pexpr.parse("a * b - c"), {"a": (-1, 2), "b": (3, 4), "c": (0, 1)}.get)
    assert (lo, hi) == (-5, 8)
    assert pexpr.evaluate(pexpr.parse("-a"), {"a": 2}.get) == -2
    for bad in ("a / b", "a +", "(a", "", "a b"):
        with pytest.raises(pexpr.ExprError):
            pexpr.parse(bad)


# ---------------------------------------------------------------- ranges file

def test_ranges_params_elements_devices(tmp_path):
    rg = files(tmp_path, toml=GV_TOML + MM)[3]
    assert rg.vars == ["a", "g.R1"]
    assert rg.param_names[-2:] == ["a", "g.R1"]           # after the sources
    assert rg.deck_sources() == ["vdd", "Vsh"]
    lo, hi = (Fraction(*q) for q in rg.param_range("g.R1"))
    assert (lo, hi) == (Fraction(10**6, 21000), Fraction(10**6, 19000))   # µS
    assert rg.elem_g == {"R1": ("var", "g.R1")}
    assert rg.dev_off[("M1", "dvt0")] == pexpr.parse("a + 0.001")
    assert rg.uses_expressions()
    assert not ranges.load(SPECS / "ota5_unity.toml").uses_expressions()


@pytest.mark.parametrize("extra,msg", [
    ('[devices.M1]\nvt0 = [0, 1]\n', "unknown key"),
    ('[devices.M1]\ndvt0 = "zz + 1"\n', "unknown names"),
    ('[devices.M1]\ndvt0 = "a / 2"\n', "only"),
    ('[elements]\nC1 = [1, 2]\n', "only resistor"),
    ('[elements]\nR1 = [0, 2]\n', "positive"),
    ('[params]\nvdd = [0, 1]\n', "already used"),
])
def test_ranges_rejections(tmp_path, extra, msg):
    with pytest.raises(ranges.RangesError, match=msg):
        ranges.parse(GV_TOML + "\n[params]\na = [0, 1]\n" * ("[params]" not in extra) + extra)


def test_validate_names_the_elements(tmp_path):
    for extra, msg in (("[elements]\nR9 = [1, 2]\n", "not an R element"),
                       ("[devices.R1]\ndvt0 = [0, 0.001]\n", "not a MOS")):
        with pytest.raises(NetlistError, match=msg):
            files(tmp_path, toml=GV_TOML + extra)


# ---------------------------------------------------------------- reader

def test_reader_g_and_floating_v(tmp_path):
    net = files(tmp_path)[2]
    g = net.element("G1")
    assert g.kind == "G" and g.terminals == ("vdd", "B", "OUT", "0") and g.value == (8, 1)
    assert net.element("Vsh").kind == "VF"
    assert net.deps == {"IN": ("B", "Vsh", 1)}           # V(IN) = V(B) + 0.2
    assert net.nodes == ["OUT", "S", "B"]                 # IN is no unknown
    assert netlist.resolve(net, "IN") == ("B", [("Vsh", 1)])
    assert "not yet in the checker" in netlist.checker_support(net)
    for name in ("ota5_unity", "cmos_latch", "beta_mult", "latch"):
        rg = ranges.load(SPECS / f"{name}.toml")
        assert netlist.checker_support(netlist.load(SPECS / f"{name}.sp", rg.models), rg) is None


@pytest.mark.parametrize("cards,msg", [
    ("V1 A B 0.1\nV2 B A 0.2\n", "loop of voltage sources"),
    ("V1 vdd 0 1.8\nV2 vdd 0 1.0\n", "already fixed"),
    ("V1 A vdd 0.1\nV2 A 0 0.2\n", "already held by voltage sources"),
    ("V1 A B 0.1\nV2 C D 0.2\nV3 A C 0.3\nR4 C 0 1k\nR5 D 0 1k\n",
     "already fixed by other voltage sources"),
    ("G1 A A B 0 1m\n", "output terminals"),
    ("G1 A 0 B 1m\n", "G card needs"),
])
def test_reader_rejections(cards, msg):
    text = "* t\nR1 A 0 1k\nR2 B 0 1k\nR3 A B 1k\n" + cards + ".end\n"
    if "vdd" in cards and "V1 vdd" not in cards:
        text = text.replace(".end", "vdd vdd 0 1.8\n.end")
    with pytest.raises(NetlistError, match=msg):
        netlist.parse(text)


def test_chain_of_floating_sources_to_a_rail():
    net = netlist.parse("* t\nV1 A B 0.1\nV2 B vdd -0.3\nR1 A 0 1k\nR2 B 0 1k\nvdd vdd 0 1.8\n"
                        ".end\n")
    assert net.nodes == []
    assert netlist.resolve(net, "A") == ("vdd", [("V1", 1), ("V2", 1)])


# ---------------------------------------------------------------- float model

def test_jacobian_matches_finite_differences(tmp_path):
    _, _, net, rg = files(tmp_path, toml=GV_TOML + MM)
    m = numeric.Model(net, rg)
    p = numeric.sample_points(rg, 3, 1)[-1]
    x = np.array([1.2, 0.05, 0.5])
    F, J, _, _ = m.eval(x, p)
    for k in range(3):
        e = np.zeros(3)
        e[k] = 1e-7
        col = (m.F(x + e, p) - m.F(x - e, p)) / 2e-7
        assert np.allclose(J[:, k], col, rtol=1e-6, atol=1e-6), k


def test_offset_and_ranged_resistor_act(tmp_path):
    _, _, net, rg = files(tmp_path, toml=GV_TOML + MM)
    m = numeric.Model(net, rg)
    p = np.array([(Fraction(*rg.param_range(n)[0]) + Fraction(*rg.param_range(n)[1])) / 2
                  for n in rg.param_names], float)
    ja, jg = rg.param_names.index("a"), rg.param_names.index("g.R1")
    assert m.vt0(m.devs[0], p) == pytest.approx(p[rg.param_names.index("n.vt0")] + 0.001)
    x = numeric.newton(m, [1.2, 0.05, 0.5], p)
    q = p.copy()
    q[ja] += 0.002
    q[jg] *= 1.05
    y = numeric.newton(m, x, q)
    assert x is not None and y is not None and abs(y[0] - x[0]) > 1e-3
    # the states multistart residual is the same function
    assert np.allclose(states_num.residual(m, y, q), m.F(y, q), atol=1e-9)


@needs_ngspice
def test_float_model_equals_ngspice(tmp_path):
    sp, _, net, rg = files(tmp_path, toml=GV_TOML + MM)
    exe = spicecheck.ngspice_path()
    m = numeric.Model(net, rg)
    worst = 0.0
    for _, p in spicecheck.points(rg)[:5]:
        vs = spicecheck.run_ngspice(spicecheck.deck(GV, rg, p), exe)
        x = numeric.newton(m, [vs[nd.lower()] for nd in net.nodes], p)
        worst = max([worst] + [abs(vs[nd.lower()] - m.volt(x, p, nd))
                               for nd in net.nodes + list(net.deps)])
    assert worst < 1e-8, worst            # measured 1.7e-9 V (beta_mult, ranged R1)


# ---------------------------------------------------------------- refusals

def test_sample_runs_and_checker_paths_refuse(tmp_path, capsys):
    sp, tm, _, _ = files(tmp_path, toml=GV_TOML + MM)
    assert cli.main(["sample", str(sp), str(tm), "-n", "20"]) == 0
    capsys.readouterr()
    for cmd in ("search", "check", "claim"):
        with pytest.raises(SystemExit) as e:
            cli.main([cmd, str(sp), str(tm)])
        assert "not yet in the checker" in str(e.value.code)
    for cmd, extra in (("states", ["-o", str(tmp_path / "c")]), ("dead", [])):
        assert cli.main([cmd, str(sp), str(tm)] + extra) == 2
        assert "not yet in the checker" in capsys.readouterr().err
    out = tmp_path / "X.lean"
    assert prove.main([str(sp), str(tm), "-o", str(out), "--no-falsify"]) == 1
    assert "not yet in the checker" in capsys.readouterr().out and not out.exists()


def test_ranged_quantities_alone_are_refused(tmp_path, capsys):
    """A plain deck (checker elements only) with a [devices] offset is refused too."""
    sp = SPECS / "cmos_latch.sp"
    tm = tmp_path / "l.toml"
    tm.write_text((SPECS / "cmos_latch.toml").read_text() + "\n[devices.MN1]\ndvt0 = [-0.005, 0.005]\n")
    assert cli.main(["states", str(sp), str(tm), "-o", str(tmp_path / "c")]) == 2
    assert "[devices]" in capsys.readouterr().err
