"""Dead-state kind (spec §15): the Python mirror of NetCheck.Dead, the candidate search, the
module emitter and its currency check, and the axiom audit's dead kinds."""
import importlib.util
import pathlib
from fractions import Fraction

import pytest

from net import dead, states_search

# DEPRECATED: unit tests of the Python integer checker (user ruling 2026-12-14; docs/usage.md, Exit codes);
# they call the checker directly and decide nothing about a shipped result
pytestmark = pytest.mark.deprecated_pyref

ROOT = pathlib.Path(__file__).resolve().parents[3]
BM_SP, BM_TOML = ROOT / "specs/net/beta_mult.sp", ROOT / "specs/net/beta_mult.toml"
BMS_SP = ROOT / "specs/net/beta_mult_startup.sp"
BM_DC = ROOT / "AnalogLeanCerts/BetaMult.lean"
Z = ("const", Fraction(0))


def _bm():
    net, rg = states_search.load(str(BM_SP), str(BM_TOML))
    return (net, rg) + dead.lean_shape(net, rg)


def _ca():
    spec = importlib.util.spec_from_file_location("check_cert_axioms",
                                                  ROOT / "scripts" / "check_cert_axioms.py")
    ca = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ca)
    return ca


def test_beta_mult_dead_point_found_and_accepted():
    _, _, N, R, srcs = _bm()
    assert srcs == ["vdd"]
    cand, k, _ = dead.search(N, R)
    assert cand == [Z, ("ext", 0), Z] and k == 1            # spec §15.5's rule, first try
    assert dead.check_dead(N, R, cand) == (True, None)


def test_rejected_candidates_name_the_first_failure():
    _, _, N, R, _ = _bm()
    ok, why = dead.check_dead(N, R, [("const", Fraction(1, 2)), ("ext", 0), Z])
    assert not ok and why.startswith("M1: not off")           # gate drive 0.5 V > vt lower bound
    ok, why = dead.check_dead(N, R, [Z, ("ext", 0), ("const", Fraction(1, 10))])
    assert not ok and why == "R1: resistor ends at different values"   # M2 stays off (gate 0)
    ok, why = dead.check_dead(N, R, [Z, ("ext", 0)])
    assert not ok and why.startswith("candidate length")


def test_resistor_and_current_source_items():
    _, _, N, R, _ = _bm()
    N2 = dead.LNet(N.n, N.r, N.node_names, N.rails, N.kappa, N.T0,
                   [e for e in N.elems if e[0] == "res"])
    assert not dead.check_dead(N2, R, [Z, ("ext", 0), ("const", Fraction(1, 10))])[0]
    N3 = dead.LNet(N.n, N.r, N.node_names, N.rails, N.kappa, N.T0,
                   N.elems + [("isrc", "I1", ("free", 0), ("gnd",), ("const", Fraction(1)))])
    ok, why = dead.check_dead(N3, R, [Z, ("ext", 0), Z])
    assert not ok and why == "I1: current source value is not 0"


def test_table_lengths_and_empty_ranges_rejected():
    _, _, N, R, _ = _bm()
    cand = [Z, ("ext", 0), Z]
    no_rail = dead.LNet(N.n, N.r, N.node_names, [], N.kappa, N.T0, N.elems)
    ok, why = dead.check_dead(no_rail, R, cand)
    assert not ok and why.startswith("table length: rails")
    short = dead.LNet(N.n, N.r, N.node_names[:2], N.rails, N.kappa, N.T0, N.elems)
    assert dead.check_dead(short, R, cand)[1].startswith("table length: nodeNames")
    R2 = dead.LRanges(R.proc, (R.T[1], R.T[0]), R.ext)
    assert dead.check_dead(N, R2, cand)[1].startswith("an interval of the ranges is empty")


def test_apart_dc_against_beta_mult_spec():
    _, _, N, R, _ = _bm()
    _, _, wins = dead.read_dc(BM_DC)
    assert len(wins) == 3 and wins[2][0] > 0                  # S window above 0 V
    assert dead.apart_dc(R, wins, [Z, ("ext", 0), Z])
    inside = [("const", (lo + hi) / 2) for lo, hi in wins]
    assert not dead.apart_dc(R, wins, inside)


def test_startup_deck_has_no_all_off_point():
    rc, lines, mod = dead.build(str(BMS_SP), str(BM_TOML), None)
    assert rc == 5 and mod is None          # falsify.EXIT_NO_DEAD: evidence of no dead state
    assert lines[0].startswith("no all-off DC point found (17 candidates tried")


def test_module_currency_and_tamper(tmp_path):
    out = tmp_path / "BetaMultDead.lean"
    rc, lines, mod = dead.build(str(BM_SP), str(BM_TOML), str(out), str(BM_DC))
    assert rc == 0 and out.read_text() == mod
    assert "theorem two_states :" in mod and "native_decide\n" not in mod.split("-/", 1)[1]
    assert dead.lean_check(out) == []
    out.write_text(mod.replace("[.const (0 / 1 : Rat), .ext 0,", "[.const (1 / 2 : Rat), .ext 0,"))
    assert dead.lean_check(out) == ["the module differs from its regeneration (edited, or a "
                                    "generator change)"]
    out.write_text(mod.replace("netlist: specs/net/beta_mult.sp sha256 9", "netlist: specs/net/beta_mult.sp sha256 8"))
    assert "changed" in dead.lean_check(out)[0]


def test_with_dc_rejects_another_deck(tmp_path):
    rc, lines, _ = dead.build(str(BM_SP), str(BM_TOML), str(tmp_path / "X.lean"),
                              str(ROOT / "AnalogLeanCerts/Ota5Unity.lean"))
    assert rc == 1 and "differ" in lines[0]


def test_audit_dead_kinds(tmp_path):
    ca = _ca()
    rc, _, pair = dead.build(str(BM_SP), str(BM_TOML), str(tmp_path / "BetaMultDead.lean"),
                             str(BM_DC), write=False)
    rc2, _, solo = dead.build(str(BM_SP), str(BM_TOML), str(tmp_path / "BetaMultDead.lean"),
                              write=False)
    assert rc == rc2 == 0
    assert ca.kind_of(pair) == "deadpair" and ca.kind_of(solo) == "dead"
    for t in (pair, solo):
        assert ca.shape_problems("BetaMultDead", t, ca.kind_of(t)) == []
        assert ca.binder_problems("BetaMultDead", t) == []
    weak = pair.replace("Net.MeetsSpec BetaMult.netlist BetaMult.spec p v ∧ ", "")
    assert any("not the deadpair form" in p for p in ca.shape_problems("M", weak, "deadpair"))
    std = "propext, Classical.choice, Quot.sound"
    nat = "BetaMult.checked._native.native_decide.ax_1_2"
    k = {"BetaMultDead": ca.dead_kind("BetaMult")}
    good = (f"'BetaMultDead.dead' depends on axioms: [{std}]\n"
            f"'BetaMultDead.two_states' depends on axioms: [{std}, {nat}]\n")
    assert ca.check(good, ["BetaMultDead"], k) == []
    bad = (f"'BetaMultDead.dead' depends on axioms: [{std}, {nat}]\n"
           f"'BetaMultDead.two_states' depends on axioms: [{std}]\n")
    assert len(ca.check(bad, ["BetaMultDead"], k)) == 2
    assert ca.check(f"'S.dead' depends on axioms: [{std}]\n", ["S"], {"S": ca.KINDS["dead"]}) == []
    own = "S.dchecked._native.native_decide.ax_1_1"
    assert ca.check(f"'S.dead' depends on axioms: [{std}, {own}]\n", ["S"],
                    {"S": ca.KINDS["dead"]}) == [f"S.dead: unexpected axioms {own}"]


def test_vectors_and_module_current():
    assert (ROOT / "NetCheckTests/Dead.lean").read_text() == dead.vectors_file()
    assert dead.lean_check(ROOT / "AnalogLeanCerts/BetaMultDead.lean") == []


# ---------------------------------------------------------------- with branches (checkDeadX)

PT_SP, PT_TOML = ROOT / "specs/net/ptat_diode.sp", ROOT / "specs/net/ptat_diode.toml"
VDD = ("ext", 0)


def _pt():
    net, rg = dead.load(str(PT_SP), str(PT_TOML))
    return (net, rg) + dead.lean_shape(net, rg)


def test_ptat_dead_point_with_diodes():
    """PTAT cell (diodes D1-D3, spec §17): the rule candidate passes checkDeadX's mirror."""
    _, _, N, R, srcs = _pt()
    assert not N.plain and [d[0] for d in N.diodes] == ["D1", "D2", "D3"] and srcs == ["vdd"]
    cand, k, _ = dead.search(N, R)
    assert cand == [VDD] + [Z] * 6 and k == 1
    assert dead.check_dead_x(N, R, cand) == (True, None)


def test_dead_x_first_failures():
    _, _, N, R, _ = _pt()
    dpt = [VDD] + [Z] * 6
    a = [VDD, Z, Z, ("const", Fraction(1, 2)), Z, Z, Z]
    assert dead.check_dead_x(N, R, a) == (False, "D1: diode ends at different values")
    four = dead.dataclasses_replace(N, diodes=[("D1", ("free", 3), ("gnd",), False)])
    assert dead.check_dead_x(four, R, dpt) == (False, "D1: diode values not of the Shockley "
                                                      "shape (shockleyDio.valsOk)")
    offs = dead.dataclasses_replace(N, vtoff=True)
    assert dead.check_dead_x(offs, R, dpt)[1].startswith("vt0 offsets")
    m = [VDD, ("const", Fraction(1)), Z, Z, Z, Z, Z]          # X = 1 V: M3 conducts
    assert dead.check_dead_x(N, R, m)[1].startswith("M3: not off")


def test_ranged_resistor_branch(tmp_path):
    net, rg = dead.ranged_beta_mult(tmp_path)
    N, R, _ = dead.lean_shape(net, rg)
    assert [x[0] for x in N.resx] == ["R1"] and all(e[1] != "R1" for e in N.elems)
    assert dead.check_dead_x(N, R, [Z, VDD, Z]) == (True, None)
    assert dead.check_dead_x(N, R, [Z, VDD, ("const", Fraction(1, 10))]) == (
        False, "R1: ranged resistor ends at different values")


def test_vt0_offsets_refused(tmp_path):
    toml = tmp_path / "off.toml"
    toml.write_text(BM_TOML.read_text() + "\n[devices.M2]\ndvt0 = [-0.003, 0.003]\n")
    from net import netlist
    with pytest.raises(netlist.NetlistError, match="vt0 offsets"):
        dead.load(str(BM_SP), str(toml))


def test_ptat_module_kind_audit_and_float_check(tmp_path):
    ca = _ca()
    out = tmp_path / "PtatDiodeDead.lean"
    rc, lines, mod = dead.build(str(PT_SP), str(PT_TOML), str(out))
    assert rc == 0 and out.read_text() == mod
    assert ("theorem dchecked : NetCheck.Dev.checkDeadX NetCheck.Dev.level1tD NetCheck.Dev.shockleyDio "
            "netlist ranges\n    cand = true" in mod)
    assert "NetSound.checkDeadX_soundM NetSound.level1tContractD NetSound.shockleyContractDioD" in mod
    assert "clamped Shockley law" in mod and "leakage currents" in mod
    assert ca.kind_of(mod) == "deadx"
    assert ca.shape_problems("PtatDiodeDead", mod, "deadx") == []
    assert ca.binder_problems("PtatDiodeDead", mod) == []
    assert dead.lean_check(out) == []
    bad, lines = dead.float_check(out)
    assert bad == [] and "max |F| = 0 µA" in lines[0]
    # the statement is pinned: another diode model, or a dropped conjunct, fails the template
    other = mod.replace("Net.IsDCSolutionX Net.level1tModel Net.Dev.Shockley.model",
                        "Net.IsDCSolutionX Net.level1tModel Net.Dev.Other.model")
    assert any("not the deadx form" in p for p in ca.shape_problems("M", other, "deadx"))
    weak = mod.replace(" ∧\n        Net.OffAtM Net.level1tModel netlist p 0 (Net.candPt cand p)", "")
    assert any("not the deadx form" in p for p in ca.shape_problems("M", weak, "deadx"))
    voff = mod.replace("  diodes := [", "  vtOff := [.const 0]\n  diodes := [", 1)
    assert any("sets vtOff" in p for p in ca.shape_problems("M", voff, "deadx"))
    # a plain dead module may not carry diodes
    assert any("sets diodes" in p for p in ca.shape_problems("M", mod, "dead"))
    std = "propext, Classical.choice, Quot.sound"
    assert ca.check(f"'P.dead' depends on axioms: [{std}]\n", ["P"], {"P": ca.KINDS["deadx"]}) == []


def test_ptat_with_dc_refused(tmp_path):
    """--with-dc on a deck with diodes needs `prove`'s dcx module (test_dcx.py has the pair)."""
    rc, lines, _ = dead.build(str(PT_SP), str(PT_TOML), str(tmp_path / "X.lean"), str(BM_DC))
    assert rc == 1 and "not a DC module of a deck with diodes" in lines[0]


def test_deadpair_header_names_the_native_dependency():
    """A module with `two_states` says it rests on the DC module's
    native_decide evaluation, and why it has no ∃p conjunct of its own."""
    text = (ROOT / "AnalogLeanCerts" / "BetaMultDead.lean").read_text()
    head = text.split("-/", 1)[0]
    assert "`two_states` rests on `BetaMult.dc`, hence on the native_decide evaluation of " \
           "`BetaMult.checked`" in head
    assert "(no native_decide in this module)" not in head
    assert "Not vacuous: `dead` proves the same ranges non-empty." in " ".join(text.split())


def test_two_states_names_the_dead_point():
    """Every dead-pair module's `two_states` states that the second
    solution IS the candidate point its docstring describes."""
    for name in ("BetaMultDead", "BetaMultLinDead", "PtatDiodeDead"):
        text = (ROOT / "AnalogLeanCerts" / f"{name}.lean").read_text()
        thm = text.split("theorem two_states :", 1)[1].split(":=", 1)[0]
        assert thm.rstrip().endswith("v' = Net.candPt cand p"), name
        assert "the dead point `Net.candPt cand p` (" in " ".join(text.split()), name


