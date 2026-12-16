"""DC modules of decks with diodes (kind `dcx`; spec §16.6, §17.6a): `prove` writes the DC check
with extra branches (`NetCheck.Dev.checkCertX level1t shockleyDio`) and the theorem over
`Net.IsDCSolutionX Net.level1tModel Net.Dev.Shockley.model` by
`NetSound.checkCertX_soundM_nonvacuous`; the front end reads D cards; the round trip, `--check`,
the axiom audit's kind and shape, the value audit's diode values and the ngspice diode card."""
import math
import sys
from fractions import Fraction

import numpy as np
import pytest

from net import lean_emit, netlist, numeric, prove, ranges, silk_import, spicecheck
from net.netlist import NetlistError

from net_certs import SPECS

ROOT = SPECS.parents[1]

sys.path.insert(0, str(ROOT / "scripts"))
import check_cert_axioms as ca          # noqa: E402
import check_cert_values as cv          # noqa: E402

DECK = (SPECS / "ptat_diode.sp").read_text()
TOML = (SPECS / "ptat_diode.toml").read_text()
SLICE = TOML.replace("lo_c = -40", "lo_c = 25").replace("hi_c = 125", "hi_c = 30")


def inputs(tmp_path, toml=SLICE):
    deck, rg = tmp_path / "ptat.sp", tmp_path / "ptat.toml"
    deck.write_text(DECK)
    rg.write_text(toml)
    return deck, rg


def test_front_end_reads_d_cards(tmp_path):
    deck, _ = inputs(tmp_path)
    net, ignored = silk_import.load_internal(deck)
    assert [e.name for e in net.diodes] == ["D1", "D2", "D3"]
    assert net.element("D2").value == (8, 1) and net.element("D2").model == "dq"
    assert net == netlist.load(deck, models=ranges.parse(TOML).models)
    _, _, note = silk_import.load_with_report(deck, second_reader="auto")
    assert "D cards" in note
    with pytest.raises(NetlistError, match="D cards"):
        silk_import.load_with_report(deck, second_reader="require")
    bad = tmp_path / "bad.sp"
    bad.write_text(DECK.replace("D2 C  0  dq 8", "D2 C  0  dq 8 9"))
    with pytest.raises(NetlistError, match="D card needs"):
        silk_import.load_internal(bad)


def test_only_a_plain_dc_module_takes_diodes(tmp_path):
    net = netlist.parse(DECK, "<ptat>", models=ranges.parse(TOML).models)
    rg = ranges.parse(TOML)
    assert prove.dcx_ok(rg)
    assert netlist.checker_support(net, rg, diodes=True) is None
    assert "D1, D2, D3" in netlist.checker_support(net, rg)
    gain = TOML.replace("[models]", '[spec.gain]\nbreak = "M4.g"\nmin = 10\n\n[models]')
    assert not prove.dcx_ok(ranges.parse(gain))
    deck, toml = inputs(tmp_path, gain)
    out = tmp_path / "P.lean"
    assert prove.main([str(deck), str(toml), "-o", str(out)]) != 0
    assert not out.exists()


@pytest.fixture(scope="module")
def module(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("dcx")
    deck, toml = inputs(tmp)
    out = tmp / "PtatSlice.lean"
    assert prove.main([str(deck), str(toml), "-o", str(out), "--jobs", "1", "--work",
                       str(tmp / "w"), "--no-falsify"]) == 0
    return out


def test_prove_writes_a_dcx_module(module):
    text = module.read_text()
    assert "theorem checked : NetCheck.Dev.checkCertX NetCheck.Dev.level1t " \
           "NetCheck.Dev.shockleyDio netlist ranges spec cert = true" in text
    assert "Net.IsDCSolutionX Net.level1tModel Net.Dev.Shockley.model netlist p v" in text
    assert ("NetSound.checkCertX_soundM_nonvacuous NetSound.level1tContract netlist ranges "
            "spec cert checked") in text
    assert "import AnalogLean.Net.Dev.LeafX" in text and "diodes := [" in text
    canon = lean_emit.read_lean(text).splitlines()
    assert sum(ln.startswith(".diode ") for ln in canon) == 3
    assert any(ln.startswith(".diode D2 C 0 ") and ln.endswith(" 2.07944154168")
               for ln in canon)                                   # ln 8 at 1e-12
    assert prove.main(["--check", str(module)]) == 0


def test_axiom_audit_kind_and_shape(module):
    text = module.read_text()
    assert ca.kind_of(text) == "dcx"
    assert ca.shape_problems("PtatSlice", text, "dcx") == []
    assert ca.binder_problems("PtatSlice", text) == []
    # the same netlist under a plain DC kind is refused (diodes), as is a second diodes field
    plain = text.replace("NetCheck.Dev.checkCertX NetCheck.Dev.level1t NetCheck.Dev.shockleyDio",
                         "NetCheck.checkCert")
    assert any("sets diodes" in p for p in ca.shape_problems("P", plain, ca.kind_of(plain)))
    twice = text.replace("  diodes := [", "  diodes := []\n  diodes := [", 1)
    assert any("twice" in p for p in ca.shape_problems("P", twice, "dcx"))
    weak = text.replace("Net.MeetsSpecX Net.level1tModel", "Net.MeetsSpecM Net.level1tModel", 1)
    assert ca.shape_problems("P", weak, "dcx")


def test_value_audit_diodes(tmp_path):
    for x in (Fraction(1, 10**11), Fraction(8), Fraction(37, 3)):
        for mode in ("near", "down", "up"):
            assert cv.ln_d(x, mode) == ranges.ln_at_d(x, mode)
    deck, toml = inputs(tmp_path)
    e = cv.expected(deck, toml)["netlist"].line
    dio = e.split("diodes=")[1]
    assert dio.startswith("[D1:f3:g:[c-5065687204587/200000000000,c3/1,c16021766340/1380649,")
    assert ",c25993019271/12500000000]" in dio                     # D2: ln 8
    toml.write_text(SLICE.replace("is0_ua = 1e-11 ", "is0_a = [1e-17, 4e-17] "))
    ex = cv.expected(deck, toml)
    rg = ranges.load(toml)
    lo, hi = rg.sources["lnis_dq"]
    assert ex["ranges"].endswith(f"[{cv.qs(Fraction(*lo))},{cv.qs(Fraction(*hi))}]]")
    assert ex["netlist"].line.count(":[e1,") == 3


def test_ngspice_diode_card_is_the_float_law():
    """The `.model d` card at a point (temperature baked into IS and N, ngspice at TNOM) gives
    the float law's current: area·IS·(exp(V/(N·Vt_nom)) − 1) A = the law's µA × 1e-6."""
    net = netlist.parse(DECK, "<ptat>", models=ranges.parse(TOML).models)
    rg = ranges.parse(TOML)
    m = numeric.Model(net, rg)
    p = numeric.nominal_params(net, rg)
    vt_nom = spicecheck.TNOM_K / spicecheck.Q_OVER_K
    for T in (233.15, 300.15, 398.15):
        p[m.jT] = T
        card = spicecheck.diode_card("dq", rg, dict(zip(rg.param_names, p)), T,
                                     float(Fraction(*rg.t0)))
        kv = dict(t.split("=") for t in card.split()[3:])
        is_a, n = float(kv["is"]), float(kv["n"])
        for dio, area in zip(m.dio, (1, 8, 1)):
            for v in (0.3, 0.6, 0.75):
                I, _ = m.diode(dio, v, p)
                assert area * is_a * math.expm1(v / (n * vt_nom)) == pytest.approx(I * 1e-6,
                                                                                  rel=1e-9)
    text = spicecheck.deck(DECK, rg, list(next(iter(spicecheck.points(rg)))[1]))
    assert "D2 C 0 dq area=8" in text and ".model dq d is=" in text


def test_dead_pair_over_a_dcx_module(module, tmp_path):
    """`cli dead --with-dc` on a deck with diodes and its `dcx` DC module: kind `deadpairx`, the
    DC module's netlist, ranges and spec, `two_states` by `NetSound.two_states_ofX`; a DC module
    of another kind is refused."""
    from net import dead
    deck, toml = module.parent / "ptat.sp", module.parent / "ptat.toml"
    out = tmp_path / "PtatSliceDead.lean"
    rc, lines, text = dead.build(str(deck), str(toml), str(out), str(module), write=False)
    assert rc == 0, lines
    assert ca.kind_of(text) == "deadpairx"
    assert ca.shape_problems("PtatSliceDead", text, "deadpairx") == []
    assert "import AnalogLeanCerts.PtatSlice" in text and "def netlist" not in text
    assert ("NetSound.two_states_ofX NetSound.level1tContractD NetSound.shockleyContractDioD "
            "(fun p hp => (PtatSlice.dc.2 p hp).imp fun _ h => ⟨h.1, h.2.1⟩) dchecked achecked"
            ) in text
    other = tmp_path / "Other.lean"
    other.write_text(module.read_text().replace("NetCheck.Dev.checkCertX NetCheck.Dev.level1t "
                                                "NetCheck.Dev.shockleyDio", "NetCheck.checkCert"))
    rc, lines, _ = dead.build(str(deck), str(toml), str(out), str(other), write=False)
    assert rc == 1 and "not a DC module of a deck with diodes" in lines[0]
