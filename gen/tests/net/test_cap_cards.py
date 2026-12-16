"""Capacitor (C) cards in the deck reader, the silk front end, the Lean emitter and `prove`
(frequency stage S1 front end): exact values in farads, ignored by the DC problem, emitted as
`.cap`; zero or negative capacitance and a node held only by capacitors are rejected."""
import pathlib

import pytest

from net import lean_emit, netlist, numeric, prove, ranges, silk_import, vectors
from net.netlist import NetlistError

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
needs_silk = pytest.mark.skipif(not silk_import.available(),
                                reason="no silk interpreter (set SILK_PYTHON)")
OTA = (SPECS / "ota5_unity.sp").read_text()
CAPS = "Cc   A   OUT 1.5p\nCL   OUT 0   2p\nCv   vcm OUT 10f\n"


def with_caps(text=OTA, caps=CAPS):
    return text.replace("\n.end", "\n" + caps + ".end")


def test_c_cards_load_exactly_and_change_nothing_at_dc():
    rg = ranges.load(SPECS / "ota5_unity.toml")
    a = netlist.parse(with_caps(), "x.sp", rg.models)
    b = netlist.parse(OTA, "y.sp", rg.models)
    cs = {e.name: e for e in a.elements if e.kind == "C"}
    assert cs["Cc"].value == (3, 2 * 10**12) and cs["Cc"].terminals == ("A", "OUT")
    assert cs["CL"].value == (1, 5 * 10**11) and cs["Cv"].value == (1, 10**14)
    assert a.nodes == b.nodes
    p = numeric.nominal_params(b, rg)
    xa = numeric.solve(a, rg, p)
    xb = numeric.solve(b, rg, p)
    assert list(xa) == list(xb)


@pytest.mark.parametrize("card,msg", [
    ("C1 A OUT 0", "capacitance must be positive"),
    ("C1 A OUT -1p", "capacitance must be positive"),
    ("C1 A A 1p", "both terminals on the same node"),
    ("C1 A OUT", "C card needs two nodes and one value"),
])
def test_bad_c_cards(card, msg):
    with pytest.raises(NetlistError, match=msg):
        netlist.parse(with_caps(caps=card + "\n"))


def test_node_held_only_by_capacitors_is_floating():
    # X touches two capacitors and nothing else: no DC path
    with pytest.raises(NetlistError, match=r"node X is floating .*capacitors are open circuits"):
        netlist.parse(with_caps(caps="C1 A X 1p\nC2 X 0 1p\n"))
    # Z: one resistor and one capacitor (a nulling-resistor node): still rejected, as a node
    # with one DC element was before (capacitors do not count)
    with pytest.raises(NetlistError, match=r"node Z is floating"):
        netlist.parse(with_caps(caps="Rz Z OUT 1k\nCc A Z 1p\n"))


def test_lean_inputs_emit_cap_and_read_back():
    rg = ranges.load(SPECS / "ota5_unity.toml")
    net = netlist.parse(with_caps(), "x.sp", rg.models)
    text = vectors.lean_inputs(net, rg)
    assert '.cap "Cc" (.free 0) (.free 2) (3 / 2000000000000 : Rat)' in text
    assert '.cap "CL" (.free 2) .gnd (1 / 500000000000 : Rat)' in text
    assert '.cap "Cv" (.rail 1) (.free 2) (1 / 100000000000000 : Rat)' in text


@needs_silk
def test_silk_cross_checks_c_cards(tmp_path):
    p = tmp_path / "d.sp"
    p.write_text(with_caps())
    a = silk_import.load(p)
    assert a == netlist.load(p)
    assert [e.name for e in a.elements if e.kind == "C"] == ["Cc", "CL", "Cv"]


def test_prove_with_c_cards_round_trips(tmp_path):
    """A deck with C cards proves (the DC problem is the deck's without them), the module
    carries the `.cap` elements, the round trip reads them back and `--check` is current."""
    p = tmp_path / "ota5_cl.sp"
    p.write_text(with_caps())
    out = tmp_path / "Ota5Cl.lean"
    assert prove.main([str(p), str(SPECS / "ota5_unity.toml"), "-o", str(out), "--jobs", "1",
                       "--work", str(tmp_path / "w")]) == 0
    text = out.read_text()
    assert text.count(".cap ") == 3
    canon = lean_emit.read_lean(text).splitlines()
    assert {"Cc A OUT 0.0000000000015", "CL OUT 0 0.000000000002",
            "Cv vcm OUT 0.00000000000001"} <= set(canon)
    assert prove.main(["--check", str(out)]) == 0
