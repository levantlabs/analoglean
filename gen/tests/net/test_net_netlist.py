"""Netlist and ranges loaders on the two frozen netlists and on broken netlists."""
import pathlib
from fractions import Fraction

import pytest

from net import netlist, ranges
from net.netlist import NetlistError

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"


def write(tmp_path, text, name="t.sp"):
    p = tmp_path / name
    if name.endswith(".sp") and not text.startswith("*"):
        text = "* test deck (the first line is a title)\n" + text
    p.write_text(text)
    return p


def test_fc_unity_counts():
    net = netlist.load(SPECS / "fc_unity.sp")
    mos = [e for e in net.elements if e.kind == "M"]
    assert len(mos) == 19
    assert len([e for e in net.elements if e.kind == "V"]) == 2
    assert len([e for e in net.elements if e.kind == "I"]) == 1
    assert len(net.nodes) == 12
    assert set(net.nodes) == {"P", "F1", "F2", "O1", "OUT", "X1", "X2", "VBN", "VBP", "VB2",
                              "VB3", "Y"}
    m6 = net.element("MB6")
    assert m6.pol == "p" and m6.wl == (7, 5) and m6.l == (1, 2)   # W/L = 0.7/0.5, L = 0.5
    assert net.element("M1").terminals == ("F1", "vcm", "P", "0")


def test_ota5_unity_counts():
    net = netlist.load(SPECS / "ota5_unity.sp")
    assert len([e for e in net.elements if e.kind == "M"]) == 6
    assert sorted(net.nodes) == ["A", "OUT", "P", "VBN"]


def test_values_in_units():
    net = netlist.load(SPECS / "fc_unity.sp")
    assert net.element("iref").value == (20, 1)          # µA
    assert net.element("vdd").value == (9, 5)             # V


def test_floating_node_names_element(tmp_path):
    p = write(tmp_path, "M1 D G 0 0 nfet_01v8 W=1 L=1\nR1 vdd D 10k\nM2 G2 G 0 0 nfet_01v8 W=1 L=1\n"
                        "R2 vdd G2 1k\nvdd vdd 0 1.8\n")
    with pytest.raises(NetlistError) as e:
        netlist.load(p)
    assert e.value.element in ("M1", "M2")
    assert "floating" in str(e.value) and "G" in str(e.value)


def test_unknown_model_names_element(tmp_path):
    p = write(tmp_path, "M7 D D 0 0 nfet_bogus W=1 L=1\nR1 vdd D 10k\nvdd vdd 0 1.8\n")
    with pytest.raises(NetlistError) as e:
        netlist.load(p)
    assert e.value.element == "M7"
    assert "nfet_bogus" in str(e.value)


def test_bad_bulk_names_element(tmp_path):
    p = write(tmp_path, "M3 D D X 0 nfet_01v8 W=1 L=1\nM4 X X 0 X nfet_01v8 W=1 L=1\n"
                        "R1 vdd D 10k\nvdd vdd 0 1.8\n")
    with pytest.raises(NetlistError) as e:
        netlist.load(p)
    assert e.value.element == "M4"
    assert "bulk" in str(e.value)


def test_ranges_param_names():
    r = ranges.load(SPECS / "fc_unity.toml")
    assert r.param_names == ["n.mucox", "n.vt0", "n.eta", "p.mucox", "p.vt0", "p.eta", "T",
                             "vdd", "vcm", "iref"]
    assert r.triode_by_design == ["MB7a"]
    r2 = ranges.load(SPECS / "ota5_unity.toml")
    assert r2.param_names[-3:] == ["vdd", "vcm", "iref"]
    assert r2.sources["vcm"] == ((4, 5), (1, 1))


@pytest.mark.parametrize("geom", ["W=1u L=1", "W=1 L=1u", "W=1 L=500n", "W=1 L=1 m=2k"])
def test_geometry_with_unit_suffix_is_rejected(tmp_path, geom):
    p = write(tmp_path, f"M1 out in 0 0 nfet_01v8 {geom}\nR1 vdd out 1k\nR2 in 0 1k\n"
                        "R3 vdd in 1k\nvdd vdd 0 1.8\n.end\n")
    with pytest.raises(NetlistError) as e:
        netlist.load(p)
    assert e.value.element == "M1" and "no unit suffix" in e.value.message


def test_sha256_is_of_the_raw_file_bytes(tmp_path):
    import hashlib
    text = "* t\r\nM1 out in 0 0 nfet_01v8 W=1 L=1\r\nR1 vdd out 1k\r\nR2 in 0 1k\r\nR3 vdd in 1k\r\nvdd vdd 0 1.8\r\n"
    p = tmp_path / "crlf.sp"
    p.write_bytes(text.encode())
    assert netlist.load(p).sha256 == hashlib.sha256(text.encode()).hexdigest()


@pytest.mark.parametrize("old,new", [
    ("vt0 = [0.40, 0.45]", "vt0 = [0.45, 0.40]"),
    ("hi_c = 125", "hi_c = -41"),
])
def test_ranges_with_lo_above_hi_are_rejected(tmp_path, old, new):
    text = (SPECS / "fc_unity.toml").read_text()
    assert old in text
    p = write(tmp_path, text.replace(old, new, 1), "r.toml")
    with pytest.raises(ranges.RangesError):
        ranges.load(p)


@pytest.mark.parametrize("tok,want", [("1meg", 10**6), ("1M", Fraction(1, 1000)),
                                      ("2.2K", 2200), ("1kOhm", 1000), ("10MEG", 10**7),
                                      ("3u", Fraction(3, 10**6))])
def test_suffixes_read_exactly(tok, want):
    assert netlist.parse_number(tok, "R1") == want


@pytest.mark.parametrize("tok", ["7mil", "7MIL", "1x", "2.2q"])
def test_unsupported_suffixes_are_rejected(tok):
    with pytest.raises(NetlistError) as e:
        netlist.parse_number(tok, "R1")
    assert e.value.element == "R1" and tok in e.value.message
