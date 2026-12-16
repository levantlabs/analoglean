"""A deck is read exactly as ngspice would run it, or refused.
A `.endc` (or `.ends`) line no longer ends the deck, nothing may follow `.end`, and the ngspice
cross-check copies no dot card of the user's deck (a `.control` block there could run `shell`)."""
import pathlib

import pytest

from net import netlist, ranges, spicecheck
from net.netlist import NetlistError

ROOT = pathlib.Path(__file__).resolve().parents[3]
DECK = (ROOT / "specs" / "net" / "ota5_unity.sp").read_text()
RG = ranges.load(ROOT / "specs" / "net" / "ota5_unity.toml")
P = [sum(spicecheck.to_float(x) for x in RG.param_range(n)) / 2 for n in RG.param_names]


def _body(deck):
    return deck[:deck.lower().rindex(".end")]


HOSTILE = [
    ".endc\n.control\nshell touch /tmp/pwned\n.endc\n.end\n",          # .endc ends nothing
    ".end\n.control\nshell touch /tmp/pwned\n.endc\n",                  # text after .end
    ".ends\n.end\n",
    ".control\nshell echo hi\n.endc\n.end\n",                           # a dot card before .end
    ".include /etc/passwd\n.end\n",
]


@pytest.mark.parametrize("tail", HOSTILE)
def test_hostile_tail_refused_by_reader_and_spicecheck(tail):
    text = _body(DECK) + tail
    with pytest.raises(NetlistError):
        netlist.parse(text, "x.sp", RG.models)
    with pytest.raises(spicecheck.SpiceCheckError):
        spicecheck.deck(text, RG, P)


def test_plain_deck_still_reads_and_comments_after_end_are_fine():
    net = netlist.parse(DECK, "x.sp", RG.models)
    assert len(net.nodes) == 4
    text = _body(DECK) + ".END\n* a trailing comment\n\n"
    assert netlist.parse(text, "x.sp", RG.models).nodes == net.nodes
    d = spicecheck.deck(text, RG, P)
    assert d.count(".control") == 1 and "shell" not in d


def test_unknown_element_kind_not_copied_to_ngspice():
    text = _body(DECK) + "B1 A 0 V=1\n.end\n"
    with pytest.raises(spicecheck.SpiceCheckError, match="element kind B"):
        spicecheck.deck(text, RG, P)


def test_title_line_required():
    with pytest.raises(NetlistError, match="first line"):
        netlist.parse("\n".join(ln for ln in DECK.splitlines()
                                 if not ln.startswith("*") and ln.strip()), "x.sp", RG.models)


@pytest.mark.parametrize("old,new,msg", [
    ("W=8   L=1", "W=8e-6 L=1", "outside"),          # metres read as µm
    ("W=8   L=1", "W=8 L=2000", "outside"),
    ("M2 ", "m1 ", "case-insensitive"),             # element names differ only by case
])
def test_geometry_and_names(old, new, msg):
    assert old in DECK
    with pytest.raises(NetlistError, match=msg):
        netlist.parse(DECK.replace(old, new, 1), "x.sp", RG.models)


def test_node_names_case_and_gnd():
    with pytest.raises(NetlistError, match="differ only by case"):
        netlist.parse(DECK.replace("M2   OUT OUT P", "M2   out OUT P", 1), "x.sp", RG.models)
    with pytest.raises(NetlistError, match="ground is"):
        netlist.parse(DECK.replace("MB1  VBN VBN 0", "MB1  VBN VBN gnd", 1), "x.sp", RG.models)
