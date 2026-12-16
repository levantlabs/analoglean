"""specs/net/README.md indexes every netlist of specs/net/: one row per deck, with the number
of MOS devices and of unknown nodes as the reader computes them from the deck, and the theorem
files whose header names the deck. A new deck without a row, a row for a deck that is gone, or
a count that no longer matches fails here."""
import pathlib
import re

from gen.net import netlist

ROOT = pathlib.Path(__file__).resolve().parents[3]
NET = ROOT / "specs" / "net"
PAGE = NET / "README.md"
ROW = re.compile(r"^\| `(\w+\.sp)` \| ([^|]+) \| (\d+) \| (\d+) \| (\d+): ([^|]+) \|$", re.M)


def rows():
    return {m.group(1): m.groups()[1:] for m in ROW.finditer(PAGE.read_text(encoding="utf-8"))}


def theorem_files():
    """{deck name: [theorem file stems]} from the `netlist:` line of each generated header."""
    out = {}
    for f in sorted((ROOT / "AnalogLeanCerts").glob("*.lean")):
        m = re.search(r"^netlist: (\S+) sha256 ", f.read_text(encoding="utf-8")[:4000], re.M)
        if m:
            out.setdefault(pathlib.Path(m.group(1)).name, []).append(f.stem)
    return out


def test_every_deck_has_a_row_and_every_row_a_deck():
    decks = {p.name for p in NET.glob("*.sp")}
    assert decks and set(rows()) == decks


def test_counts_are_the_decks():
    for name, (what, mos, nodes, n_thm, names) in rows().items():
        net = netlist.load(str(NET / name))
        assert (int(mos), int(nodes)) == (len(net.mos), len(net.nodes)), name
        assert what.strip() and len(what) <= 90, name


def test_theorem_files_are_the_ones_generated_from_the_deck():
    thm = theorem_files()
    for name, (what, mos, nodes, n_thm, names) in rows().items():
        have = thm.get(name, [])
        assert int(n_thm) == len(have), (name, len(have))
        shown = re.findall(r"`(\w+)`", names)
        assert shown == have[:3], (name, shown, have[:3])
        assert ("…" in names) == (len(have) > 3), name
    assert "docs/theorems.md" in PAGE.read_text(encoding="utf-8")


def test_the_frozen_write_ups_are_still_there():
    text = PAGE.read_text(encoding="utf-8")
    for head in ("## Format", "## fc_unity", "## ota5_unity (generality test)",
                 "### Changes after freezing"):
        assert head in text
