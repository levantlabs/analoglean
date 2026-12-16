"""The deck front end without silk: the project's reader is the only requirement, silk the
optional second reader (`silk_import.load_with_report`, `prove --second-reader`)."""
import dataclasses
import pathlib
import shutil

import pytest

from net import netlist, prove, silk_import
from net.netlist import NetlistError

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
needs_silk = pytest.mark.skipif(not silk_import.available(),
                                reason="no silk interpreter (set SILK_PYTHON)")
DECKS = sorted(p.stem for p in SPECS.glob("*.sp"))


def no_silk(monkeypatch):
    """silk absent: SILK_PYTHON unset and no interpreter found."""
    monkeypatch.delenv("SILK_PYTHON", raising=False)

    def absent():
        raise NetlistError("silk", "silk is not available: (test) no interpreter")
    monkeypatch.setattr(silk_import, "silk_python", absent)


def loads_internally(name):
    try:
        silk_import.load_internal(SPECS / f"{name}.sp")
        return True
    except NetlistError:
        return False


@pytest.mark.parametrize("name", [n for n in DECKS if loads_internally(n)])
def test_internal_reader_equals_netlist_load(name):
    a, ignored = silk_import.load_internal(SPECS / f"{name}.sp")
    b = netlist.load(SPECS / f"{name}.sp")
    assert a == b                       # elements, nodes, fixed, path and file hash
    assert ignored == []


@needs_silk
@pytest.mark.parametrize("name", ["ota5_unity", "fc_unity", "miller2_unity", "cmos_latch"])
def test_both_readers_agree_on_spec_decks(name):
    net, ignored, note = silk_import.load_with_report(SPECS / f"{name}.sp")
    assert note.startswith("silk cross-check: passed")
    assert (net, ignored) == silk_import.load_internal(SPECS / f"{name}.sp")


def test_without_silk_auto_skips_with_a_line(monkeypatch):
    no_silk(monkeypatch)
    net, ignored, note = silk_import.load_with_report(SPECS / "ota5_unity.sp")
    assert net == netlist.load(SPECS / "ota5_unity.sp")
    assert note.startswith("silk cross-check: skipped (silk is not available")
    with pytest.raises(NetlistError, match="silk is not available"):
        silk_import.load_with_report(SPECS / "ota5_unity.sp", second_reader="require")
    assert silk_import.load_with_report(SPECS / "ota5_unity.sp",
                                        second_reader="off")[2].startswith("silk cross-check: off")


def test_explicit_broken_silk_python_is_an_error_not_a_skip(monkeypatch):
    monkeypatch.setenv("SILK_PYTHON", "/nonexistent/python")
    with pytest.raises(NetlistError, match="SILK_PYTHON=/nonexistent/python"):
        silk_import.load_with_report(SPECS / "ota5_unity.sp")


def test_internal_reader_keeps_the_card_rules(tmp_path, monkeypatch):
    """Without silk the same deck language is accepted: AD/AS/PD/PS and nf=1 ignored and
    reported, everything else of `adapt` rejected."""
    no_silk(monkeypatch)
    base = (SPECS / "ota5_unity.sp").read_text()
    first = next(l for l in base.splitlines() if l.startswith("M"))
    cases = {"nf=2": "multi-finger", "delvto=0.1": "changes the device", "W=1u": "plain numbers"}
    for extra, msg in cases.items():
        p = tmp_path / "d.sp"
        line = first.replace(" W=", f" {extra} W=", 1) if extra != "W=1u" else \
            first.split(" W=")[0] + " W=1u L=1"
        p.write_text(base.replace(first, line, 1))
        with pytest.raises(NetlistError, match=msg):
            silk_import.load_with_report(p)
    p = tmp_path / "d.sp"
    p.write_text(base.replace(first, first + " AD=1 nf=1", 1))
    net, ignored, _ = silk_import.load_with_report(p)
    assert ignored == [(first.split()[0], "ad")]
    for bad, msg in (("X1 a b sub\n", "subcircuit"), (".param x=1\n", "dot cards")):
        p.write_text(base.replace("\n", "\n" + bad, 1))
        with pytest.raises(NetlistError, match=msg):
            silk_import.load_with_report(p)


def test_disagreement_of_the_readers_is_an_error(monkeypatch):
    def shifted(path, pdk, models_path, python):
        net, ignored = silk_import.load_internal(path, models_path)
        return dataclasses.replace(net, elements=net.elements[1:] + net.elements[:1]), ignored
    monkeypatch.setattr(silk_import, "_load_silk", shifted)
    monkeypatch.setattr(silk_import, "silk_python", lambda: "unused")
    with pytest.raises(NetlistError, match="disagree"):
        silk_import.load_with_report(SPECS / "ota5_unity.sp")


def test_prove_without_silk_writes_the_same_module(tmp_path, monkeypatch, capsys):
    d = tmp_path
    for f in ("ota5_unity.sp", "ota5_unity.toml"):
        shutil.copy(SPECS / f, d / f)
    outs = {}
    for mode in ("absent", "present"):
        if mode == "present" and not silk_import.available():
            break
        if mode == "absent":
            no_silk(monkeypatch)
        else:
            monkeypatch.undo()
        (d / mode).mkdir()
        out = d / mode / "Ota5Unity.lean"
        rc = prove.main([str(d / "ota5_unity.sp"), str(d / "ota5_unity.toml"), "-o", str(out),
                         "--jobs", "2", "--no-falsify"])
        text = capsys.readouterr().out
        assert rc == 0, text
        assert ("silk cross-check: skipped" if mode == "absent"
                else "silk cross-check: passed") in text
        outs[mode] = out.read_bytes()
        assert prove.main(["--check", str(out)]) == 0
    if len(outs) == 2:
        assert outs["absent"] == outs["present"]


def test_prove_require_without_silk_fails_and_writes_nothing(tmp_path, monkeypatch, capsys):
    no_silk(monkeypatch)
    out = tmp_path / "Ota5Unity.lean"
    rc = prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"), "-o",
                     str(out), "--second-reader", "require"])
    assert rc == 1 and not out.exists()
    assert "silk is not available" in capsys.readouterr().out


def test_silk_python_none_means_absent(monkeypatch):
    monkeypatch.setenv("SILK_PYTHON", "none")
    assert not silk_import.available()
    note = silk_import.load_with_report(SPECS / "ota5_unity.sp")[2]
    assert note.startswith("silk cross-check: skipped (silk is not available: SILK_PYTHON=none")



def test_without_silk_the_note_gives_no_instruction_to_a_public_user(monkeypatch):
    """silk is not published: a user without it is told it is an optional cross-check that was
    skipped, not to set SILK_PYTHON (the clean-machine run, stumble 4)."""
    monkeypatch.delenv("SILK_PYTHON", raising=False)
    monkeypatch.setattr(silk_import.importlib.util, "find_spec", lambda name: None)
    net, ignored, note = silk_import.load_with_report(SPECS / "ota5_unity.sp")
    assert note.startswith("silk cross-check: skipped (silk is not available: optional second "
                           "deck reader, not published)"), note
    assert "SILK_PYTHON" not in note and "set " not in note
