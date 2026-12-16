"""The deck front end (silk as second reader), the Lean emitter's round trip and `prove`.

Tests that read a deck through silk need a silk interpreter (SILK_PYTHON, or silk's own venv at
its default path, or silk importable); they are skipped with a reason only when there is none
(`SILK_PYTHON=none` runs the suite as without silk). `prove` itself does not need silk.
"""
import argparse
import pathlib
import re
import shutil
from fractions import Fraction as Q

import pytest

from net import cert, lean_emit, netlist, prove, ranges, search, silk_import, vectors
from net.netlist import NetlistError

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
needs_silk = pytest.mark.skipif(not silk_import.available(),
                                reason="no silk interpreter (set SILK_PYTHON)")
CIRCUITS = ["ota5_unity", "fc_unity"]

DECK = """* test deck (the first line is a title)
M1 A vcm P 0 nfet_01v8 W=8 L=1
M2 OUT OUT P 0 nfet_01v8 W=8 L=1
M3 A A vdd vdd pfet_01v8 W=12 L=1
M4 OUT A vdd vdd pfet_01v8 W=12 L=1
M5 P VBN 0 0 nfet_01v8 W=16 L=1
MB1 VBN VBN 0 0 nfet_01v8 W=16 L=1
vdd vdd 0 1.8
vcm vcm 0 0.9
iref vdd VBN 20u
.end
"""


def deck(tmp_path, text, name="d.sp"):
    p = tmp_path / name
    p.write_text(text)
    return str(p)


# ---------------------------------------------------------------- silk import

@needs_silk
@pytest.mark.parametrize("name", CIRCUITS)
def test_silk_import_equals_internal_loader(name):
    a = silk_import.load(SPECS / f"{name}.sp")
    b = netlist.load(SPECS / f"{name}.sp")
    assert a == b                       # elements, nodes, fixed, path and file hash
    assert a.elements and a.nodes


@needs_silk
def test_silk_is_really_called(monkeypatch, tmp_path):
    """A worker that fails makes the import fail: there is no fallback to the internal loader."""
    bad = tmp_path / "py"
    bad.write_text("#!/bin/sh\necho 'boom from worker' >&2\nexit 2\n")
    bad.chmod(0o755)
    monkeypatch.setenv("SILK_PYTHON", str(bad))
    with pytest.raises(NetlistError, match="boom from worker"):
        silk_import.load(SPECS / "ota5_unity.sp")


def test_no_silk_interpreter_message(monkeypatch):
    monkeypatch.setenv("SILK_PYTHON", "/nonexistent/python")
    with pytest.raises(NetlistError, match="silk is not available: SILK_PYTHON"):
        silk_import.load(SPECS / "ota5_unity.sp")


@needs_silk
def test_multiplicity_ignored_junction_parameters_and_values(tmp_path):
    extra = "iref vdd VBN 20u\nR1 OUT 0 10k"
    text = DECK.replace("M1 A vcm P 0 nfet_01v8 W=8 L=1",
                        "M1 A vcm P 0 nfet_01v8 W=4 L=1 m=2 AD=1p AS=1p PD=2u PS=2u")
    text = text.replace("iref vdd VBN 20u", extra)
    a = silk_import.load(deck(tmp_path, text))
    b = netlist.parse(DECK.replace("M1 A vcm P 0 nfet_01v8 W=8 L=1",
                                   "M1 A vcm P 0 nfet_01v8 W=4 L=1 m=2")
                      .replace("iref vdd VBN 20u", extra))
    assert a.elements == b.elements
    assert a.element("M1").wl == (8, 1)
    assert a.element("R1").value == (100, 1)            # 10 kOhm = 100 uS


REJECTS = [
    ("unmapped model", lambda t: t.replace("M5 P VBN 0 0 nfet_01v8", "M5 P VBN 0 0 nfet_lvt"),
     "M5", "unmapped model"),
    ("floating source", lambda t: t.replace("vcm vcm 0 0.9", "vcm vcm P 0.9"),
     "vcm", "floating voltage source"),
    ("nmos bulk off ground", lambda t: t.replace("M5 P VBN 0 0", "M5 P VBN 0 P"),
     "M5", "NMOS bulk"),
    ("pmos bulk on a free node", lambda t: t.replace("M4 OUT A vdd vdd", "M4 OUT A vdd A"),
     "M4", "PMOS bulk"),
    ("subcircuit instance", lambda t: t.replace("M5 P VBN 0 0 nfet_01v8 W=16 L=1",
                                                "X5 P VBN 0 0 amp"), "X5", "subcircuit"),
    ("subckt definition", lambda t: t.replace(".end", ".subckt a b\n.ends\n.end"),
     ".subckt", "dot cards"),
    ("suffix on W", lambda t: t.replace("W=12 L=1\nM4", "W=12u L=1\nM4"), "M3", "plain numbers"),
    ("fingers", lambda t: t.replace("M5 P VBN 0 0 nfet_01v8 W=16 L=1",
                                    "M5 P VBN 0 0 nfet_01v8 W=16 L=1 nf=2"), "M5", "nf=2"),
    ("behavioural parameter", lambda t: t.replace("M5 P VBN 0 0 nfet_01v8 W=16 L=1",
                                                  "M5 P VBN 0 0 nfet_01v8 W=16 L=1 delvto=0.1"),
     "M5", "delvto"),
    ("inductor", lambda t: t.replace(".end", "L1 OUT 0 1u\n.end"), "L1", "unsupported element"),
    ("zero capacitor", lambda t: t.replace(".end", "C1 OUT 0 0\n.end"), "C1", "capacitance must be"),
    ("capacitor-only node", lambda t: t.replace(".end", "C1 OUT X 1p\nC2 X 0 1p\n.end"), "C1",
     "capacitors are open"),
    ("floating node", lambda t: t.replace(".end", "R9 Z Y 1k\n.end"), "R9", "floating"),
]


@needs_silk
@pytest.mark.parametrize("label,edit,element,message", REJECTS, ids=[r[0] for r in REJECTS])
def test_rejections_name_the_element(tmp_path, label, edit, element, message):
    text = edit(DECK)
    assert text != DECK
    with pytest.raises(NetlistError) as ei:
        silk_import.load(deck(tmp_path, text))
    assert ei.value.element == element
    assert message in ei.value.message


def test_unmapped_model_is_rejected_before_silk():
    with pytest.raises(NetlistError) as ei:
        silk_import.adapt(DECK.replace("nfet_01v8 W=16", "nfet_xx W=16"),
                          silk_import.load_models()["models"])
    assert ei.value.element == "M5"


# ---------------------------------------------------------------- decimal printer

def test_decimal_is_exact():
    assert lean_emit.decimal(Q(9, 5)) == "1.8"
    assert lean_emit.decimal(Q(-1, 8)) == "-0.125"
    assert lean_emit.decimal(Q(20)) == "20"
    assert lean_emit.decimal(Q(1, 1000000)) == "0.000001"
    with pytest.raises(ValueError):
        lean_emit.decimal(Q(1, 3))


# ---------------------------------------------------------------- prove

@pytest.fixture(scope="module")
def ota(tmp_path_factory):
    d = tmp_path_factory.mktemp("ota")
    for f in ("ota5_unity.sp", "ota5_unity.toml"):
        shutil.copy(SPECS / f, d / f)
    out = d / "Ota5Unity.lean"
    rc = prove.main([str(d / "ota5_unity.sp"), str(d / "ota5_unity.toml"), "-o", str(out),
                     "--jobs", "2", "--work", str(d / "work")])
    assert rc == 0
    return d, out


def test_prove_writes_header_with_hashes(ota):
    d, out = ota
    text = out.read_text()
    assert f"sha256 {prove.sha(d / 'ota5_unity.sp')}" in text
    assert f"sha256 {prove.sha(d / 'ota5_unity.toml')}" in text
    assert "options: shard=1 kernel=false kernel_sample=0 with_dc=true rule=tight" in text
    assert "evaluation: `native_decide`" in text
    assert "theorem checked : NetCheck.checkCert netlist ranges spec cert = true" in text
    assert "sorry" not in text and "axiom" not in text
    assert "import AnalogLean.Net.Sound" in text
    assert "NetSound.checkCert_sound_nonvacuous netlist ranges spec cert checked" in text
    assert ("theorem dc :\n    (∃ p : Net.Params 3, p.In ranges) ∧\n    ∀ p : Net.Params 3, p.In ranges → "
            "∃ v : Fin 4 → ℝ,") in text


def test_prove_check_reports_staleness(ota, capsys):
    d, out = ota
    assert prove.main(["--check", str(out)]) == 0
    toml = d / "ota5_unity.toml"
    original = toml.read_text()
    try:
        toml.write_text(original.replace("[19, 21]", "[19, 22]"))
        assert prove.main(["--check", str(out)]) == 1
        msg = capsys.readouterr().out
        assert "STALE" in msg and "ota5_unity.toml" in msg and "changed" in msg
    finally:
        toml.write_text(original)
    assert prove.main(["--check", str(out)]) == 0
    text = out.read_text()
    try:
        out.write_text(text.replace("(1 / 50 : Rat)", "(1 / 49 : Rat)", 1))
        assert prove.main(["--check", str(out)]) == 1
        assert "body was edited" in capsys.readouterr().out
    finally:
        out.write_text(text)
    other = d / "other.lean"
    other.write_text("def x := 1\n")
    assert prove.main(["--check", str(other)]) == 1


def test_prove_is_deterministic(ota):
    d, out = ota
    before = out.read_bytes()
    rc = prove.main([str(d / "ota5_unity.sp"), str(d / "ota5_unity.toml"), "-o", str(out),
                     "--jobs", "1"])
    assert rc == 0 and out.read_bytes() == before


def test_prove_refuses_sharding_and_writes_nothing(tmp_path, capsys):
    """Only the PVT-box gain module is sharded (`--shard K`); any other kind refuses it."""
    out = tmp_path / "X.lean"
    rc = prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"), "-o",
                     str(out), "--shard", "4"])
    assert rc == 1 and not out.exists()
    assert "--shard 4: only the PVT-box gain module is sharded" in capsys.readouterr().out


def test_prove_failing_input_writes_nothing(tmp_path, capsys):
    sp = tmp_path / "bad.sp"
    sp.write_text(DECK.replace("M5 P VBN 0 0", "M5 P VBN 0 P"))
    out = tmp_path / "Bad.lean"
    rc = prove.main([str(sp), str(SPECS / "ota5_unity.toml"), "-o", str(out)])
    assert rc == 1 and not out.exists()
    assert "M5" in capsys.readouterr().out


def test_prove_unreachable_spec_writes_nothing(tmp_path):
    """A margin no point can meet: the falsifier finds a violating point before the search
    (exit 3, falsify.EXIT_VIOLATED), nothing is written."""
    tm = tmp_path / "t.toml"
    tm.write_text((SPECS / "ota5_unity.toml").read_text().replace("margin = 0.02", "margin = 5"))
    out = tmp_path / "Bad.lean"
    rc = prove.main([str(SPECS / "ota5_unity.sp"), str(tm), "-o", str(out), "--time-cap", "20"])
    assert rc == 3 and not out.exists()


def test_kernel_options_emit_structured_values(tmp_path):
    out = tmp_path / "OtaK.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"), "-o",
                       str(out), "--kernel-sample", "3", "--jobs", "2", "--no-dc"]) == 0
    t = out.read_text()
    assert "theorem dc" not in t and "with_dc=false" in t and "Net.Sound" not in t
    assert prove.main(["--check", str(out)]) == 0
    assert t.count("by\n  decide +kernel") == 3
    assert "def kleaf2 : NetCheck.LeafData" in t and "def kbox0 : NetCheck.Box" in t
    out2 = tmp_path / "OtaW.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"), "-o",
                       str(out2), "--kernel", "--with-dc", "--jobs", "2"]) == 0
    t = out2.read_text()
    assert "def tree : NetCheck.Tree" in t and "cert : String" not in t
    assert "NetSound.checkCover_sound netlist ranges spec tree checked" in t
    assert "theorem dc :" in t and "import AnalogLean.Net.Sound" in t


# ---------------------------------------------------------------- round trip

def make_claim(net, rg, cert_path, path):
    tree, st, base = cert.read(cert_path, net, rg)
    res = cert.check_cover(net, rg, tree, st, base=base)
    cert.write_claim(path, cert.claim_from_cover(net, rg, res))
    return cert.read_claim(path, net, rg)


@pytest.fixture(scope="module")
def rt(ota):
    d, out = ota
    rg = ranges.load(d / "ota5_unity.toml")
    net = silk_import.load_internal(d / "ota5_unity.sp")[0]
    claim = make_claim(net, rg, str(d / "work" / "cert.json"), str(d / "claim.json"))
    return net, rg, claim, out.read_text()


@pytest.mark.deprecated_pyref
def test_round_trip_agrees(rt):
    net, rg, claim, text = rt
    assert lean_emit.round_trip(net, rg, claim, text) == []


def mut(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


@pytest.mark.parametrize("label,old,new", [
    ("swapped drain/source of M1", ".mos \"M1\" .level1t .n (.free 0) (.rail 1) (.free 1) .gnd",
     ".mos \"M1\" .level1t .n (.free 1) (.rail 1) (.free 0) .gnd"),
    ("changed W of M3",
     "\"M3\" .level1t .p (.free 0) (.free 0) (.rail 0) (.rail 0) (12 / 1 : Rat)",
     "\"M3\" .level1t .p (.free 0) (.free 0) (.rail 0) (.rail 0) (13 / 1 : Rat)"),
    ("changed L of M5", "(.free 3) .gnd .gnd (16 / 1 : Rat) (1 / 1 : Rat),\n    .mos \"MB1\"",
     "(.free 3) .gnd .gnd (16 / 1 : Rat) (3 / 2 : Rat),\n    .mos \"MB1\""),
    ("dropped element M4",
     "    .mos \"M4\" .level1t .p (.free 2) (.free 0) (.rail 0) (.rail 0) (12 / 1 : Rat) "
     "(1 / 1 : Rat),\n", ""),
    ("changed rail range (vdd)", "ext := [⟨(7 / 4 : Rat), (37 / 20 : Rat)⟩",
     "ext := [⟨(7 / 4 : Rat), (19 / 10 : Rat)⟩"),
    ("exchanged external indices", "⟨\"vdd\", \"vdd\", (.ext 0)⟩, ⟨\"vcm\", \"vcm\", (.ext 1)⟩",
     "⟨\"vdd\", \"vdd\", (.ext 1)⟩, ⟨\"vcm\", \"vcm\", (.ext 0)⟩"),
    ("wrong polarity", ".mos \"M5\" .level1t .n", ".mos \"M5\" .level1t .p"),
    ("changed window", "windows := [⟨(9908 / 10000 : Rat)", "windows := [⟨(9907 / 10000 : Rat)"),
])
def test_round_trip_detects(rt, label, old, new):
    net, rg, claim, text = rt
    assert lean_emit.round_trip(net, rg, claim, mut(text, old, new)), label


@pytest.mark.deprecated_pyref
def test_round_trip_detects_changed_constant_rail(tmp_path):
    """A rail with a constant value (no entry in the ranges file): it is in the Lean netlist."""
    sp = tmp_path / "c.sp"
    sp.write_text(DECK)
    tm = tmp_path / "c.toml"
    t = (SPECS / "ota5_unity.toml").read_text()
    t2 = re.sub(r"\[sources\.vcm\]\nvalue = \[[^\]]*\][^\n]*\n", "", t)
    assert t2 != t
    tm.write_text(t2)
    net, rg = prove.load_inputs(str(sp), str(tm))
    assert "vcm" not in rg.sources
    sargs = argparse.Namespace(out=str(tmp_path / "c.json"), log=None, rule="tight", aux=True,
                               quad=True, target_extra_mv=1.0, no_theta_column=False,
                               time_cap=60, max_depth=40, jobs=2)
    assert search.main(net, rg, sargs) == 0
    claim = make_claim(net, rg, sargs.out, str(tmp_path / "cl.json"))
    lean = vectors.lean_inputs(net, rg) + vectors.lean_spec("spec", net, rg, claim)
    assert lean_emit.round_trip(net, rg, claim, lean) == []
    assert "(.const (9 / 10 : Rat))" in lean
    diffs = lean_emit.round_trip(net, rg, claim, lean.replace("(.const (9 / 10 : Rat))",
                                                              "(.const (91 / 100 : Rat))"))
    assert diffs and "vcm" in diffs[0]


# ---------------------------------------------------------------- review round 1

def fake_worker(tmp_path, monkeypatch, mutate_src):
    """A SILK_PYTHON that runs the real worker, then edits its JSON with `mutate_src`."""
    f = tmp_path / "fakepy"
    # Resolve the real interpreter once per tmp_path. A second call in the same test finds
    # SILK_PYTHON already pointing at `fakepy`; resolving again would make the fake run itself.
    side = tmp_path / "realpy"
    if not side.exists():
        real = silk_import.silk_python()
        assert pathlib.Path(real).resolve() != f.resolve(), "fake worker must not wrap itself"
        side.write_text(real)
    real = side.read_text()
    f.write_text("#!/usr/bin/env python3\nimport json, os, subprocess, sys\n"
                 "if os.environ.get('SILK_FAKE_WORKER'):\n"
                 "    sys.exit('fake silk worker invoked recursively')\n"
                 "os.environ['SILK_FAKE_WORKER'] = '1'\n"
                 f"r = subprocess.run([{real!r}] + sys.argv[1:], capture_output=True, text=True,\n"
                 "                   timeout=60)\n"
                 "doc = json.loads(r.stdout)\n" + mutate_src + "\nprint(json.dumps(doc))\n")
    f.chmod(0o755)
    monkeypatch.setenv("SILK_PYTHON", str(f))


@needs_silk
def test_exact_values_from_the_deck_not_silk_floats(tmp_path):
    text = DECK.replace("iref vdd VBN 20u", "iref vdd VBN 20.123456789012345u\n"
                        "R1 OUT 0 1.23456789012345k")
    net = silk_import.load(deck(tmp_path, text))
    assert net.element("R1").value == (Q(10**6) / Q("1234.56789012345")).as_integer_ratio()
    assert Q(*net.element("iref").value) == Q("20.123456789012345")
    assert net == netlist.parse(text, net.path)


@needs_silk
def test_silk_value_that_disagrees_with_the_deck_is_rejected(tmp_path, monkeypatch):
    fake_worker(tmp_path, monkeypatch,
                "for e in doc['elements']:\n    if e['name'] == 'iref': e['dc'] *= 1.001")
    with pytest.raises(NetlistError) as ei:
        silk_import.load(deck(tmp_path, DECK))
    assert ei.value.element == "iref"


@needs_silk
def test_terminals_must_match_the_deck(tmp_path, monkeypatch):
    fake_worker(tmp_path, monkeypatch,
                "for e in doc['elements']:\n    if e['name'] == 'XM1':\n"
                "        n = e['nets']; n['d'], n['s'] = n['s'], n['d']")
    with pytest.raises(NetlistError) as ei:
        silk_import.load(deck(tmp_path, DECK))
    assert ei.value.element == "M1" and "differ from the deck" in ei.value.message


@needs_silk
def test_source_terminals_must_match_the_deck(tmp_path, monkeypatch):
    fake_worker(tmp_path, monkeypatch,
                "for e in doc['elements']:\n    if e['name'] == 'iref':\n"
                "        n = e['nets']; n['p'], n['n'] = n['n'], n['p']")
    with pytest.raises(NetlistError) as ei:
        silk_import.load(deck(tmp_path, DECK))
    assert ei.value.element == "iref"


@needs_silk
def test_malformed_worker_document(tmp_path, monkeypatch):
    fake_worker(tmp_path, monkeypatch, "del doc['elements'][0]['nets']")
    with pytest.raises(NetlistError, match="malformed silk worker output"):
        silk_import.load(deck(tmp_path, DECK))


@needs_silk
@pytest.mark.parametrize("label,old,new,changed", [
    ("swapped D/S", "M1 A vcm P 0", "M1 P vcm A 0", "M1"),
    ("changed W", "M2 OUT OUT P 0 nfet_01v8 W=8", "M2 OUT OUT P 0 nfet_01v8 W=9", "M2"),
    ("changed gate node", "M4 OUT A vdd vdd", "M4 OUT OUT vdd vdd", "M4"),
    ("changed L", "M5 P VBN 0 0 nfet_01v8 W=16 L=1", "M5 P VBN 0 0 nfet_01v8 W=16 L=2", "M5"),
])
def test_silk_import_tracks_card_mutations(tmp_path, label, old, new, changed):
    base = silk_import.load(deck(tmp_path, DECK, "a.sp"))
    text = DECK.replace(old, new)
    assert text != DECK
    mut = silk_import.load(deck(tmp_path, text, "b.sp"))
    assert mut.elements == netlist.parse(text).elements          # same as the internal loader
    diff = [a.name for a, b in zip(base.elements, mut.elements) if a != b]
    assert diff == [changed]
    a, b = base.element(changed), mut.element(changed)
    if label == "swapped D/S":
        assert (a.terminals[0], a.terminals[2]) == (b.terminals[2], b.terminals[0])
        assert a.wl == b.wl and a.terminals[1] == b.terminals[1]
    elif label == "changed W":
        assert a.terminals == b.terminals and b.wl == (9, 1) and a.wl == (8, 1)
    elif label == "changed gate node":
        assert a.terminals[1] == "A" and b.terminals[1] == "OUT"
    else:
        assert a.l == (1, 1) and b.l == (2, 1)


def test_nominal_value_outside_range_is_rejected(tmp_path, capsys):
    sp = tmp_path / "n.sp"
    sp.write_text(DECK.replace("vdd vdd 0 1.8", "vdd vdd 0 2.5"))
    with pytest.raises(NetlistError) as ei:
        prove.load_inputs(str(sp), str(SPECS / "ota5_unity.toml"))
    assert ei.value.element == "vdd" and "2.5" in ei.value.message and "1.75" in ei.value.message
    out = tmp_path / "N.lean"
    assert prove.main([str(sp), str(SPECS / "ota5_unity.toml"), "-o", str(out)]) == 1
    assert not out.exists()


def test_ignored_parameters_are_reported_and_recorded(tmp_path, capsys):
    sp = tmp_path / "i.sp"
    sp.write_text(DECK.replace("M1 A vcm P 0 nfet_01v8 W=8 L=1",
                               "M1 A vcm P 0 nfet_01v8 W=8 L=1 AD=1p PS=2u"))
    shutil.copy(SPECS / "ota5_unity.toml", tmp_path / "i.toml")
    out = tmp_path / "I.lean"
    assert prove.main([str(sp), str(tmp_path / "i.toml"), "-o", str(out), "--jobs", "2"]) == 0
    assert "ignored device parameters (no effect on the DC model): M1.ad, M1.ps" in \
        capsys.readouterr().out
    assert "\nignored: M1.ad M1.ps\n" in out.read_text()
    assert prove.main(["--check", str(out)]) == 0


def rehash(path):
    """Rewrite body-sha256 of a generated file after an edit (what a forger would do)."""
    t = path.read_text()
    head, body = t.split("-/\n", 1)
    head = re.sub(r"body-sha256: \w+", "body-sha256: " + prove.hashlib.sha256(body.encode())
                  .hexdigest(), head)
    path.write_text(head + "-/\n" + body)


def test_check_detects_edit_with_recomputed_body_hash(ota, capsys):
    d, out = ota
    text = out.read_text()
    try:
        out.write_text(text.replace("margin := (1 / 50 : Rat)", "margin := (1 / 51 : Rat)"))
        rehash(out)
        assert prove.main(["--check", str(out)]) == 1
        assert "differs from the file regenerated" in capsys.readouterr().out
        out.write_text(text.replace("  native_decide\n", "  simp\n"))
        rehash(out)
        assert prove.main(["--check", str(out)]) == 1
        assert "differs from the file regenerated" in capsys.readouterr().out
        out.write_text(text.replace("checkCert netlist ranges spec cert = true",
                                    "checkCert netlist ranges spec \"\" = true"))
        rehash(out)
        assert prove.main(["--check", str(out)]) == 1
        # a window edited: the embedded certificate no longer proves the embedded spec
        out.write_text(text.replace("windows := [⟨(9908 / 10000 : Rat), (12899 / 10000 : Rat)⟩",
                                    "windows := [⟨(9908 / 10000 : Rat), (12000 / 10000 : Rat)⟩"))
        rehash(out)
        assert prove.main(["--check", str(out)]) == 1
        assert "certificate supports" in capsys.readouterr().out
    finally:
        out.write_text(text)
    assert prove.main(["--check", str(out)]) == 0


# ---- the claim is derived from the certificate, never read back from the file

def _zero_rads(t):
    return re.sub(r"^(  rads := )\[.*\]$", lambda m: m.group(1) + "[" + ", ".join(
        ["(0 / 1 : Rat)"] * m.group(0).count("Rat")) + "]", t, count=1, flags=re.M)


def _shift_first_window(t, d):
    return re.sub(r"^(  windows := \[⟨)\((\d+) / (\d+) : Rat\)", lambda m: m.group(1) +
                  f"({int(m.group(2)) + d} / {m.group(3)} : Rat)", t, count=1, flags=re.M)


def _widen_first_window(t):
    return _shift_first_window(t, -100)


def _narrow_first_window(t):
    return _shift_first_window(t, 1000)


def _assert_claim_pinned(out, capsys):
    """`prove --check` rejects a claim other than the one the certificate supports: a radius of
    0 before any check, a widened window by the claim pin (prove.derived_claim)."""
    text = out.read_text()
    assert prove.main(["--check", str(out)]) == 0
    capsys.readouterr()
    try:
        for edit in (_zero_rads, _widen_first_window):
            t2 = edit(text)
            assert t2 != text
            rc, msg = stale(out, capsys, text, edit)
            want = ("isolation radius not positive" if edit is _zero_rads
                    else "certificate supports")
            assert rc == 1 and want in msg, msg
    finally:
        out.write_text(text)


def test_check_pins_the_claim_dc(ota, capsys):
    _assert_claim_pinned(ota[1], capsys)


@pytest.mark.parametrize("name", ["Ota5UnityGain", "Ota5Open", "Ota5UnityUgf"])
def test_check_pins_the_claim_committed_kinds(name, tmp_path, capsys):
    out = tmp_path / f"{name}.lean"
    shutil.copy(ROOT / "AnalogLeanCerts" / f"{name}.lean", out)
    _assert_claim_pinned(out, capsys)


# ---------------------------------------------------------------- review round 2

def stale(out, capsys, text, edit):
    out.write_text(edit(text))
    rehash(out)
    rc = prove.main(["--check", str(out)])
    msg = capsys.readouterr().out
    return rc, msg


def test_check_is_byte_exact(ota, capsys):
    d, out = ota
    text = out.read_text()
    real = ("theorem checked : NetCheck.checkCert netlist ranges spec cert = true := by\n"
            "  native_decide\n")
    assert real in text
    edits = {
        "decoy comment": lambda t: t.replace(real, "/- " + real + "-/\ntheorem checked : "
                                             "NetCheck.checkCert netlist ranges spec cert = true "
                                             ":= by\n  simp\n"),
        "shadowing definition": lambda t: t.replace(
            "namespace Ota5Unity\n", "namespace Ota5Unity\n\ndef NetCheck.checkCert {n r nx : Nat}"
            " (N : NetCheck.Netlist n r nx) (R : NetCheck.Ranges nx) (Sp : NetCheck.Spec n) "
            "(s : String) : Bool := true\n"),
        "appended harmless theorem": lambda t: t.replace(
            "end Ota5Unity\n", "theorem extra : 1 = 1 := rfl\nend Ota5Unity\n"),
        "open": lambda t: t.replace("namespace Ota5Unity\n", "namespace Ota5Unity\nopen Nat\n"),
        "trailing blank": lambda t: t + "\n",
    }
    try:
        for label, edit in edits.items():
            assert text != edit(text), label
            rc, msg = stale(out, capsys, text, edit)
            assert rc == 1 and "differs from the file regenerated" in msg, (label, msg)
        # an edited header line (the body hash does not cover the header)
        out.write_text(text.replace("\nignored: none\n", "\nignored: M1.ad\n"))
        assert prove.main(["--check", str(out)]) == 1
        assert "differs from the file regenerated" in capsys.readouterr().out
    finally:
        out.write_text(text)
    assert prove.main(["--check", str(out)]) == 0


def test_committed_files_are_current():
    for f in ("Ota5Unity", "FcUnity"):
        assert prove.main(["--check", str(ROOT / "AnalogLeanCerts" / f"{f}.lean")]) == 0


def test_check_regenerates_kernel_modes(tmp_path):
    for flags, name in ((["--kernel-sample", "2"], "OtaS"), (["--kernel", "--with-dc"], "OtaT")):
        out = tmp_path / f"{name}.lean"
        assert prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"),
                           "-o", str(out), "--jobs", "2"] + flags) == 0
        assert prove.main(["--check", str(out)]) == 0
        t = out.read_text()
        out.write_text(t.replace("by\n  decide +kernel", "by\n  simp", 1))
        rehash(out)
        assert prove.main(["--check", str(out)]) == 1


@needs_silk
def test_fake_worker_gate_swap_rv_terminals_and_width(tmp_path, monkeypatch):
    cases = [
        ("M4", "for e in doc['elements']:\n    if e['name'] == 'XM4':\n"
               "        n = e['nets']; n['g'], n['d'] = n['d'], n['g']"),
        ("vdd", "for e in doc['elements']:\n    if e['name'] == 'vdd':\n"
                "        n = e['nets']; n['p'], n['n'] = n['n'], n['p']"),
        ("R1", "for e in doc['elements']:\n    if e['name'] == 'R1':\n"
               "        n = e['nets']; n['p'], n['n'] = n['n'], n['p']"),
        ("M3", "for e in doc['elements']:\n    if e['name'] == 'XM3': e['params']['w'] += 1"),
    ]
    text = DECK.replace("iref vdd VBN 20u", "iref vdd VBN 20u\nR1 OUT P 10k")
    for element, src in cases:
        fake_worker(tmp_path, monkeypatch, src)
        with pytest.raises(NetlistError) as ei:
            silk_import.load(deck(tmp_path, text))
        assert ei.value.element == element, element


# ---- spec signs and the exemption list

def _ranges_with(tmp_path, src, old, new, name="r.toml"):
    t = (SPECS / src).read_text()
    assert old in t
    p = tmp_path / name
    p.write_text(t.replace(old, new, 1))
    return p


def _signs(rg_path, sp="ota5_unity.sp"):
    rg = ranges.load(rg_path)
    net = netlist.load(SPECS / sp, models=rg.models)
    netlist.validate_ranges(net, rg)      # structural: still accepts (vectors use such specs)
    netlist.spec_signs(net, rg)


@pytest.mark.parametrize("src,old,new,key", [
    ("ota5_unity.toml", "margin = 0.02", "margin = -0.01", "spec.margin"),
    ("ota5_unity.toml", "d_min = 0.02", "d_min = 0", "spec.d_min"),
    ("ota5_unity.toml", "d_min = 0.02", "d_min = -0.01", "spec.d_min"),
    ("ota5_unity_gain.toml", "min = 65", "min = 0", "spec.gain.min"),
    ("ota5_unity_gain.toml", "min = 65", "min = -5", "spec.gain.min"),
    ("ota5_unity.toml", "triode_by_design = []",
     'triode_by_design = ["M1", "M2", "M3", "M4", "M5", "MB1"]', "spec.triode_by_design"),
])
def test_front_end_refuses_spec_signs(tmp_path, capsys, src, old, new, key):
    p = _ranges_with(tmp_path, src, old, new)
    with pytest.raises(NetlistError) as e:
        _signs(p)
    assert e.value.element == key
    # prove refuses before any search, with the key in its one-line report
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(p), "-o", str(tmp_path / "X.lean"),
                       "--no-falsify"]) == 1
    assert key in capsys.readouterr().out
    assert not (tmp_path / "X.lean").exists()


def test_front_end_allows_zero_margin_states_and_partial_exemption(tmp_path):
    _signs(_ranges_with(tmp_path, "ota5_unity.toml", "margin = 0.02", "margin = 0"))
    _signs(_ranges_with(tmp_path, "ota5_unity.toml", "triode_by_design = []",
                        'triode_by_design = ["M1", "M2", "M3", "M4", "M5"]', name="r2.toml"))
    # [states]: d_min = 0 and every MOS exempt are allowed (no MeetsSpec is stated)
    _signs(SPECS / "latch.toml", "latch.sp")
    _signs(SPECS / "cmos_latch.toml", "cmos_latch.sp")


def test_prove_prints_the_spec_values(tmp_path, capsys):
    out = tmp_path / "Ota5Unity.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"), "-o",
                       str(out), "--work", str(tmp_path / "w")]) == 0
    assert ("spec: every MOS not exempt has vds - vdsat >= 0.02 V and vgs - vt >= 0.02 V; "
            "exempt (triode_by_design): none") in capsys.readouterr().out


def test_prove_refuses_a_zero_radius(tmp_path, capsys, monkeypatch):
    """A radius that rounds to 0 µV would make the isolation clause vacuous: no module."""
    real = cert.claim_from_cover

    def zeroed(net, rg, cr):
        doc = real(net, rg, cr)
        doc["isolation"][next(iter(doc["isolation"]))] = "0.000000"
        return doc
    monkeypatch.setattr(cert, "claim_from_cover", zeroed)
    out = tmp_path / "Ota5Unity.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"), "-o",
                       str(out), "--work", str(tmp_path / "w"), "--no-falsify"]) == 1
    assert "isolation radius rounds to 0" in capsys.readouterr().out
    assert not out.exists()
    # --check of a committed module refuses the same way (the derived claim is the source)
    assert prove.main(["--check", str(ROOT / "AnalogLeanCerts" / "Ota5Unity.lean")]) == 1
    assert "isolation radius rounds to 0" in capsys.readouterr().out
