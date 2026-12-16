"""The forced gain module of `prove` (ranges file with [solve]; gain form 3, docs/net-checker-spec.md
§12) and its cross-checks (`cli sample --lean`, `cli spicecheck --lean`).

Tests that read a deck through silk are skipped without a silk interpreter; ngspice tests
without ngspice.
"""
import argparse
import re
import shutil

import pytest

from net import cli, lean_emit, netlist, prove, ranges, silk_import, spicecheck

from test_prove_gain import BANNED, SPECS, needs_ngspice, needs_silk


@pytest.fixture(scope="module")
def ota_forced(tmp_path_factory):
    d = tmp_path_factory.mktemp("otaf")
    for f in ("ota5_open.sp", "ota5_open.toml"):
        shutil.copy(SPECS / f, d / f)
    out = d / "Ota5Open.lean"
    rc = prove.main([str(d / "ota5_open.sp"), str(d / "ota5_open.toml"), "-o", str(out),
                     "--jobs", "1", "--work", str(d / "work")])
    assert rc == 0
    return d, out


def test_forced_module_contents(ota_forced):
    d, out = ota_forced
    text = out.read_text()
    assert "aux=true quad=true gain=true forced=true\n" in text
    assert ("def solveSpec : NetCheck.SolveSpec 4 where\n"
            "  free := 1  -- source vinp (external parameter 1)\n"
            "  ref := 2  -- source vinn (external parameter 2)\n"
            "  node := 2  -- node OUT\n"
            "  lo := (37 / 50 : Rat)\n  hi := (143 / 100 : Rat)\n"
            "  offsetMax := (1 / 100 : Rat)\n") in text
    assert "  kind := .transfer 1 2  -- from source vinp" in text
    assert re.search(r'^def fcert : String := "NC3 ', text, re.M)
    assert ("theorem fchecked : NetCheck.checkFCert netlist ranges spec gainSpec solveSpec fcert "
            "= true := by\n  native_decide\n") in text
    assert ("theorem gain : Net.MeetsForced netlist ranges spec gainSpec solveSpec :=\n"
            "  NetSound.checkFCert_sound netlist ranges spec gainSpec solveSpec fcert fchecked\n"
            ) in text
    # one native_decide; no DC certificate, no `dc`, no NC2 gain certificate
    assert text.count("native_decide\n") == 1
    for absent in ("def cert :", "def gcert :", "theorem dc", "theorem checked",
                   "theorem gchecked"):
        assert absent not in text
    words = re.findall(r"[#\w]+", text)
    assert not set(words) & set(BANNED), set(words) & set(BANNED)
    doc = " ".join(text.split("theorem fchecked")[1].split())
    for phrase in ("node `OUT` at exactly Vo", "|u − vinn| ≤ 0.01 V",
                   "the reference source `vinn` at the same parameter point",
                   "not the differential gain", "device mismatch is not included",
                   "systematic offset of the mismatch-free model", "about Vo/A at gain A",
                   "nothing is claimed about whether the circuit",
                   "locally unique", "at least 68 V/V", "only needs to be non-empty"):
        assert phrase in doc, phrase


def test_forced_module_spec_rads_follow_unknown_order(ota_forced):
    """`spec.rads` index o is the free source's radius (the unknown u), spec §12.6."""
    d, out = ota_forced
    text = out.read_text()
    claim = lean_emit.read_claim_raw(text)
    rg = ranges.load(d / "ota5_open.toml")
    net = netlist.load(d / "ota5_open.sp", models=rg.models)
    assert list(claim.isolation) == list(net.nodes)
    assert lean_emit.solve_mismatch(net, rg, text) == ""
    bad = text.replace("  offsetMax := (1 / 100 : Rat)", "  offsetMax := (1 / 50 : Rat)")
    assert "differs" in lean_emit.solve_mismatch(net, rg, bad)


def test_forced_module_check_and_regenerate(ota_forced, capsys):
    d, out = ota_forced
    assert prove.main(["--check", str(out)]) == 0
    text = out.read_text()
    toml = d / "ota5_open.toml"
    original = toml.read_text()
    try:
        toml.write_text(original.replace("offset_max = 0.01", "offset_max = 0.02"))
        assert prove.main(["--check", str(out)]) == 1
        assert "ota5_open.toml changed" in capsys.readouterr().out
        assert prove.main(["--regenerate", str(out)]) == 1      # refused: an input changed
        assert out.read_text() == text
    finally:
        toml.write_text(original)
    for old, new in (("  offsetMax := (1 / 100 : Rat)", "  offsetMax := (1 / 50 : Rat)"),
                     ("  node := 2  -- node OUT", "  node := 0  -- node OUT"),
                     ("NetSound.checkFCert_sound netlist", "NetSound.checkFCert_sound  netlist")):
        try:
            out.write_text(text.replace(old, new, 1))
            assert prove.main(["--check", str(out)]) == 1
            assert "STALE" in capsys.readouterr().out
        finally:
            out.write_text(text)
    assert prove.main(["--regenerate", str(out)]) == 0
    assert out.read_text() == text


def test_forced_front_end_rules_refused_before_search(tmp_path, capsys):
    out = tmp_path / "X.lean"
    tm = tmp_path / "o.toml"
    tm.write_text((SPECS / "ota5_open.toml").read_text().replace('ref = "vinn"', 'ref = "iref"'))
    assert prove.main([str(SPECS / "ota5_open.sp"), str(tm), "-o", str(out)]) == 1
    assert not out.exists() and "same kind" in capsys.readouterr().out


def test_forced_sample_cross_check(ota_forced, capsys):
    d, out = ota_forced
    argv = ["sample", str(d / "ota5_open.sp"), str(d / "ota5_open.toml"), "-n", "300",
            "--lean", str(out)]
    assert cli.main(argv) == 0
    o = capsys.readouterr().out
    assert "forced cross-check: 300 solved samples" in o and "0 violations" in o
    text = out.read_text()
    try:
        out.write_text(text.replace("  min := (68 / 1 : Rat)", "  min := (150 / 1 : Rat)"))
        assert cli.main(argv) == 1
        assert "samples with gain vinp -> OUT < 150" in capsys.readouterr().out
        out.write_text(text.replace("  offsetMax := (1 / 100 : Rat)",
                                    "  offsetMax := (1 / 1000 : Rat)"))
        assert cli.main(argv) == 1
        assert "solveSpec" in capsys.readouterr().out
    finally:
        out.write_text(text)


@needs_ngspice
def test_forced_spicecheck(ota_forced, capsys):
    d, out = ota_forced
    rg = ranges.load(d / "ota5_open.toml")
    net = netlist.load(d / "ota5_open.sp", models=rg.models)
    a = argparse.Namespace(lean=str(out))
    assert spicecheck.main(net, rg, a) == 0
    o = capsys.readouterr().out
    assert "129 forced points" in o and "0 violations" in o      # 65 points, 2 swing ends
    text = out.read_text()
    try:
        out.write_text(text.replace("  min := (68 / 1 : Rat)", "  min := (150 / 1 : Rat)"))
        assert spicecheck.main(net, rg, a) == 1
        assert "below the proven 150" in capsys.readouterr().out
    finally:
        out.write_text(text)


def test_pinned_deck_text():
    sp = "* t\nv1 a 0 1 ; c\nr1 a b 1k\n.end\n"
    t = spicecheck._pinned(sp, "b", 0.5, "v1")
    assert "v1 a 0 1 AC 1 ; c" in t and "Vforce__ b 0 0.5\n.end" in t
    t = spicecheck._pinned(sp, "b", 0.5, spicecheck.FORCE)
    assert "v1 a 0 1 ; c" in t and "Vforce__ b 0 0.5 AC 1\n.end" in t
    with pytest.raises(spicecheck.SpiceCheckError):
        spicecheck._pinned(sp, "b", 0.5, "v9")


def test_header_paths_cannot_open_a_lean_comment(tmp_path):
    """A path outside the repository with "/-" (e.g. /tmp/x/-home-y) must not open a nested Lean
    comment in the header; it round-trips through `resolve`."""
    d = tmp_path / "-home-x-" / "a b%"
    d.mkdir(parents=True)
    f = d / "-deck-.sp"
    f.write_text("* t\n")
    r = prove.relpath(f)
    assert "/-" not in r and "-/" not in r and " " not in r
    assert prove.resolve(r) == f.resolve()
    assert prove.relpath(SPECS / "ota5_open.sp") == "specs/net/ota5_open.sp"


@pytest.mark.parametrize("deck,toml,name", [
    ("ota5_unity.sp", "ota5_unity.toml", "Dc"),
    ("ota5_unity.sp", "ota5_unity_gain.toml", "Gain"),
    ("ota5_open.sp", "ota5_open.toml", "Forced"),
])
def test_inputs_cannot_break_lean_comments(tmp_path, deck, toml, name, capsys):
    """DC, gain and forced modules from inputs under a path with "/-" and "-/" segments and a deck
    whose title line holds both delimiters: the module's comments stay well formed, `--check`
    reads the encoded header paths back, and the module is current."""
    d = tmp_path / "x" / "-y-" / "z"
    d.mkdir(parents=True)
    lines = (SPECS / deck).read_text().splitlines()
    lines[0] = "* title -/ with /- both delimiters -/"
    (d / deck).write_text("\n".join(lines) + "\n")
    shutil.copy(SPECS / toml, d / toml)
    out = tmp_path / f"{name}.lean"
    assert prove.main([str(d / deck), str(d / toml), "-o", str(out), "--jobs", "1"]) == 0
    text = out.read_text()
    assert prove.lean_comments_ok(text) == ""
    head = text.split("\n-/\n", 1)[0]
    assert "/-" not in head[2:] and "-/" not in head
    assert prove.main(["--check", str(out)]) == 0
    assert "current" in capsys.readouterr().out


def test_names_in_docstrings_are_neutralised():
    assert prove.nc("M-/2") == "M%2D/2" and prove.nc("a/-b") == "a/%2Db"
    assert prove.nc("vinp") == "vinp" and prove.nc(None) is None
    bad = '/-- gain at `M-/2` -/\ntheorem x : True := trivial\n'
    assert "outside" in prove.lean_comments_ok(bad)
    assert prove.lean_comments_ok("/-- a /- b -/ -/") .startswith("a comment opens")
    assert prove.lean_comments_ok("/-- open") == "a comment is not closed"
    assert prove.lean_comments_ok('def s := "-/ /-"  -- -/ /-\n/-- ok -/') == ""
    from net import ranges, netlist
    from net.ranges import GainSpec
    import dataclasses
    rg = ranges.load(SPECS / "ota5_unity.toml")
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    els = [dataclasses.replace(e, name="M-/2") if e.name == "M2" else e for e in net.elements]
    net2 = dataclasses.replace(net, elements=els)
    rg2 = dataclasses.replace(rg, gain=GainSpec(kind="loop", min=(65, 1), dev="M-/2"),
                              triode_by_design=["M-/2"])
    what, _ = prove.gain_words(net2, rg2)
    assert "-/" not in what and "M%2D/2" in what
    assert "-/" not in prove.lean_gain_spec(net2, rg2).split("def gainSpec")[0][3:-4]


def test_documented_solve_example_parses():
    """The form-3 example of docs/theorems.md is valid TOML that the loader's [solve] and [spec.gain]
    parsers accept, and equals specs/net/fc_open.toml's blocks."""
    import tomllib
    readme = (SPECS.parents[1] / "docs" / "theorems.md").read_text()
    blocks = [b for b in re.findall(r"```toml\n(.*?)```", readme, re.S) if "[solve]" in b]
    assert len(blocks) == 1
    doc = tomllib.loads(blocks[0], parse_float=ranges.Fraction)   # as ranges.load reads it
    s = ranges.parse_solve(doc["solve"])
    g = ranges.parse_gain(doc["spec"]["gain"])
    real = ranges.load(SPECS / "fc_open.toml")
    assert s == real.solve and g == real.gain


def test_uncovered_search_message():
    from net import search
    st = search.Stats(leaves=7, split_offset=40, split_spec=3, split_gain=1)
    rg = ranges.load(SPECS / "ota5_open.toml")
    sargs = argparse.Namespace(time_cap=900.0, stats=st, covered=0.25)
    lines = prove.not_covered(rg, sargs)
    text = "\n".join(lines)
    assert "within 900 s" in lines[0] and "covered 25.00 % with 7 leaves" in text
    assert "offset 40, spec (windows, margin, overdrive) 3, gain 1" in text
    assert "swing is too wide" in text and "offset_max is too small" in text
    assert "gain min is too high" in text
    assert prove.TIME_CAP == 900.0


def test_uncovered_forced_search_fails_with_causes(tmp_path, capsys):
    tm = tmp_path / "o.toml"
    tm.write_text((SPECS / "ota5_open.toml").read_text().replace("offset_max = 0.01",
                                                                 "offset_max = 0.00001"))
    out = tmp_path / "X.lean"
    # the float model breaks offset_max = 10 µV: the falsifier reports it before any search
    # (exit 3, falsify.EXIT_VIOLATED)
    assert prove.main([str(SPECS / "ota5_open.sp"), str(tm), "-o", str(out), "--jobs", "1",
                       "--time-cap", "3"]) == 3
    o = capsys.readouterr().out
    assert not out.exists()
    assert "prove: VIOLATED at p = {" in o and "V(OUT) forced=" in o
    assert "|offset vinp - vinn| = " in o and "vs <= 1e-05 V" in o and "no search run" in o
