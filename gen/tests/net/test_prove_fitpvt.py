"""Generator side of the PVT-box kind: emitted table values equal the fit file exactly, copies
share one def, and the audit refusals A6/A7/A8 fire."""
import re
from fractions import Fraction

from net import prove_fitpvt as G, ranges, netlist
from net.devmodels import fitpvt
from tests.net.test_fitpvt import DECK, FIT, RANGES, setup


def test_emitted_values_are_the_fit_file(tmp_path):
    net, rg = setup(tmp_path)
    assert G.problems(net, rg) == []
    text = G.lean_fits(net, rg)
    F = fitpvt._T["dev"]["M1"]
    nums = [Fraction(int(a), int(b)) for a, b in re.findall(r"\((-?\d+) / (\d+) : Rat\)", text)]
    # the CPoly defs first (g0, d0, b0, each term's), then the fit: coordinates, halves, bands
    want = [c for _, c in F["g0"]] + [c for _, c in F["d0"]] + [c for _, c in F["b0"]]
    want += [c for _, q in F["terms"] for _, c in q]
    want += [G.FP.T_MID, G.FP.T_HALF, Fraction(0), Fraction(1)]
    want += list(F["half"]) + list(F["eps"])
    assert nums == want
    # every exponent list is typed and every CPoly is its own def (default elaboration limits)
    assert not re.search(r"\(\[\d", text.replace("(([", "")), "untyped exponent list"
    assert "def fit0_g0 : NetCheck.CPoly := " in text and "g0 := fit0_g0" in text
    assert f"def fit0_t{len(F['terms']) - 1} : NetCheck.CPoly := " in text
    k = list(rg.sources).index("lv_n")
    assert f"(.ext {k}), " in text and "def fits : NetCheck.FitTableC" in text


def test_copies_share_one_def(tmp_path):
    fit = FIT.format(gds="1.000000000000")
    fit2 = fit + fit[fit.index("[device.M1]"):].replace("[device.M1]", "[device.M1b]")
    (tmp_path / "f.toml").write_text(fit2)
    (tmp_path / "d.sp").write_text(DECK.replace("M1 G G 0 0 nfet_01v8 W=7 L=1",
                                                "M1 G G 0 0 nfet_01v8 W=7 L=1\nM1b G G 0 0 nfet_01v8 W=7 L=1"))
    (tmp_path / "r.toml").write_text(RANGES.format(fit=tmp_path / "f.toml"))
    rg = ranges.load(tmp_path / "r.toml")
    net = netlist.load(tmp_path / "d.sp", models=rg.models)
    text = G.lean_fits(net, rg)
    assert text.count("def fit0 ") == 1 and "def fit1 " not in text
    assert '("M1", [fit0])' in text and '("M1b", [fit0])' in text
    # a gain break at one of two parallel copies is refused (A7)
    (tmp_path / "r2.toml").write_text(RANGES.format(fit=tmp_path / "f.toml")
                                      + '[spec.gain]\nbreak = "M1.g"\nmin = 1\n')
    rg2 = ranges.load(tmp_path / "r2.toml")
    assert any("parallel copies ['M1b']" in p for p in G.problems(net, rg2))


def test_window_reaching_vds_zero_refused(tmp_path):
    net, rg = setup(tmp_path)
    fitpvt._T["dev"]["M1"]["half"][1] = Fraction("0.69")    # d0 min over the box is 0.67
    assert any(p.startswith("A8: M1") for p in G.problems(net, rg))


def test_coordinate_range_must_be_mid_half(tmp_path):
    (tmp_path / "f.toml").write_text(FIT.format(gds="1.000000000000"))
    (tmp_path / "d.sp").write_text(DECK)
    (tmp_path / "r.toml").write_text(RANGES.format(fit=tmp_path / "f.toml").replace("lv = [-1, 1]", "lv = [-1, 0.5]"))
    rg = ranges.load(tmp_path / "r.toml")
    net = netlist.load(tmp_path / "d.sp", models=rg.models)
    assert any(p.startswith("A6: lv_n") for p in G.problems(net, rg))


def test_module_body_names_the_coordinate_fit_checker_and_theorems(tmp_path):
    """The module `prove` writes for the PVT-box kind: imports, `checked`/`gchecked` over
    `NetCheck.Dev.FitPVT.checkCertC`/`checkGCertC`, the statement from their soundness
    theorems, and the reference model's `margin` statement nowhere."""
    from net import check, prove
    net, rg = setup_ev(tmp_path)
    w = ((1, 2), (3, 2))
    claim = check.Claim(windows={nd: w for nd in net.nodes},
                        isolation={nd: (1, 1000) for nd in net.nodes})
    body = prove.lean_pvt_body("M", net, rg, claim, "NC1 1 1 1 L", gain=False)
    assert body.startswith("import NetCheck\nimport NetCheck.Dev.FitPVT\n"
                           "import AnalogLean.Net.Dev.FitPVTSound\n")
    assert ("theorem checked : NetCheck.Dev.FitPVT.checkCertC fits netlist ranges spec cert "
            "= true := by\n  native_decide\n") in body
    assert "NetSound.FitPVT.checkCertC_sound fits netlist ranges spec cert checked" in body
    assert "∀ D : Net.DevFamP, Net.FitsAllFP ranges netlist fits D →" in body
    assert "Net.MeetsWindowsFC netlist spec fits p v" in body and "MeetsGainFP" not in body
    assert "def fits : NetCheck.FitTableC" in body and '(.named "fitpvt")' in body
    assert "9 had their 1 kept coordinate inside the box" in body


EXTRA = """ngspice = "ngspice-test"
band_rule = "the frozen rule"
deck_sha256 = "{deck_sha}"
[library]
"lib/montecarlo.spice" = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
[mc]
variables = 5
[box]
draws = 10
inside = 9
kept = 1
[corners]
source = "testlog"
w_um = 7
l_um = 1
temp_c = 27
bias = "test bias"
fit_sigma = 3
fit_vars = ["lv", "dq"]
fit_temps_c = [-40, 27, 125]
fit_method = "Levenberg-Marquardt"
miss_pct = { ss = 3.8, ff = 4.7, sf = 51.4, fs = 45.5 }
no_fit_within_pct = 10
no_fit_within = ["sf", "fs"]
explanation = "a test reason"
rows = [
  { card = "ss", kind = "corner", n_ua = 1.5, n_pct = -10.0, p_ua = 2.5, p_pct = 5.0 },
  { card = "MC nominal", kind = "mc", n_ua = 7.0, n_pct = 0.0, p_ua = 6.0, p_pct = 0.0 },
]
"""


def _sha(path):
    import hashlib
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def setup_ev(tmp_path, extra=EXTRA, deck=DECK, fit_edit=lambda f: f, monkeypatch=None):
    base_edit = fit_edit
    fit_edit = lambda f: base_edit(f.replace("dropped = []\n", 'dropped = ["dq"]\n'))
    """The synthetic circuit with a complete evidence record; the repository root is `tmp_path`
    (the PVT kind refuses inputs outside the repository)."""
    (tmp_path / "d.sp").write_text(deck)
    fit = FIT.format(gds="1.000000000000")
    fit = fit.replace('kind = "pvt-box"\n', 'kind = "pvt-box"\n'
                      + extra.replace("{deck_sha}", _sha(tmp_path / "d.sp")))
    (tmp_path / "f.toml").write_text(fit_edit(fit))
    (tmp_path / "r.toml").write_text(RANGES.format(fit="f.toml"))
    G.FP.ROOT = str(tmp_path)
    rg = ranges.load(tmp_path / "r.toml")
    return netlist.load(tmp_path / "d.sp", models=rg.models), rg


def _claim(net):
    from net import check
    return check.Claim(windows={nd: ((1, 2), (3, 2)) for nd in net.nodes},
                       isolation={nd: (1, 1000) for nd in net.nodes})


def _body(net, rg, gain=False):
    from net import prove
    return prove.lean_pvt_body("M", net, rg, _claim(net), "NC1 1 1 1 L", gain=gain)


def _refused(net, rg, pattern):
    import pytest
    with pytest.raises(ValueError, match=pattern):
        _body(net, rg)


def test_evidence_paragraphs_state_hypothesis_box_and_corners(tmp_path):
    """Review I1: the bands are a sampled hypothesis, set from the samples they are checked
    against; the box is a worst-case box, not a yield figure, and the hold count is about the
    kept coordinates; the corner misses, the unreachable corners and the measuring conditions;
    MC rows apart from the corner cards."""
    net, rg = setup_ev(tmp_path)
    words = " ".join(G.evidence_words(G.fit_toml(), rg))
    k = list(rg.sources).index("lv_n")
    for s in (f"lv (.ext {k}; σ 1; read by n)",
              "Dropped (measured; not coordinates of the theorem; their effect enters the bands)",
              "the bands are a hypothesis supported by finite sampling",
              "they are not proven bounds",
              "were set from the same samples they are checked against",
              "no independent set remains",
              "worst-case box", "not a yield figure",
              "of 10 seeded Gaussian draws of all 5 Monte Carlo variables, 9 had their 1 kept "
              "coordinate inside the box",
              "σ is the AGAUSS σ in critical.spice, in that file's units",
              "A fit of each corner card by the 1 coordinates and the 1 dropped variables, each "
              "within ±3σ, found by an iterative optimiser from one start (Levenberg-Marquardt; it "
              "need not find the best fit) on the cards' windows at -40, 27 and 125 °C, misses ss by up to 3.8 %, ff by up to 4.7 %, "
              "sf by up to 51.4 % and fs by up to 45.5 %",
              "the best fit over the 1 coordinates alone cannot miss by less than the best fit "
              "over all 2; neither best fit is known",
              "For sf and fs no fit within 10 % was found (our threshold; found by that optimiser, "
              "not a proof). An explanation, not a measurement: a test reason.",
              "single W = 7 µm, L = 1 µm device at 27 °C",
              "ss: n 1.5 µA (-10.00 % vs tt), p 2.5 µA (+5.00 % vs tt)",
              "Monte Carlo rows, not corner cards: MC nominal: n 7 µA"):
        assert s in words, s
    assert "?" not in words and "not recorded" not in words
    assert G._range_words(net, rg) == "T in [-40, 125] °C, vdd 1.8 V, iref in [19, 21] µA"


def test_module_body_carries_the_evidence_and_no_kernel_line(tmp_path):
    net, rg = setup_ev(tmp_path)
    body = _body(net, rg)
    assert "the bands are a hypothesis supported by finite sampling" in body
    assert "square-law" in body                 # the unused square-law fields are marked


def test_comment_injection_refused(tmp_path):
    """Review I2: a fit-file field that would close the doc comment and inject a declaration."""
    inj = 'dropped = ["dq", "x -/ theorem bad : False := sorry /- y"]\n'
    net, rg = setup_ev(tmp_path, fit_edit=lambda f: f.replace('dropped = ["dq"]\n', inj))
    _refused(net, rg, "fit file field coords.dropped")
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace("n_ua = 1.5", 'n_ua = "1.5 -/ x /-"'))
    _refused(net, rg, "fit file field corners.rows.0.n_ua: not a number")
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace('"a test reason"', '"a /- b"'))
    _refused(net, rg, "fit file field corners.explanation")
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace("n_ua = 1.5", "n_ua = nan"))
    _refused(net, rg, "corners.rows.0.n_ua: not a finite number")
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace("draws = 10", "draws = inf"))
    _refused(net, rg, "box.draws: not a finite number")
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace("draws = 10", 'draws = "10"'))
    _refused(net, rg, "fit file field box.draws: not a number")


def test_corner_and_box_records_required(tmp_path):
    """Review I3 (A11): missing keys or empty rows are refused, never printed as '?'."""
    net, rg = setup_ev(tmp_path, extra=EXTRA[:EXTRA.index("[box]")])
    _refused(net, rg, "rule A11")
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace("kept = 1\n", ""))
    _refused(net, rg, r"\[box\] lacks kept")
    rows = EXTRA[EXTRA.index("rows = ["):]
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace(rows, "rows = []\n"))
    _refused(net, rg, "corners.rows")
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace("miss_pct = { ss = 3.8, ", "miss_pct = { "))
    _refused(net, rg, "corners.miss_pct")


def test_n_card_reading_p_only_coordinate_refused(tmp_path):
    """Review I3 (A5): the card's polarity must be among the readers of every coordinate."""
    net, rg = setup_ev(tmp_path, fit_edit=lambda f: f.replace('read_by = "n"', 'read_by = "p"'))
    assert any("A5: M1 (n card) reads lv" in p for p in G.problems(net, rg))


def test_mult_card_refused(tmp_path):
    """Review I3 (A7): W = 3.5 with m = 2 folds to W/L = 7 and must not pass as W = 7."""
    net, rg = setup_ev(tmp_path, deck=DECK.replace("W=7 L=1", "W=3.5 L=1 m=2"))
    assert any("A7: M1 has m=" in p for p in G.problems(net, rg))


def test_copies_must_have_identical_entries(tmp_path):
    """Review I3 (A7): parallel copies of a device carry identical fit entries."""
    two = DECK.replace("M1 G G 0 0 nfet_01v8 W=7 L=1",
                       "M1 G G 0 0 nfet_01v8 W=7 L=1\nM1b G G 0 0 nfet_01v8 W=7 L=1")

    def add_copy(f, eps="0.010000000000"):
        dev = f[f.index("[device.M1]"):]
        return f + dev.replace("[device.M1]", "[device.M1b]").replace(
            'eps = ["0.010000000000"', f'eps = ["{eps}"', 1)
    net, rg = setup_ev(tmp_path, deck=two, fit_edit=add_copy)
    assert not any("A7: copies" in p for p in G.problems(net, rg))
    net, rg = setup_ev(tmp_path, deck=two, fit_edit=lambda f: add_copy(f, "0.020000000000"))
    assert any("A7: copies M1, M1b" in p for p in G.problems(net, rg))


def test_diode_in_deck_refused(tmp_path):
    """Review I3 (A5 'nowhere else'): the kind stamps no diodes, resx, vtOff or betaOff."""
    net, rg = setup_ev(tmp_path, deck=DECK.replace(".end", "D1 G 0 dq\n.end"),
                       fit_edit=lambda f: f)
    rgtext = (tmp_path / "r.toml").read_text().replace(
        "[models]", "[diodes.dq]\nis0_ua = 1e-11\nn = 1\nxti = 3\neg = 1.11\n\n[models]")
    (tmp_path / "r.toml").write_text(rgtext)
    rg = ranges.load(tmp_path / "r.toml")
    net = netlist.load(tmp_path / "d.sp", models=rg.models)
    assert any("A5: the deck has diodes" in p for p in G.problems(net, rg))


def test_deck_and_fit_file_binding(tmp_path):
    """Review I3: the fit file's deck_sha256 is the deck's; the loaded fit file is the ranges'
    [fit] file; inputs outside the repository are refused."""
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace("{deck_sha}", "0" * 64))
    _refused(net, rg, "deck_sha256")
    net, rg = setup_ev(tmp_path)
    G.FP.ROOT = str(tmp_path / "elsewhere")
    _refused(net, rg, "outside the repository")
    net, rg = setup_ev(tmp_path)
    G.FP._T["path"] = str(tmp_path / "other.toml")
    _refused(net, rg, "is not the ranges file's")


def test_fit_file_changed_after_load_refused(tmp_path):
    """Review I4: the fit file is hashed at load; a change before writing is refused."""
    net, rg = setup_ev(tmp_path)
    with open(tmp_path / "f.toml", "a") as f:
        f.write("# changed\n")
    _refused(net, rg, "changed since it was loaded")


def test_second_reader_compares_written_table_with_fit_file(tmp_path):
    """Review I3: an independent reader of the written `fits` text against the fit file."""
    net, rg = setup_ev(tmp_path)
    body = _body(net, rg)
    names = [e.name for e in net.mos]
    assert G.second_reader(body, G.FP._T["path"], names, rg) == []
    bad = body.replace("(800 / 1 : Rat)", "(801 / 1 : Rat)", 1)
    assert bad != body
    assert any("M1" in p and "terms" in p
               for p in G.second_reader(bad, G.FP._T["path"], names, rg))
    k = list(rg.sources).index("lv_n")
    co = f"((.ext {k}), (0 / 1 : Rat), (1 / 1 : Rat))"
    assert co in body
    for wrong in (f"((.ext {k - 1}), (0 / 1 : Rat), (1 / 1 : Rat))",       # index
                  f"((.ext {k}), (1 / 10 : Rat), (1 / 1 : Rat))",          # mid
                  f"((.ext {k}), (0 / 1 : Rat), (1 / 2 : Rat))"):          # half
        p = G.second_reader(body.replace(co, wrong), G.FP._T["path"], names, rg)
        assert any("M1: coords" in x for x in p), wrong
    t_mid = "(.temp, (6313 / 20 : Rat), (165 / 2 : Rat))"
    assert t_mid in body
    p = G.second_reader(body.replace(t_mid, "(.temp, (6313 / 20 : Rat), (83 / 1 : Rat))"),
                        G.FP._T["path"], names, rg)
    assert any("M1: coords" in x for x in p)



def test_names_must_be_identifiers(tmp_path):
    """Delta check 1: an element name that would close the comment is refused."""
    net, rg = setup_ev(tmp_path, deck=DECK.replace("M1 G G", "M1-/#exit/- G G"),
                       fit_edit=lambda f: f.replace("[device.M1]", '[device."M1-/#exit/-"]'))
    assert any("are not [A-Za-z0-9_]+" in p for p in G.problems(net, rg))


def test_expression_deck_source_and_lambda_refusals(tmp_path):
    """Review I3 (A5 'nowhere else'), each refusal on its own."""
    import types
    net, rg = setup_ev(tmp_path)
    assert G.problems(net, rg) == []
    r1 = types.SimpleNamespace(**{k: getattr(rg, k) for k in rg.__dataclass_fields__})
    r1.uses_expressions = lambda: True
    r1.deck_sources = rg.deck_sources
    r1.model_param = rg.model_param
    assert any("expressions" in p for p in G.problems(net, r1))
    r2 = types.SimpleNamespace(**vars(r1))
    r2.uses_expressions = lambda: False
    r2.deck_sources = lambda: ["lv_n"]
    assert any("are deck sources" in p for p in G.problems(net, r2))
    r3 = types.SimpleNamespace(**vars(r2))
    r3.deck_sources = rg.deck_sources
    r3.lambdas = {"n": "lv_n"}
    assert any("ranged lambda0" in p for p in G.problems(net, r3))


def test_absolute_fit_path_refused(tmp_path):
    """Review Q4: the ranges' [fit] file is a path from the repository root."""
    net, rg = setup_ev(tmp_path)
    (tmp_path / "r.toml").write_text(RANGES.format(fit=tmp_path / "f.toml"))
    rg = ranges.load(tmp_path / "r.toml")
    _refused(net, rg, "is not a path from the repository root")


def test_banned_word_in_fit_text_refused(tmp_path):
    """A Lean keyword acceptance refuses (here `local`) in a printed fit-file field."""
    net, rg = setup_ev(tmp_path, extra=EXTRA.replace('"a test reason"', '"a local reason"'))
    _refused(net, rg, "words acceptance refuses")


def test_shard_cut_covers_the_tree_with_the_largest_parts_split():
    """`pvt_shard_cut`: the parts' paths are disjoint, cover every leaf, and the part with most
    leaves is split first; `_box_expr` refines `rootBox ranges` along the path."""
    from net import prove
    leaf = ("leaf",)
    t = ("split", 6, 10, ("split", 7, -3, leaf, ("split", 7, 5, leaf, leaf)), leaf)
    cut, at = prove.pvt_shard_cut(t, 3)
    assert cut == ["00", "01", "1"]
    assert sum(prove._leaf_count(at(p)) for p in cut) == prove._leaf_count(t) == 4
    assert prove.pvt_shard_cut(t, 1)[0] == [""]
    assert prove.pvt_shard_cut(t, 99)[0] == ["00", "010", "011", "1"]
    assert prove._box_expr(t, "01") == ("(NetCheck.upperBox (NetCheck.lowerBox "
                                       "(NetCheck.rootBox ranges) 6 (10)) 7 (-3))")


def _sharded_copy(tmp_path):
    """The committed sharded PVT-box gain module (final file, Base, parts, cert.nc2) copied
    under tmp_path, or None when it is not in this tree."""
    import shutil
    from net import prove
    src = prove.ROOT / "AnalogLeanCerts" / "Ota5UnityW7PvtGain.lean"
    if not src.exists():
        return None
    shutil.copy(src, tmp_path / src.name)
    shutil.copytree(src.parent / src.stem, tmp_path / src.stem)
    return tmp_path / src.name


def test_check_regenerates_every_file_of_the_sharded_gain_module(tmp_path, monkeypatch):
    """`prove --check` of a sharded PVT-box gain module: every file regenerated from the pinned
    cert.nc2 and Base's claim equals the committed one (the Lean verdict stubbed out here); an
    edited part, an extra file and an edited cert.nc2 are each reported."""
    import pytest
    from net import prove
    final = _sharded_copy(tmp_path)
    if final is None:
        pytest.skip("Ota5UnityW7PvtGain is not in this tree")
    monkeypatch.setenv("ANALOG_GATE", "lean")        # never the Python checker (deprecated)
    monkeypatch.setattr(fitpvt, "ROOT", str(prove.ROOT))   # other tests point it elsewhere
    monkeypatch.setattr(prove, "SECOND_READER", "off")
    monkeypatch.setattr(prove, "leanexe_gate", lambda full: "")
    import io, os
    opened, real_open = [], io.open

    def counting(file, *a, **k):       # the final file is read once (one snapshot is checked)
        if not isinstance(file, int) and os.path.realpath(os.fspath(file)) == str(final):
            opened.append(file)
        return real_open(file, *a, **k)
    monkeypatch.setattr(io, "open", counting)
    assert prove.check_file(str(final)) == 0
    monkeypatch.setattr(io, "open", real_open)
    assert len(opened) == 1, opened
    part = tmp_path / "Ota5UnityW7PvtGain" / "Part3.lean"
    good = part.read_bytes()
    part.write_bytes(good.replace(b"theorem pchecked_3", b"theorem pchecked_3 ", 1))
    assert prove.check_file(str(final)) == 1
    part.write_bytes(good)
    (tmp_path / "Ota5UnityW7PvtGain" / "Extra.lean").write_text("-- x\n")
    assert prove.check_file(str(final)) == 1
    (tmp_path / "Ota5UnityW7PvtGain" / "Extra.lean").unlink()
    cert = tmp_path / "Ota5UnityW7PvtGain" / "cert.nc2"
    good_cert = cert.read_bytes()
    cert.write_bytes(good_cert + b" ")
    assert prove.check_file(str(final)) == 1
    cert.write_bytes(good_cert)
    for f in (tmp_path / "Ota5UnityW7PvtGain" / "Base.lean", final):
        good = f.read_bytes()
        i = good.rindex(b"end Ota5UnityW7PvtGain")
        f.write_bytes(good[:i] + b" " + good[i:])          # one byte in the body
        assert prove.check_file(str(final)) == 1, f.name
        f.write_bytes(good)
    assert prove.check_file(str(final)) == 0


def test_check_of_each_committed_fitpvt_module(monkeypatch, capsys):
    """`prove --check` regenerates both committed PVT-box modules (the unsharded DC module and
    the sharded gain module) byte for byte (Lean verdict stubbed out), and a failure inside the
    regeneration is a STALE line, never a traceback."""
    import pytest
    from net import prove
    mods = [prove.ROOT / "AnalogLeanCerts" / f"{m}.lean"
            for m in ("Ota5UnityW7Pvt", "Ota5UnityW7PvtGain")]
    if not all(f.exists() for f in mods):
        pytest.skip("the PVT-box modules are not in this tree")
    monkeypatch.setenv("ANALOG_GATE", "lean")        # never the Python checker (deprecated)
    monkeypatch.setattr(fitpvt, "ROOT", str(prove.ROOT))   # other tests point it elsewhere
    monkeypatch.setattr(prove, "SECOND_READER", "off")
    monkeypatch.setattr(prove, "leanexe_gate", lambda full: "")
    for f in mods:
        assert prove.check_file(str(f)) == 0, f.name

    def boom(*a, **k):
        raise TypeError("injected")
    monkeypatch.setattr(prove, "lean_pvt_body", boom)
    capsys.readouterr()
    for f in mods:
        assert prove.check_file(str(f)) == 1
        out = capsys.readouterr().out
        assert "STALE: cannot be regenerated: TypeError: injected" in out, out


def test_text_only_check_is_for_fitpvt_modules_and_says_it_is_not_a_lean_verdict(
        monkeypatch, capsys):
    """`prove --check --text-only`: on a PVT-box module the files are compared and the Lean
    EVAL is not run (the output says it is not a Lean verdict); on any other module it is
    refused (exit 2); plain `--check` on a PVT-box module runs the Lean EVAL."""
    import pytest
    from net import prove
    pvt = [prove.ROOT / "AnalogLeanCerts" / f"{m}.lean"
           for m in ("Ota5UnityW7Pvt", "Ota5UnityW7PvtGain")]
    other = prove.ROOT / "AnalogLeanCerts" / "Ota5Unity.lean"
    if not all(f.exists() for f in pvt + [other]):
        pytest.skip("the modules are not in this tree")
    monkeypatch.setenv("ANALOG_GATE", "lean")
    monkeypatch.setattr(fitpvt, "ROOT", str(prove.ROOT))
    monkeypatch.setattr(prove, "SECOND_READER", "off")
    gated = []
    monkeypatch.setattr(prove, "leanexe_gate", lambda full: gated.append(1) or "")
    capsys.readouterr()
    for f in pvt:
        assert prove.check_file(str(f), text_only=True) == 0
        assert "NOT a Lean verdict" in capsys.readouterr().out
    assert gated == []
    assert prove.check_file(str(other), text_only=True) == 2
    assert "PVT-box (fitpvt) modules only" in capsys.readouterr().out
    for f in pvt:
        assert prove.check_file(str(f)) == 0
    assert len(gated) == 2
