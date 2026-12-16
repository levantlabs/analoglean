"""offcheck: the [spec.offset] difference window in cli sample / spicecheck --lean."""
import numpy as np
import pytest

from gen.net import numeric, offcheck, prove, spicecheck

DECK, RG = "specs/net/ota5_unity.sp", "specs/net/ota5_unity_mm.toml"
needs_ngspice = pytest.mark.skipif(spicecheck.ngspice_path() is None, reason="no ngspice")


def module_text(lo="(-1 / 50 : Rat)", hi="(1 / 50 : Rat)", out_win=None):
    """The parts of a dcxw module the cross-checks read (windows wide, the [spec.offset] one)."""
    w = "⟨(0 / 1 : Rat), (2 / 1 : Rat)⟩"
    wo = out_win or w
    return (
        'def netlist : NetCheck.Netlist 4 2 15 where\n'
        '  nodeNames := ["A", "P", "OUT", "VBN"]\n'
        '  rails := [⟨"vdd", "vdd", (.ext 0)⟩, ⟨"vcm", "vcm", (.ext 1)⟩]\n'
        '  T0 := (6003 / 20 : Rat)\n\n'
        'def spec : NetCheck.Spec 4 where\n'
        '  margin := (1 / 50 : Rat)\n  dMin := (1 / 50 : Rat)\n  triodeByDesign := []\n'
        f'  windows := [{w}, {w}, {wo}, {w}]\n'
        '  rads := [(1 / 1000 : Rat), (1 / 1000 : Rat), (1 / 1000 : Rat), (1 / 1000 : Rat)]\n\n'
        'def wins : List (NetCheck.DiffWin 4 2) :=\n'
        f'  [⟨.free 2, .rail 1, {lo}, {hi}⟩]\n\n'
        'def cert : String := ""\n')


def load():
    return prove.load_inputs(DECK, RG)


def test_read_wins_and_ranges_agreement():
    net, rg = load()
    assert offcheck.read_wins(module_text()) == [("OUT", "vcm", -0.02, 0.02)]
    assert offcheck.wins_problems(offcheck.read_wins(module_text()), rg) == ""
    assert "differ" in offcheck.wins_problems(
        offcheck.read_wins(module_text("(-1 / 100 : Rat)", "(1 / 100 : Rat)")), rg)
    assert offcheck.read_wins("def spec : NetCheck.Spec 4 where\n") == []


def test_process_points_keep_offsets_at_midpoints():
    net, rg = load()
    pts = offcheck.process_points(rg)
    assert len(pts) == len(spicecheck.points(rg)) == 65      # 4 processes x 2^4 + nominal
    idx = offcheck.offset_indices(rg)
    assert len(idx) == 12 and all(p[j] == 0 for _, p in pts for j in idx)


def test_extreme_corners_bracket_the_patterns():
    """The sensitivity corners give the max and min of V(OUT) − V(vcm) over all 4096 sign
    patterns at nominal process (the offset is close to linear in the offsets)."""
    net, rg = load()
    model = numeric.Model(net, rg)
    lo, hi = np.zeros(4), np.full(4, 2.0)
    solve = offcheck._solver(net, rg, model, lo, hi)
    w = ("OUT", "vcm", -0.02, 0.02)
    pts = offcheck.corner_points(net, rg, model, w, solve)
    d = {lab: offcheck.diff(net, rg, w, solve(q, x0), q) for lab, q, x0 in pts}
    pat = [v for k, v in d.items() if k.startswith("nominal offsets ")
           and k.split()[-1] not in ("up", "down")]
    assert len(pat) == 4096
    assert abs(d["nominal offsets up"] - max(pat)) < 1e-9
    assert abs(d["nominal offsets down"] - min(pat)) < 1e-9


def test_sample_violation_reported():
    net, rg = load()
    s = numeric.sample(net, rg, 50, 1)
    out = []
    tight = module_text("(-1 / 1000 : Rat)", "(1 / 1000 : Rat)")
    bad = offcheck.sample_against_lean(net, rg, s, tight, log=out.append)
    assert bad and "differ from [spec.offset]" in bad[0]       # the window must be the file's
    bad = offcheck.sample_against_lean(net, rg, s, module_text(), log=out.append)
    assert bad == [] and any("smallest slack" in ln for ln in out)
    rg2 = rg.__class__(**{**rg.__dict__, "offset": rg.offset.__class__("OUT", "vcm", (1, 100))})
    bad = offcheck.sample_against_lean(net, rg2, s, module_text("(-1 / 100 : Rat)",
                                                               "(1 / 100 : Rat)"), log=out.append)
    assert any("outside [-10, 10] mV" in b for b in bad)


@needs_ngspice
def test_spice_offset_window():
    net, rg = load()
    out = []
    bad = offcheck.spice_against_lean(net, rg, open(DECK).read(), module_text(),
                                      spicecheck.ngspice_path(), log=out.append)
    assert bad == [], bad
    assert any("195 points" in ln for ln in out)


def test_unreadable_or_missing_wins_is_a_violation():
    net, rg = load()
    s = numeric.sample(net, rg, 10, 1)
    odd = module_text().replace("[⟨.free 2, .rail 1,", "[⟨ .free 2 , .rail 1 ;")
    bad = offcheck.sample_against_lean(net, rg, s, odd, log=lambda *_: None)
    assert bad and "offset window:" in bad[0]
    gone = module_text().split("def wins")[0] + "def cert : String := \"\"\n"
    bad = offcheck.sample_against_lean(net, rg, s, gone, log=lambda *_: None)
    assert bad and "[spec.offset]" in bad[0]
    two = module_text().replace("(1 / 50 : Rat)⟩]", "(1 / 50 : Rat)⟩, ⟨.free 9⟩]")
    with pytest.raises(Exception):
        offcheck.read_wins(two)


@needs_ngspice
def test_spice_checks_every_node_at_the_offset_corners(monkeypatch):
    """ngspice's VBN moved by 1 mV (a node the window V(OUT) − V(vcm) does not read) is reported
    at the offset corners."""
    net, rg = load()
    real = spicecheck.run_ngspice

    def shifted(text, exe, *a, **k):
        vs = real(text, exe, *a, **k)
        return dict(vs, vbn=vs["vbn"] + 1e-3)
    monkeypatch.setattr(spicecheck, "run_ngspice", shifted)
    bad = offcheck.spice_against_lean(net, rg, open(DECK).read(), module_text(),
                                      spicecheck.ngspice_path(), log=lambda *_: None)
    assert any("offsets up: VBN ngspice" in b for b in bad)
    assert any("offsets down: VBN ngspice" in b for b in bad)
