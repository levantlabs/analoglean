"""The gain module of `prove` (ranges file with [spec.gain]; docs/net-checker-spec.md §9) and the
gain cross-checks (`cli sample --lean`, `cli spicecheck --lean`).

Tests that read a deck through silk are skipped without a silk interpreter; ngspice tests
without ngspice.
"""
import dataclasses
import pathlib
import re
import shutil
from fractions import Fraction as Q

import numpy as np
import pytest

from net import check, cli, lean_emit, netlist, numeric, numgain, prove, ranges, silk_import, \
    spicecheck
from net.fixed import D
from net.ranges import GainSpec

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
needs_silk = pytest.mark.skipif(not silk_import.available(),
                                reason="no silk interpreter (set SILK_PYTHON)")
needs_ngspice = pytest.mark.skipif(spicecheck.ngspice_path() is None,
                                   reason="ngspice not installed")
BANNED = ("sorry", "axiom", "open", "notation", "instance", "set_option", "macro", "elab",
          "attribute", "unsafe", "implemented_by", "extern", "opaque", "run_cmd", "#eval",
          "syntax")


@pytest.fixture(scope="module")
def ota_gain(tmp_path_factory):
    d = tmp_path_factory.mktemp("otag")
    for f in ("ota5_unity.sp", "ota5_unity_gain.toml"):
        shutil.copy(SPECS / f, d / f)
    out = d / "Ota5UnityGain.lean"
    rc = prove.main([str(d / "ota5_unity.sp"), str(d / "ota5_unity_gain.toml"), "-o", str(out),
                     "--jobs", "1", "--work", str(d / "work")])
    assert rc == 0
    return d, out


def test_gain_module_contents(ota_gain):
    d, out = ota_gain
    text = out.read_text()
    assert "options: shard=1 kernel=false kernel_sample=0 with_dc=true rule=tight aux=true " \
           "quad=true gain=true\n" in text
    assert f"ranges: {prove.relpath(d / 'ota5_unity_gain.toml')} sha256 " \
           f"{prove.sha(d / 'ota5_unity_gain.toml')}" in text
    assert "def gainSpec : NetCheck.GainSpec 4 where\n  kind := .loop \"M2\"\n" \
           "  inverting := false\n  min := (65 / 1 : Rat)\n" in text
    assert re.search(r'^def gcert : String := "NC2 4 10 6 ', text, re.M)
    assert ("theorem gchecked : NetCheck.checkGCert netlist ranges spec gainSpec gcert = true "
            ":= by\n  native_decide\n") in text
    assert ("theorem gain :\n    (∃ p : Net.Params 3, p.In ranges) ∧\n    ∀ p : Net.Params 3, "
            "p.In ranges → ∃ v : Fin 4 → ℝ,") in text
    assert "Net.MeetsGain netlist gainSpec p v :=\n  NetSound.checkGCert_sound_nonvacuous netlist ranges " \
           "spec gainSpec gcert gchecked\n" in text
    # one module, the gain theorem only: no DC certificate, no `dc`
    assert "def cert :" not in text and "theorem dc" not in text and "theorem checked" not in text
    assert text.count("native_decide\n") == 1
    words = re.findall(r"[#\w]+", text)
    assert not set(words) & set(BANNED), set(words) & set(BANNED)
    assert "loop broken at the gate of `M2`" in text and "at least 65 V/V" in text


def test_gain_module_regenerates_and_detects_edits(ota_gain, capsys):
    d, out = ota_gain
    assert prove.main(["--check", str(out)]) == 0
    text = out.read_text()
    toml = d / "ota5_unity_gain.toml"
    original = toml.read_text()
    try:
        toml.write_text(original.replace("min = 65", "min = 64"))
        assert prove.main(["--check", str(out)]) == 1
        assert "ota5_unity_gain.toml changed" in capsys.readouterr().out
    finally:
        toml.write_text(original)
    for old, new in (("  min := (65 / 1 : Rat)", "  min := (66 / 1 : Rat)"),
                     ("kind := .loop \"M2\"", "kind := .loop \"M3\""),
                     ("  inverting := false", "  inverting := true")):
        try:
            out.write_text(text.replace(old, new, 1))
            assert prove.main(["--check", str(out)]) == 1
            assert "STALE" in capsys.readouterr().out
        finally:
            out.write_text(text)
    assert prove.main(["--check", str(out)]) == 0


def test_gain_module_is_deterministic(ota_gain):
    d, out = ota_gain
    before = out.read_bytes()
    assert prove.main([str(d / "ota5_unity.sp"), str(d / "ota5_unity_gain.toml"), "-o",
                       str(out), "--jobs", "1"]) == 0
    assert out.read_bytes() == before


def test_gain_module_refuses_kernel_options(tmp_path, capsys):
    out = tmp_path / "X.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity_gain.toml"), "-o",
                       str(out), "--kernel-sample", "2"]) == 1
    assert not out.exists() and "not available for a gain module" in capsys.readouterr().out


def test_gain_spec_structure_is_refused_before_search(tmp_path, capsys):
    tm = tmp_path / "g.toml"
    tm.write_text((SPECS / "ota5_unity_gain.toml").read_text().replace('"M2.g"', '"M1.g"'))
    out = tmp_path / "X.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(tm), "-o", str(out)]) == 1
    assert not out.exists() and "not an unknown node" in capsys.readouterr().out


def test_dc_options_line_is_unchanged():
    o = dataclasses.make_dataclass("O", ["shard", "kernel", "kernel_sample", "with_dc", "rule",
                                         "aux", "quad"])(1, False, 0, True, "tight", True, True)
    assert prove.options_string(o) == ("shard=1 kernel=false kernel_sample=0 with_dc=true "
                                       "rule=tight aux=true quad=true")
    assert prove.tokens_of("options: " + prove.options_string(o)).gain is False


# ------------------------------------------------------------------ gainSpec emission

def _ota(g):
    rg = dataclasses.replace(ranges.load(SPECS / "ota5_unity.toml"), gain=g)
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    return net, rg


@pytest.mark.parametrize("g", [
    GainSpec(kind="loop", min=(65, 1), dev="M2"),
    GainSpec(kind="loop", min=(-3, 7), dev="M4", inverting=True),
    GainSpec(kind="transfer", min=(99, 100), src="vcm", out="OUT"),
    GainSpec(kind="transfer", min=(1, 50), src="iref", out="VBN", inverting=True),
])
def test_gain_spec_emission_reads_back(g):
    net, rg = _ota(g)
    text = prove.lean_gain_spec(net, rg)
    assert lean_emit.gain_mismatch(net, rg, text) == ""
    assert numgain.spec_of_module(net, rg, text) == g
    if g.kind == "transfer":
        assert f"-- from source {g.src} (external parameter {list(rg.sources).index(g.src)}) " \
               f"to node {g.out} (node {net.nodes.index(g.out)})" in text
    other = dataclasses.replace(rg, gain=dataclasses.replace(g, min=(g.min[0] + 1, g.min[1])))
    assert lean_emit.gain_mismatch(net, other, text)
    words = set(re.findall(r"[#\w]+", text))
    assert not words & set(BANNED)


def test_gain_words_units_and_sign():
    net, rg = _ota(GainSpec(kind="transfer", min=(1, 50), src="iref", out="VBN",
                            inverting=True))
    what, bound = prove.gain_words(net, rg)
    assert "V/µA" in bound and "its negative is at least 0.02" in bound and "at most -0.02" in bound
    net, rg = _ota(GainSpec(kind="transfer", min=(99, 100), src="vcm", out="OUT"))
    what, bound = prove.gain_words(net, rg)
    assert "V/V" in bound and bound.startswith("it is at least")


# ------------------------------------------------------------------ the float gain

def test_numgain_matches_hand_formula(tmp_path):
    sp = """* common source, 2k load
M1  D  G  0  0  nfet_01v8 W=10 L=1
R1  vdd D 2k
vdd vdd 0 1.8
vg  G   0 0.7
.end
"""
    tm = (SPECS / "ota5_unity.toml").read_text()
    tm = tm.replace("[sources.vcm]\nvalue = [0.80, 1.00]      # V, input common mode\n\n"
                    "[sources.iref]\nvalue = [19, 21]          # µA\n",
                    "[sources.vg]\nvalue = [0.65, 0.75]\n")
    (tmp_path / "cs.sp").write_text(sp)
    (tmp_path / "cs.toml").write_text(tm)
    rg = ranges.load(tmp_path / "cs.toml")
    assert list(rg.sources) == ["vdd", "vg"]
    net = netlist.load(tmp_path / "cs.sp", models=rg.models)
    model = numeric.Model(net, rg)
    p = numeric.nominal_params(net, rg)
    x = numeric.gmin_solve(model, p)
    dv = model.devs[0]
    vgs, vds, vsb = model.bias(dv, x, p)
    _, gm, gds, _, reg = numeric.mos_partials(p[dv["jmu"]] * dv["wl"], p[dv["jvt"]],
                                              p[dv["jeta"]], dv["lam"], dv["kappa"], model.T0,
                                              model.theta(p), p[model.jT], vgs, vds, vsb)
    assert reg == "sat"
    G = 1e6 / 2e3
    g = GainSpec(kind="transfer", min=(1, 1), src="vg", out="D", inverting=True)
    a = numgain.gain(model, x, p, g)
    assert abs(a / (-gm / (gds + G)) - 1) < 1e-8
    assert numgain.signed(g, a) == -a > 0


def test_sample_gain_cross_check_flags_a_low_gain(capsys):
    net, rg = _ota(None)
    s = numeric.sample(net, rg, 40, 3)
    text = prove.lean_gain_spec(net, dataclasses.replace(
        rg, gain=GainSpec(kind="loop", min=(65, 1), dev="M2")))
    assert cli.gain_against_lean(net, rg, s, text) == []
    assert "sampled minimum" in capsys.readouterr().out
    text = prove.lean_gain_spec(net, dataclasses.replace(
        rg, gain=GainSpec(kind="loop", min=(1000, 1), dev="M2")))
    bad = cli.gain_against_lean(net, rg, s, text)
    assert len(bad) == 1 and "40 samples" in bad[0]
    assert cli.gain_against_lean(net, rg, s, "def x := 1\n") == []      # DC module


# ------------------------------------------------------------------ ngspice

def test_probe_text():
    """Tian's probe: only the break device's gate token moves to the probe node; a 0 V series
    source from the probe node to the original gate, a 0 A shunt source into the probe node,
    both before `.end`; no inductor or capacitor break."""
    text, gate = spicecheck.probe_text((SPECS / "ota5_unity.sp").read_text(), "M2")
    assert gate == "OUT"
    assert f"M2 OUT {spicecheck.PROBE_E} P 0 nfet_01v8 W=8 L=1" in text
    assert f"{spicecheck.PROBE_V} {spicecheck.PROBE_E} OUT DC 0 AC 1" in text
    assert f"{spicecheck.PROBE_I} 0 {spicecheck.PROBE_E} DC 0 AC 0" in text
    assert text.index(spicecheck.PROBE_I) < text.index(".end")
    assert "1e20" not in text
    with pytest.raises(spicecheck.SpiceCheckError):
        spicecheck.probe_text((SPECS / "ota5_unity.sp").read_text(), "M9")


def test_probe_rows_checks_the_excitation():
    """A table row whose excitation residual exceeds TOL_EXC is refused; the one-point form
    (`name = value` lines) reads with frequency None."""
    ok = "Index frequency real(tr) imag(tr) mag(xv) mag(xi)\n0 1.0e+00 2.0e+00 -1.0e-01 0 0\n"
    assert spicecheck.probe_rows(ok) == [(1.0, complex(2.0, -0.1))]
    with pytest.raises(spicecheck.SpiceCheckError, match="excitation"):
        spicecheck.probe_rows(ok.replace("0 0\n", "0 1e-3\n"))
    one = "real(tr) = 3.5\nimag(tr) = 0\nmag(xv) = 0\nmag(xi) = 0\n"
    assert spicecheck.probe_rows(one) == [(None, complex(3.5, 0))]


@pytest.mark.parametrize("lv", [0, 1, 2, 4])
def test_gain_tolerance_is_loosened_only_at_the_gmin_level(lv):
    """A 4.6e-6 relative difference (FcUnityGain's fs corner at gmin 1e-12 S) is a violation at
    every retry level but the gmin level (the polish level included); at the gmin level it
    passes, and the bound is still checked there."""
    gf = 5026.0103
    gs = gf * (1 - 4.6e-6)
    assert spicecheck.gain_problems("p", gs, gf, lv, "gain", 1000, gs)
    assert spicecheck.gain_problems("p", gs, gf, spicecheck.GMIN_LEVEL, "gain", 1000, gs) == []
    assert spicecheck.gain_problems("p", gf * (1 - 2e-5), gf, spicecheck.GMIN_LEVEL, "gain",
                                    1000, gs)
    below = spicecheck.gain_problems("p", gs, gf, spicecheck.GMIN_LEVEL, "gain", 6000, gs)
    assert len(below) == 1 and "below the proven" in below[0]


@needs_ngspice
def test_spice_gain_check(capsys):
    net, rg = _ota(None)
    sp = (SPECS / "ota5_unity.sp").read_text()
    exe = spicecheck.ngspice_path()
    for g, worst_ok in ((GainSpec(kind="loop", min=(65, 1), dev="M2"), True),
                        (GainSpec(kind="transfer", min=(9, 10), src="vcm", out="OUT"), True),
                        (GainSpec(kind="transfer", min=(-10**6, 1), src="iref", out="OUT"),
                         True),
                        (GainSpec(kind="loop", min=(150, 1), dev="M2"), False)):
        text = prove.lean_gain_spec(net, dataclasses.replace(rg, gain=g))
        bad, worst, smin = spicecheck.check_gain(net, rg, sp, text, exe, log=lambda s: None)
        assert worst < spicecheck.TOL_GAIN, (g, worst)
        assert (bad == []) == worst_ok, (g, bad[:2])
        if not worst_ok:
            assert all("below the proven" in b for b in bad)


def test_sample_gain_cross_check_non_finite_and_missing_spec(monkeypatch, capsys):
    net, rg = _ota(None)
    s = numeric.sample(net, rg, 20, 5)
    text = prove.lean_gain_spec(net, dataclasses.replace(
        rg, gain=GainSpec(kind="loop", min=(65, 1), dev="M2")))
    calls = {"n": 0}
    real = numgain.gain

    def some_nan(model, x, p, g):
        calls["n"] += 1
        return float("nan") if calls["n"] % 2 else real(model, x, p, g)
    monkeypatch.setattr(numgain, "gain", some_nan)
    bad = cli.gain_against_lean(net, rg, s, text)
    assert any("non-finite" in b for b in bad), bad

    def singular(model, x, p, g):
        raise np.linalg.LinAlgError("Singular matrix")
    monkeypatch.setattr(numgain, "gain", singular)
    bad = cli.gain_against_lean(net, rg, s, text)
    assert bad and "non-finite" in bad[0], bad
    monkeypatch.setattr(numgain, "gain", real)
    # `theorem gain` without a gainSpec fails instead of being skipped
    bad = cli.gain_against_lean(net, rg, s, "theorem gain :\n    True := trivial\n")
    assert bad and "no gainSpec" in bad[0]


def test_spice_gain_check_non_finite_and_missing_spec(monkeypatch):
    net, rg = _ota(None)
    sp = (SPECS / "ota5_unity.sp").read_text()
    bad, worst, _ = spicecheck.check_gain(net, rg, sp, "theorem gain :\n  True := trivial\n",
                                          "/nonexistent/ngspice", log=lambda s: None)
    assert bad and "no gainSpec" in bad[0] and worst == float("inf")
    text = prove.lean_gain_spec(net, dataclasses.replace(
        rg, gain=GainSpec(kind="loop", min=(65, 1), dev="M2")))
    monkeypatch.setattr(spicecheck, "spice_gain", lambda *a, **k: (float("nan"), 0))
    bad, worst, _ = spicecheck.check_gain(net, rg, sp, text, "/nonexistent/ngspice",
                                          log=lambda s: None)
    assert bad and all("non-finite" in b for b in bad) and worst == float("inf")
    assert len(bad) == len(spicecheck.points(rg))


class _Net:
    nodes = ["A", "B"]


def test_polish_replaces_a_gmin_level_result():
    """A result reached only at the gmin level is replaced by the polish run's (POLISH_LEVEL,
    `.nodeset` at the gmin level's operating point); when the polish run fails the gmin-level
    result stands; a result at a lower level is never polished."""
    out = "v(a) = 1.25\nv(b) = 0.5\n"

    def run(lv):
        if lv < spicecheck.GMIN_LEVEL:
            raise spicecheck.SpiceCheckError("ngspice failed: Timestep too small")
        return 10.0, out
    seen = []

    def polish(xs):
        seen.append(xs)
        return 11.0, out
    assert spicecheck.with_polish(run, polish, [1.0, 0.5], _Net) == (11.0, spicecheck.POLISH_LEVEL)
    assert seen == [[1.25, 0.5]]

    def bad(xs):
        raise spicecheck.SpiceCheckError("ngspice failed")
    assert spicecheck.with_polish(run, bad, [1.0, 0.5], _Net) == (10.0, spicecheck.GMIN_LEVEL)
    assert spicecheck.with_polish(lambda lv: (9.0, out), bad, [1.0, 0.5], _Net) == (9.0, 0)
    deck = "* t\n.options " + spicecheck.OPTIONS + "\n.control\nop\n.endc\n"
    d = spicecheck._polish(deck, _Net, [1.25, 0.5])
    assert "abstol=1e-13" in d and "gmin=1e-20" in d and ".nodeset v(A)=1.25 v(B)=0.5" in d
