"""The ngspice deck writer (no simulator needed) and the sampling cross-check; the tests that run
ngspice are skipped when it is not installed."""
import argparse
import math
import pathlib
import re

import numpy as np
import pytest

from net import cli, lean_emit, netlist, numeric, ranges, spicecheck

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
CERTS = ROOT / "AnalogLeanCerts"
needs_ngspice = pytest.mark.skipif(spicecheck.ngspice_path() is None,
                                   reason="ngspice not installed")


def load(name):
    rg = ranges.load(SPECS / f"{name}.toml")
    net = netlist.load(SPECS / f"{name}.sp", models=rg.models)
    return net, rg, (SPECS / f"{name}.sp").read_text()


def test_points_nominal_and_corners():
    _, rg, _ = load("fc_unity")
    pts = spicecheck.points(rg)
    assert len(pts) == 1 + 4 * 2 ** (1 + len(rg.sources)) == 65
    assert pts[0][0] == "nominal"
    names = rg.param_names
    slow = dict(zip(names, pts[1][1]))
    fast = dict(zip(names, pts[32][1]))
    fs = dict(zip(names, pts[33][1]))
    sf = dict(zip(names, pts[-1][1]))
    assert slow["n.mucox"] == 270 and slow["n.vt0"] == 0.45 and slow["p.eta"] == 0.25
    assert fast["n.mucox"] == 330 and fast["n.vt0"] == 0.40 and fast["p.eta"] == 0.15
    # skew corners: one polarity fast, the other slow
    assert pts[33][0].startswith("fs ") and pts[-1][0].startswith("sf ")
    assert fs["n.mucox"] == 330 and fs["n.vt0"] == 0.40 and fs["p.mucox"] == slow["p.mucox"]
    assert fs["p.vt0"] == slow["p.vt0"] and fs["p.eta"] == 0.25
    assert sf["n.mucox"] == 270 and sf["n.vt0"] == 0.45 and sf["p.mucox"] == fast["p.mucox"]
    assert sf["p.vt0"] == fast["p.vt0"] and sf["p.eta"] == 0.15


def test_deck_keeps_the_text_and_adds_model_cards():
    _, rg, text = load("fc_unity")
    p = dict(zip(rg.param_names, spicecheck.points(rg)[0][1]))
    d = spicecheck.deck(text, rg, np.array(list(p.values())))
    lines = d.splitlines()
    # original lines kept in order up to .end, MOS model token suffixed with the card's L
    orig = [l for l in text.splitlines()]
    end = next(i for i, l in enumerate(orig) if l.strip().lower() == ".end")
    for a, b in zip(orig[:end], lines[:end]):
        if a.startswith("M"):
            m = re.search(r"L=(\S+)", a).group(1)
            assert b == re.sub(r"(nfet_01v8|pfet_01v8)", rf"\1__L{m.replace('.', 'p')}", a)
        else:
            assert a == b
    assert lines[-1] == ".end" and lines.count(".end") == 1
    assert "nfet_01v8__L0p5" in d and "pfet_01v8__L1" in d
    # model values at the nominal point (mid-range: T = 315.65 K, T0 = 300.15 K)
    th = (315.65 / 300.15) ** -1.5
    card = next(l for l in lines if l.startswith(".model pfet_01v8__L0p5"))
    kv = dict(t.split("=") for t in card.split()[4:])
    assert float(kv["kp"]) == pytest.approx(70e-6 * th)
    assert float(kv["vto"]) == pytest.approx(-(0.525 - 0.001 * 15.5))
    assert float(kv["lambda"]) == pytest.approx(0.2)
    assert float(kv["gamma"]) == pytest.approx(2 * 0.2 * math.sqrt(spicecheck.PHI))
    assert "level=1" in card and "is=0" in card
    assert "alter iref = 2e-05" in d and "alter vdd = 1.8" in d and ".temp 27" in d


def test_deck_bakes_temperature():
    _, rg, text = load("ota5_unity")
    p = dict(zip(rg.param_names, spicecheck.points(rg)[0][1]))
    p["T"] = 398.15
    d = spicecheck.deck(text, rg, np.array([p[n] for n in rg.param_names]))
    card = next(l for l in d.splitlines() if l.startswith(".model nfet_01v8__L1"))
    kv = dict(t.split("=") for t in card.split()[4:])
    assert float(kv["kp"]) == pytest.approx(300e-6 * (398.15 / 300.15) ** -1.5)
    assert float(kv["vto"]) == pytest.approx(0.425 - 0.001 * 98)


def test_deck_rejects_a_title_that_is_an_element():
    _, rg, text = load("ota5_unity")
    body = "\n".join(l for l in text.splitlines() if not l.startswith("*"))
    with pytest.raises(spicecheck.SpiceCheckError, match="title"):
        spicecheck.deck(body, rg, spicecheck.points(rg)[0][1])


def sample_args(name, lean, n=200):
    return argparse.Namespace(netlist=str(SPECS / f"{name}.sp"), ranges=str(SPECS / f"{name}.toml"),
                              t_slice=None, n=n, seed=1, lean=str(lean))


def test_sample_against_lean_passes_on_committed_file(capsys):
    assert cli.cmd_sample(sample_args("ota5_unity", CERTS / "Ota5Unity.lean")) == 0
    assert "cross-check: 0 violations" in capsys.readouterr().out


def test_sample_against_lean_detects_a_narrowed_window(tmp_path, capsys):
    text = (CERTS / "Ota5Unity.lean").read_text()
    # narrow the first window (node A) to [1.1, 1.2] V
    m = re.search(r"windows := \[⟨\((\d+) / (\d+) : Rat\), \((\d+) / (\d+) : Rat\)⟩", text)
    bad = text[:m.start()] + "windows := [⟨(11 / 10 : Rat), (12 / 10 : Rat)⟩" + text[m.end():]
    f = tmp_path / "Narrow.lean"
    f.write_text(bad)
    assert cli.cmd_sample(sample_args("ota5_unity", f)) == 1
    out = capsys.readouterr().out
    # the solve looks for the solution in the windows; where the real one is outside, there is
    # none inside: a violation (the solution outside is named, not taken)
    assert "samples with no float solution inside the proven windows" in out


def test_window_solve_leaves_a_unique_branch_module_unchanged():
    """A module whose plain solution is in its windows (the OTA): the windowed sample is the plain
    sample, number for number, and nothing is found outside."""
    net, rg, _ = load("ota5_unity")
    claim = lean_emit.read_claim((CERTS / "Ota5Unity.lean").read_text())
    plain = numeric.sample(net, rg, 200, 1)
    win = numeric.sample(net, rg, 200, 1, windows=numeric.window_bounds(claim, net.nodes))
    assert np.array_equal(plain["X"], win["X"], equal_nan=True)
    assert win["outside"] == win["only_outside"] == 0 and win["unsolved"] == plain["unsolved"]
    # step 1 (plain solve, no window knowledge): every root inside the windows
    assert win["plain_outside"] == 0 and win["plain_inside"] == 200 - win["plain_none"]
    assert np.array_equal(win["X_plain"], plain["X"], equal_nan=True)


def test_sample_against_lean_dead_state_is_information(capsys):
    """BetaMult (beta multiplier, no start-up): the plain solve (step 1, no window knowledge)
    falls onto the dead state at some points and is counted as outside the windows; the
    windowed solve (step 2) takes the solution in the proven windows for the spec items; the
    cross-check passes and reports the other solution as a metric."""
    assert cli.cmd_sample(sample_args("beta_mult", CERTS / "BetaMult.lean", n=400)) == 0
    out = capsys.readouterr().out
    assert "cross-check: 0 violations" in out and "VIOLATION" not in out
    m = re.search(r"step 1, plain solve \(no knowledge of the windows\): (\d+) of 400 points "
                  r"inside the proven windows, (\d+) outside them", out)
    assert m and int(m.group(2)) > 0 and int(m.group(1)) + int(m.group(2)) <= 400, out
    m = re.search(r"METRIC the plain solve found a DC solution outside the proven windows at "
                  r"(\d+) points", out)
    assert m and int(m.group(1)) > 0, out
    # what the plain solve finds there is the dead state: S = 0
    net, rg, _ = load("beta_mult")
    claim = lean_emit.read_claim((CERTS / "BetaMult.lean").read_text())
    lo, hi = numeric.window_bounds(claim, net.nodes)
    model = numeric.Model(net, rg)
    for p in numeric.sample_points(rg, 400, 1):
        x, other = numeric.solve_in_window(net, rg, p, lo, hi, model=model)
        assert x is not None and np.all(x >= lo) and np.all(x <= hi)
        if other is not None:
            assert abs(other[net.nodes.index("S")]) < 1e-9
            break
    else:
        pytest.fail("no point with a solution outside the windows")


def test_sample_against_lean_detects_a_larger_margin(tmp_path, capsys):
    text = (CERTS / "Ota5Unity.lean").read_text()
    bad = text.replace("margin := (1 / 50 : Rat)", "margin := (1 / 2 : Rat)", 1)
    assert bad != text
    f = tmp_path / "Margin.lean"
    f.write_text(bad)
    assert cli.cmd_sample(sample_args("ota5_unity", f)) == 1
    assert "vds - vdsat < margin 0.5" in capsys.readouterr().out


@needs_ngspice
@pytest.mark.parametrize("name,mod", [("ota5_unity", "Ota5Unity"), ("fc_unity", "FcUnity")])
def test_spicecheck_passes(name, mod):
    net, rg, text = load(name)
    bad, worst, rows = spicecheck.check(net, rg, text, (CERTS / f"{mod}.lean").read_text(),
                                        spicecheck.ngspice_path(), log=lambda *a: None)
    assert bad == [] and len(rows) == 65 and worst < spicecheck.TOL_V


@needs_ngspice
def test_spicecheck_beta_mult_takes_the_window_solution():
    net, rg, text = load("beta_mult")
    logs = []
    bad, worst, rows = spicecheck.check(net, rg, text, (CERTS / "BetaMult.lean").read_text(),
                                        spicecheck.ngspice_path(), log=logs.append)
    assert bad == [] and len(rows) == len(list(spicecheck.points(rg)))
    assert worst < spicecheck.TOL_V
    assert any(l.startswith("METRIC the plain float solve found a DC solution outside the proven "
                            "windows at ") for l in logs), logs
    assert any(l.startswith("window containment: ngspice without a .nodeset at ") for l in logs)


@needs_ngspice
@pytest.mark.parametrize("old,new", [
    ("M4   OUT A   vdd vdd pfet_01v8 W=12", "M4   OUT A   vdd vdd pfet_01v8 W=13"),  # W
    ("M1   A   vcm P   0", "M1   vcm A   P   0"),  # gate/drain swap (a D/S swap is the same
    # circuit for a symmetric device: neither model can tell)
    ("iref vdd VBN 20u", "iref VBN 0 20u"),                                        # terminals
])
def test_spicecheck_detects_a_deck_ngspice_reads_differently(old, new):
    # the float model and the windows stay those of the original deck; ngspice reads the edit
    net, rg, text = load("ota5_unity")
    assert old in text
    bad, worst, _ = spicecheck.check(net, rg, text.replace(old, new),
                                     (CERTS / "Ota5Unity.lean").read_text(),
                                     spicecheck.ngspice_path(), log=lambda *a: None)
    assert bad and worst > 1e-3


def narrowed_ranges(tmp_path):
    f = tmp_path / "narrow.toml"
    f.write_text((SPECS / "ota5_unity.toml").read_text().replace(
        "value = [0.80, 1.00]", "value = [0.85, 0.95]"))
    return f


def test_sample_against_lean_rejects_other_inputs(tmp_path, capsys):
    a = sample_args("ota5_unity", CERTS / "Ota5Unity.lean")
    a.ranges = str(narrowed_ranges(tmp_path))
    assert cli.cmd_sample(a) == 1
    assert "is not the theorem's input" in capsys.readouterr().out


def test_spicecheck_rejects_other_inputs(tmp_path, capsys):
    rg = ranges.load(narrowed_ranges(tmp_path))
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    rc = spicecheck.main(net, rg, argparse.Namespace(lean=str(CERTS / "Ota5Unity.lean")))
    out = capsys.readouterr().out
    if spicecheck.ngspice_path() is None:
        assert rc == 2
    else:
        assert rc == 1 and "ranges" in out and "is not the theorem's input" in out


def test_failure_reason_is_never_empty():
    out = ("\nError: Transient op failed, timestep too small\n\n"
           "doAnalyses: OP:  Timestep too small; trouble with node \"f1\"\n\nop aborted\n")
    assert spicecheck._failure(out, 1).splitlines()[0] == (
        'ngspice failed: doAnalyses: OP:  Timestep too small; trouble with node "f1"')
    assert spicecheck._failure("Error: bad card\n", 1).splitlines()[0] == \
        "ngspice failed: Error: bad card"
    assert spicecheck._failure("", 3).splitlines()[0] == \
        "ngspice failed: exit code 3, no output"


def test_transient_op_fallback_is_a_failure(monkeypatch):
    """An operating point from ngspice's transient-op fallback is not a result:
    both runners raise, so the retry ladder takes the next level."""
    import subprocess
    out = ("Warning: source stepping failed\nNote: Transient op started\n"
           "Note: Transient op finished successfully\n\nv(a) = 1.0\n")
    done = subprocess.CompletedProcess([], 0, stdout=out, stderr="")
    monkeypatch.setattr(spicecheck.subprocess, "run", lambda *a, **k: done)
    for run in (spicecheck.run_ngspice, spicecheck._run_raw):
        with pytest.raises(spicecheck.SpiceCheckError, match="transient-op fallback"):
            run("* deck\n.end\n", "ngspice")
    ok = subprocess.CompletedProcess([], 0, stdout="v(a) = 1.0\n", stderr="")
    monkeypatch.setattr(spicecheck.subprocess, "run", lambda *a, **k: ok)
    assert spicecheck.run_ngspice("* deck\n.end\n", "ngspice") == {"a": 1.0}
    calls = []

    def run(lv):
        calls.append(lv)
        if lv < 2:
            raise spicecheck.SpiceCheckError("ngspice failed: the operating point came from the "
                                              "transient-op fallback")
        return lv
    assert spicecheck.with_retries(run) == (2, 2) and calls == [0, 1, 2]


def test_retry_ladder_decks_and_order():
    net, rg, text = load("ota5_unity")
    p = [pp for _, pp in spicecheck.points(rg)][0]
    d = spicecheck.deck(text, rg, p)
    x = [0.5] * len(net.nodes)
    assert spicecheck._retry(d, 0, net, x) == d
    d1 = spicecheck._retry(d, 1, net, x)
    assert ".nodeset v(" in d1 and "abstol=1e-15" in d1
    d2 = spicecheck._retry(d, 2, net, x)
    assert ".nodeset v(" in d2 and "abstol=1e-14" in d2 and "abstol=1e-15" not in d2
    seen = []

    def run(lv):
        seen.append(lv)
        if lv < 2:
            raise spicecheck.SpiceCheckError("ngspice failed: x")
        return "ok"
    assert spicecheck.with_retries(run) == ("ok", 2) and seen == [0, 1, 2]
    with pytest.raises(spicecheck.SpiceCheckError):
        spicecheck.with_retries(lambda lv: (_ for _ in ()).throw(
            spicecheck.SpiceCheckError(f"ngspice failed: {lv}")))


@needs_ngspice
def test_spicecheck_retries_the_points_that_did_not_converge():
    """fc_unity with ranged λ0: 3 of the 65 slow/fast points need a retry (without the retry
    ladder acceptance failed on them), 6 of all 129 with the skew corners; with the
    ladder every point compares and none is a violation."""
    rg = ranges.load(SPECS / "fc_unity_lam.toml")
    net = netlist.load(SPECS / "fc_unity.sp", models=rg.models)
    text = (SPECS / "fc_unity.sp").read_text()
    logs = []
    bad, worst, rows = spicecheck.check(net, rg, text, (CERTS / "FcUnityLam.lean").read_text(),
                                        spicecheck.ngspice_path(), log=logs.append)
    assert bad == [] and len(rows) == len(list(spicecheck.points(rg))) == 129
    assert worst < spicecheck.TOL_V
    assert any(s.startswith("DC: 6 points needed a retry") for s in logs)
