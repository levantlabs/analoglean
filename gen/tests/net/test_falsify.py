"""Falsifier (gen/net/falsify.py): on a failed proof attempt, VIOLATED (a float counterexample,
exit 3) versus NOT PROVEN (none found, exit 1), for `cli prove`, `cli states` and `cli dead`."""
import pytest

from net import dead, falsify, prove, states, states_cli, states_search

from test_prove_gain import SPECS, needs_silk


def _margin(tmp_path, value):
    tm = tmp_path / "m.toml"
    tm.write_text((SPECS / "miller2_unity.toml").read_text().replace(
        "margin = 0.02", f"margin = {value}"))
    return tm


def test_dc_violation_found_on_the_float_model(tmp_path):
    # a spec that is false on the float model: miller2_unity with margin raised to 0.25 V
    net, rg = states_search.load(str(SPECS / "miller2_unity.sp"), str(_margin(tmp_path, 0.25)))
    v = falsify.falsify(net, rg, n=64, starts=0, spice=False)
    assert v.violated and v.item.name.endswith("vds - vdsat") and v.item.value < 0.25
    line = v.lines()[0]
    assert line.startswith("VIOLATED at p = {n.mucox=") and "vs >= 0.25 V (float model)" in line


def test_dc_not_proven_reports_the_tightest_item(tmp_path):
    net, rg = states_search.load(str(SPECS / "miller2_unity.sp"), str(SPECS / "miller2_unity.toml"))
    v = falsify.falsify(net, rg, n=64, starts=1, evals=30, spice=False)
    assert not v.violated and v.item.slack >= 0
    assert v.lines()[0].startswith("NOT PROVEN (no violation found in 64 samples and ")
    assert "tightest item" in v.lines()[0]


def test_gain_item_is_checked(tmp_path):
    tm = tmp_path / "g.toml"
    tm.write_text((SPECS / "ota5_unity_gain.toml").read_text().replace("min = 65", "min = 1e6"))
    net, rg = states_search.load(str(SPECS / "ota5_unity.sp"), str(tm))
    v = falsify.falsify(net, rg, n=32, starts=0, spice=False)
    assert v.violated and "gain" in v.item.name and v.item.bound == 1e6


def test_prove_exit_codes(tmp_path, capsys):
    out = tmp_path / "M.lean"
    rc = prove.main([str(SPECS / "miller2_unity.sp"), str(_margin(tmp_path, 0.25)), "-o", str(out)])
    o = capsys.readouterr().out
    assert rc == falsify.EXIT_VIOLATED == 3 and not out.exists()
    assert "prove: VIOLATED at p = {" in o and "no search run" in o
    rc = prove.main([str(SPECS / "miller2_unity.sp"), str(SPECS / "miller2_unity.toml"), "-o",
                     str(out), "--time-cap", "0.2", "--jobs", "1"])
    o = capsys.readouterr().out
    assert rc == 1 and not out.exists()
    assert "prove: search did not cover the ranges" in o and "prove: NOT PROVEN (" in o


def test_states_window_list_counterexample(tmp_path, capsys):
    tm = tmp_path / "l.toml"
    tm.write_text("\n".join(ln for ln in (SPECS / "latch.toml").read_text().splitlines()
                            if "metastable symmetric point" not in ln) + "\n")
    rc = states_cli.main([str(SPECS / "latch.sp"), str(tm), "-o", str(tmp_path / "c.ns1"),
                          "--time-cap", "30"])
    o = capsys.readouterr().out
    assert rc == falsify.EXIT_VIOLATED
    assert "VIOLATED at p = {" in o and "lies in no window" in o


def test_states_not_proven_when_every_solution_is_in_a_window():
    net, rg = states_search.load(str(SPECS / "latch.sp"), str(SPECS / "latch.toml"))
    B, W = states.statement(net, rg)
    violated, lines = falsify.falsify_states(net, rg, B, W, n=12)
    assert not violated and lines[0].startswith("NOT PROVEN (no violation found in 12 ")


def test_dead_no_all_off_point_on_startup_deck_feasible_on_beta_mult():
    rc, lines, mod = dead.build(str(SPECS / "beta_mult_startup.sp"), str(SPECS / "beta_mult.toml"),
                                None)
    assert rc == falsify.EXIT_NO_DEAD == 5 and rc != falsify.EXIT_VIOLATED and mod is None
    assert lines[1].startswith("NO ALL-OFF DC POINT at 200 sampled parameter points (LP "
                               "infeasible; float model")
    assert lines[1].endswith("this is evidence, not a proof, that the circuit has no dead state")
    assert "VIOLATED" not in "\n".join(lines)
    net, rg = states_search.load(str(SPECS / "beta_mult.sp"), str(SPECS / "beta_mult.toml"))
    none, lines = falsify.falsify_dead(net, rg, n=16)
    assert not none and lines[0].startswith("NOT PROVEN (the all-off conditions are feasible at "
                                            "16 of 16")


def _gain_case(tmp_path, inverting=False):
    import dataclasses
    tm = tmp_path / "g.toml"
    tm.write_text((SPECS / "ota5_unity_gain.toml").read_text().replace("min = 65", "min = 1e6"))
    net, rg = states_search.load(str(SPECS / "ota5_unity.sp"), str(tm))
    if inverting:
        rg = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, inverting=True))
    return net, rg


@pytest.mark.parametrize("inverting,want", [(False, "102.5"), (True, "-102.5")])
def test_violated_gain_reports_the_simulators_value(tmp_path, monkeypatch, inverting, want):
    """The simulator's gain helper returns (gain, retry level). The falsifier must report the
    gain with the spec's sign, not fail on the pair and say "gain not run" (which hid the
    simulator's independent value of a violated gain). Simulator stubbed."""
    from net import spicecheck
    net, rg = _gain_case(tmp_path, inverting)
    monkeypatch.setattr(spicecheck, "ngspice_path", lambda: "/stub/ngspice")
    monkeypatch.setattr(spicecheck, "run_ngspice",
                        lambda deck, exe: {nd.lower(): 0.9 for nd in net.nodes})
    monkeypatch.setattr(spicecheck, "spice_gain", lambda *a, **k: (102.5, 1))
    v = falsify.falsify(net, rg, n=32, starts=0, spice=True)
    assert v.violated and "gain" in v.item.name
    assert v.spice == want, v.spice
    assert "gain not run" not in " ".join(v.lines())


def test_violated_gain_simulator_error_is_still_reported_as_not_run(tmp_path, monkeypatch):
    from net import spicecheck
    net, rg = _gain_case(tmp_path)
    monkeypatch.setattr(spicecheck, "ngspice_path", lambda: "/stub/ngspice")
    monkeypatch.setattr(spicecheck, "run_ngspice",
                        lambda deck, exe: {nd.lower(): 0.9 for nd in net.nodes})

    def boom(*a, **k):
        raise spicecheck.SpiceCheckError("no convergence")
    monkeypatch.setattr(spicecheck, "spice_gain", boom)
    v = falsify.falsify(net, rg, n=32, starts=0, spice=True)
    assert v.violated and v.spice == "gain not run (no convergence)"


def test_violated_gain_with_real_ngspice(tmp_path):
    """The case that showed the defect: OTA loop gain bound raised from 65 to 1e6, 32 samples,
    no optimiser starts, simulator on. ngspice's loop gain at the violating point is about
    102.36."""
    from net import spicecheck
    if spicecheck.ngspice_path() is None:
        pytest.skip("ngspice not found")
    net, rg = _gain_case(tmp_path)
    v = falsify.falsify(net, rg, n=32, starts=0, spice=True)
    assert v.violated and "gain" in v.item.name
    assert v.spice.startswith("102.36"), v.spice
