"""Checker routing (gen/net/routing.py): which gate judges the leaves of the search and the
cover of `prove`, by an explicit table keyed on (device model, kind). The expected routes below
are literals, written from the checker each committed module states (`theorem …checked`) and
from what the Lean checker executable runs for each request kind (NetCheckExe/Main.lean): a
route to the executable is right only when the executable's check is the module's check."""
import pathlib
import re

import pytest

from gen.net import leanexe, prove, routing, search

ROOT = pathlib.Path(__file__).resolve().parents[3]
NET = ROOT / "specs" / "net"
PY = "python-reference"

# ranges file -> (deck, kind, search gate, LEAF kind, prove gate, CERT kind); the CERT kind is
# that of the search's own certificate (DC or DC+gain leaves), sent when the search gate is lean
EXPECTED = {
    # reference model, plain DC and gain: the executable's own kinds
    "beta_mult.toml": ("beta_mult.sp", "dc", "lean", "dc", "lean", "nc1"),
    "beta_mult_startup_pd.toml": ("beta_mult_startup_pd.sp", "dc", "lean", "dc", "lean", "nc1"),
    "fc_unity.toml": ("fc_unity.sp", "dc", "lean", "dc", "lean", "nc1"),
    "fc_unity_lam.toml": ("fc_unity.sp", "dc", "lean", "dc", "lean", "nc1"),
    "miller2_unity.toml": ("miller2_unity.sp", "dc", "lean", "dc", "lean", "nc1"),
    "ota5_unity.toml": ("ota5_unity.sp", "dc", "lean", "dc", "lean", "nc1"),
    "ota5_unity_lam.toml": ("ota5_unity.sp", "dc", "lean", "dc", "lean", "nc1"),
    "fc_unity_gain.toml": ("fc_unity.sp", "gain", "lean", "gain", "lean", "nc2"),
    "fc_unity_gain_lam.toml": ("fc_unity.sp", "gain", "lean", "gain", "lean", "nc2"),
    "miller2_unity_gain.toml": ("miller2_unity.sp", "gain", "lean", "gain", "lean", "nc2"),
    "ota5_unity_gain.toml": ("ota5_unity.sp", "gain", "lean", "gain", "lean", "nc2"),
    "ota5_unity_gain_lam.toml": ("ota5_unity.sp", "gain", "lean", "gain", "lean", "nc2"),
    "ota5_unity_szg_base.toml": ("ota5_unity.sp", "gain", "lean", "gain", "lean", "nc2"),
    "ota5_unity_tf.toml": ("ota5_unity.sp", "gain", "lean", "gain", "lean", "nc2"),
    # reference model, UGF/PM/crossover (DC+gain leaves) and stability/bandwidth (DC leaves): the
    # search's certificate is nc2/nc1; the module's whole certificate goes to FINAL_CERT
    "miller2_unity_ugf.toml": ("miller2_unity.sp", "ugf", "lean", "gain", "lean", "nc2"),
    "miller2_unity_ugf_cox.toml": ("miller2_unity.sp", "ugf", "lean", "gain", "lean", "nc2"),
    "ota5_unity_ugf.toml": ("ota5_unity_cl.sp", "ugf", "lean", "gain", "lean", "nc2"),
    "ota5_unity_ugf_cox.toml": ("ota5_unity_cl.sp", "ugf", "lean", "gain", "lean", "nc2"),
    "miller2_unity_pm_cox.toml": ("miller2_unity.sp", "pm", "lean", "gain", "lean", "nc2"),
    "miller2_unity_xover_cox.toml": ("miller2_unity.sp", "xover", "lean", "gain", "lean", "nc2"),
    "miller2_unity_stab_cox.toml": ("miller2_unity.sp", "stab", "lean", "dc", "lean", "nc1"),
    "ota5_unity_stab_cox.toml": ("ota5_unity_cl.sp", "stab", "lean", "dc", "lean", "nc1"),
    "ota5_unity_bw_cox.toml": ("ota5_unity_cl.sp", "bw", "lean", "dc", "lean", "nc1"),
    "ota5_unity_bw25_cox.toml": ("ota5_unity_cl.sp", "bw", "lean", "dc", "lean", "nc1"),
    # reference model, forced coordinates: no executable kind
    "fc_open.toml": ("fc_open.sp", "forced", "lean", "forced", "lean", "nc3"),
    "fc_open_lam.toml": ("fc_open.sp", "forced", "lean", "forced", "lean", "nc3"),
    "fc_open_lam5.toml": ("fc_open.sp", "forced", "lean", "forced", "lean", "nc3"),
    "ota5_open.toml": ("ota5_open.sp", "forced", "lean", "forced", "lean", "nc3"),
    "ota5_open_lam.toml": ("ota5_open.sp", "forced", "lean", "forced", "lean", "nc3"),
    # reference model with diodes, offsets, variables (the X checkers) or a difference window
    # (XW): the executable's x kinds; the plain dc/gain kinds would ignore the extra branches
    "ptat_diode.toml": ("ptat_diode.sp", "dcx", "lean", "xdc", "lean", "xnc1"),
    "ota5_unity_off.toml": ("ota5_unity.sp", "dcx", "lean", "xdc", "lean", "xnc1"),
    "ota5_unity_mm.toml": ("ota5_unity.sp", "dcxw", "lean", "xwdc", "lean", "xwnc1"),
    "ota5_unity_sz.toml": ("ota5_unity.sp", "dcxw", "lean", "xwdc", "lean", "xwnc1"),
    "ota5_unity_sz_base.toml": ("ota5_unity.sp", "dcxw", "lean", "xwdc", "lean", "xwnc1"),
    "ota5_unity_xw.toml": ("ota5_unity.sp", "dcxw", "lean", "xwdc", "lean", "xwnc1"),
    "ota5_unity_szg.toml": ("ota5_unity.sp", "gainx", "lean", "xgain", "lean", "xnc2"),
    "ota5_unity_gain_gx.toml": ("ota5_unity.sp", "gainx", "lean", "xgain", "lean", "xnc2"),
    "ota5_unity_tf_gx.toml": ("ota5_unity.sp", "gainx", "lean", "xgain", "lean", "xnc2"),
    # another device law: no executable route: unsupported (exit 6), never judged by the
    # deprecated Python reference
    "beta_mult_lin.toml": ("beta_mult.sp", "dc", PY, None, PY, None),
    "ota5_unity_lin.toml": ("ota5_unity.sp", "dc", PY, None, PY, None),
    "ota5_unity_bd.toml": ("ota5_unity.sp", "dc", PY, None, PY, None),
    "ota5_unity_gain_lin.toml": ("ota5_unity.sp", "gain", PY, None, PY, None),
    "ota5_open_lin.toml": ("ota5_open.sp", "forced", PY, None, PY, None),
    "ota5_unity_ugf_lin.toml": ("ota5_unity_cl.sp", "ugf", PY, None, PY, None),
    "ota5_unity_ugf_cox_lin.toml": ("ota5_unity_cl.sp", "ugf", PY, None, PY, None),
    "miller2_unity_pm_cox_lin.toml": ("miller2_unity.sp", "pm", PY, None, PY, None),
    "miller2_unity_xover_cox_lin.toml": ("miller2_unity.sp", "xover", PY, None, PY, None),
    "ota5_unity_fit_tt27_gain.toml": ("ota5_unity.sp", "gain", "lean", "fit-gain", "lean",
                                      "fit-nc2"),
    # PVT-box fitted devices: the executable's own kinds for that checker (Dev.FitPVT)
    "ota5_unity_w7x_pvt.toml": ("ota5_unity_w7x.sp", "dc", "lean", "pvt-dc", "lean", "pvt-nc1"),
    "ota5_unity_w7x_pvt_gain.toml": ("ota5_unity_w7x.sp", "gain", "lean", "pvt-gain", "lean",
                                     "pvt-nc2"),
}

# ranges files of the states, confinement and dead-state commands (their own searches and
# checkers; never the gate of search/prove), and files that are not ranges files
NOT_ROUTED = {
    "beta_mult_rx.toml", "beta_mult_startup_cold.toml", "beta_mult_startup_nom.toml",
    "beta_mult_startup_pd_confine.toml", "beta_mult_startup_pd_confine_t8.toml",
    "beta_mult_startup_pd_nom.toml", "beta_mult_startup_pd_states.toml",
    "cmos_latch.toml", "cmos_latch_bd.toml", "cmos_latch_lam.toml", "cmos_latch_lin.toml",
    "latch.toml",
    "models.toml", "ota5_unity_fit_tt27.toml", "ota5_unity_w7x_pvt_fit.toml",
    "ota5_unity_sz_axes.toml",
    "ota5_unity_mm_base.toml",
}

# what the executable runs for a request kind (NetCheckExe/Main.lean, `leaf` and `cert`)
EXE_CERT = {"nc1": "NetCheck.checkCert", "nc2": "NetCheck.checkGCert",
            "nc3": "NetCheck.checkFCert", "fit-nc2": "NetCheck.Dev.Fit.checkGCert",
            "pvt-nc1": "NetCheck.Dev.FitPVT.checkCertC",
            "pvt-nc2": "NetCheck.Dev.FitPVT.checkGCertC",
            "xnc1": "NetCheck.Dev.checkCertX NetCheck.Dev.level1t NetCheck.Dev.shockleyDio",
            "xwnc1": "NetCheck.Dev.checkCertXW NetCheck.Dev.level1t NetCheck.Dev.shockleyDio",
            "xnc2": "NetCheck.Dev.checkGCertX NetCheck.Dev.level1t",
            "nc4": "NetCheck.checkUCert", "nc4-2": "NetCheck.checkUCert2",
            "nc5": "NetCheck.checkPMCert2", "nc5x": "NetCheck.checkPMXCert",
            "nc6": "NetCheck.Dev.checkStabCert NetCheck.Dev.level1t",
            "nc7": "NetCheck.Dev.checkBWCert NetCheck.Dev.level1t"}
OTHER_LAW = ("level1lin", "level1bd")

_loaded = {}


def load(name):
    if name not in _loaded:
        deck = EXPECTED[name][0]
        net, rg, _ = prove.load_inputs_full(str(NET / deck), str(NET / name))
        _loaded[name] = (net, rg)
    return _loaded[name]


def test_every_shipped_ranges_file_has_an_expected_route():
    on_disk = {p.name for p in NET.glob("*.toml")}
    assert on_disk == set(EXPECTED) | NOT_ROUTED
    assert not set(EXPECTED) & NOT_ROUTED


@pytest.mark.parametrize("name", sorted(EXPECTED))
def test_shipped_example_route(name, monkeypatch):
    monkeypatch.setenv("ANALOG_GATE", "lean")
    monkeypatch.setenv("FIT_TOML", "")
    net, rg = load(name)
    _, kind, sgate, leaf, pgate, ckind = EXPECTED[name]
    if sgate == PY:                 # no executable route: unsupported under the Lean gate
        assert routing.kind_of(net, rg) == kind
        key = (rg.device_model, kind)
        assert key in routing.unsupported_under_lean()
        for f in (lambda: routing.route(net, rg), lambda: search.gate_for(rg, net),
                  lambda: prove.lean_gated(None, rg, net)):
            with pytest.raises(routing.RoutingError, match="unsupported under the Lean gate"):
                f()
        with pytest.raises(leanexe.LeanExeError, match="no CERT kind"):
            leanexe.cert_kind(net, rg)
        monkeypatch.setenv("ANALOG_GATE", "python-reference")
        with pytest.raises(routing.ReferenceRefused):
            routing.route(net, rg)
        return
    r = routing.route(net, rg)
    assert (routing.kind_of(net, rg), r.search, r.leaf, r.prove, r.cert) == \
        (kind, sgate, leaf, pgate, ckind)
    # the deciders of the search, of prove and of the executable's client all read the table
    assert search.gate_for(rg, net) == sgate
    assert prove.lean_gated(None, rg, net) == (pgate == "lean")
    if ckind is None:
        with pytest.raises(leanexe.LeanExeError, match="no CERT kind"):
            leanexe.cert_kind(net, rg)
    else:
        assert leanexe.cert_kind(net, rg) == ckind
    if leaf is None:
        with pytest.raises(leanexe.LeanExeError, match="no LEAF kind"):
            leanexe.leaf_kind(net, rg, has_gain=rg.gain is not None)
    else:
        assert leanexe.leaf_kind(net, rg, has_gain=leaf.endswith("gain")
                                 or leaf == "forced") == leaf


PROVE_THEOREMS = ("checked", "gchecked", "fchecked", "uchecked", "pchecked", "xchecked",
                  "stchecked", "bchecked")
# rows no committed module exercises: their checker names are read from the writers, not from
# a module (fitpvt gain: the committed module `Ota5UnityW7PvtGain` is sharded, its check is
# stated per part as `pchecked_i`, not as one `gchecked` this test reads)
NO_MODULE = {("level1bd", "gain"), ("level1bd", "forced"), ("level1bd", "ugf"),
             ("fitpvt", "gain")}


def module_checkers():
    """{ranges file: (module, checker expression of its `…checked` theorem, result theorems)}
    of the committed modules `cli prove` writes, read from the modules."""
    out = {}
    for f in sorted((ROOT / "AnalogLeanCerts").glob("*.lean")):
        text = f.read_text()
        r = re.search(r"specs/net/(\w+\.toml)", text[:6000])
        c = re.search(r"^theorem (\w+) :\s*([^=]+?)\s+(?:netlist|\w+\.netlist|fits)\b",
                      text, re.M)
        if r and c and c.group(1) in PROVE_THEOREMS:
            thms = set(re.findall(r"^theorem (\w+)", text, re.M))
            out[r.group(1)] = (f.stem, c.group(2), thms)
    return out


def test_routes_agree_with_the_committed_modules_checkers():
    """Read from the committed modules, not typed: the check each module states is one its
    table row names, and it concludes the row's theorems. A leaf or certificate goes to the
    executable only when the module states a check over the reference law without extra
    branches or offsets, and a CERT kind only when the executable's check for it is the
    module's own. Every checker a row names is stated by some module (or the row is in
    NO_MODULE)."""
    mods = module_checkers()
    assert len(mods) >= 30
    seen = {}
    for name, (mod, checker, thms) in mods.items():
        assert name in EXPECTED, (name, mod)
        _, _, sgate, _, pgate, ckind = EXPECTED[name]
        net, rg = load(name)
        key = (rg.device_model, routing.kind_of(net, rg))
        row = routing.TABLE[key]
        assert checker in row.checkers, (name, mod, checker, key)
        assert set(row.theorems) <= thms, (name, mod, row.theorems)
        assert row.command == "prove"
        seen.setdefault(key, set()).add(checker)
        other = any(w in checker for w in OTHER_LAW)
        if other:
            assert (sgate, pgate) == (PY, PY), (name, mod, checker)
        if pgate == "lean":     # the executable's check for the module's CERT is the module's
            assert checker == EXE_CERT[routing.FINAL_CERT.get(checker, ckind)], \
                (name, mod, checker)
    unexercised = {(key, c) for key, row in routing.TABLE.items() for c in row.checkers
                   if c not in seen.get(key, ())}
    # the second UGF form (S2) of the reference law and of level1lin is in modules; a row's
    # checker that no module states must be a NO_MODULE row
    assert {key for key, _ in unexercised} <= NO_MODULE, sorted(unexercised)
    assert NO_MODULE.isdisjoint(seen), "a NO_MODULE row now has a module: remove it from the set"


def test_section_commands():
    """The command that proves each requesting section, for the requested-vs-concluded check;
    every prove kind's command is the one its sections name."""
    assert routing.section_command("spec.gain") == "prove"
    assert routing.section_command("states") == "states"
    assert routing.section_command("confine") == "confine"
    with pytest.raises(KeyError):
        routing.section_command("tolerances")
    assert {r.command for r in routing.TABLE.values()} == {"prove"}
    # every [spec.<x>] table ranges.py parses requests a property and has its command here
    src = (ROOT / "gen" / "net" / "ranges.py").read_text()
    subs = set(re.findall(r'parse_\w+\(sp\["(\w+)"\]', src))
    assert {"gain", "ugf", "pm", "xover", "stab", "bw", "offset"} <= subs
    assert {f"spec.{k}" for k in subs} | {"spec", "solve", "states", "confine"} == set(
        routing.SECTION_COMMAND)


def test_unsupported_is_its_own_outcome(monkeypatch, tmp_path, capsys):
    """Three outcomes, three exit codes: proven 0 and NOT PROVEN 1 (or 3 with a violating
    point) are tested in test_leanexe.test_prove_takes_the_lean_verdict and test_falsify;
    here, a (model, kind) pair without a row: exit 6 from `cli prove` and `cli search` before
    anything is searched or written."""
    from gen.net import cli
    assert routing.EXIT_UNSUPPORTED not in (0, 1, 2, 3, 5, routing.EXIT_REFUSED)
    sp, toml = str(NET / "ota5_unity.sp"), str(NET / "ota5_unity.toml")
    monkeypatch.setitem(routing.TABLE, ("level1t", "dc"), None)
    monkeypatch.delitem(routing.TABLE, ("level1t", "dc"))
    for gate in ("lean",):
        monkeypatch.setenv("ANALOG_GATE", gate)
        out, work = tmp_path / gate / "Out.lean", tmp_path / f"work-{gate}"
        out.parent.mkdir()
        rc = cli.main(["prove", sp, toml, "-o", str(out), "--work", str(work), "--no-falsify"])
        o = capsys.readouterr()
        assert rc == routing.EXIT_UNSUPPORTED, o
        assert "prove: unsupported: no checker for device model 'level1t' with kind 'dc'" in o.out
        assert "NOT PROVEN" not in o.out
        assert not out.exists() and not list(work.glob("**/*.json"))
        c = tmp_path / f"{gate}.json"
        rc = cli.main(["search", sp, toml, "-o", str(c), "--time-cap", "5"])
        o = capsys.readouterr()
        assert rc == routing.EXIT_UNSUPPORTED and "search: unsupported:" in o.err
        assert not c.exists()


def test_unsupported_shipped_combination(tmp_path, capsys):
    """A model the generator knows with a property it has no checker for: fitted devices
    without [spec.gain]."""
    from gen.net import cli
    src = (NET / "ota5_unity_fit_tt27_gain.toml").read_text()
    assert "[spec.gain]" in src
    toml = tmp_path / "fit_dc.toml"
    toml.write_text(re.sub(r"\[spec\.gain\][^\[]*", "", src))
    sp = NET / "ota5_unity.sp"            # the deck the committed fitted module pins
    out = tmp_path / "FitDc.lean"
    rc = cli.main(["prove", str(sp), str(toml), "-o", str(out), "--no-falsify"])
    o = capsys.readouterr().out
    assert rc == routing.EXIT_UNSUPPORTED and "prove: unsupported:" in o, o
    assert not out.exists()


def test_python_reference_is_refused_with_exit_7(monkeypatch, tmp_path, capsys):
    """The Python integer checker is DEPRECATED (user ruling 2026-12-14): selecting it is an
    error naming the deprecation and the Lean route, exit 7, before anything runs or is
    written, for every command."""
    from gen.net import cli
    assert routing.EXIT_REFUSED == 7
    assert routing.EXIT_REFUSED not in (0, 1, 2, 3, 5, routing.EXIT_UNSUPPORTED)
    monkeypatch.setenv("ANALOG_GATE", "python-reference")
    net, rg = load("ota5_unity.toml")
    with pytest.raises(routing.ReferenceRefused, match="DEPRECATED.*Lean checker executable"):
        routing.route(net, rg)
    sp, toml = str(NET / "ota5_unity.sp"), str(NET / "ota5_unity.toml")
    for argv in (["prove", sp, toml, "-o", str(tmp_path / "Out.lean")],
                 ["search", sp, toml, "-o", str(tmp_path / "s.json")],
                 ["states", sp, toml, "-o", str(tmp_path / "c")],
                 ["dead", "--check", "AnalogLeanCerts/BetaMultDead.lean"],
                 ["check", sp, toml, "-c", str(tmp_path / "s.json")]):
        rc = cli.main(argv)
        err = capsys.readouterr().err
        assert rc == 7 and "DEPRECATED" in err and "Lean checker executable" in err, argv
    assert not list(tmp_path.iterdir())


def test_unknown_pair_is_a_hard_error(monkeypatch):
    monkeypatch.setenv("ANALOG_GATE", "lean")
    net, rg = load("ota5_unity_stab_cox.toml")
    monkeypatch.setitem(routing.TABLE, ("level1t", "stab"), None)
    monkeypatch.delitem(routing.TABLE, ("level1t", "stab"))
    with pytest.raises(routing.RoutingError, match=r"level1t.*stab"):
        routing.route(net, rg)
    with pytest.raises(routing.RoutingError):
        search.gate_for(rg, net)


def test_unknown_gate_mode(monkeypatch):
    monkeypatch.setenv("ANALOG_GATE", "python")
    net, rg = load("ota5_unity.toml")
    with pytest.raises(ValueError, match="ANALOG_GATE"):
        routing.route(net, rg)


def test_table_rows_are_well_formed():
    for (model, kind), r in routing.TABLE.items():
        assert kind in routing.KINDS
        assert r.search in (*routing.GATES, routing.PY) and r.prove in (*routing.GATES, routing.PY)
        assert (r.leaf is not None) == (r.search == "lean")
        assert (r.cert is not None) == (r.search == "lean")
        assert r.prove != "lean" or r.search == "lean"
        if r.search == "lean" and model == "fit":
            # the fit- kinds run Dev.Fit's checker: that model only, gain only
            assert (kind, r.leaf, r.cert) == ("gain", "fit-gain", "fit-nc2")
        elif r.search == "lean" and model == "fitpvt":
            # the pvt- kinds run Dev.FitPVT's checker: that model only, DC and gain
            assert (kind, r.leaf, r.cert) in (("dc", "pvt-dc", "pvt-nc1"),
                                              ("gain", "pvt-gain", "pvt-nc2"))
        elif r.search == "lean":
            # the executable's plain and x kinds run the reference law: reference model only;
            # the x kinds (extra branches, offsets, windows) exactly for the x kinds
            assert model == "level1t"
            assert (r.leaf, r.cert) in (("dc", "nc1"), ("gain", "nc2"), ("forced", "nc3"),
                                        ("xdc", "xnc1"), ("xwdc", "xwnc1"), ("xgain", "xnc2"))
            assert ((r.leaf, r.cert) == ("forced", "nc3")) == (kind == "forced")
            assert r.leaf.startswith("x") == ("x" in kind[-2:] and kind != "xover")
            assert (r.leaf == "xwdc") == (kind == "dcxw")
        for c in r.checkers:            # a whole-certificate kind only for a checker it runs
            assert c not in routing.FINAL_CERT or kind in ("ugf", "pm", "xover", "stab", "bw")


def test_client_refuses_a_circuit_the_table_does_not_send(monkeypatch, tmp_path):
    """Even when called directly, the executable's client builds no request for a circuit
    whose route is the Python reference (so no caller can send a level1lin leaf as `dc`)."""
    net, rg = load("ota5_unity_lin.toml")
    with pytest.raises(leanexe.LeanExeError, match="level1lin"):
        leanexe.leaf_kind(net, rg, has_gain=False)
    with pytest.raises(leanexe.LeanExeError, match="level1lin"):
        leanexe.cert_text({"leaf": None}, net, rg)
    exe = tmp_path / "netcheck"
    exe.write_text("#!/bin/sh\nexit 0\n")
    exe.chmod(0o755)
    monkeypatch.setenv("NETCHECK_EXE", str(exe))
    with pytest.raises(leanexe.LeanExeError, match="level1lin"):
        leanexe.LeanChecker(net, rg)


def test_usage_page_lists_the_exit_codes():
    """The exit-code table of docs/usage.md, and the README's one-line summary of it."""
    from gen.net import falsify
    text = (ROOT / "docs" / "usage.md").read_text()
    table = text[text.index("Exit codes of `./analog prove`"):text.index("The theorem file goes to")]
    readme = " ".join((ROOT / "README.md").read_text().split())
    line = re.search(r"Exit status: ([^.]*)\.", readme).group(1)
    assert {int(c) for c in re.findall(r"\b(\d) [a-z]", line)} == {
        0, 1, 2, falsify.EXIT_VIOLATED, routing.EXIT_UNSUPPORTED}
    assert f"{routing.EXIT_UNSUPPORTED} unsupported" in line and "0 proven" in line
    codes = {int(c): w for c, w in re.findall(r"^\| (\d) \| (\w+)", table, re.M)}
    assert codes[routing.EXIT_UNSUPPORTED] == "unsupported"
    assert codes[0] == "proven" and codes[1] == "not" and codes[falsify.EXIT_VIOLATED] == "not"
    assert codes[routing.EXIT_REFUSED] == "refused"
    assert set(codes) == {0, 1, 2, falsify.EXIT_VIOLATED, routing.EXIT_UNSUPPORTED,
                          routing.EXIT_REFUSED}
    stopped = dict(re.findall(r"^\| (124|137) \| (.*) \|$", table, re.M))
    assert set(stopped) == {"124", "137"} and all("not a verdict" in w for w in stopped.values())
    assert "time limit" in stopped["124"] and "memory limit" in stopped["137"]
    note = " ".join(text[text.index("**The Python integer checker is deprecated.**"):].split())
    assert "no command calls it" in note and "refused with exit 7" in note
    assert "`deprecated_pyref`" in note and "gen/net/pyref.py" in note


def _sections(**on):
    import types
    keys = ("solve", "stab", "bw", "pm", "xover", "ugf", "gain", "offset")
    return types.SimpleNamespace(**{k: (object() if on.get(k) else None) for k in keys},
                                 device_model="level1t")


def test_one_dispatch_order_for_routing_requirements_and_prove(monkeypatch):
    """Which module `prove` writes for a set of sections is decided in one place
    (routing.base_kind). The route's kind, the requirements a module is said to conclude and
    prove's writer all follow it, for every combination of sections: with [spec.stab] and
    [spec.pm] together the route used to be chosen for a PM module while prove wrote the
    stability module."""
    import itertools
    from gen.net import requirements
    monkeypatch.setattr(prove, "x_path", lambda net, rg: False)
    monkeypatch.setattr(routing, "x_path", lambda net, rg: False)
    monkeypatch.setattr(prove, "gain_x", lambda rg: False)
    names = ("solve", "stab", "bw", "pm", "xover", "ugf", "gain")
    seen = set()
    for bits in itertools.product((False, True), repeat=len(names)):
        on = dict(zip(names, bits))
        rg = _sections(**on)
        kind = routing.base_kind(rg)
        seen.add(kind)
        assert routing.kind_of(None, rg) == kind
        assert requirements.prove_concludes(None, rg) == set(routing.CONCLUDES[kind])
        assert prove.writer_kind(rg) == kind
        # the order, written out: forced first, then stability (with bandwidth), then phase
        # margin (with crossover), UGF, gain, DC
        want = ("forced" if on["solve"] else
                ("bw" if on["bw"] else "stab") if on["stab"] else
                ("xover" if on["xover"] else "pm") if (on["pm"] or on["xover"]) else
                "ugf" if on["ugf"] else "gain" if on["gain"] else "dc")
        assert kind == want, on
    assert seen == set(routing.CONCLUDES) == {k for k in routing.KINDS
                                              if not k.endswith(("x", "xw"))}


def test_prove_has_no_second_dispatch_chain():
    """prove.run chooses its writer by routing.base_kind, not by its own chain of section
    tests."""
    src = (ROOT / "gen" / "net" / "prove.py").read_text()
    run = src[src.index("\ndef run(a) -> int:"):src.index("\ndef main(argv=None)")]
    assert "routing.base_kind(rg)" in run or "writer_kind(rg)" in run
    for flag in ("a.forced", "a.stab", "a.pm", "a.ugf"):
        assert not re.search(rf"^\s+if {re.escape(flag)}:\n\s+return spec_line", run, re.M), flag
