"""Device models of the netlist checker (gen/net/devmodels/, docs/net-checker-spec.md §5.4): the
ranges file's `device_model` selects one; the reference model's integers are those of the
pre-dispatch checker (every committed module is `prove --check` current in acceptance); the
second model `level1lin` (float law, its partials, the integer check end to end, the emitted
statement and its audit kind)."""
import argparse
import importlib.util
import pathlib
from fractions import Fraction

import pytest

from net import cert, check, devmodels, netlist, numeric, prove, ranges, search
from net.ranges import RangesError

from net_certs import SPECS

ROOT = pathlib.Path(__file__).resolve().parents[3]
BASE = (SPECS / "ota5_unity.toml").read_text()
LIN = (SPECS / "ota5_unity_lin.toml").read_text()


def test_loader_selects_the_model():
    assert ranges.parse(BASE).device_model == "level1t"
    assert ranges.parse(LIN).device_model == "level1lin"
    with pytest.raises(RangesError, match="device_model"):
        ranges.parse('device_model = "ekv"\n' + BASE)
    with pytest.raises(RangesError, match="process.n.mu_slope: .*not positive"):
        ranges.parse(LIN.replace("hi_c = 125", "hi_c = 227"))
    # the slope is a model parameter per polarity: required, rangeable, its range checked
    rg = ranges.parse(LIN)
    assert rg.model_param("n", 0) == ("q", (1, 200)) and rg.model_param("p", 0) == ("q", (1, 200))
    with pytest.raises(RangesError, match="process.n.mu_slope"):
        ranges.parse(LIN.replace("mu_slope = 0.005          #", "#", 1))
    ranged = ranges.parse(LIN.replace("mu_slope = 0.005\n", "mu_slope = [0.004, 0.006]\n"))
    assert ranged.model_param("p", 0) == ("ext", "mu_slope_p")
    assert ranged.param_names[-1] == "mu_slope_p" and "mu_slope_p" not in ranged.deck_sources()
    with pytest.raises(RangesError, match="process.p.mu_slope: .*not positive"):
        ranges.parse(LIN.replace("mu_slope = 0.005\n", "mu_slope = [0.004, 0.02]\n"))
    with pytest.raises(RangesError, match="unknown keys"):
        ranges.parse(BASE.replace("lambda0 = 0.08", "lambda0 = 0.08\nmu_slope = 0.005"))
    assert set(devmodels.MODELS) == {"level1t", "level1lin", "level1bd", "fit", "fitpvt"}
    assert numeric.mos_partials is devmodels.level1t.partials


def test_moved_source_is_not_a_model_parameter():
    """Python mirror of `modelFree` (spec §5.4): a transfer gain's source and `[solve]`'s free and
    ref must not be a ranged model parameter (the Lean vector: NetCheckTests/Dev.lean,
    `gainModelOk … = false`)."""
    import dataclasses
    from net import forced, gain
    net = netlist.load(str(SPECS / "ota5_unity.sp"))
    rg = ranges.parse(LIN.replace("mu_slope = 0.005\n", "mu_slope = [0.004, 0.006]\n"))
    g = ranges.GainSpec(kind="transfer", min=(1, 1), src="mu_slope_p", out="OUT")
    assert "model parameter" in gain.spec_structure(net, dataclasses.replace(rg, gain=g))
    ok = dataclasses.replace(g, src="vcm")
    assert "model parameter" not in gain.spec_structure(net, dataclasses.replace(rg, gain=ok))
    for key in ("free", "ref"):
        sv = ranges.SolveSpec(free="vcm", ref="vdd", node="OUT", lo=(1, 2), hi=(1, 1),
                              offset_max=(1, 10))
        sv = dataclasses.replace(sv, **{key: "mu_slope_p"})
        why = forced.structure(net, dataclasses.replace(rg, solve=sv, gain=g))
        assert f"solve: {key} = mu_slope_p is a model parameter" in why


ARGS = dict(k0=300.0, vt0=0.42, eta=0.2, lam=0.08, kappa=0.001, T0=300.15, th=0.9, mp=(0.005,))


@pytest.mark.parametrize("T,vgs,vds,vsb", [(250.0, 0.9, 0.2, 0.1), (360.0, 0.9, 0.6, 0.05),
                                             (300.15, 0.7, 0.05, 0.0)])
def test_level1lin_partials_are_the_derivatives(T, vgs, vds, vsb):
    f = lambda a, b, c: devmodels.level1lin.current(**ARGS, T=T, vgs=a, vds=b, vsb=c)
    _, gm, gds, gsb, _ = devmodels.level1lin.partials(**ARGS, T=T, vgs=vgs, vds=vds, vsb=vsb)
    h = 1e-6
    assert gm == pytest.approx((f(vgs + h, vds, vsb) - f(vgs - h, vds, vsb)) / (2 * h), rel=1e-6)
    assert gds == pytest.approx((f(vgs, vds + h, vsb) - f(vgs, vds - h, vsb)) / (2 * h), rel=1e-6)
    assert gsb == pytest.approx((f(vgs, vds, vsb + h) - f(vgs, vds, vsb - h)) / (2 * h), rel=1e-6)


def test_level1lin_law():
    T0 = ARGS["T0"]
    d = 0.9 - (0.42 - 0.001 * 10)                      # vt falls by κ·(T − T0)
    k = 300.0 * (1 - 10 / 200)
    sat = devmodels.level1lin.partials(**ARGS, T=T0 + 10, vgs=0.9, vds=0.8, vsb=0.0)
    assert sat[4] == "sat" and sat[0] == pytest.approx(k / 2 * d * d * (1 + 0.08 * (0.8 - d)))
    d = 0.9 - 0.42
    # continuous at vds = d (no λ term in triode); θ is not used
    lo = devmodels.level1lin.current(**ARGS, T=T0, vgs=0.9, vds=d - 1e-9, vsb=0.0)
    hi = devmodels.level1lin.current(**ARGS, T=T0, vgs=0.9, vds=d + 1e-9, vsb=0.0)
    assert lo == pytest.approx(hi, rel=1e-7)
    other = dict(ARGS, th=0.1)
    slope = dict(ARGS, mp=(0.01,))
    assert devmodels.level1lin.current(**slope, T=T0 + 10, vgs=0.9, vds=0.8, vsb=0.0) == \
        pytest.approx(300.0 * 0.9 / 2 * (0.9 - 0.41) ** 2 * (1 + 0.08 * (0.8 - 0.49)))
    assert devmodels.level1lin.current(**other, T=T0, vgs=0.9, vds=0.3, vsb=0.0) == \
        devmodels.level1lin.current(**ARGS, T=T0, vgs=0.9, vds=0.3, vsb=0.0)


def test_level1lin_search_is_unsupported():
    """No Lean checker executable row checks a level1lin DC leaf: the search refuses before any
    leaf (routing.RoutingError, exit 6 from the commands); the deprecated Python reference that
    used to check it is not called. The law itself is checked by NetCheckTests/Dev.lean."""
    from net import routing
    rg = ranges.parse(LIN)
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    a = argparse.Namespace(out="unused.json", log=None, rule=check.DEFAULT_RULE, aux=True,
                           quad=True, target_extra_mv=1.0, no_theta_column=False, time_cap=300,
                           max_depth=40, jobs=1)
    with pytest.raises(routing.RoutingError, match="level1lin"):
        search.main(net, rg, a)
BD = dict(k0=300.0, vt0=0.42, eta=0.2, lam=0.08, kappa=0.001, T0=300.15, th=0.9)


@pytest.mark.parametrize("T,vgs,vds,vsb,mp", [(250.0, 0.9, 0.2, 0.1, (1.2, 0.02)),
                                                (360.0, 0.9, 0.6, 0.05, (1.1, 0.03)),
                                                (300.15, 0.7, 0.05, 0.0, (1.3, 0.0))])
def test_level1bd_partials_are_the_derivatives(T, vgs, vds, vsb, mp):
    m = devmodels.level1bd
    f = lambda a, b, c: m.current(**BD, T=T, vgs=a, vds=b, vsb=c, mp=mp)
    _, gm, gds, gsb, _ = m.partials(**BD, T=T, vgs=vgs, vds=vds, vsb=vsb, mp=mp)
    h = 1e-6
    assert gm == pytest.approx((f(vgs + h, vds, vsb) - f(vgs - h, vds, vsb)) / (2 * h), rel=1e-6)
    assert gds == pytest.approx((f(vgs, vds + h, vsb) - f(vgs, vds - h, vsb)) / (2 * h), rel=1e-6)
    assert gsb == pytest.approx((f(vgs, vds, vsb + h) - f(vgs, vds, vsb - h)) / (2 * h), rel=1e-6)


def test_level1bd_law():
    """vt falls by σ·vds; vdsat = d/m is the region boundary, where the two laws meet with the
    same slope; the overdrive form is vdsat; m ≥ 1 and σ ≥ 0 are required."""
    m, T0 = devmodels.level1bd, BD["T0"]
    mp = (1.25, 0.02)
    d = 0.9 - (0.42 - 0.02 * 0.8)
    sat = m.partials(**BD, T=T0, vgs=0.9, vds=0.8, vsb=0.0, mp=mp)
    assert sat[4] == "sat"
    assert sat[0] == pytest.approx(300.0 * 0.9 / 2 * d * d / 1.25 * (1 + 0.08 * 0.8))
    assert m.overdrive(0.42, 0.2, 0.001, T0, T0, 0.9, 0.0, vds=0.8, mp=mp) == pytest.approx(d / 1.25)
    # at vds = vdsat (solved with DIBL: vds = (vgs − vt0 + σ·vds)/m)
    vb = (0.9 - 0.42) / (1.25 - 0.02)
    lo = m.partials(**BD, T=T0, vgs=0.9, vds=vb - 1e-9, vsb=0.0, mp=mp)
    hi = m.partials(**BD, T=T0, vgs=0.9, vds=vb + 1e-9, vsb=0.0, mp=mp)
    assert (lo[4], hi[4]) == ("triode", "sat")
    assert lo[0] == pytest.approx(hi[0], rel=1e-7) and lo[2] == pytest.approx(hi[2], rel=1e-6)
    lim = {p: {"bulk_m": (Fraction(1), Fraction(13, 10)), "dibl_sigma": (Fraction(0), Fraction(1, 50))}
           for p in ("n", "p")}
    assert m.ranges_problem(0, 0, 0, lim) == ""
    lim["p"]["bulk_m"] = (Fraction(9, 10), Fraction(1))
    assert m.ranges_problem(0, 0, 0, lim)[0] == "process.p.bulk_m"
    lim["p"]["bulk_m"] = (Fraction(1), Fraction(1))
    lim["n"]["dibl_sigma"] = (Fraction(-1, 100), Fraction(0))
    assert m.ranges_problem(0, 0, 0, lim)[0] == "process.n.dibl_sigma"
    lim["n"]["dibl_sigma"] = (Fraction(0), Fraction(1))          # sigma_hi = m_lo: inverted region
    assert m.ranges_problem(0, 0, 0, lim)[0] == "process.n.dibl_sigma"
    lim["n"]["dibl_sigma"] = (Fraction(0), Fraction(99, 100))
    assert m.ranges_problem(0, 0, 0, lim) == ""


def test_level1bd_search_is_unsupported():
    """As level1lin: no executable row for a level1bd DC leaf; the search refuses (exit 6).
    The law is checked by NetCheckTests/DevBD.lean."""
    from net import routing
    text = (SPECS / "ota5_unity_bd.toml").read_text().replace("bulk_m = [1.1, 1.3]", "bulk_m = 1.2")
    rg = ranges.parse(text)
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    a = argparse.Namespace(out="unused.json", log=None, rule=check.DEFAULT_RULE, aux=True,
                           quad=True, target_extra_mv=1.0, no_theta_column=False, time_cap=300,
                           max_depth=40, jobs=1)
    with pytest.raises(routing.RoutingError, match="level1bd"):
        search.main(net, rg, a)
def test_statement_names_the_model():
    dm = devmodels.get("level1lin")
    st = prove.dc_statement(4, 3, dm)
    assert st.count("Net.IsDCSolutionM Net.Dev.Level1Lin.model") == 2
    assert "Net.MeetsSpecM Net.Dev.Level1Lin.model" in st
    assert prove.dc_statement(4, 3) == prove.dc_statement(4, 3, devmodels.get("level1t"))
    assert "IsDCSolutionM" not in prove.dc_statement(4, 3)


def _audit():
    spec = importlib.util.spec_from_file_location("cca", ROOT / "scripts" / "check_cert_axioms.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def test_audit_pins_record_and_model():
    ca = _audit()
    for base in ("dc", "gain", "forced", "ugf"):
        assert ca.DEV_MODELS[f"{base}_level1lin"] == (devmodels.level1lin.LEAN_RECORD,
                                                      devmodels.level1lin.LEAN_MODEL)
    ugf = ("theorem uchecked : NetCheck.Dev.checkUCert NetCheck.Dev.level1lin netlist ranges "
           "spec gainSpec ugfSpec ucert = true := by\n")
    assert ca.kind_of(ugf) == "ugf_level1lin"
    assert ca.kind_of(ugf.replace("level1lin", "level9")) == "ugf"
    st = prove.ugf_statement(4, 3, "M2", False, devmodels.get("level1lin"))
    assert ca._template_re(ca.STATEMENTS["ugf_level1lin"]["ugf"]).fullmatch(" ".join(st.split()))
    # a generic UGF module is stage S1: a netlist with coxN/coxP (S2's Meyer data) fails
    s2 = "def netlist : NetCheck.Netlist 4 2 3 where\n  coxN := (1 / 125 : Rat)\n" + ugf
    assert any("coxN/coxP" in p for p in ca.shape_problems("X", s2, "ugf_level1lin"))
    good = ("theorem checked : NetCheck.Dev.checkCert NetCheck.Dev.level1lin netlist ranges spec "
            "cert = true := by\n  native_decide\n")
    assert ca.kind_of(good) == "dc_level1lin"
    # an unknown record falls to the reference kind, whose template it fails
    assert ca.kind_of(good.replace("level1lin", "level9")) == "dc"
    st = prove.dc_statement(4, 3, devmodels.get("level1lin"))
    assert ca._template_re(ca.STATEMENTS["dc_level1lin"]["dc"]).fullmatch(" ".join(st.split()))
    swapped = st.replace("MeetsSpecM Net.Dev.Level1Lin.model", "MeetsSpecM Net.level1tModel")
    assert not ca._template_re(ca.STATEMENTS["dc_level1lin"]["dc"]).fullmatch(
        " ".join(swapped.split()))


def test_model_attributes():
    assert devmodels.level1t.HAS_NGSPICE and not devmodels.level1lin.HAS_NGSPICE
    assert "demonstration model" in devmodels.level1lin.DESCRIPTION
    assert "s*(T - T0) < 1" in devmodels.level1lin.DESCRIPTION
    # level1lin shares Level1T's threshold: the overdrive is the same function
    assert devmodels.level1lin.int_overdrive is devmodels.level1t.int_overdrive
    assert devmodels.level1t.overdrive(0.42, 0.2, 0.001, 300.15, 310.15, 0.9, 0.1) == \
        pytest.approx(0.9 - (0.42 - 0.001 * 10 + 0.2 * 0.1))


def test_non_string_model_is_a_ranges_error():
    with pytest.raises(RangesError, match="device_model"):
        ranges.parse("device_model = [1]\n" + BASE)
    with pytest.raises(RangesError, match="device_model"):
        ranges.parse("device_model = 3\n" + BASE)


def test_header_and_docstring_say_demonstration_model():
    rg = ranges.parse(LIN)
    head = prove.model_header(rg)
    words = prove.model_words(devmodels.get("level1lin"))
    for text in (head, words):
        assert "demonstration model" in text and "s*(T - T0) < 1" in " ".join(text.split())
    assert all(len(line) <= 100 for line in head.splitlines())
    assert "No ngspice model matches it" in words
    # the reference model is named too, in the words of the `prove` footer (gen/net/trust.py)
    from net import trust
    ref = prove.model_header(ranges.parse(BASE))
    assert ref.startswith("device model: level1t (") and ref.endswith("\n")
    for words in (trust.PROJECT_MODEL, trust.HAND_ENTERED, trust.NOT_SILICON):
        assert words in ref
    assert all(len(line) <= 100 for line in ref.splitlines())
    assert trust.header_model("/-\n" + ref + "-/\n") == "level1t"
    assert trust.header_model("/-\n" + head + "-/\n") == "level1lin"


def _lin_files(tmp_path):
    rg_path = tmp_path / "lin.toml"
    rg_path.write_text(LIN)
    return str(SPECS / "ota5_unity.sp"), str(rg_path)


def test_states_refuse_models_without_states_functions(tmp_path, monkeypatch):
    """states v2 runs over a model with states functions (`STATES_V2`: level1lin, level1bd;
    gen/tests/net/test_states_lin.py, test_states_bd.py); a model without them is refused."""
    from net import states_search
    deck, rgp = _lin_files(tmp_path)
    states_search.load(deck, rgp)
    monkeypatch.delattr(devmodels.level1lin, "STATES_V2")
    with pytest.raises(RangesError, match="supports only device_model = 'level1t'"):
        states_search.load(deck, rgp)
    states_search.load(str(SPECS / "ota5_unity.sp"), str(SPECS / "ota5_unity.toml"))
    states_search.load(deck, rgp, dead=True)          # the dead-state check has a record


def test_dead_module_over_the_model():
    """`cli dead` over level1lin has no executable kind (CERT dead/deadx check the reference
    record): refused, exit 6 (routing.RoutingError); the reference module text is unchanged in
    form (`checkDead`, `checkDead_sound`), its candidate checked by the executable. The
    level1lin audit template is checked on the committed BetaMultLinDead."""
    from net import dead, routing
    with pytest.raises(routing.RoutingError, match="level1lin"):
        dead.build(str(SPECS / "beta_mult.sp"), str(SPECS / "beta_mult_lin.toml"),
                   "AnalogLeanCerts/BetaMultLinX.lean", write=False)
    audit = _audit()
    mod = (ROOT / "AnalogLeanCerts" / "BetaMultLinDead.lean").read_text()
    k = audit.kind_of(mod)
    assert k.endswith("_level1lin") and audit.shape_problems("BetaMultLinDead", mod, k) == []
    # a statement over the reference record fails the pinned template
    bad = mod.replace("Net.OffAtM Net.Dev.Level1Lin.model BetaMultLin.netlist",
                      "Net.OffAtM Net.level1tModel BetaMultLin.netlist", 1)
    assert audit.shape_problems("BetaMultLinDead", bad, k)
    rc, _, ref = dead.build(str(SPECS / "beta_mult.sp"), str(SPECS / "beta_mult.toml"),
                            "AnalogLeanCerts/BetaMultX.lean", write=False)
    assert rc == 0 and "NetCheck.Dead.checkDead netlist ranges cand" in ref
    assert audit.kind_of(ref) == "dead"


def test_seeded_solve_stays_on_the_seeded_branch():
    """With [start] the float solve continues from the seeded nominal on-state before trying a
    Newton step from a previous point's solution (which can fall into the dead state of a
    self-biased cell): the beta multiplier under level1lin at the point that used to fail."""
    rg = ranges.load(str(SPECS / "beta_mult_lin.toml"))
    net = netlist.load(str(SPECS / "beta_mult.sp"), models=rg.models)
    model = numeric.Model(net, rg)
    p = [288.4, 0.448068, 0.196584, 71.7934, 0.531761, 0.168389, 243.358, 1.79115]
    dead_pt = numeric.np.array([0.0, 1.79115, 0.0])
    x = numeric.solve(net, rg, p, x0=dead_pt, model=model)
    assert x is not None and x[net.nodes.index("S")] > 0.02


def test_float_states_refuse_and_float_gain_uses_the_model(monkeypatch):
    """states_num refuses a model without states functions; numgain's gm is the model's own
    float law."""
    from net import numgain, states_num
    rg = ranges.parse(LIN)
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    with monkeypatch.context() as mp:
        mp.delattr(devmodels.level1lin, "STATES_V2")
        with pytest.raises(RangesError, match="states cross-check"):
            states_num.check(net, rg, [], [])
    model = numeric.Model(net, rg)
    p = numeric.sample_points(rg, 1, 1)[0]
    x = numeric.solve(net, rg, p, model=model)
    dv = model.devs[0]
    vgs, vds, vsb = model.bias(dv, x, p)
    want = devmodels.level1lin.partials(p[dv["jmu"]] * dv["wl"], model.vt0(dv, p),
                                        p[dv["jeta"]], model.lam(dv, p), dv["kappa"], model.T0,
                                        model.theta(p), p[model.jT], vgs, vds, vsb, (0.005,))[1]
    assert numgain.gm_of(model, x, p, 0) == pytest.approx(want, rel=1e-12)
    ref = numeric.Model(net, ranges.parse(BASE))
    assert numgain.gm_of(ref, x, p, 0) != pytest.approx(want, rel=1e-6)


GAIN = """
[spec.gain]
break = "M2.g"
min = 65
"""


UGF_LIN = (SPECS / "ota5_unity_ugf_lin.toml").read_text()


def test_prove_refuses_non_generic_paths(tmp_path, capsys):
    """States and kernel forms stay level1t-only (their Lean paths are not generic)."""
    rgp = tmp_path / "r.toml"
    rgp.write_text(LIN + '\n[states]\nbox = [0, 1.8]\nwindows = [{OUT = [0.5, 1.2]}]\n')
    out = tmp_path / "X.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(rgp), "-o", str(out)]) != 0
    assert not out.exists()
    # prove proves no [states] section for any model: the requirement check refuses it first and
    # names the command that does (gen/net/requirements.py)
    text = " ".join(capsys.readouterr().out.split())
    assert "[states]" in text and "states_cli" in text, text


UGF2_LIN = UGF_LIN.replace("cgdo = 0.25e-15\n", "cgdo = 0.25e-15\ncox = 8e-15\n")


@pytest.mark.parametrize("text", [UGF2_LIN,
                                  UGF2_LIN + '\n[spec.pm]\nbreak = "M2.g"\nmin_deg = 30\n'])
def test_s2_modules_over_the_model(tmp_path, text):
    """prove refuses S2 UGF and PM modules over level1lin: no Lean checker executable row
    (exit 6, nothing written; the committed ones: test_s2_modules_over_the_model_audit)."""
    rgp = tmp_path / "r.toml"
    rgp.write_text(text)
    out = tmp_path / "S2Lin.lean"
    # no Lean checker executable row for level1lin: refused before any search (exit 6)
    assert prove.main([str(SPECS / "ota5_unity_cl.sp"), str(rgp), "-o", str(out),
                       "--jobs", "1"]) == 6
    assert not out.exists()


@pytest.mark.parametrize("name, kind, checked, concl", [
    ("Ota5UnityUgfCoxLin", "ugf2_level1lin",
     "theorem uchecked : NetCheck.Dev.checkUCert2 NetCheck.Dev.level1lin netlist ranges spec "
     "gainSpec ugfSpec ucert = true", "Net.MeetsUGF2M Net.Dev.Level1Lin.model "
     "Net.Dev.Level1Lin.capModel netlist p v \"M2\""),
    ("Miller2UnityPmCoxLin", "pmugf2_level1lin",
     "theorem pchecked : NetCheck.Dev.checkPMCert2 NetCheck.Dev.level1lin netlist ranges spec "
     "gainSpec pmSpec pcert = true", "Net.MeetsPM2M Net.Dev.Level1Lin.model "
     "Net.Dev.Level1Lin.capModel netlist p v \"M1\""),
])
def test_s2_modules_over_the_model_audit(name, kind, checked, concl):
    """The committed S2 UGF and PM modules over level1lin: the checked lemma over the record, the
    conclusion over the model and its capacitance model, the proof by both contracts; the
    docstring names both models; the audit kind pins the triple."""
    cca = _audit()
    t = (ROOT / "AnalogLeanCerts" / f"{name}.lean").read_text()
    assert checked in t and concl in t
    assert "NetSound.level1linContract NetSound.level1linContractC" in t
    assert "`Net.Dev.Level1Lin.model`" in t and "`Net.Dev.Level1Lin.capModel`" in t
    assert cca.kind_of(t) == kind
    assert cca.shape_problems(name, t, kind) == []
    # the reference conclusion or another cap model fails the pinned template
    bad = t.replace("Net.Dev.Level1Lin.capModel netlist", "Net.level1tCap netlist")
    assert cca.shape_problems(name, bad, kind) != []


def test_gain_module_over_the_model(tmp_path):
    """prove writes a gain module over level1lin: gchecked over the record, gain over the
    `…M` definitions, proof by the contract; its audit kind is gain_level1lin (the committed
    Ota5UnityGainLin). A new one is refused: no executable row for level1lin (exit 6)."""
    deck, rgp = str(SPECS / "ota5_unity.sp"), tmp_path / "g.toml"
    rgp.write_text(LIN + GAIN)
    out = tmp_path / "GainLin.lean"
    assert prove.main([deck, str(rgp), "-o", str(out), "--jobs", "1"]) == 6
    assert not out.exists()
    text = (ROOT / "AnalogLeanCerts" / "Ota5UnityGainLin.lean").read_text()
    assert ("theorem gchecked : NetCheck.Dev.checkGCert NetCheck.Dev.level1lin netlist ranges spec "
            "gainSpec gcert = true") in text
    assert "Net.MeetsGainM Net.Dev.Level1Lin.model netlist gainSpec p v" in text
    assert "NetSound.checkGCert_soundM_nonvacuous NetSound.level1linContract" in text
    assert "device model: level1lin" in text and "import AnalogLean.Net.Dev.GainSound" in text
    ca = _audit()
    assert ca.kind_of(text) == "gain_level1lin"
    assert ca.shape_problems("GainLin", text, "gain_level1lin") == []
    ref = text.replace("Net.MeetsGainM Net.Dev.Level1Lin.model netlist gainSpec", "Net.MeetsGain "
                       "netlist gainSpec")
    assert ca.shape_problems("GainLin", ref, "gain_level1lin")


def test_signoff_reads_other_model_modules_as_dcdev(tmp_path):
    # signoff signs off a DC module over a device-model record (kind dcdev, NetCheck/JoinDev.lean)
    from net import signoff
    src = (ROOT / "AnalogLeanCerts" / "Ota5UnityLin.lean").read_text()
    path = tmp_path / "Ota5UnityLin.lean"
    path.write_text(src)
    assert signoff.read_module(str(path))[1] == "dcdev"


def test_falsify_attaches_no_ngspice_figure_for_other_models(monkeypatch):
    from net import falsify
    rg = ranges.parse(LIN)
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    called = []
    monkeypatch.setattr(falsify, "spice_value", lambda *a: called.append(a) or "x")
    # a margin no sample can meet, so that the falsifier reports a violation
    tight = ranges.parse(LIN.replace("margin = ", "margin = 0.9 #"))
    v = falsify.falsify(net, tight, n=8, starts=0, spice=True)
    assert v.violated and not called and not v.spice


def test_ugf_reader_takes_the_model_statement():
    from net import lean_emit
    st = prove.ugf_statement(4, 3, "M2", False, devmodels.get("level1lin"))
    assert "Net.MeetsUGFM Net.Dev.Level1Lin.model netlist p v" in st
    assert lean_emit.read_ugf_dev(st) == "M2"
    assert lean_emit.read_ugf_dev(prove.ugf_statement(4, 3, "M2")) == "M2"
