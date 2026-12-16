"""Fitted devices (spec §18): the reference's cover preconditions (`fit.cover_problems`,
mirror of `fitsOk`, the window of every MOS and `rads` of length n), the generator's refusals
(`prove.fit_problems`, §18.7), the committed module `Ota5UnityFitGainTt27` (current, audit kind
`gain_fit`, shape and statement template) and its refusal by `signoff`."""
import copy
import dataclasses
import os
import pathlib
import re
from fractions import Fraction

import pytest

from net import cert, netlist, prove, ranges, signoff
from net.devmodels import fit as FM

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
FIT = SPECS / "ota5_unity_fit_tt27.toml"
RG = SPECS / "ota5_unity_fit_tt27_gain.toml"
MODULE = ROOT / "AnalogLeanCerts" / "Ota5UnityFitGainTt27.lean"
FITTED_POLS = {"nfet_01v8": "n", "pfet_01v8": "p"}


@pytest.fixture
def fitted(monkeypatch):
    """The OTA with the tt 27 °C fit loaded (FIT_TOML as the generator reads it)."""
    monkeypatch.setenv("FIT_TOML", str(FIT))
    dev, half = FM._load()
    monkeypatch.setattr(FM, "DEV", dev)
    monkeypatch.setattr(FM, "HALF", half)
    rg = ranges.load(str(RG))
    net = netlist.load(str(SPECS / "ota5_unity.sp"), models=rg.models)
    return net, rg


def _claim(net):
    return cert.check.Claim(windows={nd: ((0, 1), (1, 1)) for nd in net.nodes},
                            isolation={nd: (1, 10**6) for nd in net.nodes})


def test_cover_preconditions(fitted, monkeypatch):
    net, rg = fitted
    base = copy.deepcopy(FM.DEV)
    assert FM.cover_problems(net, _claim(net)) == ""
    d = copy.deepcopy(base)
    d["M1"]["eps"] = list(d["M1"]["eps"])
    d["M1"]["eps"][1] = Fraction(-1)
    monkeypatch.setattr(FM, "DEV", d)
    assert "negative band" in FM.cover_problems(net)
    d = copy.deepcopy(base)
    del d["M5"]
    monkeypatch.setattr(FM, "DEV", d)
    assert "M5 has no window" in FM.cover_problems(net)
    d = copy.deepcopy(base)
    d["M2"]["c0"] += Fraction(1, 10**13)
    monkeypatch.setattr(FM, "DEV", d)
    assert "not multiples of 1e-12" in FM.cover_problems(net)
    monkeypatch.setattr(FM, "DEV", base)
    cl = _claim(net)
    cl = dataclasses.replace(cl, isolation={k: v for k, v in cl.isolation.items()
                                            if k != net.nodes[-1]})
    assert "no radius" in FM.cover_problems(net, cl)


def test_generator_refusals(fitted, monkeypatch):
    net, rg = fitted
    assert prove.fit_problems(net, rg, _claim(net)) == []
    d = copy.deepcopy(FM.DEV)
    d["M1"]["centre"] = [d["M1"]["centre"][0], Fraction(3, 100), d["M1"]["centre"][2]]
    monkeypatch.setattr(FM, "DEV", d)
    assert any("d0 - hd" in p for p in prove.fit_problems(net, rg, _claim(net)))
    monkeypatch.setattr(FM, "DEV", copy.deepcopy(FM.DEV))
    text = RG.read_text().replace("mucox = [300, 300]", "mucox = [270, 330]")
    rg2 = ranges.parse(text)
    assert any("process.n.mucox is ranged" in p for p in prove.fit_problems(net, rg2, _claim(net)))
    rg3 = ranges.parse(text.replace("hi_c = 27", "hi_c = 28").replace(
        "mucox = [270, 330]", "mucox = [300, 300]"))
    assert any("temperature" in p for p in prove.fit_problems(net, rg3, _claim(net)))


def test_committed_module_is_current(fitted):
    if not MODULE.exists():
        pytest.skip("AnalogLeanCerts/Ota5UnityFitGainTt27.lean is not in this tree")
    assert prove.main(["--check", str(MODULE), "--second-reader", "off"]) == 0


@pytest.fixture
def generated(fitted, tmp_path):
    """The module as `prove` writes it (falsifier and silk off here: they do not change the
    text; the committed module is generated with both on)."""
    out = tmp_path / "Ota5UnityFitGainTt27.lean"
    assert prove.main([str(SPECS / "ota5_unity.sp"), str(RG), "-o", str(out), "--work",
                       str(tmp_path / "w"), "--no-falsify", "--second-reader", "off"]) == 0
    return out.read_text()


def test_generated_module_fit_file_read_twice(fitted, generated):
    from net import fit_reader2
    assert fit_reader2.problems(str(FIT), str(SPECS / "ota5_unity.sp"), FITTED_POLS,
                                generated) == []
    bad = generated.replace("epsI := (65801 / 12500000 : Rat)", "epsI := (65802 / 12500000 : Rat)", 1)
    assert bad != generated
    assert any("M1" in p and "epsI" in p for p in
               fit_reader2.problems(str(FIT), str(SPECS / "ota5_unity.sp"), FITTED_POLS, bad))


def test_deck_binding_refused_on_mismatch(fitted, monkeypatch):
    net, rg = fitted
    d = copy.deepcopy(FM.DEV)
    d["M3"]["card"] = dict(d["M3"]["card"], w=10)
    monkeypatch.setattr(FM, "DEV", d)
    assert any("MOS M3" in p for p in prove.fit_problems(net, rg, _claim(net)))


def test_generated_module_audit_kind_and_template(generated):
    import importlib.util
    spec = importlib.util.spec_from_file_location("ca", ROOT / "scripts" / "check_cert_axioms.py")
    ca = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ca)
    text = generated
    assert ca.kind_of(text) == "gain_fit"
    assert ca.shape_problems("Ota5UnityFitGainTt27", text, "gain_fit") == []
    # a weakened statement (the fit hypothesis dropped) fails the template
    bad = text.replace("∀ D : Net.DevFam, Net.FitsAllF ranges fits D → ∀ p",
                       "∀ D : Net.DevFam, ∀ p", 1)
    assert ca.shape_problems("Ota5UnityFitGainTt27", bad, "gain_fit") != []
    # a card tagged for another record fails the tag pin
    bad = text.replace('.mos "M1" (.named "fit")', '.mos "M1" .level1t', 1)
    assert any("model tag" in p for p in ca.shape_problems("Ota5UnityFitGainTt27", bad,
                                                           "gain_fit"))


def test_signoff_takes_fit_modules(generated, tmp_path):
    """Since the `gain_fit` sign-off kind (`NetCheck/JoinFitStab.lean`), `signoff` reads a
    fitted gain module as that kind (its `--staged` refusal and the joined files are tested on
    the committed module in `test_signoff.py`)."""
    name, kind, _, _ = signoff.read_module(tmp_path / "Ota5UnityFitGainTt27.lean")
    assert (name, kind) == ("Ota5UnityFitGainTt27", "gain_fit")


def test_check_reads_the_fit_file_from_the_header(generated, tmp_path, monkeypatch):
    """`prove --check` (and `cli sample`/`spicecheck --lean`) need no FIT_TOML: the module's
    header names the fit file and its sha256."""
    monkeypatch.delenv("FIT_TOML")
    FM.DEV.clear()
    assert prove.main(["--check", str(tmp_path / "Ota5UnityFitGainTt27.lean")]) == 0
    assert "M1" in FM.DEV


def test_sky130_cross_check(fitted):
    """The falsifier's and spicecheck's step for a fitted deck (fitspice.py): the Sky130 model
    the fit file names, on the deck, at the corners of the ranged sources and two random
    points: every bias in its fit window and the loop gain at least gainSpec.min."""
    import os
    from net import fitspice, spicecheck
    if spicecheck.ngspice_path() is None:
        pytest.skip("ngspice not found")
    net, rg = fitted
    _, t = fitspice.fit_file()
    try:
        fitspice.model_lib_path(t)
    except fitspice.FitSpiceError as e:          # PDK_ROOT unset, or no Sky130 PDK under it
        pytest.skip(f"the Sky130 model library is not available: {e}")
    res = fitspice.check(net, rg, n_random=2)
    assert len(res) == 2 ** 3 + 1 + 2
    for _, items in res:
        for name, val, bound, upper in items:
            assert (val <= bound) if upper else (val >= bound), (name, val)


def test_model_lib_relative_root_and_spaces(tmp_path, monkeypatch):
    """A relative PDK_ROOT is resolved against the caller's directory (ngspice runs in a
    temporary one), and the `.lib` line quotes the path, so a PDK_ROOT containing spaces
    reaches ngspice whole; a double quote in the path is refused."""
    import tomllib
    from net import fitspice
    with open(FIT, "rb") as f:
        t = tomllib.load(f)
    root = tmp_path / "pdk root with space"
    lib = root / t["model_lib"]
    lib.parent.mkdir(parents=True)
    lib.write_text("* stand-in\n")
    monkeypatch.chdir(tmp_path)
    env = {"PDK_ROOT": "pdk root with space"}
    with pytest.raises(fitspice.FitSpiceError, match="not the one the fit file records"):
        fitspice.model_lib_path(t, env=env)        # a stand-in is not the recorded library
    assert fitspice.model_lib_path(t, env=env, verify=False) == str(lib)
    t = {k: v for k, v in t.items() if k != "model_sha256"}
    assert fitspice.lib_line(t, env=env) == f'.lib "{lib}" {t["corner"]}'
    bad = tmp_path / 'a"b'
    (bad / t["model_lib"]).parent.mkdir(parents=True)
    (bad / t["model_lib"]).write_text("* stand-in\n")
    with pytest.raises(fitspice.FitSpiceError, match="double quote"):
        fitspice.model_lib_path(t, env={"PDK_ROOT": str(bad)}, verify=False)


def test_library_tree_hash(tmp_path):
    """`library_sha256`: the files `.lib <lib> <corner>` reads (the corner's section, `.include`
    and `.lib <file> <section>` followed, other sections not), hashed by path relative to the
    root, so the same tree installed elsewhere has the same hash; a changed byte in an included
    file changes it, a file only another section includes does not; a mismatch is refused."""
    from net import fitspice
    def tree(root):
        d = root / "sky130A" / "libs.tech" / "ngspice"
        (d / "c").mkdir(parents=True)
        (d / "top.lib").write_text(".lib tt\n.include \"c/tt.spice\"\n.lib all.lib base\n.endl\n"
                                   ".lib ff\n.include c/ff.spice\n.endl\n")
        (d / "all.lib").write_text(".lib base\n.include c/m.spice\n.endl\n.lib other\n"
                                   ".include c/x.spice\n.endl\n")
        for n in ("tt", "ff", "m", "x"):
            (d / "c" / f"{n}.spice").write_text(f"* {n}\n")
        return d
    a, b = tree(tmp_path / "one"), tree(tmp_path / "two words")
    rel = "sky130A/libs.tech/ngspice/top.lib"
    names = [os.path.relpath(f, tmp_path / "one") for f in
             fitspice.library_files(str(tmp_path / "one" / rel), "tt")]
    assert names == [rel, "sky130A/libs.tech/ngspice/c/tt.spice",
                     "sky130A/libs.tech/ngspice/all.lib", "sky130A/libs.tech/ngspice/c/m.spice"]
    h = fitspice.library_sha256(str(tmp_path / "one"), rel, "tt")
    assert h == fitspice.library_sha256(str(tmp_path / "two words"), rel, "TT")
    (b / "c" / "ff.spice").write_text("* changed, another corner\n")
    (b / "c" / "x.spice").write_text("* changed, another section\n")
    assert fitspice.library_sha256(str(tmp_path / "two words"), rel, "tt") == h
    (b / "c" / "m.spice").write_text("* m changed\n")
    assert fitspice.library_sha256(str(tmp_path / "two words"), rel, "tt") != h
    t = {"model_lib": rel, "corner": "tt", "model_sha256": h}
    assert fitspice.model_lib_path(t, env={"PDK_ROOT": str(tmp_path / "one")}).endswith(rel)
    with pytest.raises(fitspice.FitSpiceError, match="not the one the fit file records"):
        fitspice.model_lib_path(t, env={"PDK_ROOT": str(tmp_path / "two words")})


def test_sky130_cross_check_from_another_directory_with_spaces(fitted, tmp_path, monkeypatch):
    """The Sky130 cross-check run from a directory outside the repository, with PDK_ROOT a
    relative path containing spaces (a link to the real PDK root): ngspice finds the library
    and every bias lies in its fit window."""
    from net import fitspice, spicecheck
    if spicecheck.ngspice_path() is None:
        pytest.skip("ngspice not found")
    net, rg = fitted
    _, t = fitspice.fit_file()
    try:
        fitspice.model_lib_path(t)
    except fitspice.FitSpiceError as e:          # PDK_ROOT unset, or no Sky130 PDK under it
        pytest.skip(f"the Sky130 model library is not available: {e}")
    real = os.path.abspath(os.environ["PDK_ROOT"])
    (tmp_path / "pdk root with space").symlink_to(real, target_is_directory=True)
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("PDK_ROOT", "pdk root with space")
    res = fitspice.check(net, rg, n_random=0)
    assert len(res) == 2 ** 3 + 1
    for _, items in res:
        for name, val, bound, upper in items:
            assert (val <= bound) if upper else (val >= bound), (name, val)


def test_ranges_fit_file_binding(tmp_path, monkeypatch):
    """The ranges file names the fit file (`[fit] file`); FIT_TOML must agree; `[fit]` is
    refused for another device model."""
    from net.devmodels import fit as fitm
    rg = ranges.load(str(RG))
    assert rg.fit_file == "specs/net/ota5_unity_fit_tt27.toml"
    other = tmp_path / "other.toml"
    other.write_bytes(FIT.read_bytes())
    monkeypatch.setenv("FIT_TOML", str(other))
    assert "is not the ranges file's [fit] file" in fitm.bind_ranges(rg, ROOT)
    monkeypatch.delenv("FIT_TOML")
    assert fitm.bind_ranges(rg, ROOT) == ""
    text = (SPECS / "ota5_unity_gain.toml").read_text()
    with pytest.raises(ranges.RangesError, match="fit"):
        ranges.parse('[fit]\nfile = "x.toml"\n' + text)
    with pytest.raises(ranges.RangesError, match="fit"):
        ranges.parse(RG.read_text().replace('file = "specs/net/ota5_unity_fit_tt27.toml"\n', ""))


def test_model_lib_is_relative_to_pdk_root(tmp_path):
    """The fit file names the Sky130 model library relative to $PDK_ROOT, never by a machine
    path; an unset PDK_ROOT, an absolute path or a missing file is an error
    that names what to set."""
    import tomllib
    from net import fitspice
    with open(ROOT / "specs" / "net" / "ota5_unity_fit_tt27.toml", "rb") as f:
        t = tomllib.load(f)
    assert not os.path.isabs(t["model_lib"]) and t["model_lib"].startswith("sky130A/"), t["model_lib"]
    with pytest.raises(fitspice.FitSpiceError, match="PDK_ROOT is not set.*export PDK_ROOT"):
        fitspice.model_lib_path(t, env={})
    with pytest.raises(fitspice.FitSpiceError, match="absolute path"):
        fitspice.model_lib_path({"model_lib": str(tmp_path / "x.lib")}, env={"PDK_ROOT": "/"})
    with pytest.raises(fitspice.FitSpiceError, match="does not exist"):
        fitspice.model_lib_path(t, env={"PDK_ROOT": str(tmp_path)})
    lib = tmp_path / t["model_lib"]
    lib.parent.mkdir(parents=True)
    lib.write_text("* stand-in\n")
    assert fitspice.model_lib_path(t, env={"PDK_ROOT": str(tmp_path)}, verify=False) == str(lib)
