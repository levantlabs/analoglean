"""PM module emission (spec §13.11): the combined module (gain, UGF, PM; S2) and the PM-only
module, their statements and proofs (template: checkPMUgfCert2_sound / checkPMCert2_sound
… rfl), the readers of pmSpec, and the axiom audit's pmugf2/pm2 kinds. The cover is the reference
search and PM producer on miller2_unity with miller2_unity_pm_cox.toml over 25–26 °C."""
import dataclasses
import importlib.util
import pathlib
from fractions import Fraction

import pytest

from net import lean_emit, prove, vectors, freq
from net.pyref_gen import pm_vectors

ROOT = pathlib.Path(__file__).resolve().parents[3]


def _axioms():
    spec = importlib.util.spec_from_file_location(
        "check_cert_axioms", ROOT / "scripts" / "check_cert_axioms.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(scope="module")
def pmcover(tmp_path_factory):
    _, deck, rgname, t_slice = pm_vectors.PM_CIRCUIT
    net, rg, tree, slices, claim = pm_vectors.load_pm_certified(
        deck, rgname, t_slice, str(tmp_path_factory.mktemp("pm")))
    return net, rg, claim, freq.to_lean_pm_text(tree, slices, net, rg)


@pytest.mark.deprecated_pyref
def test_combined_module_text_and_audit(pmcover):
    net, rg, claim, text = pmcover
    assert vectors.py_pm_verdict(net, rg, text, claim) == (True, "")
    body = prove.lean_pm_body("Miller2UnityPmCox", net, rg, claim, text, None)
    for m in prove.PM_IMPORTS:
        assert f"import {m}\n" in body
    assert "def pmSpec : NetCheck.PMSpec := ⟨(2887 / 5000 : Rat), some ugfSpec.f⟩" in body
    assert ("theorem pchecked : NetCheck.checkPMCert2 netlist ranges spec gainSpec pmSpec pcert "
            "= true := by\n  native_decide") in body
    assert ("      Net.MeetsUGF2 netlist p v \"M1\" (ugfSpec.f : ℝ) ∧\n"
            "      Net.MeetsPM2 netlist p v \"M1\" pmSpec.t :=\n"
            "  NetSound.checkPMUgfCert2_sound netlist ranges spec gainSpec pmSpec ugfSpec.f rfl "
            "\"M1\" rfl pcert pchecked") in body
    flat = " ".join(body.split())
    assert "arctan(2887/5000); that this is 30.0021° ≥ 30°" in flat and "phase margin ≥ 30° at every crossing" in flat
    assert "is arithmetic outside the theorem" in flat and "vacuous wherever" in flat
    assert "not proven in Lean, not used by the proof" in flat
    assert "nothing about closed-loop stability" in flat and "no gain margin" in flat
    assert " stable" not in flat
    assert lean_emit.read_pm(body) == (Fraction(2887, 5000), Fraction(13 * 10**6))
    assert lean_emit.pm_mismatch(net, rg, body) == ""
    assert lean_emit.ugf_mismatch(net, rg, body) == ""
    rg45 = dataclasses.replace(rg, pm=dataclasses.replace(rg.pm, t=(10001, 10000)))
    assert "pmSpec.t" in lean_emit.pm_mismatch(net, rg45, body)
    ca = _axioms()
    assert ca.kind_of(body) == "pmugf2" and ca.KINDS["pmugf2"] == ("pm", "pchecked")
    assert ca.shape_problems("Miller2UnityPmCox", body, "pmugf2") == []
    assert ca.binder_problems("Miller2UnityPmCox", body) == []
    # the two conjuncts must name the same break device; the PM conjunct cannot be dropped
    other = body.replace('Net.MeetsPM2 netlist p v "M1"', 'Net.MeetsPM2 netlist p v "M2"', 1)
    assert any("not the pmugf2 form" in x for x in ca.shape_problems("X", other, "pmugf2"))
    weak = body.replace(" ∧\n      Net.MeetsPM2 netlist p v \"M1\" pmSpec.t", "", 1)
    assert any("not the pmugf2 form" in x for x in ca.shape_problems("X", weak, "pmugf2"))


@pytest.mark.deprecated_pyref
def test_pm_only_module(pmcover):
    net, rg, claim, text = pmcover
    rg1 = dataclasses.replace(rg, ugf=None)
    assert vectors.py_pm_verdict(net, rg1, text, claim) == (True, "")
    body = prove.lean_pm_body("Miller2UnityPm", net, rg1, claim, text, None)
    assert "def ugfSpec" not in body and "MeetsUGF2" not in body
    assert "def pmSpec : NetCheck.PMSpec := ⟨(2887 / 5000 : Rat), none⟩" in body
    assert ("  NetSound.checkPMCert2_sound netlist ranges spec gainSpec pmSpec \"M1\" rfl pcert "
            "pchecked") in body
    assert lean_emit.pm_mismatch(net, rg1, body) == ""
    assert "pmSpec.f" in lean_emit.pm_mismatch(net, rg, body)
    ca = _axioms()
    assert ca.kind_of(body) == "pm2" and ca.shape_problems("Miller2UnityPm", body, "pm2") == []
    # reverse mixed case: a pm2 body with a ugfSpec definition added is pmugf2 and fails there
    mixed = body.replace("def pmSpec :", "def ugfSpec : NetCheck.UgfSpec := ⟨(13000000 / 1 : Rat)⟩\n\n"
                         "def pmSpec :", 1)
    assert ca.kind_of(mixed) == "pmugf2"
    assert any("not the pmugf2 form" in x for x in ca.shape_problems("X", mixed, "pmugf2"))


def test_options_record_pm():
    o = prove.tokens_of("options: shard=1 kernel=false kernel_sample=0 with_dc=true rule=tight "
                        "aux=true quad=true gain=true ugf=true pm=true")
    assert o.pm and o.ugf and prove.options_string(o).endswith(" gain=true ugf=true pm=true")
    assert not prove.tokens_of("options: shard=1 kernel=false kernel_sample=0 with_dc=true "
                               "rule=tight aux=true quad=true").pm


def test_pm_sampling_cross_check(pmcover):
    """ugfcheck.sample_pm_against_lean: no violation at the module's own t (30°); a module
    claiming 70° (above the sampled ~54°) gives a violation; a pmSpec that differs from the
    ranges file is reported."""
    from net import numeric, ugfcheck
    net, rg, claim, text = pmcover
    s = numeric.sample(net, rg, 40, 1)
    body = prove.lean_pm_body("M", net, rg, claim, text, None)
    logs = []
    assert ugfcheck.sample_pm_against_lean(net, rg, s, body, log=logs.append) == []
    assert "sampled phase margin at the first crossing" in logs[0]
    rg70 = dataclasses.replace(rg, pm=dataclasses.replace(rg.pm, t=(27475, 10000)))
    body70 = prove.lean_pm_body("M", net, rg70, claim, text, None)
    bad = ugfcheck.sample_pm_against_lean(net, rg70, s, body70, log=lambda m: None)
    assert len(bad) == 1 and "arctan t = 70.0" in bad[0]
    assert "pmSpec.t" in ugfcheck.sample_pm_against_lean(net, rg70, s, body, log=lambda m: None)[0]
    # a module without a PM is not checked
    assert ugfcheck.sample_pm_against_lean(net, rg, s, "def x := 1", log=lambda m: None) == []
