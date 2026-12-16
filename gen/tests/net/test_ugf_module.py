"""UGF module emission (spec §13): ovN/ovP in the emitted netlist and its round trip, the
generated module `AnalogLeanCerts/Ota5UnityUgf.lean` (prove --check current, theorem with no
binders, discharged by checkUCert_sound … rfl, the capacitance-model docstring), the axiom
audit's UGF kind and binder check, and the float/ngspice cross-check helpers."""
import dataclasses
import importlib.util
import pathlib
import re

import pytest

from net import lean_emit, netlist, prove, ranges, vectors

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"
MOD = ROOT / "AnalogLeanCerts" / "Ota5UnityUgf.lean"


def _axioms():
    spec = importlib.util.spec_from_file_location(
        "check_cert_axioms", ROOT / "scripts" / "check_cert_axioms.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _load():
    rg = ranges.load(SPECS / "ota5_unity_ugf.toml")
    return netlist.load(SPECS / "ota5_unity_cl.sp", models=rg.models), rg


def test_overlaps_emitted_only_when_nonzero_and_read_back():
    net, rg = _load()
    text = vectors.lean_inputs(net, rg)
    assert "  ovN := ⟨(1 / 4000000000000000 : Rat), (1 / 4000000000000000 : Rat)⟩\n" in text
    zero = dataclasses.replace(rg, process={p: dict(v, cgso=(0, 1), cgdo=(0, 1))
                                            for p, v in rg.process.items()})
    assert "ovN" not in vectors.lean_inputs(net, zero)
    only_p = dataclasses.replace(rg, process=dict(zero.process, p=rg.process["p"]))
    t2 = vectors.lean_inputs(net, only_p)
    assert "ovN" not in t2 and "  ovP := " in t2
    body = MOD.read_text(encoding="utf-8")
    canon = lean_emit.read_lean(body)
    assert ".overlap n 0.00000000000000025 0.00000000000000025" in canon
    # a different overlap in the ranges is a round-trip difference
    other = dataclasses.replace(rg, process=dict(rg.process, n=dict(rg.process["n"],
                                                                    cgso=(1, 2 * 10**15))))
    assert lean_emit.from_objects(net, rg, _claim_of(body, net, rg)) == canon
    assert lean_emit.from_objects(net, other, _claim_of(body, net, rg)) != canon


def _claim_of(body, net, rg):
    c = lean_emit.read_claim_raw(body)
    return lean_emit._Claim(c)


def test_module_is_current_and_theorem_has_no_binders():
    assert prove.check_file(str(MOD)) == 0
    text = MOD.read_text(encoding="utf-8")
    assert re.search(r"^theorem ugf :\n", text, re.M)
    assert "NetSound.checkUCert_sound netlist ranges spec gainSpec ugfSpec \"M2\" rfl ucert " \
           "uchecked" in text
    assert "no intrinsic\ngate (Meyer), junction or bias-dependent capacitances" in text or \
        "no intrinsic gate (Meyer), junction or bias-dependent capacitances" in \
        " ".join(text.split())
    assert "18 MHz (18000000 Hz)" in text
    assert _axioms().binder_problems("Ota5UnityUgf", text) == []
    assert _axioms().theorem_of("Ota5UnityUgf") == ("ugf", "uchecked")
    net, rg = _load()
    assert lean_emit.ugf_mismatch(net, rg, text) == ""
    raised = dataclasses.replace(rg, ugf=dataclasses.replace(rg.ugf, f=(19 * 10**6, 1)))
    assert "differs" in lean_emit.ugf_mismatch(net, raised, text)


def test_binder_check():
    ca = _axioms()
    ok = "theorem ugf :\n    True := trivial\ntheorem uchecked : x = true := by\n  native_decide\n"
    assert ca.binder_problems("M", ok) == []
    for bad in ("theorem ugf (h : 1 = 1) :\n    True := trivial\n",
                "theorem ugf {n : Nat} : True := trivial\n",
                "theorem ugf\n    (hU : True) : True := trivial\n",
                "theorem ugf [inst : Inhabited Nat] : True := trivial\n"):
        assert ca.binder_problems("M", bad), bad


def test_ugf_axioms_kind():
    ca = _axioms()
    std = "propext, Classical.choice, Quot.sound"
    good = f"'U.ugf' depends on axioms: [{std}, U.uchecked._native.native_decide.ax_1_1]\n"
    assert ca.check(good, ["U"], {"U": ca.KINDS["ugf"]}) == []
    wrong = f"'U.ugf' depends on axioms: [{std}, U.gchecked._native.native_decide.ax_1_1]\n"
    assert ca.check(wrong, ["U"], {"U": ca.KINDS["ugf"]})


def test_regenerate_refuses_kind_mismatch(tmp_path):
    text = MOD.read_text(encoding="utf-8")
    f = tmp_path / "Ota5UnityUgf.lean"
    f.write_text(text.replace(" gain=true ugf=true", " gain=true"), encoding="utf-8")
    assert prove.check_file(str(f)) == 1


def test_cox_emitted_only_when_nonzero_and_read_back():
    net, rg = _load()
    assert "coxN" not in vectors.lean_inputs(net, rg)            # S1 modules unchanged
    rgx = dataclasses.replace(rg, process=dict(rg.process, n=dict(rg.process["n"],
                                                                  cox=(21, 2500 * 10**12))))
    text = vectors.lean_inputs(net, rgx)
    assert "  coxN := (21 / 2500000000000000 : Rat)\n" in text and "coxP" not in text
    body = MOD.read_text(encoding="utf-8")
    claim = _claim_of(body, net, rg)
    lean = body.replace(vectors.lean_inputs(net, rg), text)
    canon = lean_emit.read_lean(lean)
    assert ".cox n 0.0000000000000084" in canon
    assert lean_emit.from_objects(net, rgx, claim) == canon
    assert lean_emit.from_objects(net, rg, claim) != canon


def test_s2_module_emission_and_audit_template():
    """cox > 0 (stage S2, §13.10): the module imports Sound.FreqS2, checks with checkUCert2,
    concludes MeetsUGF2 through checkUCert2_sound … rfl, says 'for every admissible
    gate-capacitance matrix of the Meyer model'; the audit classifies it as ugf2 and its
    template rejects the S1 conclusion."""
    net, rg = _load()
    rgx = dataclasses.replace(rg, process={p: dict(v, cox=(21, 2500 * 10**12))
                                           for p, v in rg.process.items()})
    body = MOD.read_text(encoding="utf-8")
    claim = lean_emit.read_claim_raw(body)
    lit = re.search(r'^def ucert : String := ("(?:[^"\\]|\\.)*")', body, re.S | re.M)
    text = " ".join(lean_emit._unq(lit.group(1)[1:-1]).split())
    s2 = prove.lean_ugf_body("Ota5UnityUgfCox", net, rgx, claim, text, None)
    assert "import AnalogLean.Net.Sound.FreqS2\n" in s2
    assert "theorem uchecked : NetCheck.checkUCert2 netlist ranges spec gainSpec ugfSpec ucert" in s2
    assert "Net.MeetsUGF2 netlist p v \"M2\" (ugfSpec.f : ℝ) :=\n  NetSound.checkUCert2_sound " \
           "netlist ranges spec gainSpec ugfSpec \"M2\" rfl ucert uchecked" in s2
    flat = " ".join(s2.split())
    assert "for every admissible gate-capacitance matrix of the Meyer model" in flat
    assert "coxN := (21 / 2500000000000000 : Rat)" in s2
    assert lean_emit.read_ugf_dev(s2) == "M2" and lean_emit.ugf_mismatch(net, rgx, s2) == ""
    ca = _axioms()
    assert ca.kind_of(s2) == "ugf2" and ca.KINDS["ugf2"] == ("ugf", "uchecked")
    assert ca.shape_problems("Ota5UnityUgfCox", s2, "ugf2") == []
    weak = s2.replace("Net.MeetsUGF2 netlist p v", "Net.MeetsUGF netlist p v", 1)
    assert any("not the ugf2 form" in x for x in ca.shape_problems("X", weak, "ugf2"))
    # S1 stays S1
    s1 = prove.lean_ugf_body("Ota5UnityUgf", net, rg, claim, text, None)
    assert "FreqS2" not in s1 and "checkUCert2" not in s1 and ca.kind_of(s1) == "ugf"
    # the other mixed direction: S1 checker (checkUCert) with the S2 conclusion is rejected
    mixed = s1.replace("Net.MeetsUGF netlist p v", "Net.MeetsUGF2 netlist p v", 1)
    assert ca.kind_of(mixed) == "ugf"
    assert any("not the ugf form" in x for x in ca.shape_problems("X", mixed, "ugf"))


def test_audit_fails_s1_module_with_cox():
    """An S1 UGF module (checkUCert, MeetsUGF) must not carry coxN/coxP in its netlist: S1
    ignores the Meyer capacitance, so such a module would not state what its netlist says."""
    ca = _axioms()
    text = MOD.read_text(encoding="utf-8")
    assert ca.kind_of(text) == "ugf" and ca.shape_problems("Ota5UnityUgf", text, "ugf") == []
    net, rg = _load()
    rgx = dataclasses.replace(rg, process=dict(rg.process, p=dict(rg.process["p"],
                                                                  cox=(21, 2500 * 10**12))))
    bad = text.replace(vectors.lean_inputs(net, rg), vectors.lean_inputs(net, rgx))
    assert "coxP :=" in bad
    assert any("sets coxN/coxP" in x for x in ca.shape_problems("Ota5UnityUgf", bad, "ugf"))
