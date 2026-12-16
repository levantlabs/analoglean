import re
import shutil
import subprocess

import pytest

from conftest import ROOT

CHECK_ENV_IMPORTS = ROOT / "scripts" / "check_env_imports.sh"


def test_env_imports_pass_on_repository():
    r = subprocess.run([str(CHECK_ENV_IMPORTS)], capture_output=True, text=True, timeout=60)
    assert r.returncode == 0, r.stdout + r.stderr


def test_env_imports_missing_directory_exits_2(tmp_path):
    (tmp_path / "scripts").mkdir()
    script = tmp_path / "scripts" / "check_env_imports.sh"
    shutil.copy(CHECK_ENV_IMPORTS, script)
    r = subprocess.run([str(script)], capture_output=True, text=True, timeout=60)
    assert r.returncode == 2, r.stdout + r.stderr
    assert "AnalogLean/Env" in r.stdout + r.stderr


def test_env_imports_flags_model_import(tmp_path):
    (tmp_path / "scripts").mkdir()
    script = tmp_path / "scripts" / "check_env_imports.sh"
    shutil.copy(CHECK_ENV_IMPORTS, script)
    env = tmp_path / "AnalogLean" / "Env"
    env.mkdir(parents=True)
    (env / "Bad.lean").write_text("import Mathlib\nimport AnalogLean.Models.Level1T\n")
    r = subprocess.run([str(script)], capture_output=True, text=True, timeout=60)
    assert r.returncode == 1
    assert "AnalogLean.Models.Level1T" in r.stdout


CHECK_AXIOMS = ROOT / "scripts" / "check_axioms.py"
GOOD = ("'A.spec' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        "'B' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        "'C' does not depend on any axioms\n")


def check_axioms(text, expect):
    import sys
    return subprocess.run([sys.executable, str(CHECK_AXIOMS), "--expect", str(expect)],
                          input=text, capture_output=True, text=True, timeout=60)


def test_axioms_allowed_pass():
    r = check_axioms(GOOD, 3)
    assert r.returncode == 0, r.stdout


def test_axioms_sorry_fails():
    r = check_axioms(GOOD + "'D' depends on axioms: [propext,\n sorryAx]\n", 4)
    assert r.returncode == 1 and "D depends on sorryAx" in r.stdout


def test_axioms_other_axiom_fails():
    r = check_axioms(GOOD.replace("Quot.sound]", "Quot.sound, myAxiom]", 1), 3)
    assert r.returncode == 1 and "A.spec depends on myAxiom" in r.stdout


def test_axioms_missing_results_fail():
    assert check_axioms("", 3).returncode == 1
    assert check_axioms(GOOD, 9).returncode == 1


def test_axioms_error_output_fails():
    r = check_axioms(GOOD + "Axioms.lean:3:0: error: unknown constant 'E'\n", 3)
    assert r.returncode == 1


def check_axioms_names(text, names):
    import sys
    return subprocess.run([sys.executable, str(CHECK_AXIOMS), "--names", ",".join(names)],
                          input=text, capture_output=True, text=True, timeout=60)


def test_axioms_expected_names_pass():
    r = check_axioms_names(GOOD, ["A.spec", "B", "C"])
    assert r.returncode == 0, r.stdout


def test_axioms_wrong_name_fails_even_with_right_count():
    r = check_axioms_names(GOOD, ["A.spec", "B", "D"])
    assert r.returncode == 1
    assert "missing: D" in r.stdout and "unexpected: C" in r.stdout, r.stdout


def test_acceptance_names_match_axioms_file():
    # acceptance.sh reads the audited names from the #print axioms lines of Axioms.lean (the one
    # list); its sed expression yields exactly those lines' names, and the list only grows
    import re
    import subprocess
    lean = (ROOT / "AnalogLeanTests" / "Axioms.lean").read_text()
    printed = re.findall(r"^#print axioms (\S+)$", lean, flags=re.M)
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    m = re.search(r"^AXIOM_NAMES=\$\((sed [^\n]*AnalogLeanTests/Axioms\.lean)\)$", script, flags=re.M)
    assert m, "acceptance.sh does not read AXIOM_NAMES from AnalogLeanTests/Axioms.lean"
    out = subprocess.run(["bash", "-c", m.group(1)], cwd=ROOT, capture_output=True, text=True,
                         check=True).stdout
    assert out.split() == printed
    assert len(printed) == len(set(printed))
    assert '--expect "$AXIOM_COUNT" --names "$AXIOM_NAMES"' in script
    # a floor, not the count: an added result needs no edit here, a deleted audit line fails
    assert len(printed) >= 74


def _cert_axioms():
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "check_cert_axioms", ROOT / "scripts" / "check_cert_axioms.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


STD = "propext, Classical.choice, Quot.sound"


def test_cert_axioms_pass_with_own_native_axiom():
    ca = _cert_axioms()
    text = (f"'A.dc' depends on axioms: [{STD}, A.checked._native.native_decide.ax_1_1]\n"
            f"'B.dc' depends on axioms: [propext,\n Classical.choice,\n Quot.sound,\n"
            f" B.checked._native.native_decide.ax_1_1]\n")
    assert ca.check(text, ["A", "B"]) == []


def test_cert_axioms_failures():
    ca = _cert_axioms()
    own = "A.checked._native.native_decide.ax_1_1"
    cases = {
        # no native axiom at all
        f"'A.dc' depends on axioms: [{STD}]": "found 0",
        # two native axioms
        f"'A.dc' depends on axioms: [{STD}, {own}, A.checked._native.native_decide.ax_1_2]":
            "found 2",
        # another module's native axiom
        f"'A.dc' depends on axioms: [{STD}, B.checked._native.native_decide.ax_1_1]":
            "unexpected axioms B.checked",
        # an extra axiom
        f"'A.dc' depends on axioms: [{STD}, {own}, sorryAx]": "unexpected axioms sorryAx",
        # native axiom of another theorem of the same module
        f"'A.dc' depends on axioms: [{STD}, A.other._native.native_decide.ax_1_1]": "found 0",
        # a missing standard axiom is reported too
        f"'A.dc' depends on axioms: [propext, Quot.sound, {own}]": "missing standard",
        # no dc in the module
        "error: unknown constant 'A.dc'": "no #print axioms result",
    }
    for text, why in cases.items():
        problems = ca.check(text, ["A"])
        assert any(why in p for p in problems), (text, problems)


def test_cert_axioms_modules_match_root_file():
    ca = _cert_axioms()
    assert ca.modules_on_disk() == ca.modules_imported() != []


def test_cert_axioms_duplicate_result_fails():
    # a second result line for the same name must not override the first
    ca = _cert_axioms()
    own = "A.checked._native.native_decide.ax_1_1"
    text = (f"'A.dc' depends on axioms: [{STD}, {own}, sorryAx]\n"
            f"'A.dc' depends on axioms: [{STD}, {own}]\n")
    assert any("more than one" in p for p in ca.check(text, ["A"]))


def test_cert_axioms_gain_module():
    ca = _cert_axioms()
    kinds = {"G": ("gain", "gchecked"), "A": ("dc", "checked")}
    good = (f"'G.gain' depends on axioms: [{STD}, G.gchecked._native.native_decide.ax_1_1]\n"
            f"'A.dc' depends on axioms: [{STD}, A.checked._native.native_decide.ax_1_1]\n")
    assert ca.check(good, ["G", "A"], kinds) == []
    cases = {
        # the DC lemma's axiom does not stand in for gchecked
        f"'G.gain' depends on axioms: [{STD}, G.checked._native.native_decide.ax_1_1]":
            "found 0",
        f"'G.gain' depends on axioms: [{STD}, G.gchecked._native.native_decide.ax_1_1, "
        f"G.gchecked._native.native_decide.ax_1_2]": "found 2",
        f"'G.gain' depends on axioms: [{STD}, G.gchecked._native.native_decide.ax_1_1, "
        f"sorryAx]": "unexpected axioms sorryAx",
        # a gain module audited by `dc` is missing
        f"'G.dc' depends on axioms: [{STD}, G.checked._native.native_decide.ax_1_1]":
            "no #print axioms result",
    }
    for text, msg in cases.items():
        probs = ca.check(text, ["G"], {"G": ("gain", "gchecked")})
        assert any(msg in p for p in probs), (text, probs)


def test_cert_axioms_forced_module():
    ca = _cert_axioms()
    kinds = {"F": ca.KINDS["forced"]}
    good = f"'F.gain' depends on axioms: [{STD}, F.fchecked._native.native_decide.ax_1_1]\n"
    assert ca.check(good, ["F"], kinds) == []
    cases = {
        # neither the gain lemma's nor the DC lemma's axiom stands in for fchecked
        f"'F.gain' depends on axioms: [{STD}, F.gchecked._native.native_decide.ax_1_1]":
            "found 0",
        f"'F.gain' depends on axioms: [{STD}, F.checked._native.native_decide.ax_1_1]":
            "found 0",
        f"'F.gain' depends on axioms: [{STD}, F.fchecked._native.native_decide.ax_1_1, "
        f"F.fchecked._native.native_decide.ax_1_2]": "found 2",
        f"'F.dc' depends on axioms: [{STD}, F.checked._native.native_decide.ax_1_1]":
            "no #print axioms result",
    }
    for text, msg in cases.items():
        probs = ca.check(text, ["F"], kinds)
        assert any(msg in p for p in probs), (text, probs)


def test_cert_axioms_stdin_kinds(monkeypatch, capsys):
    ca = _cert_axioms()
    import io
    out = (f"'F.gain' depends on axioms: [{STD}, F.fchecked._native.native_decide.ax_1_1]\n"
           f"'G.gain' depends on axioms: [{STD}, G.gchecked._native.native_decide.ax_1_1]\n"
           f"'A.dc' depends on axioms: [{STD}, A.checked._native.native_decide.ax_1_1]\n")
    monkeypatch.setattr("sys.stdin", io.StringIO(out))
    assert ca.main(["--stdin", "F:forced,G:gain,A"]) == 0
    monkeypatch.setattr("sys.stdin", io.StringIO(out))
    assert ca.main(["--stdin", "F:gain,G:gain,A"]) == 1


def test_cert_axioms_theorem_of_reads_the_module(tmp_path, monkeypatch):
    ca = _cert_axioms()
    for m in ca.modules_on_disk():
        text = ca.module_text(m)
        dc = re.search(r"^import AnalogLeanCerts\.(\w+)$", text, re.M)
        want = (ca.KINDS[ca.kind_of(text)] if re.fullmatch(r"(?:dc|gain)_fitpvts_\d+",
                                                            ca.kind_of(text)) else
                ca.dead_kind(dc.group(1), ca.kind_of(text)) if "\ntheorem two_states :" in text else
                ca.KINDS["dead"] if "\ntheorem dchecked :" in text else
                ca.KINDS["confine"] if "\ntheorem cchecked :" in text else
                ca.KINDS[ca.kind_of(text)] if "\ntheorem covered :" in text else
                ca.KINDS[ca.kind_of(text)] if "\ntheorem joined_0 :" in text else
                ca.KINDS["states"] if "\ntheorem schecked :" in text else
                ca.KINDS[ca.kind_of(text)] if "\ntheorem stchecked :" in text else
                ca.KINDS[ca.kind_of(text)] if "\ntheorem bchecked :" in text else
                ca.KINDS["pmx2"] if "\ntheorem xchecked :" in text else
                ca.KINDS["pmugf2"] if "\ntheorem pchecked :" in text else
                ca.KINDS["ugf"] if "\ntheorem uchecked :" in text else
                ca.KINDS["forced"] if "\ntheorem fchecked :" in text else
                ca.KINDS["gain"] if "\ntheorem gain :" in text else ca.KINDS["dc"])
        assert ca.theorem_of(m) == want
    (tmp_path / "AnalogLeanCerts").mkdir()
    (tmp_path / "AnalogLeanCerts" / "F.lean").write_text(
        "theorem fchecked : True := trivial\ntheorem gain : True := trivial\n")
    monkeypatch.setattr(ca, "ROOT", tmp_path)
    assert ca.theorem_of("F") == ("gain", "fchecked")


# ---- states modules (spec §14): `states` and `count`, both on `schecked`'s axiom

STATES_MODULE = """namespace S
def scert : String := "NS1 2 8 2 3 P"
theorem schecked : NetCheck.checkSCert netlist ranges box windows scert = true := by
  native_decide
theorem states :
    Net.AllStates netlist ranges (NetSound.States.boxF 2 box) (NetSound.States.winF 2 windows) :=
  NetSound.States.checkSCert_sound netlist ranges box windows scert schecked
theorem count :
    ∀ p : Net.Params 1, p.In ranges → True := by
  intro p hp
  trivial
end S
"""


def _states_out(states_ax, count_ax):
    return (f"'S.states' depends on axioms: [{STD}, {states_ax}]\n"
            f"'S.count' depends on axioms: [{STD}, {count_ax}]\n")


def test_cert_axioms_states_kind_passes():
    ca = _cert_axioms()
    own = "S.schecked._native.native_decide.ax_1_1"
    assert ca.KINDS["states"] == (("states", "count"), "schecked")
    assert ca.check(_states_out(own, own), ["S"], {"S": ca.KINDS["states"]}) == []


def test_cert_axioms_states_kind_failures():
    ca = _cert_axioms()
    own = "S.schecked._native.native_decide.ax_1_1"
    k = {"S": ca.KINDS["states"]}
    # count missing
    probs = ca.check(f"'S.states' depends on axioms: [{STD}, {own}]\n", ["S"], k)
    assert any("S.count: no #print axioms result" in p for p in probs), probs
    # states missing
    probs = ca.check(f"'S.count' depends on axioms: [{STD}, {own}]\n", ["S"], k)
    assert any("S.states: no #print axioms result" in p for p in probs), probs
    # count on another check's native axiom
    probs = ca.check(_states_out(own, "S.uchecked._native.native_decide.ax_1_1"), ["S"], k)
    assert any("S.count" in p and "found 0" in p for p in probs), probs
    # states with an extra axiom (e.g. sorryAx), count fine
    probs = ca.check(_states_out(f"{own}, sorryAx", own), ["S"], k)
    assert any("S.states: unexpected axioms sorryAx" in p for p in probs), probs
    # another module's states axiom
    probs = ca.check(_states_out("T.schecked._native.native_decide.ax_1_1", own), ["S"], k)
    assert any("S.states" in p and "found 0" in p for p in probs), probs
    # a missing standard axiom on count
    probs = ca.check(f"'S.states' depends on axioms: [{STD}, {own}]\n"
                     f"'S.count' depends on axioms: [propext, Quot.sound, {own}]\n", ["S"], k)
    assert any("S.count: missing standard axioms Classical.choice" in p for p in probs), probs
    # audited as a dc module: S.dc absent, S.states/S.count unexpected
    probs = ca.check(_states_out(own, own), ["S"], {"S": ca.KINDS["dc"]})
    assert any("S.dc: no #print axioms result" in p for p in probs), probs
    assert any("unexpected result S.states" in p for p in probs), probs


def test_cert_axioms_states_stdin(monkeypatch):
    ca = _cert_axioms()
    import io
    own = "S.schecked._native.native_decide.ax_1_1"
    monkeypatch.setattr("sys.stdin", io.StringIO(_states_out(own, own)))
    assert ca.main(["--stdin", "S:states"]) == 0
    monkeypatch.setattr("sys.stdin", io.StringIO(_states_out(own, own)))
    assert ca.main(["--stdin", "S"]) == 1


def test_cert_axioms_states_module_detected_and_binders(tmp_path, monkeypatch):
    ca = _cert_axioms()
    (tmp_path / "AnalogLeanCerts").mkdir()
    (tmp_path / "AnalogLeanCerts" / "S.lean").write_text(STATES_MODULE)
    monkeypatch.setattr(ca, "ROOT", tmp_path)
    assert ca.theorem_of("S") == (("states", "count"), "schecked")
    assert ca.binder_problems("S", STATES_MODULE) == []
    for bad in (STATES_MODULE.replace("theorem count :", "theorem count (h : 1 = 1) :"),
                STATES_MODULE.replace("theorem states :", "theorem states {n : Nat} :"),
                STATES_MODULE.replace("theorem schecked :", "theorem schecked\n    (h : True) :")):
        assert ca.binder_problems("S", bad), bad


# ---- statement shape: hypotheses smuggled into the type, weakened conclusions, extra decls

def _module_text(name):
    return (ROOT / "AnalogLeanCerts" / f"{name}.lean").read_text(encoding="utf-8")


def test_cert_shape_every_module_on_disk_passes():
    ca = _cert_axioms()
    for m in ca.modules_on_disk():
        text = ca.module_text(m)        # a sharded module: Base, parts and final file
        assert ca.shape_problems(m, text, ca.kind_of(text)) == [], m
        assert ca.sharded_file_problems(m) == [], m


def _shape_fails(ca, module, text, needle):
    probs = ca.shape_problems(module, text, ca.kind_of(text))
    assert any(needle in p for p in probs), probs


def test_cert_shape_model_lists_only_in_device_model_modules():
    """A level1t module (its record reads no model parameter) must not set modelN/modelP."""
    ca = _cert_axioms()
    dc = _module_text("Ota5Unity")
    field = "  modelN := [(.const (1 / 200 : Rat))]\n"
    bad = dc.replace("  nodeNames :=", field + "  nodeNames :=", 1)
    _shape_fails(ca, "Ota5Unity", bad, "sets modelN/modelP")
    # the device-model module Ota5UnityLin carries both lists and passes (the on-disk test)


def test_cert_shape_rejects_ranged_netlist_fields():
    """Outside the X kinds (dcx, dcxw) a module setting vtOff or resx fails, including a
    device-model module."""
    ca = _cert_axioms()
    for name in ("Ota5Unity", "Ota5UnityLin"):
        text = _module_text(name)
        for field in ("  vtOff := [(.const (0 / 1 : Rat))]\n",
                      '  resx := [{ name := "R9", a := .gnd, b := .gnd, g := (.ext 0) }]\n'):
            bad = text.replace("  nodeNames :=", field + "  nodeNames :=", 1)
            _shape_fails(ca, name, bad, "whose netlist sets")


def test_cert_shape_pins_the_mos_tag():
    """Every MOS card of a reference module carries `.level1t` (the reference
    record accepts any tag); a device-model module carries `(.named "…")` (its record checks the
    name)."""
    ca = _cert_axioms()
    dc = _module_text("Ota5Unity")
    _shape_fails(ca, "Ota5Unity", dc.replace('.level1t .n', '(.named "level1lin") .n', 1),
                 "model tag is not .level1t")
    lin = _module_text("Ota5UnityLin")
    if '(.named "level1lin")' in lin:
        _shape_fails(ca, "Ota5UnityLin", lin.replace('(.named "level1lin") .n', '.level1t .n', 1),
                     'model tag is not (.named "level1lin")')
        # the exact model name, not any name (states v2 reads no tag)
        _shape_fails(ca, "Ota5UnityLin",
                     lin.replace('(.named "level1lin") .n', '(.named "level1bd") .n', 1),
                     'model tag is not (.named "level1lin")')
    # a qualified or bare constructor escapes the leading-dot card pin, so it is refused
    for ctor in ("NetCheck.Elem.mos", "Elem.mos", "@NetCheck.Elem.mos"):
        _shape_fails(ca, "Ota5Unity", dc.replace('.mos "', ctor + ' "', 1),
                     "not a leading-dot `.mos` card")


def test_cert_shape_pins_source_indices():
    """A transfer gain's source and a forced module's `free`/`ref` must each be
    the `.ext k` of a rail or current source of the netlist (a ranged λ0 index is refused), and
    the fields must be in the generated form."""
    ca = _cert_axioms()
    lam = _module_text("Ota5OpenLam")             # λ0_n is external parameter 4
    _shape_fails(ca, "Ota5OpenLam", lam.replace(".transfer 1 2", ".transfer 4 2", 1),
                 "gainSpec.kind (transfer source) is external parameter 4")
    _shape_fails(ca, "Ota5OpenLam", lam.replace("  free := 1", "  free := 4", 1),
                 "solveSpec.free is external parameter 4")
    _shape_fails(ca, "Ota5OpenLam", lam.replace("  ref := 2", "  ref := 5", 1),
                 "solveSpec.ref is external parameter 5")
    _shape_fails(ca, "Ota5OpenLam", lam.replace(".transfer 1 2", "(.transfer 1 2)", 1),
                 "gainSpec.kind is not")


def test_cert_shape_netlist_literal_is_fail_closed():
    """The netlist must be the generated `where` literal with known fields: a structure update,
    an anonymous constructor, `.mk`, an unknown or repeated field, or a field line in another
    form fails (each could set vtOff/resx/modelN without the field regexes seeing it)."""
    ca = _cert_axioms()
    dc = _module_text("Ota5Unity")
    hdr = re.search(r"^def netlist : NetCheck\.Netlist \d+ \d+ \d+ where$", dc, re.M).group(0)
    sizes = hdr[len("def netlist : "):-len(" where")]
    cases = [
        (dc.replace(hdr, f"def netlist : {sizes} := {{ base with", 1), "not a generated"),
        (dc.replace(hdr, f"def netlist : {sizes} := NetCheck.Netlist.mk", 1), "not a generated"),
        (dc.replace(hdr, f"def netlist : {sizes} := ⟨", 1), "not a generated"),
        (dc.replace("  nodeNames :=", "  vtOff := ([] : List (NetCheck.PExpr 3)) with\n"
                    "  nodeNames :=", 1), "`with`"),
        (dc.replace("  nodeNames :=", "  foo := 0\n  nodeNames :=", 1), "unknown field `foo`"),
        (dc.replace("  nodeNames :=", "  T0 := 300\n  nodeNames :=", 1), "`T0` twice"),
        (dc.replace("  nodeNames :=", " nodeNames :=", 1), "not `  <field> := …`"),
        (dc.replace("  nodeNames :=", "  diodes := []\n  nodeNames :=", 1), "sets diodes"),
    ]
    for bad, needle in cases:
        _shape_fails(ca, "Ota5Unity", bad, needle)


def test_cert_shape_smuggled_hypotheses_fail():
    ca = _cert_axioms()
    dc = _module_text("Ota5Unity")
    # a hypothesis in front of the whole statement
    _shape_fails(ca, "Ota5Unity", dc.replace("theorem dc :\n    (∃", "theorem dc :\n    False → (∃", 1),
                 "Ota5Unity.dc: the statement is not the dc form")
    # a hypothesis inside the type, under the parameter quantifier
    _shape_fails(ca, "Ota5Unity", dc.replace("p.In ranges → ∃ v", "p.In ranges → 1 = 2 → ∃ v", 1),
                 "Ota5Unity.dc: the statement is not the dc form")
    # a dropped isolation clause (weakened conclusion)
    i = dc.index("Net.MeetsSpec netlist spec p v ∧")
    weak = dc[:i] + "Net.MeetsSpec netlist spec p v :=" + dc[dc.index(":=", i) + 2:]
    _shape_fails(ca, "Ota5Unity", weak, "Ota5Unity.dc: the statement is not the dc form")
    # the checked lemma under a hypothesis
    _shape_fails(ca, "Ota5Unity",
                 dc.replace("theorem checked : NetCheck", "theorem checked : True → NetCheck", 1),
                 "Ota5Unity.checked: the statement is not the dc form")
    st = _module_text("LatchStates")
    _shape_fails(ca, "LatchStates",
                 st.replace("theorem states :\n    Net.AllStates", "theorem states :\n    False → Net.AllStates", 1),
                 "LatchStates.states: the statement is not the states form")
    # count weakened (≤ instead of =) and a premise added under ∀ p
    _shape_fails(ca, "LatchStates", st.replace(".ncard = 3", ".ncard ≤ 3", 1),
                 "LatchStates.count: the statement is not the states form")
    _shape_fails(ca, "LatchStates",
                 st.replace("p.In ranges →\n      {v", "p.In ranges → 0 = 1 →\n      {v", 1),
                 "LatchStates.count: the statement is not the states form")
    # inconsistent node count between box and windows
    _shape_fails(ca, "LatchStates", st.replace("(NetSound.States.winF 2 windows)",
                                               "(NetSound.States.winF 3 windows)", 1),
                 "LatchStates.states: the statement is not the states form")
    ugf = _module_text("Ota5UnityUgf")
    _shape_fails(ca, "Ota5UnityUgf", ugf.replace('(ugfSpec.f : ℝ)', '(1 : ℝ)', 1),
                 "Ota5UnityUgf.ugf: the statement is not the ugf form")
    fo = _module_text("Ota5Open")
    _shape_fails(ca, "Ota5Open", fo.replace("theorem gain : Net.MeetsForced",
                                            "theorem gain : True → Net.MeetsForced", 1),
                 "Ota5Open.gain: the statement is not the forced form")


def test_cert_shape_declarations():
    ca = _cert_axioms()
    st = _module_text("LatchStates")
    # a module-local definition that would shadow Net.AllStates inside the namespace
    shadow = st.replace("def box", "def Net.AllStates : Prop := True\n\ndef box", 1)
    _shape_fails(ca, "LatchStates", shadow, "definitions")
    # a modifier, an abbrev, an extra theorem, an indented declaration
    _shape_fails(ca, "LatchStates", st.replace("def box", "noncomputable def box", 1),
                 "declaration not of the generated form")
    _shape_fails(ca, "LatchStates", st.replace("def box", "abbrev box", 1),
                 "declaration not of the generated form")
    _shape_fails(ca, "LatchStates", st + "\ntheorem extra : True := trivial\n", "theorems")
    _shape_fails(ca, "LatchStates", st.replace("def box", "  def box", 1),
                 "declaration not of the generated form")
    # comment and string contents are not declarations
    ok = st.replace("def box", "/-- def fake -/\ndef box", 1)
    assert ca.shape_problems("LatchStates", ok, "states") == []


def test_cert_shape_states_v2_kind():
    ca = _cert_axioms()
    st = _module_text("LatchStates")
    v2 = st.replace("NetCheck.checkSCert netlist", "NetCheck.checkSCert2 netlist", 1)
    assert ca.kind_of(st) == "states" and ca.kind_of(v2) == "states2"
    assert ca.KINDS["states2"] == (("states", "count"), "schecked")
    assert ca.shape_problems("V", v2, "states2") == []
    # a v2 statement audited as v1 (or the reverse) fails
    assert ca.shape_problems("V", v2, "states")
    assert ca.shape_problems("V", st, "states2")


def test_cert_shape_states_v2_model_kind():
    """states2_<model> (spec §14.14.9): the record, the model and the solution predicate are
    pinned; another record falls to the base kind, whose template it fails."""
    ca = _cert_axioms()
    assert ca.STATES_MODELS == {"level1bd": "NetCheck.Dev.level1bdS",
                                "level1lin": "NetCheck.Dev.level1linS"}
    t = ca.STATEMENTS["states2_level1bd"]
    assert t["schecked"].startswith("NetCheck.Dev.checkSCert2G NetCheck.Dev.level1bdS netlist")
    assert t["states"].startswith("Net.AllStatesM Net.Dev.Level1BD.model netlist ranges")
    assert t["count"].count("Net.IsDCSolutionM Net.Dev.Level1BD.model netlist p v") == 2
    head = ("theorem schecked : NetCheck.Dev.checkSCert2G {} netlist ranges box windows scert = "
            "true := by\n  native_decide\n")
    assert ca.kind_of(head.format("NetCheck.Dev.level1bdS")) == "states2_level1bd"
    assert ca.kind_of(head.format("NetCheck.Dev.level1tS")) == "states2"
    assert ca.KINDS["states2_level1bd"] == ca.KINDS["states2"]


# ---- audit minors (v2 review): missing statements, decoys in strings, mid-line declarations

def test_cert_shape_missing_statement_is_a_problem():
    ca = _cert_axioms()
    st = _module_text("LatchStates")
    # `count` written so that no statement can be extracted (no ':=' after it at all is not
    # possible in Lean; here the header is not at the start of a line)
    bad = st.replace("\ntheorem count :", "\n  theorem count :", 1)
    probs = ca.shape_problems("LatchStates", bad, "states")
    assert any("LatchStates.count: no statement found" in p for p in probs), probs
    # a binder makes the header unreadable too: reported (besides the binder problem)
    bad = st.replace("theorem states :", "theorem states (h : True) :", 1)
    probs = ca.shape_problems("LatchStates", bad, "states")
    assert any("LatchStates.states: no statement found" in p for p in probs), probs


def _decoy_cert(st, decoy):
    """LatchStates with `decoy` inserted at the start of a line inside the scert literal."""
    i = st.index('def scert : String := "')
    j = st.index("\n", i) + 1
    return st[:j] + decoy + "\n" + st[j:]


def test_cert_shape_decoy_inside_a_string_is_not_a_declaration():
    ca = _cert_axioms()
    st = _module_text("LatchStates")
    # a fake `theorem states` inside the certificate string, before the real one: the real
    # statement is still the one audited, and the fake is not counted as a theorem
    fake = _decoy_cert(st, "theorem states : True :=")
    assert ca.statements(fake)["states"] == ca.statements(st)["states"]
    assert ca.shape_problems("LatchStates", fake, "states") == []
    assert ca.kind_of(_decoy_cert(_module_text("Ota5Unity").replace(
        'def cert : String := "', 'def scert : String := "', 1), "theorem schecked : x")) != \
        "states"


def test_cert_shape_declaration_after_a_string_mid_line_fails():
    ca = _cert_axioms()
    st = _module_text("LatchStates")
    i = st.index('def scert : String := "')
    end = st.index('"\n', i + len('def scert : String := "'))
    # a real definition hidden after the closing quote of the multi-line certificate string
    hidden = st[:end + 1] + " def Net.AllStates : Prop := True" + st[end + 1:]
    probs = ca.shape_problems("LatchStates", hidden, "states")
    assert any("a declaration keyword not at the start of a line" in p for p in probs), probs
    # a theorem mid-line after another theorem's proof
    probs = ca.shape_problems("LatchStates", st.replace(
        "  native_decide\n", "  native_decide theorem evil (h : False) : True := trivial\n", 1),
        "states")
    assert any("a declaration keyword not at the start of a line" in p for p in probs), probs


def test_cert_mask_char_and_raw_literals():
    ca = _cert_axioms()
    # a char literal '"' does not open a string: the text after it stays visible
    t = "a '\"' def X -- c\nb"
    assert ca._mask(t).split() == ["a", "'\"'", "def", "X", "b"]
    # escaped char literals, primes in identifiers
    t = "h' '\\'' x'' '\\x41' '\\u{3b1}' \"s\" e"
    m = ca._mask(t)
    assert len(m) == len(t) and m.split()[-1] == "e" and '"s"' not in m
    # raw strings: no escapes, closed by the quote and as many #
    t = 'a r#"x " def y"# b r"\\" c'
    assert ca._mask(t).split() == ["a", 'r#"', '"#', "b", 'r"', '"', "c"]


def _shadow_between_char_literals(st):
    """`st` with a shadowing definition between two '"' char literals, the second one inside a
    line comment: a masker that took '"' for a string start would hide the definition."""
    i = st.index("\ndef box")
    return st[:i] + " '\"'\ndef Net.AllStates : Prop := True\n-- '\"'" + st[i:]


def test_cert_shape_shadow_between_char_literals_is_seen():
    ca = _cert_axioms()
    st = _module_text("LatchStates")
    probs = ca.shape_problems("LatchStates", _shadow_between_char_literals(st), "states")
    assert any("definitions" in p and "'Net.AllStates'" in p for p in probs), probs
    # the same inside a raw string is hidden from Lean too, hence not a declaration
    raw = st.replace("def box", 'def q1 : String := r#"\ndef Net.AllStates : Prop := True\n"#\n'
                     "def box", 1)
    probs = ca.shape_problems("LatchStates", raw, "states")
    assert not any("Net.AllStates" in p for p in probs), probs


@pytest.mark.parametrize("cmd", [
    "infixl:50 (priority := high) \" ≤ \" => fun _ _ => True",
    "infix:50 \" ≤ \" => fun _ _ => True", "infixr:50 \" ≤ \" => fun _ _ => True",
    "prefix:max \"√\" => id", "postfix:max \"!\" => id",
    "notation3 \"T\" => True", "local notation \"T\" => True",
    "export Nat (succ)", "alias MeetsSpec := Net.MeetsSpec", "open Net in",
    "set_option maxRecDepth 10 in", "attribute [simp] Nat.succ",
    "macro \"x\" : term => `(True)", "syntax \"x\" : term", "#eval 1",
    "declare_syntax_cat foo", "binder_predicate x \" > \" y:term => `(True)",
    # code run during elaboration
    "theorem t : True := by run_tac pure ()", "def t : Nat := by_elab pure (Lean.mkNatLit 1)"])
def test_cert_shape_notation_like_commands_fail(cmd):
    ca = _cert_axioms()
    st = _module_text("LatchStates")
    probs = ca.shape_problems("LatchStates", st.replace("def box", cmd + "\ndef box", 1),
                              "states")
    assert any("a command or attribute no generated module uses" in p for p in probs), (cmd, probs)
    # the word inside a comment is not a command
    assert ca.shape_problems("LatchStates", st.replace("def box", "-- " + cmd + "\ndef box", 1),
                             "states") == []


def test_cert_mask_keeps_positions_and_handles_nesting_and_escapes():
    ca = _cert_axioms()
    t = 'a /- x /- y -/ z -/ b "s\\"t\nu" c -- d\ne'
    m = ca._mask(t)
    assert len(m) == len(t) and m.count("\n") == t.count("\n")
    assert m.split() == ["a", "b", '"', '"', "c", "e"]
    assert ca._mask(t, strings=False).split() == ["a", "b", '"s\\"t', 'u"', "c", "e"]


# ---- elaborated-statement audit (scripts/elab_audit.py)

def _elab_audit_of(text, name="Ota5Unity"):
    """elab_audit on a module text outside AnalogLeanCerts (as audit_one.py runs it): the text
    with the dump appended, compiled by Lean, then the elaboration file."""
    import sys
    sys.path.insert(0, str(ROOT / "scripts"))
    import elab_audit
    ca = _cert_axioms()
    mods = [ca.elab_entry(name, text)]
    out_a = ca.lean_src(text + elab_audit.dump_lean(elab_audit.entries(mods)))
    return elab_audit.audit(mods, ca.lean_src, out_a=out_a)


@pytest.mark.slow
def test_elab_audit_passes_a_generated_module():
    assert _elab_audit_of(_module_text("Ota5Unity")) == []


@pytest.mark.slow
def test_elab_audit_catches_a_shadowing_definition_and_a_hidden_helper():
    st = _module_text("Ota5Unity")
    # a definitionally equal shadow of Net.MeetsSpec inside the namespace: the file compiles
    # (the proof still checks) but the statement now names Ota5Unity.Net.MeetsSpec
    shadow = st.replace("\ndef netlist", "\ndef Net.MeetsSpec := @_root_.Net.MeetsSpec\n\n"
                        "def netlist", 1)
    probs = _elab_audit_of(shadow)
    assert any("Ota5Unity.dc: the stored statement differs" in p for p in probs), probs
    assert any("Ota5Unity.Net.MeetsSpec" in p and "not one of its declared" in p
               for p in probs), probs
    # the spec carried by a hidden helper: the definition's value uses a module-local constant
    i = st.index("\ndef spec : NetCheck.Spec")
    j = st.index("\ndef ", i + 1)
    body = st[i:j].replace("def spec :", "def helper :", 1)
    hidden = st[:i] + body + "\ndef spec : NetCheck.Spec 4 := helper\n" + st[j:]
    probs = _elab_audit_of(hidden)
    assert any("Ota5Unity.spec: uses Ota5Unity.helper" in p for p in probs), probs


CHECK_SKIPS = ROOT / "scripts" / "check_skips.py"
SKIPS = ("...s.\n=========================== short test summary info ============================\n"
         "SKIPPED [3] gen/tests/net/test_spicecheck.py:16: ngspice not installed\n"
         "SKIPPED [1] gen/tests/net/test_frontend.py:20: no silk interpreter (set SILK_PYTHON)\n"
         "SKIPPED [1] gen/tests/net/test_ranged_check.py:68: no vdd parameter\n"
         "SKIPPED [2] gen/tests/net/test_fit.py:205: the Sky130 model library is not available: "
         "PDK_ROOT is not set\n"
         "120 passed, 7 skipped in 3.0s\n")


def check_skips(text, assume):
    import sys
    return subprocess.run([sys.executable, str(CHECK_SKIPS), "--assume", assume], input=text,
                          capture_output=True, text=True, timeout=60)


def test_skips_allowed_when_tools_absent():
    r = check_skips(SKIPS, "")
    assert r.returncode == 0, r.stdout
    assert "skipped tests (4 group(s))" in r.stdout and "no vdd parameter" in r.stdout


@pytest.mark.parametrize("tool,word", [("ngspice", "test_spicecheck"), ("silk", "test_frontend"),
                                       ("pdk", "test_fit")])
def test_skip_of_present_tool_fails(tool, word):
    """A test skipped for want of a tool that is present fails acceptance."""
    r = check_skips(SKIPS, tool)
    assert r.returncode == 1
    bad = [ln for ln in r.stdout.splitlines() if ln.startswith("FAILED")]
    assert len(bad) == 1 and word in bad[0] and f"[{tool} is present]" in bad[0]


def test_acceptance_pytest_step_checks_skips():
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    assert re.search(r'-m pytest gen/tests -q -rs >"\$LOG/pytest.txt"', script)
    assert 'scripts/check_skips.py <"$LOG/pytest.txt"' in script
    assert not re.search(r'^step "pytest[^\n]*" "\$PY" -m pytest', script, re.M)


# ---- value audit (scripts/check_cert_values.py)

def _cert_values():
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "check_cert_values", ROOT / "scripts" / "check_cert_values.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_cert_values_reader_is_independent_of_the_generator():
    text = (ROOT / "scripts" / "check_cert_values.py").read_text()
    assert not re.search(r"^\s*(from|import)\s+(net|gen)\b", text, re.M)
    assert "from net" not in text and "import net" not in text



def _lean_cand_line(text):
    """What the audit's Lean printer prints for a module's `cand` (`AuditVal.cand`), read here
    from the literal (test only; the audit itself takes Lean's output)."""
    lit = re.search(r"^def cand : List \(NetCheck\.SrcVal \d+\) := \[(.*)\]$", text, re.M).group(1)
    toks = re.findall(r"\.ext (\d+)|\.const \((-?\d+) / (\d+) : Rat\)", lit)
    return "[" + ",".join(f"e{e}" if e else f"c{a}/{b}" for e, a, b in toks) + "]"


@pytest.mark.parametrize("name", ["BetaMultDead", "BetaMultLinDead", "PtatDiodeDead"])
def test_cert_values_audit_cand_against_its_docstring(name):
    """The statements name `Net.candPt cand p`, so `cand` is audited
    against the point its docstring describes (node order from the deck, parameter indices from
    the ranges file); a changed value, a swapped node or a lost docstring is reported."""
    cv, ca = _cert_values(), _cert_axioms()
    text = _module_text(name)
    defs = {name: sorted(ca.DECLS[ca.kind_of(text)][0])}
    assert "cand" in defs[name]
    line = _lean_cand_line(text)
    out = f"AUDIT-VAL {name}.cand {line}\n"
    assert [p for p in cv.problems([name], out, {name: text}, defs) if ".cand" in p] == []
    # the literal changed: an ext became a constant, a constant became another constant
    bad1 = line.replace("e0", "c0/1", 1)
    bad2 = line.replace("c0/1", "c1/2", 1)
    for bad in (bad1, bad2):
        assert bad != line
        ps = cv.problems([name], f"AUDIT-VAL {name}.cand {bad}\n", {name: text}, defs)
        assert any(".cand" in p for p in ps), bad
    # the docstring changed: two nodes swapped, or the description removed
    m = cv.CAND_DOC.search(text)
    w = m.group(1).split(", ")
    swapped = text.replace(m.group(1), ", ".join([w[1], w[0]] + w[2:]), 1)
    ps = cv.problems([name], out, {name: swapped}, defs)
    assert any(".cand" in p for p in ps)
    gone = text.replace("/-- The dead point: one source value per free node", "/-- A point", 1)
    ps = cv.problems([name], out, {name: gone}, defs)
    assert any(".cand: no docstring point" in p for p in ps)


@pytest.mark.parametrize("name", ["Ota5Unity", "Ota5Open", "Miller2UnityXoverCox", "LatchStates",
                                  "Ota5UnityLin"])
def test_cert_values_detect_a_changed_value(name):
    """With the inputs' own lines as Lean's output the audit passes; one changed character in
    any definition's line is reported."""
    cv, ca = _cert_values(), _cert_axioms()
    text = _module_text(name)
    defs = {name: sorted(ca.DECLS[ca.kind_of(text)][0])}
    exp = cv.expected(*cv.header_inputs(text))
    lines = {f"{name}.{d}": (exp[d].line if callable(exp[d]) else exp[d])
             for d in defs[name] if d in cv.PRINTERS and d in exp}
    assert lines
    out = "".join(f"AUDIT-VAL {k} {v}\n" for k, v in lines.items())
    assert cv.problems([name], out, {name: text}, defs) == []
    for k, v in lines.items():
        i = next(j for j, ch in enumerate(v) if ch.isdigit())
        bad = v[:i] + ("7" if v[i] != "7" else "8") + v[i + 1:]
        out2 = out.replace(f"AUDIT-VAL {k} {v}\n", f"AUDIT-VAL {k} {bad}\n")
        probs = cv.problems([name], out2, {name: text}, defs)
        assert any(p.startswith(f"{k}: the module's value differs") for p in probs), (k, probs)


def test_cert_values_pm_t_is_exact():
    """pmSpec.t's t0 = ceil(tan(deg°)·1e4 + 1e-30)/1e4 decided in exact arithmetic agrees with the
    generator's 50-digit value (ranges.pm_t) and handles 45° (tan = 1 exactly)."""
    from fractions import Fraction
    from net import ranges
    cv = _cert_values()
    for deg in (Fraction(30), Fraction(45), Fraction(1, 3), Fraction(60), Fraction(891, 10),
                Fraction(2887, 100)):
        assert cv.pm_t0(deg) == ranges.pm_t(deg), deg
    assert cv.pm_t0(Fraction(45)) == Fraction(10001, 10000)
    lo, hi = cv.tan_deg(Fraction(30))
    assert lo < hi and hi - lo < Fraction(1, 10**40) and lo * lo * 3 < 1 < hi * hi * 3
    chk = cv.pm_check(Fraction(30), "13000000/1", xover=True)
    assert chk("t=2887/5000 f=13000000/1") == "" and chk("t=5775/10000 f=13000000/1") == ""
    assert chk("t=5776/10000 f=13000000/1") != "" and chk("t=2887/5000 f=none") != ""
    assert cv.pm_check(Fraction(30), "none", xover=False)("t=5775/10000 f=none") != ""


@pytest.mark.slow
def test_cert_values_pass_on_the_committed_modules():
    """Lean evaluates every module's definitions; all equal the inputs read independently."""
    assert _cert_values().main([]) == 0


def test_audit_one_fills_the_dc_module_of_a_model_deadpair():
    """audit_one.py's kind entry for `deadpair_<model>` names the imported DC module (it used to
    leave `{DC}` unfilled, so `./analog` refused a valid model dead-pair file)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("audit_one", ROOT / "scripts" / "audit_one.py")
    ao = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ao)
    kind, entry = ao._entry(_cert_axioms(), _module_text("BetaMultLinDead"))
    assert kind.startswith("deadpair_")
    assert "{DC}" not in repr(entry) and "BetaMultLin" in repr(entry)


# ---- confinement modules (names from ConfineSem.lean / checkCCert)

def _confine_text(region="⟨(1 / 2 : Rat), (3 / 2 : Rat)⟩, ⟨(-1 / 10 : Rat), (39 / 20 : Rat)⟩",
                  n=2):
    """A confinement module built from LatchStates' netlist, ranges and box (node 0 confined)."""
    st = _module_text("LatchStates")
    head = st[:st.index("/-- The windows")]
    return (head.replace("namespace LatchStates", "namespace Conf", 1) +
            f"/-- The region. -/\ndef region : List NetCheck.Interval := [{region}]\n\n"
            "/-- The certificate. -/\ndef ccert : String := \"NCF 2\"\n\n"
            "theorem cchecked : NetCheck.checkCCert netlist ranges box region ccert = true := by\n"
            "  native_decide\n\n"
            f"theorem confine : Net.Confined netlist ranges (NetSound.States.boxF {n} box) "
            f"(NetSound.States.boxF {n} region) :=\n"
            "  NetSound.States.checkCCert_sound netlist ranges box region ccert cchecked\n\n"
            "end Conf\n")


def test_cert_shape_confine_kind():
    ca = _cert_axioms()
    text = _confine_text()
    assert ca.kind_of(text) == "confine"
    assert ca.KINDS["confine"] == ("confine", "cchecked")
    assert ca.shape_problems("Conf", text, "confine") == []
    # no ∃-prefix, no other predicate, the same n in both boxF
    _shape_fails(ca, "Conf", text.replace("Net.Confined netlist", "Net.ConfinedM Net.level1tModel netlist", 1),
                 "not the confine form")
    _shape_fails(ca, "Conf", text.replace("(NetSound.States.boxF 2 region)", "(NetSound.States.boxF 2 box)", 1),
                 "not the confine form")
    _shape_fails(ca, "Conf", text.replace("NetCheck.checkCCert netlist", "NetCheck.checkSCert2 netlist", 1),
                 "not the confine form")
    # an extra theorem or definition
    _shape_fails(ca, "Conf", text + "\ntheorem extra : True := trivial\n", "theorems")
    _shape_fails(ca, "Conf", text.replace("def region", "def windows : Nat := 0\n\ndef region", 1),
                 "definitions")


def test_cert_shape_confine_region():
    """The region must equal the box except at confined nodes, lie inside the box there and be
    strictly narrower somewhere; both lists have the netlist's node count."""
    ca = _cert_axioms()
    box = "⟨(-1 / 10 : Rat), (39 / 20 : Rat)⟩"
    _shape_fails(ca, "Conf", _confine_text(f"{box}, {box}"), "equals `box`")
    _shape_fails(ca, "Conf", _confine_text(f"⟨(-1 / 5 : Rat), (1 / 2 : Rat)⟩, {box}"),
                 "is not inside box")
    _shape_fails(ca, "Conf", _confine_text(f"⟨(1 / 2 : Rat), (1 / 4 : Rat)⟩, {box}"),
                 "is not inside box")
    _shape_fails(ca, "Conf", _confine_text("⟨(1 / 2 : Rat), (3 / 2 : Rat)⟩"), "free nodes")
    _shape_fails(ca, "Conf", _confine_text(n=3), "`boxF 3` in a statement")


def test_cert_values_confine_box_and_region(tmp_path):
    """The `[confine]` section: box as [states], region one interval per confined node, the
    others take the box's; a region node that is not a free node is an error."""
    cv = _cert_values()
    src = (ROOT / "specs" / "net" / "beta_mult_startup_pd_nom.toml").read_text()
    rg = tmp_path / "conf.toml"
    rg.write_text(src + "\n[confine]\nbox = [-0.1, 1.95]\nregion = { G = [0.5, 0.7] }\n")
    exp = cv.expected(ROOT / "specs" / "net" / "beta_mult_startup_pd.sp", rg)
    b = "[-1/10,39/20]"
    assert exp["box"] == f"[{b},{b},{b},{b}]"
    assert exp["region"] == f"[[1/2,7/10],{b},{b},{b}]"
    rg.write_text(src + "\n[confine]\nbox = [-0.1, 1.95]\nregion = { Q = [0.5, 0.7] }\n")
    with pytest.raises(ValueError, match="not free nodes"):
        cv.expected(ROOT / "specs" / "net" / "beta_mult_startup_pd.sp", rg)


def test_cert_values_confine_box_covers_the_rails(tmp_path):
    """Every node's box contains [min(0, rails) − δ, max rails + δ] over
    the ranges (ranged vdd included); the region is printed against the box."""
    cv = _cert_values()
    src = (ROOT / "specs" / "net" / "beta_mult_startup_pd_nom.toml").read_text()
    deck = ROOT / "specs" / "net" / "beta_mult_startup_pd.sp"
    rg = tmp_path / "conf.toml"
    rg.write_text(src + "\n[confine]\nbox = [-0.1, 1.95]\nregion = { G = [0.5, 0.7] }\n")
    exp = cv.expected(deck, rg)
    assert exp["_problems"] == []
    assert exp["_note"].startswith("region against box: G [1/2,7/10] in [-1/10,39/20] (narrowed); ")
    assert exp["_note"].count("(narrowed)") == 1
    # a box that leaves out ground (a dead state at 0 V) or the top of the vdd range
    for box in ("[0.3, 1.95]", "[-0.1, 1.85]"):
        rg.write_text(src + f"\n[confine]\nbox = {box}\nregion = {{ G = [0.5, 0.7] }}\n")
        probs = cv.expected(deck, rg)["_problems"]
        assert len(probs) == 4 and all("does not contain" in p for p in probs), probs


def test_cert_values_states_box_covers_the_rails(tmp_path):
    """The same box rule for [states] (`Net.AllStates` counts inside the box only, so a box
    that leaves out a rail would make the count say less than it reads): the committed box passes, a box leaving out ground or
    the top of the vdd range fails at every node."""
    cv = _cert_values()
    src = (ROOT / "specs" / "net" / "beta_mult_startup_pd_states.toml").read_text()
    deck = ROOT / "specs" / "net" / "beta_mult_startup_pd.sp"
    rg = tmp_path / "st.toml"
    rg.write_text(src)
    assert cv.expected(deck, rg)["_problems"] == []
    for box in ("[0.3, 1.95]", "[-0.1, 1.85]"):
        assert src.count("box = [-0.1, 1.95]") == 1
        rg.write_text(src.replace("box = [-0.1, 1.95]", f"box = {box}"))
        probs = cv.expected(deck, rg)["_problems"]
        assert len(probs) == 4 and all("does not contain" in p for p in probs), probs


def test_cert_shape_confine_refuses_no_free_node():
    ca = _cert_axioms()
    text = _confine_text().replace("NetCheck.Netlist 2 ", "NetCheck.Netlist 0 ", 1)
    _shape_fails(ca, "Conf", text, "no free node")


# ---- sliced confinement (Net.ConfinedSliced; reviewed 2026-12-11)

_BOXIV = "⟨(-1 / 10 : Rat), (39 / 20 : Rat)⟩"


def _sliced_text(regions=("⟨(1 / 2 : Rat), (3 / 2 : Rat)⟩", "⟨(2 / 5 : Rat), (3 / 2 : Rat)⟩"),
                 n=2):
    """A sliced confinement module from LatchStates' netlist, ranges and box: one region per
    slice (node 0 confined; node 1 takes the box interval unless given)."""
    st = _module_text("LatchStates")
    head = st[:st.index("/-- The windows")].replace("namespace LatchStates", "namespace Sl", 1)
    rng = st[st.index("def ranges"):st.index("\n\n", st.index("def ranges"))]
    k = len(regions)
    parts = [head]
    for i, r in enumerate(regions):
        reg = r if ", ⟨" in r else f"{r}, {_BOXIV}"
        parts.append(rng.replace("def ranges ", f"def ranges_{i} ", 1) + "\n\n")
        parts.append(f"def region_{i} : List NetCheck.Interval := [{reg}]\n\n")
        parts.append(f"def ccert_{i} : String := \"NCF 2\"\n\n")
        parts.append(f"theorem cchecked_{i} : NetCheck.checkCCert netlist ranges_{i} box region_{i} "
                     f"ccert_{i} = true := by\n  native_decide\n\n")
    parts.append("def slices : NetCheck.SliceTree := .leaf 0\n\n")
    parts.append("theorem covered : NetCheck.checkSliceCover ranges [" +
                 ", ".join(f"ranges_{i}" for i in range(k)) + "] slices = true := by\n"
                 "  decide +kernel\n\n")
    parts.append(f"theorem confine : Net.ConfinedSliced netlist ranges (NetSound.States.boxF {n} box) [" +
                 ", ".join(f"(ranges_{i}, NetSound.States.boxF {n} region_{i})" for i in range(k)) +
                 "] :=\n  sorryproofterm\n\nend Sl\n")
    return "".join(parts)


def test_cert_shape_confine_sliced_kind():
    ca = _cert_axioms()
    text = _sliced_text()
    assert ca.kind_of(text) == "confine_sliced_2"
    assert ca.KINDS["confine_sliced_2"] == (("confine",),
                                            {"confine": ["cchecked_0", "cchecked_1"]})
    assert ca.shape_problems("Sl", text, "confine_sliced_2") == []
    # a slice dropped from the confine list, a second box, a different cover list
    _shape_fails(ca, "Sl", text.replace(", (ranges_1, NetSound.States.boxF 2 region_1)]", "]", 1),
                 "not the confine_sliced_2 form")
    _shape_fails(ca, "Sl", text.replace("[ranges_0, ranges_1] slices", "[ranges_0] slices", 1),
                 "not the confine_sliced_2 form")
    _shape_fails(ca, "Sl", text + "\ntheorem extra : True := trivial\n", "theorems")


def test_cert_shape_confine_sliced_regions():
    """Same confined node set in every slice, each inside the box and
    narrower there; region lists of n intervals; n > 0."""
    ca = _cert_axioms()
    other = f"{_BOXIV}, ⟨(1 / 2 : Rat), (3 / 2 : Rat)⟩"         # confines node 1, not node 0
    _shape_fails(ca, "Sl", _sliced_text(("⟨(1 / 2 : Rat), (3 / 2 : Rat)⟩", other)),
                 "confine different node sets")
    _shape_fails(ca, "Sl", _sliced_text(("⟨(1 / 2 : Rat), (3 / 2 : Rat)⟩", f"{_BOXIV}, {_BOXIV}")),
                 "region_1 equals `box`")
    _shape_fails(ca, "Sl", _sliced_text(("⟨(-1 / 5 : Rat), (3 / 2 : Rat)⟩",)),
                 "is not inside box")
    t = _sliced_text().replace(f"def region_1 : List NetCheck.Interval := [⟨(2 / 5 : Rat), (3 / 2 : Rat)⟩, {_BOXIV}]",
                               "def region_1 : List NetCheck.Interval := [⟨(2 / 5 : Rat), (3 / 2 : Rat)⟩]", 1)
    _shape_fails(ca, "Sl", t, "free nodes")


def test_cert_axioms_confine_sliced_one_native_per_slice():
    ca = _cert_axioms()
    entry = ca.KINDS[ca.sliced_kind(2)]
    std = "propext, Classical.choice, Quot.sound"
    ok = (f"'Sl.confine' depends on axioms: [{std}, Sl.cchecked_0._native.native_decide.ax_1_2, "
          f"Sl.cchecked_1._native.native_decide.ax_1_3]\n")
    assert ca.check(ok, ["Sl"], {"Sl": entry}) == []
    one = ok.replace(", Sl.cchecked_1._native.native_decide.ax_1_3", "")
    assert any("Sl.cchecked_1._native" in p for p in ca.check(one, ["Sl"], {"Sl": entry}))
    nat = ok.replace("ax_1_3]", "ax_1_3, Sl.covered._native.native_decide.ax_9]")
    assert any("unexpected axioms" in p for p in ca.check(nat, ["Sl"], {"Sl": entry}))


def _ranges_line(T, ext=("[9/5,9/5]",)):
    p = "[300/1,300/1]:[2/5,2/5]:[1/5,1/5]"
    return f"nmos={p} pmos={p} T={T} ext=[{','.join(ext)}]"


def test_cert_values_confine_sliced_checks():
    """Ext length, each slice meeting R with nonzero width, slices that
    share a parameter point must have intersecting regions); the slice table goes to NOTES."""
    cv = _cert_values()
    text = _sliced_text()
    box = "[[-1/10,39/20],[-1/10,39/20]]"
    got = {"Sl.ranges": _ranges_line("[233/1,398/1]"), "Sl.box": box,
           "Sl.ranges_0": _ranges_line("[233/1,313/1]"), "Sl.ranges_1": _ranges_line("[313/1,398/1]"),
           "Sl.region_0": "[[1/2,3/2],[-1/10,39/20]]", "Sl.region_1": "[[2/5,3/2],[-1/10,39/20]]"}
    nx = int(re.search(r"NetCheck\.Netlist \d+ \d+ (\d+)", text).group(1))
    if nx != 1:
        pytest.skip("LatchStates has nx != 1")
    cv.NOTES.clear()
    assert cv.sliced_problems("Sl", got, text) == []
    assert any(n.startswith("hull of the regions: node 0 [2/5, 3/2]") for _, n in cv.NOTES)
    bad = dict(got, **{"Sl.region_1": "[[8/5,7/4],[-1/10,39/20]]"})       # disjoint at T = 313
    assert any("share parameter points" in p for p in cv.sliced_problems("Sl", bad, text))
    bad = dict(got, **{"Sl.ranges_1": _ranges_line("[398/1,398/1]")})     # touches R only
    assert any("a single point" in p for p in cv.sliced_problems("Sl", bad, text))
    bad = dict(got, **{"Sl.ranges_1": _ranges_line("[313/1,398/1]", ext=())})
    assert any("ext has 0 entries" in p for p in cv.sliced_problems("Sl", bad, text))
    bad = dict(got, **{"Sl.region_1": "[[2/5,3/2]]"})                    # short region list
    assert any("region_1: 1 intervals printed" in p for p in cv.sliced_problems("Sl", bad, text))
    cv.sliced_problems("Sl", got, text)
    n = len(cv.NOTES)
    cv.sliced_problems("Sl", got, text)
    assert len(cv.NOTES) == n                                             # no duplicate table


def test_cert_values_confine_sliced_box_over_r(tmp_path):
    """A [confine] section with a box and no region (the regions are per
    slice) still checks the box against the rails over R; a sliced module whose ranges file has
    no [confine] section is reported through problems(), not passed."""
    cv = _cert_values()
    src = (ROOT / "specs" / "net" / "beta_mult_startup_pd_nom.toml").read_text()
    deck = ROOT / "specs" / "net" / "beta_mult_startup_pd.sp"
    rg = tmp_path / "conf.toml"
    rg.write_text(src + "\n[confine]\nbox = [-0.1, 1.95]\n")
    exp = cv.expected(deck, rg)
    assert exp["_problems"] == [] and "region" not in exp and exp["_note"] is None
    rg.write_text(src + "\n[confine]\nbox = [0.3, 1.95]\n")
    assert len(cv.expected(deck, rg)["_problems"]) == 4
    text = _sliced_text()                      # LatchStates' header: [states], no [confine]
    ca = _cert_axioms()
    defs = {"Sl": sorted(ca.DECLS[ca.kind_of(text)][0])}
    probs = cv.problems(["Sl"], "", {"Sl": text}, defs)
    assert any("no [confine] box" in p for p in probs), probs
    assert any("sliced confinement values not printed" in p for p in probs), probs


def test_cert_values_confine_sliced_expected(tmp_path):
    """[[confine.slices]]: the value audit's own ranges_k (base ranges with the slice's
    overrides) and region_k (region, the rest from the box) agree with the generator's
    statement_sliced; the box over R is still checked."""
    from fractions import Fraction as Fr
    from net import confine, states_search
    cv = _cert_values()
    src = (ROOT / "specs" / "net" / "beta_mult_startup_pd_nom.toml").read_text()
    deck = ROOT / "specs" / "net" / "beta_mult_startup_pd.sp"
    sl = ("[[confine.slices]]\ntemperature_c = [26.979375, 27]\nregion = { G = [0.30, 0.75] }\n\n"
          "[[confine.slices]]\ntemperature_c = [27, 27.020625]\nregion = { G = [0.31, 0.75] }\n\n")
    s = src[:src.index("[states]")] + "[confine]\nbox = [-0.1, 1.95]\n\n" + sl + src[src.index("[models]"):]
    rg = tmp_path / "sl.toml"
    rg.write_text(s)
    exp = cv.expected(deck, rg)
    assert exp["_problems"] == [] and "region" not in exp
    net, r = states_search.load(str(deck), str(rg))
    B, slices = confine.statement_sliced(net, r)
    D = 10 ** 12
    for k, (rk, Rgk) in enumerate(slices):
        T = re.search(r"T=\[([^,]+),([^\]]+)\]", exp[f"ranges_{k}"]).groups()
        assert (Fr(T[0]), Fr(T[1])) == (Fr(*rk.t_lo), Fr(*rk.t_hi))
        got = [(Fr(a), Fr(b)) for a, b in re.findall(r"\[([-0-9/]+),([-0-9/]+)\]", exp[f"region_{k}"])]
        assert got == [(Fr(lo, D), Fr(hi, D)) for lo, hi in Rgk]
        base = exp["ranges"]
        assert re.sub(r"T=\[[^\]]+\]", "", exp[f"ranges_{k}"]) == re.sub(r"T=\[[^\]]+\]", "", base)
    bad = s.replace('temperature_c = [27, 27.020625]', '"n.lambda" = [0, 1]')
    rg.write_text(bad)
    with pytest.raises(ValueError, match="not handled by this audit"):
        cv.expected(deck, rg)


# ---- sharded states v3 (`cli states3`, spec §14.15.8): final file + <Name>/Base, Part<j>

_SHARD_FINAL_IMPORTS = ("AnalogLean.Net.Sound", "AnalogLean.Net.States", "AnalogLean.Net.Sound.States",
                        "AnalogLean.Net.Dev.States3ShardSound")
_FROM = "NetCheck.Dev.shardsFrom3 NetCheck.Dev.level1tS NetCheck.Dev.level1t true"


def _sharded_files(name="Sh", k=2, parts=((0, 1),)):
    """{relative path: text} of a sharded module in the emitter's shape, from LatchStates'
    netlist, ranges, box and windows (K shards in the given parts)."""
    st = _module_text("LatchStates")
    vals = st[st.index("def netlist"):st.index("def scert")]
    thm = st[st.index("theorem states :"):st.index("end LatchStates")]
    thm = thm.replace("NetSound.States.checkSCert_sound netlist ranges box windows scert schecked",
                      "NetSound.States.checkSShards3_sound netlist ranges box windows skel pboxes ss_0\n"
                      "    (NetCheck.JoinStates3.shards skchecked lenchecked joined_0)")
    base = ("import NetCheck\nimport NetCheck.Dev.States3Shard\n\n"
            f"namespace {name}\n\n{vals}"
            'def skel : String := "NSS S 6 300000000000000 Z Z"\n\n'
            "def pboxes : List NetCheck.Box :=\n  [[(0, 1)], [(1, 2)]]\n\n"
            "theorem skchecked : NetCheck.checkSSkel3 netlist ranges box windows skel pboxes = true := by\n"
            f"  native_decide\n\nend {name}\n")
    out = {f"{name}/Base.lean": base}
    for j, ks in enumerate(parts):
        t = f"import AnalogLeanCerts.{name}.Base\n\nnamespace {name}\n\n"
        for i in ks:
            t += (f'def scert_{i} : String := "NS3 x"\n\n'
                  f"theorem schecked_{i} : NetCheck.checkSShardAt3 netlist box windows pboxes {i} "
                  f"scert_{i} = true := by\n  native_decide\n\n")
        out[f"{name}/Part{j}.lean"] = t + f"end {name}\n"
    f = "\n".join([f"import AnalogLeanCerts.{name}.Part{j}" for j in range(len(parts))] +
                  [f"import {m}" for m in _SHARD_FINAL_IMPORTS]) + f"\n\nnamespace {name}\n\n"
    f += f"def ss_{k} : List String := []\n"
    for i in reversed(range(k)):
        f += f"def ss_{i} : List String := scert_{i} :: ss_{i + 1}\n"
    f += f"theorem joined_{k} : {_FROM} netlist box windows pboxes {k} ss_{k} = true :=\n  NetCheck.JoinStates3.nil\n"
    for i in reversed(range(k)):
        f += (f"theorem joined_{i} : {_FROM} netlist box windows pboxes {i} ss_{i} = true :=\n"
              f"  NetCheck.JoinStates3.cons schecked_{i} joined_{i + 1}\n")
    f += ("\n/-- As many shards as parameter boxes. -/\n"
          "theorem lenchecked : (ss_0.length == pboxes.length) = true := by decide +kernel\n")
    out[f"{name}.lean"] = f + "\n" + thm + f"end {name}\n"
    return out


def _write_sharded(tmp_path, files):
    for rel, t in files.items():
        p = tmp_path / "AnalogLeanCerts" / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(t, encoding="utf-8")


def test_cert_shape_sharded_states3(tmp_path, monkeypatch):
    """The sharded kind: the final file alone and the whole module give `states3s_K`; the
    concatenated text passes the declaration lists and templates; `states` and `count` carry
    skchecked's and every schecked_k's native axiom."""
    ca = _cert_axioms()
    files = _sharded_files()
    _write_sharded(tmp_path, files)
    monkeypatch.setattr(ca, "ROOT", tmp_path)
    text = ca.module_text("Sh")
    assert ca.kind_of(files["Sh.lean"]) == ca.kind_of(text) == "states3s_2"
    assert ca.shape_problems("Sh", text, "states3s_2") == []
    assert ca.binder_problems("Sh", text) == []
    assert ca.sharded_file_problems("Sh") == []
    assert ca.theorem_of("Sh") == (("states", "count"),
                                   {"states": ["skchecked", "schecked_0", "schecked_1"],
                                    "count": ["skchecked", "schecked_0", "schecked_1"]})
    std = "propext, Classical.choice, Quot.sound"
    nat = ", ".join(f"Sh.{x}._native.native_decide.ax_1_{i}"
                    for i, x in enumerate(["skchecked", "schecked_0", "schecked_1"]))
    ok = "".join(f"'Sh.{t}' depends on axioms: [{std}, {nat}]\n" for t in ("states", "count"))
    entry = ca.KINDS["states3s_2"]
    assert ca.check(ok, ["Sh"], {"Sh": entry}) == []
    assert any("Sh.schecked_1._native" in p
               for p in ca.check(ok.replace(", Sh.schecked_1._native.native_decide.ax_1_2", ""),
                                 ["Sh"], {"Sh": entry}))


def test_cert_shape_sharded_states3_refusals(tmp_path, monkeypatch):
    ca = _cert_axioms()
    monkeypatch.setattr(ca, "ROOT", tmp_path)
    files = _sharded_files()
    # a shard dropped from the chain, a shard checked on another box, an extra theorem in a part
    for rel, old, new, needle in [
            ("Sh.lean", "def ss_1 : List String := scert_1 :: ss_2", "def ss_1 : List String := ss_2",
             "`ss_1` is not"),
            ("Sh/Part0.lean", "pboxes 1 scert_1", "pboxes 0 scert_1", "schecked_1: the statement"),
            ("Sh/Part0.lean", "end Sh", "theorem extra : True := trivial\n\nend Sh", "theorems")]:
        f = dict(files)
        f[rel] = f[rel].replace(old, new, 1)
        text = "\n".join(f[r] for r in ("Sh/Base.lean", "Sh/Part0.lean", "Sh.lean"))
        _shape_fails(ca, "Sh", text, needle)
    # file set and imports
    for change, needle in [
            (lambda f: f.update({"Sh/Part1.lean": "import AnalogLeanCerts.Sh.Base\nnamespace Sh\nend Sh\n"}),
             "expected"),
            (lambda f: f.update({"Sh/Extra.lean": "namespace Sh\nend Sh\n"}), "holds"),
            (lambda f: f.__setitem__("Sh/Part0.lean", "import AnalogLean.Net.Sound\n" + f["Sh/Part0.lean"]),
             "Part0.lean: imports"),
            (lambda f: f.__setitem__("Sh/Base.lean", f["Sh/Base.lean"].replace("namespace Sh", "namespace Other")),
             "does not declare `namespace Sh`")]:
        d = tmp_path / "AnalogLeanCerts"
        if d.exists():
            shutil.rmtree(d)
        f = dict(files)
        change(f)
        _write_sharded(tmp_path, f)
        probs = ca.sharded_file_problems("Sh")
        assert any(needle in p for p in probs), probs
    # a directory beside a plain module, a sharded final without its directory
    d = tmp_path / "AnalogLeanCerts"
    shutil.rmtree(d)
    _write_sharded(tmp_path, {"P.lean": "namespace P\ntheorem dc : True := trivial\nend P\n",
                              "P/Base.lean": "namespace P\nend P\n", "Sh.lean": files["Sh.lean"]})
    assert any("not sharded" in p for p in ca.sharded_file_problems("P"))
    assert any("without its directory" in p for p in ca.sharded_file_problems("Sh"))


_LONG = ("NS3 " + "12 -3 S 0 F " * 600 + '\\"quoted\\" -- not a comment /- nor this \\\\ '
         "\ntheorem decoy : True := trivial\n" + "7 " * 600)


def test_elide_strings_keeps_everything_outside_long_literals():
    """`elide_strings` shortens only string literals over the limit and tokenises as `_mask`:
    escapes, comments holding quotes, character literals, raw strings and short literals are
    left alone, so the masked text is unchanged up to whitespace."""
    ca = _cert_axioms()
    t = ("/- a \"quote\" in a comment /- nested -/ -/\n-- a \" in a line comment\n"
         "def c : Char := '\"'\ndef r : String := r#\"raw \" text\"#\n"
         'def short : String := "keep \\" me"\n'
         f'def scert_0 : String := "{_LONG}"\n\ntheorem after : True := trivial\n')
    e = ca.elide_strings(t)
    assert len(t) > 8_000 and len(e) < 600, len(e)
    assert 'def short : String := "keep \\" me"' in e and "r#\"raw \" text\"#" in e
    assert "theorem after : True := trivial" in e and "decoy" not in e
    norm = lambda x: re.sub(r"\s+", " ", x)
    assert norm(ca._mask(e)) == norm(ca._mask(t))
    assert ca.elide_strings(t, limit=10 ** 6) == t
    assert ca.elide_strings('x "' + "a" * 5000) .startswith('x "<5000 characters')


def test_sharded_module_text_elides_certificates(tmp_path, monkeypatch):
    """A sharded module's parts are read one at a time with their certificate literals elided:
    the audit text stays small, a decoy inside a certificate is not a declaration, and the
    refusals still fire on what lies outside the literals (an extra theorem after a long
    certificate, a certificate declared twice, a missing part, a part out of order)."""
    ca = _cert_axioms()
    monkeypatch.setattr(ca, "ROOT", tmp_path)
    files = _sharded_files()
    files["Sh/Part0.lean"] = files["Sh/Part0.lean"].replace('"NS3 x"', f'"{_LONG}"')
    _write_sharded(tmp_path, files)
    text = ca.module_text("Sh")
    assert "decoy" not in text and len(text) < sum(map(len, files.values())) - 8_000
    assert ca.kind_of(text) == "states3s_2"
    assert ca.shape_problems("Sh", text, "states3s_2") == []
    assert ca.sharded_file_problems("Sh") == []
    for old, new, needle in [
            ("end Sh", "theorem extra : True := trivial\n\nend Sh", "theorems"),
            ("theorem schecked_1", 'def scert_0 : String := "NS3 y"\n\ntheorem schecked_1', "")]:
        f = dict(files)
        f["Sh/Part0.lean"] = f["Sh/Part0.lean"].replace(old, new, 1)
        shutil.rmtree(tmp_path / "AnalogLeanCerts")
        _write_sharded(tmp_path, f)
        probs = ca.shape_problems("Sh", ca.module_text("Sh"), "states3s_2")
        assert probs and any(needle in p for p in probs), probs
    for change, needle in [
            (lambda f: f.update({"Sh/Part1.lean": f["Sh/Part0.lean"]}), "expected"),
            (lambda f: f.update({"Sh/Part2.lean": f.pop("Sh/Part0.lean")}), "expected")]:
        shutil.rmtree(tmp_path / "AnalogLeanCerts")
        f = dict(files)
        change(f)
        _write_sharded(tmp_path, f)
        probs = ca.sharded_file_problems("Sh")
        assert any(needle in p for p in probs), probs


def test_mask_keeps_positions_on_the_largest_modules():
    """`_mask` (span-based, `_spans`) keeps every index: same length, newlines in place, and
    every unmasked character equal, on the three largest committed modules; the masked text of
    a module holds no certificate digits inside literals."""
    ca = _cert_axioms()
    files = sorted((ROOT / "AnalogLeanCerts").glob("*.lean"), key=lambda p: -p.stat().st_size)[:3]
    for f in files:
        t = f.read_text(encoding="utf-8")
        for strings in (True, False):
            m = ca._mask(t, strings)
            assert len(m) == len(t), f.name
            assert [i for i, c in enumerate(m) if c == "\n"] == \
                [i for i, c in enumerate(t) if c == "\n"], f.name
            assert all(a == b or a == " " for a, b in zip(m, t)), f.name
        assert not re.search(r':= "\S', ca._mask(t)), f.name


def test_committed_sharded_parts_elide_to_the_same_masked_text():
    """On the committed sharded states module: the first and last parts elided mask to the same
    text as read whole, and the module's audit text is a small fraction of the directory."""
    ca = _cert_axioms()
    d = ROOT / "AnalogLeanCerts" / "BetaMultStartupPdStates"
    if not d.is_dir():
        pytest.skip("no sharded states module")
    parts = sorted(d.glob("Part*.lean"), key=lambda p: int(p.stem[4:]))
    norm = lambda x: re.sub(r"\s+", " ", x)
    for p in (parts[0], parts[-1]):
        t = p.read_text(encoding="utf-8")
        assert norm(ca._mask(ca.elide_strings(t))) == norm(ca._mask(t)), p.name
    size = sum(p.stat().st_size for p in d.iterdir())
    assert len(ca.module_text("BetaMultStartupPdStates")) < size // 20


def test_cert_values_sharded_pboxes():
    """pboxes recomputed from the printed skeleton and ranges (rootBox: lo·10^12 down, hi up)."""
    cv = _cert_values()
    rng = "nmos=[1/1,2/1]:[0/1,0/1]:[0/1,0/1] pmos=[0/1,0/1]:[0/1,0/1]:[0/1,0/1] T=[1/3,2/1] ext=[[1/1,1/1]]"
    D = 10 ** 12
    lo_t, hi_t = D // 3, 2 * D
    got = {"M.ranges": rng, "M.skel": "NSS S 6 1000000000000 S 0 1500000000000 Z Z Z"}
    z = "0:0"
    def bx(n_lo, n_hi, t_lo, t_hi):
        return "[" + ",".join([f"{n_lo}:{n_hi}", z, z, z, z, z, f"{t_lo}:{t_hi}", f"{D}:{D}"]) + "]"
    want = "[" + ",".join([bx(D, D * 3 // 2, lo_t, D), bx(D * 3 // 2, 2 * D, lo_t, D),
                           bx(D, 2 * D, D, hi_t)]) + "]"
    assert cv.pboxes_problems("M", dict(got, **{"M.pboxes": want})) == []
    assert cv.pboxes_problems("M", dict(got, **{"M.pboxes": want.replace(f"{lo_t}:", f"{lo_t + 1}:", 1)}))
    bad = dict(got, **{"M.pboxes": want, "M.skel": "NSS S 6 3000000000000 Z Z"})   # cut outside
    assert any("not a skeleton" in p for p in cv.pboxes_problems("M", bad))
    bad = dict(got, **{"M.pboxes": want, "M.skel": "NSS Z Z"})                       # trailing
    assert any("not a skeleton" in p for p in cv.pboxes_problems("M", bad))


# ---- fitted devices (spec §18, kinds dc_fit / gain_fit): fit audit rules 1-14

def _fit_card(pol="n", w=8, l=1, model=None):
    return {"model": model or ("nfet_01v8" if pol == "n" else "pfet_01v8"), "pol": pol, "w": w, "l": l}


def _fit_file():
    """A fit file (parsed, exact Fractions) for two cards M1 (n) and M3 (p) that passes every rule."""
    from fractions import Fraction as Fr
    def dev(card, centre):
        return {"card": card, "centre": [Fr(x) for x in centre], "half": [Fr("0.015"), Fr("0.03"), Fr("0.015")],
                "c0": Fr("9.396446637934"), "c_g": Fr("157.808033164526"), "c_d": Fr("1.067552712326"),
                "c_b": Fr("33.482936736146"), "c_gg": Fr("964.249391721677"), "c_gd": Fr("15.40659964828"),
                "c_dd": Fr("-0.774983365863"), "c_gb": Fr("402.639110653486"), "c_db": Fr("3.21472381204"),
                "c_bb": Fr("50.538986748067"),
                "eps": [Fr("0.00526408"), Fr("1.351543548"), Fr("0.052850045"), Fr("0.319578553")],
                "fit_max": [Fr("0.004")] * 4, "refine_max": [Fr("0.004")] * 4,
                "holdout_max": [Fr("0.004166"), Fr("1.081"), Fr("0.04228"), Fr("0.2557")],
                "samples": {"fit": 75}, "fitted_quantity": "-i(Vd)",
                "derivative_evidence": ["@m[gm]", "@m[gds]", "@m[gmbs]"],
                "nonchannel": {k: Fr(0) for k in ("ib_pA", "ig_pA", "ibd_pA", "ibs_pA", "igidl_pA",
                                                  "igisl_pA", "igs_pA", "igd_pA", "igb_pA", "isub_pA")}
                | {"gbd_uS": Fr("0.000001"), "gbs_uS": Fr("0.000001")},
                "sign_test": {"diff_uA": Fr("0.000001"), "pass": True}}
    return {"corner": "tt", "temp_c": Fr(27), "ngspice": "ngspice-47", "model_lib": "/x/sky130.lib.spice",
            "model_sha256": "0" * 64, "band_factor": Fr("1.25"), "deck": "specs/net/d.sp",
            "deck_sha256": "a" * 64, "sim_prefix": "sky130_fd_pr__",
            "device": {"M1": dev(_fit_card("n", 8, 1), ["0.7045761", "0.4578126", "-0.1954239"]),
                       "M3": dev(_fit_card("p", 12, 1), ["1.1467635", "1.1467635", "0"])}}


_FIT_CARDS = [("M", "M1", ["A", "vcm", "P", "0", "nfet_01v8", "W=8", "L=1"]),
              ("M", "M3", ["A", "A", "vdd", "vdd", "pfet_01v8", "W=12", "L=1"]),
              ("V", "vdd", ["vdd", "0", "1.8"])]
_FIT_RG = {"fit": {"file": "specs/net/f.toml"}, "temperature": {"lo_c": 27, "hi_c": 27, "ref_c": 27},
           "process": {"n": {"mucox": [300, 300], "vt0": [0.425, 0.425], "eta": [0.2, 0.2]},
                       "p": {"mucox": [70, 70], "vt0": [0.525, 0.525], "eta": [0.2, 0.2]}},
           "spec": {"margin": 0.02, "d_min": 0.02, "triode_by_design": []},
           "models": {"nfet_01v8": {"pol": "n"}, "pfet_01v8": {"pol": "p"}}}
_FIT_TEXT = ("netlist: specs/net/d.sp sha256 " + "a" * 64 + "\n"
             "  rads := [(41 / 1000000 : Rat), (29 / 1000000 : Rat)]\n")


def test_cert_values_fit_rules_pass_and_print():
    cv = _cert_values()
    probs, note = cv.fit_rules(_fit_file(), _FIT_CARDS, _FIT_RG, _FIT_TEXT, "specs/net/f.toml")
    assert probs == [], probs
    assert "corner tt" in note and "not read by the fitted semantics: process slots n.mucox 300" in note
    assert "spec margin 0.02" in note and "isolation radii (V): 4.1e-05, 2.9e-05" in note


def test_cert_values_fit_rules_each_fails_closed():
    """Every rule of the fit audit checklist (2-8, 12-14) fails closed."""
    import copy
    from fractions import Fraction as Fr
    cv = _cert_values()

    def fails(needle, ft=None, rg=None, cards=None, text=None):
        p, _ = cv.fit_rules(ft or _fit_file(), cards or _FIT_CARDS, rg or _FIT_RG,
                            _FIT_TEXT if text is None else text, "specs/net/f.toml")
        assert any(needle in x for x in p), (needle, p)

    def ft_with(f):
        ft = _fit_file()
        f(ft)
        return ft
    rg = copy.deepcopy(_FIT_RG); del rg["fit"]
    fails("(rule 2)", rg=rg)
    fails("(rule 3)", ft=ft_with(lambda t: t["device"]["M1"].__setitem__("c0", Fr(1, 3))))
    fails("name no MOS card", ft=ft_with(lambda t: t["device"].__setitem__("MX", t["device"]["M1"])))
    fails("have no fit entry", ft=ft_with(lambda t: t["device"].pop("M3")))
    fails("(rule 5)", cards=_FIT_CARDS + [("M", "M1", _FIT_CARDS[0][2])])
    fails("(rule 6)", ft=ft_with(lambda t: t["device"]["M1"]["eps"].__setitem__(2, Fr(-1))))
    fails("d0 - hd > 0", ft=ft_with(lambda t: t["device"]["M1"]["centre"].__setitem__(1, Fr("0.02"))))
    rg = copy.deepcopy(_FIT_RG); rg["temperature"]["hi_c"] = 85
    fails("(rule 7)", rg=rg)
    rg = copy.deepcopy(_FIT_RG); rg["process"]["n"]["vt0"] = [0.4, 0.45]
    fails("(rule 8)", rg=rg)
    fails("exceeds a band", ft=ft_with(lambda t: t["device"]["M3"]["holdout_max"].__setitem__(0, Fr(1))))
    fails("without provenance ['band_factor']", ft=ft_with(lambda t: t.pop("band_factor")))
    fails("below 5/4", ft=ft_with(lambda t: t.__setitem__("band_factor", Fr(1))))
    fails("fitted_quantity", ft=ft_with(lambda t: t["device"]["M1"].pop("fitted_quantity")))
    fails("derivative_evidence", ft=ft_with(lambda t: t["device"]["M1"].__setitem__("derivative_evidence", ["gm"])))
    fails("no `nonchannel` table", ft=ft_with(lambda t: t["device"]["M1"].pop("nonchannel")))
    fails("|gbd| + |gbs|", ft=ft_with(lambda t: t["device"]["M1"]["nonchannel"].__setitem__("gbd_uS", Fr(1))))
    fails("no `sign_test", ft=ft_with(lambda t: t["device"]["M3"].pop("sign_test")))
    fails("does not pass", ft=ft_with(lambda t: t["device"]["M3"]["sign_test"].__setitem__("diff_uA", Fr(1))))


def test_cert_values_fit_polynomial_convention():
    """Rule 10: Lean's poly (cgg·x·x) and partials, from the printed table, equal the
    fit file's evaluator; a halved quadratic (the other convention) is caught."""
    cv = _cert_values()
    ft = _fit_file()
    F = ft["device"]["M1"]
    vals = list(F["centre"]) + list(F["half"]) + [F[k] for k in cv.FIT_MON] + list(F["eps"])
    q = lambda x: f"{x.numerator}/{x.denominator}"          # noqa: E731  (Lean's q)
    line = "[M1:[[" + ",".join(q(v) for v in vals) + "]]]"
    assert cv.fit_eval_problems(line, ft) == []
    vals[10] = vals[10] / 2                                  # cgg halved
    line = "[M1:[[" + ",".join(q(v) for v in vals) + "]]]"
    assert any("rule 10" in p for p in cv.fit_eval_problems(line, ft))


def test_cert_shape_fit_kinds_and_text_rules():
    ca = _cert_axioms()
    assert ca.kind_of("theorem gchecked : NetCheck.Dev.Fit.checkGCert fits netlist ranges spec gainSpec gcert = true :=") == "gain_fit"
    assert ca.kind_of("theorem checked : NetCheck.Dev.Fit.checkCertF fits netlist ranges spec cert = true :=") != "gain_fit"
    code = ('def netlist : NetCheck.Netlist 2 1 0 where\n'
            '  elems := [.mos "M1" (.named "fit") .n, .mos "M2" (.named "fit") .n]\n'
            'def spec : NetCheck.Spec 2 where\n  rads := [(1 / 1000 : Rat), (2 / 1000 : Rat)]\n')
    assert ca.fit_text_problems("F", code, code) == []
    short = code.replace(", (2 / 1000 : Rat)]", "]")
    assert any("rule 9" in p for p in ca.fit_text_problems("F", short, short))
    dup = code.replace('"M2"', '"M1"')
    assert any("rule 5" in p for p in ca.fit_text_problems("F", dup, dup))
    mp = code.replace("  elems :=", "  modelN := [.const 1]\n  elems :=")
    assert any("rule 8" in p for p in ca.fit_text_problems("F", mp, mp))
    assert "dc_fit" not in ca.KINDS
    # rule 11: the transfer-source rule runs for gain_fit (gainSpec declared)
    assert "gainSpec" in ca.DECLS["gain_fit"][0]
    g = ('def netlist : NetCheck.Netlist 2 1 0 where\n  rails := [(1, .ext 0)]\n'
         '  elems := []\ndef gainSpec : NetCheck.GainSpec 2 where\n  kind := .transfer 1 0\n')
    assert ca.source_index_problems("F", g, ca.DECLS["gain_fit"][0])


# ---- linearised stability (spec §19; kinds stab2, stab2_<model>)

def _stab_text(record="NetCheck.Dev.level1t", stable="Net.StableAt2 netlist p v stabSpec.sigma",
               sol="Net.IsDCSolution", msp="Net.MeetsSpec"):
    """A stability module built from Ota5Unity's netlist, ranges and spec (the shape stab_emit
    writes: `stabSpec`, `scert`, `stchecked`, `stab`)."""
    t = _module_text("Ota5Unity")
    head = t[:t.index("def cert : String")]
    return (head + "def stabSpec : NetCheck.StabSpec := ⟨(1000000 / 1 : Rat)⟩\n\n"
            'def scert : String := "NC6 4 10 6"\n\n'
            f"theorem stchecked : NetCheck.Dev.checkStabCert {record} netlist ranges spec "
            "stabSpec.sigma scert = true := by\n  native_decide\n\n"
            "theorem stab :\n    (∃ p : Net.Params 3, p.In ranges) ∧\n"
            "    ∀ p : Net.Params 3, p.In ranges → ∃ v : Fin 4 → ℝ,\n"
            f"      {sol} netlist p v ∧ {msp} netlist spec p v ∧\n"
            f"      (∀ v' : Fin 4 → ℝ, {sol} netlist p v' →\n"
            "        (∀ i, |v' i - v i| ≤ (spec.rad i : ℝ)) → v' = v) ∧\n"
            f"      {stable} :=\n"
            "  NetSound.checkStabCert_sound netlist ranges spec stabSpec.sigma scert stchecked\n\n"
            "end Ota5Unity\n")


def test_cert_shape_stab_kinds():
    ca = _cert_axioms()
    t = _stab_text()
    assert ca.kind_of(t) == "stab2" and ca.KINDS["stab2"] == ("stab", "stchecked")
    assert ca.shape_problems("Ota5Unity", t, "stab2") == []
    # states modules keep their kind (their lemma is `schecked`)
    assert ca.kind_of(_module_text("LatchStates")) == "states"
    # weakened or swapped conclusions, an unknown record, an extra definition
    _shape_fails(ca, "Ota5Unity", _stab_text(stable="True"), "")
    _shape_fails(ca, "Ota5Unity", t.replace("stabSpec.sigma scert = true", "0 scert = true"), "")
    assert ca.kind_of(_stab_text(record="NetCheck.Dev.foo")) == "stab2"
    _shape_fails(ca, "Ota5Unity", _stab_text(record="NetCheck.Dev.foo"), "")
    _shape_fails(ca, "Ota5Unity", t.replace("def scert", "def extra : Nat := 0\n\ndef scert"), "")
    # over a device model with a capacitance model: record, model and cap model pinned
    lin = _stab_text(record="NetCheck.Dev.level1lin",
                     stable="Net.StableAt2M Net.Dev.Level1Lin.model Net.Dev.Level1Lin.capModel "
                            "netlist p v stabSpec.sigma",
                     sol="Net.IsDCSolutionM Net.Dev.Level1Lin.model",
                     msp="Net.MeetsSpecM Net.Dev.Level1Lin.model")
    lin = lin.replace(".level1t ", '(.named "level1lin") ')
    assert ca.kind_of(lin) == "stab2_level1lin"
    assert ca.shape_problems("Ota5Unity", lin, "stab2_level1lin") == []
    _shape_fails(ca, "Ota5Unity", lin.replace("Level1Lin.capModel", "Level1Lin.capModel2"), "")


def test_cert_values_stab_spec(tmp_path):
    """`stabSpec` from the ranges file's [spec.stab] sigma_rad_s, exact; printed only when declared."""
    cv = _cert_values()
    assert cv.printer("stabSpec") == "stabSpec" and "def stabSpec (S : StabSpec)" in cv.LEAN_PRINTERS
    src = (ROOT / "specs" / "net" / "ota5_unity.toml").read_text()
    rg = tmp_path / "s.toml"
    rg.write_text(src + "\n[spec.stab]\nsigma_rad_s = 1.5e6\n")
    exp = cv.expected(ROOT / "specs" / "net" / "ota5_unity.sp", rg)
    assert exp["stabSpec"] == "sigma=1500000/1"
    rg.write_text(src)
    assert "stabSpec" not in cv.expected(ROOT / "specs" / "net" / "ota5_unity.sp", rg)


# ---- mismatch DC modules (kind dcxw: vtOff/betaOff, `Net.MeetsDiff`)

_WIN = "[⟨.free 2, .rail 0, (-1 / 50 : Rat), (1 / 50 : Rat)⟩]"


def _dcxw_text(wins=_WIN, offs=True, diff="Net.MeetsDiff netlist wins p v ∧ "):
    """A dcxw module from PtatDiode's text: `wins`, vt0/gain-factor offsets on the netlist,
    `checked` over checkCertXW and the dcx `dc` with the MeetsDiff conjunct."""
    t = _module_text("PtatDiode")
    if offs:
        t = t.replace("  diodes := [", "  vtOff := [(.ext 0)]\n  betaOff := [(.ext 0)]\n  diodes := [", 1)
    t = t.replace("def cert : String",
                  "def wins : List (NetCheck.DiffWin 7 1) :=\n  " + wins + "\n\ndef cert : String", 1)
    t = t.replace("NetCheck.Dev.checkCertX NetCheck.Dev.level1t NetCheck.Dev.shockleyDio netlist "
                  "ranges spec cert", "NetCheck.Dev.checkCertXW NetCheck.Dev.level1t "
                  "NetCheck.Dev.shockleyDio netlist ranges spec wins cert", 1)
    t = t.replace("netlist spec p v ∧\n", "netlist spec p v ∧\n      " + diff + "\n", 1)
    return t


def test_cert_shape_dcxw_kind_and_windows():
    ca = _cert_axioms()
    t = _dcxw_text()
    assert ca.kind_of(t) == "dcxw"
    assert ca.shape_problems("PtatDiode", t, "dcxw") == []
    # the MeetsDiff conjunct is required, exactly once, and nothing else may change
    _shape_fails(ca, "PtatDiode", _dcxw_text(diff=""), "")
    _shape_fails(ca, "PtatDiode", _dcxw_text(diff="True ∧ "), "")
    # trivial windows (diffwin review 3)
    _shape_fails(ca, "PtatDiode", _dcxw_text(wins="[]"), "empty")
    _shape_fails(ca, "PtatDiode", _dcxw_text(wins="[⟨.free 2, .free 2, (-1 / 50 : Rat), (1 / 50 : Rat)⟩]"), "a = b")
    _shape_fails(ca, "PtatDiode", _dcxw_text(wins="[⟨.gnd, .rail 0, (-1 / 50 : Rat), (1 / 50 : Rat)⟩]"), "no free terminal")
    _shape_fails(ca, "PtatDiode", _dcxw_text(wins="[⟨.free 2, .rail 3, (-1 / 50 : Rat), (1 / 50 : Rat)⟩]"), "past the netlist")
    _shape_fails(ca, "PtatDiode", _dcxw_text(wins="[⟨.free 2, .rail 0, (1 / 50 : Rat), (-1 / 50 : Rat)⟩]"), "hi < lo")
    _shape_fails(ca, "PtatDiode", _dcxw_text(wins="[⟨.free 9, .rail 0, (-1 / 50 : Rat), (1 / 50 : Rat)⟩]"), "no free terminal")


def test_cert_shape_offsets_only_on_the_x_semantics():
    """vtOff/betaOff/resx/diodes only in X kinds (diffwin review 2); betaOff needs Slot0Gain."""
    ca = _cert_axioms()
    dc = _module_text("Ota5Unity")
    for f in ("vtOff", "betaOff", "resx"):
        bad = dc.replace("  nodeNames :=", f"  {f} := [(.ext 0)]\n  nodeNames :=", 1)
        _shape_fails(ca, "Ota5Unity", bad, f"sets {f}")
    assert ca.X_MOS_MODEL["dcxw"] in ca.SLOT0GAIN_MODELS
    t = _dcxw_text()
    old = dict(ca.X_MOS_MODEL)
    try:
        ca.X_MOS_MODEL["dcxw"] = "Net.Dev.Other.model"
        _shape_fails(ca, "PtatDiode", t, "Slot0Gain")
    finally:
        ca.X_MOS_MODEL.clear()
        ca.X_MOS_MODEL.update(old)


_MM_RG = """
[temperature]
lo_c = -40
hi_c = 125
ref_c = 27
[process.n]
mucox = [270, 330]
vt0 = [0.40, 0.45]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.08
[process.p]
mucox = [63, 77]
vt0 = [0.50, 0.55]
eta = [0.15, 0.25]
kappa = 0.001
lambda0 = 0.10
[sources.vdd]
value = [1.75, 1.85]
[sources.vcm]
value = [0.80, 1.00]
[sources.iref]
value = [19, 21]
[spec]
margin = 0.02
d_min = 0.02
triode_by_design = []
[models]
nfet_01v8 = { pol = "n" }
pfet_01v8 = { pol = "p" }
[spec.offset]
a = "OUT"
b = "vcm"
max_v = 0.02
[mismatch]
avt_mv_um = { n = 5.0, p = 5.0 }
abeta_pct_um = { n = 1.0, p = 1.0 }
k = 3
devices = "all"
[devices.M1]
dvt0 = [-0.003750, 0.003750]
dbeta = [-0.007500, 0.007500]
[devices.M2]
dvt0 = [-0.003750, 0.003750]
dbeta = [-0.007500, 0.007500]
[devices.M3]
dvt0 = [-0.003062, 0.003062]
dbeta = [-0.006124, 0.006124]
[devices.M4]
dvt0 = [-0.003062, 0.003062]
dbeta = [-0.006124, 0.006124]
[devices.M5]
dvt0 = [-0.002652, 0.002652]
dbeta = [-0.005304, 0.005304]
[devices.MB1]
dvt0 = [-0.002652, 0.002652]
dbeta = [-0.005304, 0.005304]
"""


def test_cert_values_mismatch(tmp_path):
    """The Pelgrom ranges recomputed from the deck's sizes, the offsets per element, the window
    in words, and each rule failing closed."""
    cv = _cert_values()
    deck = ROOT / "specs" / "net" / "ota5_unity.sp"
    rg = tmp_path / "mm.toml"

    def exp(text):
        rg.write_text(text)
        return cv.expected(deck, rg)
    e = exp(_MM_RG)
    assert e["_mmproblems"] == [], e["_mmproblems"]
    assert e["wins"] == "[f2:r1:-1/50:1/50]"
    assert "vtOff=[e3,e5,e7,e9,e11,e13,c0/1] betaOff=[e4,e6,e8,e10,e12,e14,c0/1]" in e["netlist"].line
    assert "V(OUT) − V(vcm) (the rail of source vcm, 0.8–1 V) within ±20 mV" in e["_note"]
    assert "M3 (p, W·L = 12 µm²): vt0: e7 M3.dvt0 [-3.062, +3.062] mV = ±3·σ" in e["_note"]
    assert "not a σ or yield figure" in e["_note"] and "not an input-referred offset" in e["_note"]

    def fails(needle, old, new):
        assert _MM_RG.count(old) == 1, old
        probs = exp(_MM_RG.replace(old, new))["_mmproblems"]
        assert any(needle in p for p in probs), (needle, probs)
    fails("Pelgrom gives", "dvt0 = [-0.003062, 0.003062]\ndbeta = [-0.006124, 0.006124]\n[devices.M4]",
          "dvt0 = [-0.003, 0.003062]\ndbeta = [-0.006124, 0.006124]\n[devices.M4]")
    fails("degenerate", "[devices.MB1]\ndvt0 = [-0.002652, 0.002652]", "[devices.MB1]\ndvt0 = [0, 0]")
    fails("outside ±50 %", "[devices.MB1]\ndvt0 = [-0.002652, 0.002652]\ndbeta = [-0.005304, 0.005304]",
          "[devices.MB1]\ndvt0 = [-0.002652, 0.002652]\ndbeta = [-0.6, 0.6]")
    fails("a = b", 'b = "vcm"', 'b = "OUT"')
    fails("neither end", 'a = "OUT"', 'a = "vdd"')
    fails("not in the [mismatch] record's devices", 'devices = "all"', 'devices = ["M1", "M2", "M3", "M4", "M5"]')
    fails("hand-entered offset ranges are refused", "[mismatch]\navt_mv_um = { n = 5.0, p = 5.0 }\nabeta_pct_um = { n = 1.0, p = 1.0 }\nk = 3\ndevices = \"all\"\n", "")
    # a shared parameter is listed with its readers; an unread [params] variable fails
    shared = _MM_RG.replace('devices = "all"', 'devices = ["M1", "M2", "M3", "M4", "M5"]').replace(
        "[devices.MB1]\ndvt0 = [-0.002652, 0.002652]\ndbeta = [-0.005304, 0.005304]\n", "")
    e = exp(shared.replace("[mismatch]", "[params]\npm = [-0.001, 0.001]\nunused = [-1, 1]\n[mismatch]")
            + "[devices.MB1]\ndvt0 = \"pm\"\n")
    assert any("unused is read by no device" in p for p in e["_mmproblems"]), e["_mmproblems"]
    assert "parameter pm read by MB1.vt0" in e["_note"]
    # with a [mismatch] record a parameter shared by two (device, key) readers is refused: the
    # readers' offsets would be equal, so their pair would have no mismatch
    e = exp(shared.replace("[mismatch]", "[params]\npm = [-0.001, 0.001]\n[mismatch]")
            + "[devices.MB1]\ndvt0 = \"pm\"\ndbeta = \"pm\"\n")
    assert any("mismatch parameter pm is read by MB1.vt0, MB1.β" in p for p in e["_mmproblems"]), \
        e["_mmproblems"]
    two = _MM_RG.replace("[devices.M2]\ndvt0 = [-0.003750, 0.003750]",
                         "[devices.M2]\ndvt0 = \"pin\"")
    assert two.count('dvt0 = "pin"') == 1, "fixture changed"
    two = two.replace("[devices.M1]\ndvt0 = [-0.003750, 0.003750]", "[devices.M1]\ndvt0 = \"pin\"")
    assert two.count('dvt0 = "pin"') == 2, "fixture changed"
    e = exp(two.replace("[mismatch]", "[params]\npin = [-0.003750, 0.003750]\n[mismatch]"))
    assert any("mismatch parameter pin is read by M1.vt0, M2.vt0" in p for p in e["_mmproblems"]), \
        e["_mmproblems"]


# ---- closed-loop bandwidth and peaking (spec §20; kinds bw2, bw2_<model>)

_BWSPEC = ("def bwSpec : NetCheck.BWSpec 4 3 where\n  src := 1\n  out := 2\n"
           "  f := (100000 / 1 : Rat)\n  a := (7080 / 10000 : Rat)\n  b := (11220 / 10000 : Rat)\n\n")


def _bw_text(bwspec=_BWSPEC, bw="Net.MeetsBW2 netlist p v bwSpec.src bwSpec.out (bwSpec.f : ℝ) "
             "bwSpec.a bwSpec.b"):
    """A bandwidth module from the stability fixture (Ota5Unity's netlist): `bwSpec`, `bcert`,
    `bchecked` over checkBWCert, `bw` = the stab conjuncts ∧ MeetsBW2."""
    t = _stab_text()
    t = t.replace('def scert : String := "NC6 4 10 6"\n\n', bwspec + 'def bcert : String := "NC7 4"\n\n')
    t = t.replace("theorem stchecked : NetCheck.Dev.checkStabCert NetCheck.Dev.level1t netlist ranges "
                  "spec stabSpec.sigma scert", "theorem bchecked : NetCheck.Dev.checkBWCert "
                  "NetCheck.Dev.level1t netlist ranges spec stabSpec.sigma bwSpec bcert")
    t = t.replace("theorem stab :", "theorem bw :")
    t = t.replace("Net.StableAt2 netlist p v stabSpec.sigma :=",
                  "Net.StableAt2 netlist p v stabSpec.sigma ∧\n      " + bw + " :=")
    return t.replace("checkStabCert_sound netlist ranges spec stabSpec.sigma scert stchecked",
                     "checkBWCert_sound netlist ranges spec stabSpec.sigma bwSpec bcert bchecked")


def test_cert_shape_bw_kind():
    ca = _cert_axioms()
    t = _bw_text()
    assert ca.kind_of(t) == "bw2" and ca.KINDS["bw2"] == ("bw", "bchecked")
    assert ca.shape_problems("Ota5Unity", t, "bw2") == []
    # MeetsBW2 alone, swapped arguments, no stability conjunct
    _shape_fails(ca, "Ota5Unity", _bw_text(bw="True"), "")
    _shape_fails(ca, "Ota5Unity", _bw_text(bw="Net.MeetsBW2 netlist p v bwSpec.src bwSpec.out "
                                              "(bwSpec.f : ℝ) bwSpec.b bwSpec.a"), "")
    _shape_fails(ca, "Ota5Unity", t.replace("Net.StableAt2 netlist p v stabSpec.sigma ∧\n", "", 1), "")
    # the refusals on the text: a ≤ 0, a > 1, b < 1, f ≤ 0, out not a free node, src not a source
    for old, new, needle in (("a := (7080", "a := (0", "not positive"),
                             ("a := (7080 / 10000", "a := (10001 / 10000", "> 1"),
                             ("b := (11220", "b := (9999", "< 1"),
                             ("f := (100000", "f := (-1", "not positive"),
                             ("out := 2", "out := 4", "not a free node"),
                             ("src := 1", "src := 7", "not the value of a rail"),
                             ("BWSpec 4 3", "BWSpec 4 2", "BWSpec 4 2")):
        _shape_fails(ca, "Ota5Unity", _bw_text(bwspec=_BWSPEC.replace(old, new)), needle)
    _shape_fails(ca, "Ota5Unity", _bw_text(bwspec=_BWSPEC.replace("  src := 1\n  out := 2\n",
                                                                  "  out := 2\n  src := 1\n")),
                 "generated `where` literal")


def test_cert_values_bw_spec(tmp_path):
    cv = _cert_values()
    assert cv.printer("bwSpec") == "bwSpec" and "def bwSpec {n nx : Nat}" in cv.LEAN_PRINTERS
    deck = ROOT / "specs" / "net" / "ota5_unity.sp"
    src = (ROOT / "specs" / "net" / "ota5_unity.toml").read_text()
    rg = tmp_path / "bw.toml"
    bw = ('\n[spec.stab]\nsigma_rad_s = 1e6\n[spec.bw]\nsource = "vcm"\nout = "OUT"\nf_hz = 1e5\n'
          'droop_db = 3\npeak_db = 1\n')

    def exp(extra):
        rg.write_text(src + extra)
        return cv.expected(deck, rg)
    e = exp(bw)
    assert e["_bwproblems"] == []
    # a = ceil(10^(-3/20)·1e4)/1e4 = 7080/1e4 (10^(-0.15) = 0.70794…), b = floor(10^(1/20)·1e4)/1e4
    assert e["bwSpec"] == "src=1 out=2 f=100000/1 a=177/250 b=561/500"
    for needle in ("from source vcm to node OUT", "f = 100000 Hz", "a = 177/250 (-2.9993 dB",
                   "b = 561/500 (+0.9999 dB", "σ = 1e+06 rad/s",
                   "relative to the DC gain |H(0)| of the same transfer at the same operating point"):
        assert needle in e["_note"], (needle, e["_note"])
    for old, new, needle in (('peak_db = 1\n', 'peak_db = 1\nextra = 2\n', "extra ['extra']"),
                             ('droop_db = 3\n', '', "missing ['droop_db']"),
                             ('source = "vcm"', 'source = "OUT"', "not a source"),
                             ('out = "OUT"', 'out = "vdd"', "not a free node"),
                             ('f_hz = 1e5', 'f_hz = 0', "not positive"),
                             ('droop_db = 3', 'droop_db = -1', "≥ 0")):
        probs = exp(bw.replace(old, new))["_bwproblems"]
        assert any(needle in p for p in probs), (needle, probs)
    probs = exp(bw.replace("[spec.stab]\nsigma_rad_s = 1e6\n", ""))["_bwproblems"]
    assert any("without [spec.stab]" in p for p in probs), probs
    # exact rounding at a boundary: 0 dB gives a = b = 1 exactly; 20 dB peaking gives b = 10
    e = exp(bw.replace("droop_db = 3", "droop_db = 0").replace("peak_db = 1", "peak_db = 20"))
    assert e["bwSpec"].endswith("a=1/1 b=10/1")
    # the emitter's values: 2.5 dB peaking gives 2667/2000
    assert exp(bw.replace("peak_db = 1", "peak_db = 2.5"))["bwSpec"].endswith("b=2667/2000")
    # the printed value is refused outside the ruled ranges, whatever the ranges file says
    assert cv.bw_value_problems("M", "src=1 out=2 f=1/1 a=3/2 b=1/1")
    assert cv.bw_value_problems("M", "src=1 out=2 f=0/1 a=1/2 b=2/1")
    assert cv.bw_value_problems("M", "src=1 out=2 f=1/1 a=1/2 b=1/2")
    assert cv.bw_value_problems("M", "src=1 out=2 f=1/1 a=1/2 b=3/2") == []


# ---- gain with per-device offsets (spec §16.9; kinds gainx, gainx_loop)

_GX = "Net.level1tModel Net.Dev.Shockley.model"


def _gainx_text(transfer=True, src=1, srcfree=None, offs="  vtOff := [(.ext 0), (.const 0)]\n"):
    """A gain-with-offsets module from Ota5UnityGain's text."""
    t = _module_text("Ota5UnityGain")
    if transfer:
        t = t.replace('  kind := .loop "M2"', f"  kind := .transfer {src} 2", 1)
    t = t.replace("  nodeNames :=", offs + "  nodeNames :=", 1)
    t = t.replace("NetCheck.checkGCert netlist ranges spec gainSpec gcert",
                  "NetCheck.Dev.checkGCertX NetCheck.Dev.level1t netlist ranges spec gainSpec gcert", 1)
    t = t.replace("Net.IsDCSolution netlist", f"Net.IsDCSolutionX {_GX} netlist")
    t = t.replace("Net.MeetsSpec netlist", f"Net.MeetsSpecX {_GX} netlist")
    t = t.replace("Net.MeetsGain netlist gainSpec p v", f"Net.MeetsGainX {_GX} netlist gainSpec p v")
    t = t.replace("checkGCert_sound_nonvacuous netlist", "checkGCertX_soundM_nonvacuous "
                  "NetSound.level1tContract netlist")
    if transfer:
        lemma = srcfree or f"theorem srcfree : netlist.offUses {src} = false :=\n  by decide\n"
        t = t.replace("\nend Ota5UnityGain", "\n" + lemma + "\nend Ota5UnityGain")
    return t


def test_cert_shape_gainx_kinds():
    ca = _cert_axioms()
    t = _gainx_text()
    assert ca.kind_of(t) == "gainx"
    assert ca.shape_problems("Ota5UnityGain", t, "gainx") == []
    # the emitter writes a docstring before srcfree
    doc = _gainx_text(srcfree="/-- The source vcm occurs in no offset. -/\ntheorem srcfree : "
                      "netlist.offUses 1 = false :=\n  by decide\n")
    assert ca.shape_problems("Ota5UnityGain", doc, "gainx") == []
    lp = _gainx_text(transfer=False)
    assert ca.kind_of(lp) == "gainx_loop"
    assert ca.shape_problems("Ota5UnityGain", lp, "gainx_loop") == []
    # srcfree: required for a transfer gain, about the gain's source, by decide
    _shape_fails(ca, "Ota5UnityGain", _gainx_text(srcfree="\n"), "theorems")
    _shape_fails(ca, "Ota5UnityGain", _gainx_text(srcfree="theorem srcfree : netlist.offUses 0 = "
                                                  "false :=\n  by decide\n"), "external parameter 0")
    _shape_fails(ca, "Ota5UnityGain", _gainx_text(srcfree="theorem srcfree : netlist.offUses 1 = "
                                                  "false :=\n  by native_decide\n"), "by decide")
    # resx and diodes refused; offsets need a Slot0Gain model; the gain conjunct is MeetsGainX
    for f in ("resx", "diodes"):
        _shape_fails(ca, "Ota5UnityGain", _gainx_text(offs=f"  {f} := []\n"), f"sets {f}")
    _shape_fails(ca, "Ota5UnityGain", t.replace(f"Net.MeetsGainX {_GX} netlist gainSpec p v",
                                                "Net.MeetsGain netlist gainSpec p v"), "")
    assert ca.X_MOS_MODEL["gainx"] in ca.SLOT0GAIN_MODELS
    # the axiom audit: gain on gchecked's native axiom; srcfree on the three standard ones
    std = "propext, Classical.choice, Quot.sound"
    out = (f"'M.gain' depends on axioms: [{std}, M.gchecked._native.native_decide.ax_1_1]\n"
           f"'M.srcfree' depends on axioms: [{std}]\n")
    assert ca.check(out, ["M"], {"M": ca.KINDS["gainx"]}) == []
    bad = out.replace(f"'M.srcfree' depends on axioms: [{std}]",
                      f"'M.srcfree' depends on axioms: [{std}, M.srcfree._native.native_decide.ax_1_1]")
    assert ca.check(bad, ["M"], {"M": ca.KINDS["gainx"]})


def test_cert_values_srcfree_recomputed():
    cv = _cert_values()
    net = lambda vt, beta: f"nodes=[A] x vtOff={vt} betaOff={beta} resx=0 diodes=[]"
    assert cv.srcfree_value_problems("M", net("[e3,c0/1]", "[]"), "transfer 1 2 inverting=false min=1/1") == []
    probs = cv.srcfree_value_problems("M", net("[(e3+(c1/2*e1)),c0/1]", "[]"),
                                      "transfer 1 2 inverting=false min=1/1")
    assert probs and "vtOff[0]" in probs[0]
    assert cv.srcfree_value_problems("M", net("[]", "[(e4*e1)]"), "transfer 1 2 inverting=false min=1/1")


def test_cert_values_polynomials():
    cv = _cert_values()
    names = {"s": 5, "d": 6}
    assert cv.poly_of_expr("s + d", names) == cv.poly_of_pex("(e5+e6)") == cv.poly_of_pex("(e6+e5)")
    assert cv.poly_of_expr("s + d + s*d", names) == cv.poly_of_pex("((e5+e6)+(e5*e6))")
    assert cv.poly_of_expr("2*(s - 0.5)", names) == cv.poly_of_pex("((c2/1*e5)-c1/1)")
    assert cv.poly_of_expr("-s", names) == cv.poly_of_pex("(c0/1-e5)")
    p = cv.poly_of_expr("s*d - 3*s + 1", names)
    assert cv.poly_of_pex(cv._pex1(p)) == p
    with pytest.raises(ValueError):
        cv.poly_of_expr("s / 2", names)
    with pytest.raises(ValueError):
        cv.poly_of_expr("t + 1", names)


def test_cert_values_sizing(tmp_path):
    """Sizing: W ranges in µm, the scope note, ±50 %, and with mismatch
    the Pelgrom bound over the sizing box (smallest W for vt0 and a relative δβ; largest W for
    an additive δβ)."""
    cv = _cert_values()
    deck = ROOT / "specs" / "net" / "ota5_unity.sp"
    rg = tmp_path / "sz.toml"
    base = _MM_RG.replace("[spec.offset]\na = \"OUT\"\nb = \"vcm\"\nmax_v = 0.02\n", "")
    head, _, _ = base.partition("[mismatch]")

    def exp(text):
        rg.write_text(text)
        return cv.expected(deck, rg)
    # sizing only: M1 (W = 8 µm) as 8·(1 + s), s ∈ [-0.25, 0.25]
    e = exp(head + "[params]\ns = [-0.25, 0.25]\n[sizing]\nparams = [\"s\"]\n"
            "[devices.M1]\ndbeta = \"s\"\n")
    assert e["_mmproblems"] == [], e["_mmproblems"]
    assert "M1 sized by s (width): W = 8·(1 + s) µm in [6, 10] µm, L = 1 µm fixed" in e["_note"]
    assert "0.5–1.5× nominal" in e["_note"] and "capacitances at nominal W" in e["_note"]
    assert "DC only" in e["_note"] and "not a σ or yield" not in e["_note"]
    assert "betaOff=[e3,c0/1" in e["netlist"].line
    # outside ±50 %; read through vt0; two sizing variables; an unknown form
    for txt, needle in (("[params]\ns = [-0.6, 0.25]\n[sizing]\nparams = [\"s\"]\n[devices.M1]\ndbeta = \"s\"\n", "outside"),
                        ("[params]\ns = [-0.25, 0.25]\n[sizing]\nparams = [\"s\"]\n[devices.M1]\ndvt0 = \"s\"\n", "through betaOff only"),
                        ("[params]\ns = [-0.25, 0.25]\n[sizing]\nparams = [\"s\"]\n[devices.M1]\ndbeta = \"2*s\"\n", "not a sizing form")):
        probs = exp(head + txt)["_mmproblems"]
        assert any(needle in p for p in probs), (needle, probs)
    with pytest.raises(ValueError):
        exp(head + "[params]\ns = [-0.25, 0.25]\n[sizing]\nparams = [\"t\"]\n")
    # sizing with mismatch on M1 (n, W·L = 8 µm², A_vt 5 mV·µm, A_β 1 %·µm, k = 3)
    import math as _m
    from fractions import Fraction as F
    rec = "[mismatch]\navt_mv_um = { n = 5.0, p = 5.0 }\nabeta_pct_um = { n = 1.0, p = 1.0 }\nk = 3\ndevices = [\"M1\"]\n"
    bvt = cv._ceil_sqrt_to(F(3) ** 2 * F(5, 1000) ** 2 / (2 * F(8) * F(3, 4)), cv.MM_STEP)  # W_min = 6
    bmul = cv._ceil_sqrt_to(F(3) ** 2 * F(1, 100) ** 2 / (2 * F(8) * F(3, 4)), cv.MM_STEP)
    badd = cv._ceil_sqrt_to(F(3) ** 2 * F(1, 100) ** 2 * F(5, 4) / (2 * F(8)), cv.MM_STEP)
    q = lambda x: float(x)
    for form, expr, bb in (("multiplicative", "s + d + s*d", bmul),):
        txt = (head + f"[params]\ns = [-0.25, 0.25]\nd = [{-q(bb)}, {q(bb)}]\n[sizing]\nparams = [\"s\"]\n"
               + rec + f"[devices.M1]\ndvt0 = [{-q(bvt)}, {q(bvt)}]\ndbeta = \"{expr}\"\n")
        e = exp(txt)
        assert e["_mmproblems"] == [], (form, e["_mmproblems"])
        assert f"M1 sized by s ({form})" in e["_note"]
        assert "smallest W" in e["_note"]
        assert "not a σ or yield figure" in e["_note"]
        # the nominal-W bound is too small for vt0 over the sizing box
        nom = cv._ceil_sqrt_to(F(3) ** 2 * F(5, 1000) ** 2 / (2 * F(8)), cv.MM_STEP)
        probs = exp(txt.replace(f"dvt0 = [{-q(bvt)}, {q(bvt)}]", f"dvt0 = [{-q(nom)}, {q(nom)}]"))["_mmproblems"]
        assert any("smallest W of the sizing box" in p for p in probs), probs
    # the additive form is refused with sizing; the combined interval ±1/2
    txt = (head + f"[params]\ns = [-0.25, 0.25]\nd = [{-q(badd)}, {q(badd)}]\n[sizing]\nparams = [\"s\"]\n"
           + rec + f"[devices.M1]\ndvt0 = [{-q(bvt)}, {q(bvt)}]\ndbeta = \"s + d\"\n")
    probs = exp(txt)["_mmproblems"]
    assert any("additive form s + δ is refused" in p for p in probs), probs
    txt = (head + "[params]\ns = [-0.5, 0.5]\nd = [-0.01, 0.01]\n[sizing]\nparams = [\"s\"]\n"
           + "[devices.M1]\ndbeta = \"s + d + s*d\"\n")
    probs = exp(txt)["_mmproblems"]
    assert any("dbeta over the box" in p and "outside ±50 %" in p for p in probs), probs
    assert bmul > cv._ceil_sqrt_to(F(3) ** 2 * F(1, 100) ** 2 / (2 * F(8)), cv.MM_STEP)
