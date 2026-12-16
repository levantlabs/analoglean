"""Certificate audits of the PVT-box kind (dc_fitpvt / gain_fitpvt; spec §18.8):
the shape audit (scripts/check_cert_axioms.py: kind, templates, the variable fit-table
definitions, the card tag, the model lists, imports, the library), and the value audit
(scripts/check_cert_values.py: the table against the fit file, the deck binding, rules A5-A7).
The module is the generator's own (`prove.lean_pvt_body` and `prove.header` on the one-card
fixture of test_fitpvt.py); Lean's printed lines are stood in for by the audit's expected lines
(the Lean side of the dump is exercised in acceptance)."""
import hashlib
import importlib.util
import re

import pytest

from conftest import ROOT
from net import check, netlist, prove, ranges
from tests.net.test_fitpvt import DECK
from tests.net.test_prove_fitpvt import setup_ev


def _script(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


ca, cv = _script("check_cert_axioms"), _script("check_cert_values")


def _sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


@pytest.fixture(autouse=True)
def _repo_root(tmp_path, monkeypatch):
    """The fixture's inputs live in `tmp_path`, which stands for the repository root (the PVT
    kind refuses inputs outside it); the value audit resolves header paths against it."""
    monkeypatch.setattr(cv, "ROOT", tmp_path)


def module(tmp_path, deck=DECK, gain=False):
    """(module text, deck, ranges) of the generator's PVT-box module over the fixture of
    test_prove_fitpvt.py (`setup_ev`)."""
    net, rg = setup_ev(tmp_path, deck=deck)
    claim = check.Claim(windows={nd: ((1, 2), (3, 2)) for nd in net.nodes},
                        isolation={nd: (1, 1000) for nd in net.nodes})
    body = prove.lean_pvt_body("PvtFix", net, rg, claim, "NC1 1 1 1 L", gain=gain)
    text = prove.header(tmp_path / "d.sp", tmp_path / "r.toml", "test", body,
                        extra=prove.pvt_header(rg)) + body
    return text, tmp_path / "d.sp", tmp_path / "r.toml"


# ------------------------------------------------------------------ shape audit

def test_templates_are_the_generators():
    """The audit's templates are `prove.pvt_statement` (and the checked lemmas prove writes),
    written out in the audit so that it imports no generator code."""
    for kind, gain in (("dc_fitpvt", False), ("gain_fitpvt", True)):
        thm = "gain" if gain else "dc"
        want = " ".join(prove.pvt_statement("{N}", "{NX}", gain).split())
        assert ca.STATEMENTS[kind][thm] == want, kind
    assert ca.kind_of("theorem checked : NetCheck.Dev.FitPVT.checkCertC fits netlist ranges "
                      "spec cert = true :=") == "dc_fitpvt"
    assert ca.kind_of("theorem gchecked : NetCheck.Dev.FitPVT.checkGCertC fits netlist ranges "
                      "spec gainSpec gcert = true :=") == "gain_fitpvt"
    assert ca.KINDS["dc_fitpvt"] == ("dc", "checked")
    assert ca.KINDS["gain_fitpvt"] == ("gain", "gchecked")


def test_generated_module_passes_the_shape_audit(tmp_path):
    text, _, _ = module(tmp_path)
    assert ca.kind_of(text) == "dc_fitpvt"
    assert ca.binder_problems("PvtFix", text) == []
    assert ca.shape_problems("PvtFix", text, "dc_fitpvt") == []
    assert ca.decl_names(text) == {"netlist", "ranges", "spec", "fits", "cert", "fit0",
                                   "fit0_g0", "fit0_d0", "fit0_b0", "fit0_t0", "fit0_t1",
                                   "fit0_t2"}
    m, _, defs, thms, extra = ca.elab_entry("PvtFix", text)
    assert defs == sorted(ca.decl_names(text)) and thms == ["checked", "dc"] and extra == []


def _shape(text):
    return ca.shape_problems("PvtFix", text, "dc_fitpvt")


def test_wrong_tag_is_refused(tmp_path):
    text, _, _ = module(tmp_path)
    for tag in ('(.named "fit")', ".level1t", '(.named "level1lin")'):
        bad = text.replace('(.named "fitpvt")', tag, 1)
        assert any('model tag is not (.named "fitpvt")' in p for p in _shape(bad)), tag


def test_extra_definition_is_refused(tmp_path):
    text, _, _ = module(tmp_path)
    helper = text.replace("\ndef fits :", "\ndef helper : Nat := 1\n\ndef fits :", 1)
    assert any("['helper'] are neither" in p for p in _shape(helper))
    # a definition of the generated form that nothing reads, or a fit nothing names
    for extra in ("def fit0_t3 : NetCheck.CPoly := []", "def fit7_g0 : NetCheck.CPoly := []"):
        bad = text.replace("\ndef fits :", f"\n{extra}\n\ndef fits :", 1)
        assert any("nothing reads" in p for p in _shape(bad)), extra
    # a missing one (a term the fit names but the module does not declare)
    gone = re.sub(r"^def fit0_t2 : .*\n\n", "", text, count=1, flags=re.M)
    assert gone != text and any("not declared" in p for p in _shape(gone))
    # a fixed definition twice
    twice = text.replace("\ndef fits :", "\ndef spec : Nat := 1\n\ndef fits :", 1)
    assert _shape(twice)


@pytest.mark.parametrize("old,new", [
    ("Net.MeetsWindowsFC netlist spec fits p v ∧", "Net.MeetsWindowsFC netlist spec fits p v ∨"),
    ("∀ D : Net.DevFamP,", "∃ D : Net.DevFamP,"),
    ("(∃ D, Net.FitsAllFP", "(∃ D : Net.DevFamP, Net.FitsAllFP"),
    ("→ v' = v", "→ v' = v'"),
    ("checkCertC fits netlist ranges spec cert = true", "checkCertC fits netlist ranges spec cert = false"),
])
def test_statement_one_token_off_is_refused(tmp_path, old, new):
    text, _, _ = module(tmp_path)
    assert old in text
    bad = text.replace(old, new, 1)
    assert any("the statement is not the dc_fitpvt form" in p for p in _shape(bad)), (old, new)


def test_model_lists_ext_or_const_only(tmp_path):
    text, _, _ = module(tmp_path)
    m = re.search(r"^  modelN := (.*)$", text, re.M)
    assert m and "(.ext 2)" in m.group(1)
    for bad in ("[(.ext 2), x]", "[NetCheck.SrcVal.ext 2]", "[(.ext 9)]"):
        t = text.replace(m.group(0), f"  modelN := {bad}", 1)
        assert any("modelN" in p for p in _shape(t)), bad
    t = re.sub(r"^  modelP := .*\n", "", text, count=1, flags=re.M)
    assert any("`modelP` is not a one-line literal" in p for p in _shape(t))


def test_rads_and_unique_names_rules_apply(tmp_path):
    text, _, _ = module(tmp_path)
    short = re.sub(r"^  rads := \[.*\]$", "  rads := []", text, count=1, flags=re.M)
    assert any("rule 9" in p for p in _shape(short))


def test_imports_pinned(tmp_path):
    text, _, _ = module(tmp_path)
    bad = text.replace("import AnalogLean.Net.Dev.FitPVTSound\n",
                       "import AnalogLean.Net.Dev.FitPVTSound\nimport Mathlib\n", 1)
    assert any("imports" in p for p in _shape(bad))


def test_module_goes_in_the_sharded_library(tmp_path):
    (tmp_path / "AnalogLeanCerts.lean").write_text("import AnalogLeanCerts.A\n")
    (tmp_path / "AnalogLeanCertsSharded.lean").write_text("import AnalogLeanCerts.B\n")
    kinds = {"A": "dc_fitpvt", "B": "gain_fitpvt", "C": "dc"}
    probs = ca.library_problems(["A", "B", "C"], kinds, root=tmp_path)
    assert len(probs) == 1 and probs[0].startswith("A: a dc_fitpvt module must be imported by "
                                                    "AnalogLeanCertsSharded.lean")


# ------------------------------------------------------------------ value audit

@pytest.fixture
def no_library(monkeypatch):
    """The library rules (A1-A12 by gen/net/audit_pvt.py with PDK_ROOT) are not exercised by the
    fixture, whose fit file names no real library."""
    monkeypatch.setattr(cv, "pvt_library_problems", lambda *a: [])


def _values(text, deck, rg):
    exp = cv.expected(deck, rg, text)
    defs = sorted(ca.decl_names(text))
    lines = {d: (exp[d].line if callable(exp[d]) else exp[d])
             for d in defs if cv.printer(d, defs) and d in exp}
    return exp, defs, lines


def _audit(text, lines, defs):
    out = "".join(f"AUDIT-VAL PvtFix.{d} {v}\n" for d, v in lines.items())
    return cv.problems(["PvtFix"], out, {"PvtFix": text}, {"PvtFix": defs})


def test_values_of_the_generated_module_pass(tmp_path, no_library, monkeypatch):
    text, deck, rg = module(tmp_path)
    monkeypatch.setattr(cv, "header_inputs", lambda t: (deck, rg))
    exp, defs, lines = _values(text, deck, rg)
    assert set(lines) == {"netlist", "ranges", "spec", "fits"}
    assert cv.printer("fits", defs) == "fitsC" and cv.printer("fits", ["fits"]) == "fits"
    assert exp["_pvtproblems"] == []
    assert lines["fits"].startswith("[M1:[coords=[T:6313/20:165/2,e2:0/1:1/1] g0=[[0,0]:7/10,")
    assert "modelN=[e2] modelP=[c0/1]" in exp["netlist"].line
    assert _audit(text, lines, defs) == []
    # the dump prints the FitTableC printer and its helpers for this module only
    dump = cv.lean_dump([("PvtFix", defs)])
    assert "AuditVal.fitsC PvtFix.fits" in dump and "def fitC " in dump
    assert "def fitC " not in cv.lean_dump([("Other", ["fits", "netlist"])])


def test_tampered_table_value_is_caught(tmp_path, no_library, monkeypatch):
    text, deck, rg = module(tmp_path)
    monkeypatch.setattr(cv, "header_inputs", lambda t: (deck, rg))
    _, defs, lines = _values(text, deck, rg)
    for old, new in (("]:20/1,", "]:21/1,"), ("eps=1/100:", "eps=1/50:"), ("e2:0/1:1/1", "e2:0/1:2/1"),
                     ("1.0.0=", "0.1.0=")):
        assert old in lines["fits"], old
        bad = dict(lines, fits=lines["fits"].replace(old, new, 1))
        assert any(p.startswith("PvtFix.fits: the module's value differs") for p in
                   _audit(text, bad, defs)), old


def test_n_device_reading_a_p_only_coordinate_is_caught(tmp_path, no_library, monkeypatch):
    text, deck, rg = module(tmp_path)
    monkeypatch.setattr(cv, "header_inputs", lambda t: (deck, rg))
    _, defs, lines = _values(text, deck, rg)
    # the module side: the n list reads an external the fit file records as read by p only
    bad = dict(lines, netlist=lines["netlist"].replace("modelP=[c0/1]", "modelP=[e2]"))
    assert any(p.startswith("PvtFix.netlist: the module's value differs")
               for p in _audit(text, bad, defs))
    # the inputs side: the fit file says montecarlo.spice reads lv for p only, but the n card's
    # fit reads it and the ranges file ranges it in the n list
    text2 = _after(text, tmp_path / "f.toml", lambda f: f.replace('read_by = "n"', 'read_by = "p"'))
    exp2 = cv.expected(deck, rg, text2)
    assert any(p.startswith("A5: M1 (n) reads coordinate lv") for p in exp2["_pvtproblems"])
    assert any(p.startswith("A5: lv is read by 'p'") for p in exp2["_pvtproblems"])


def _after(text, path, change):
    """`change` the input file after the module was written (the generator refuses the changed
    inputs itself); the module's fit-file pin follows the file, as a stale-but-repinned module's
    would."""
    old = _sha(path)
    path.write_text(change(path.read_text()))
    return text.replace(old, _sha(path))


def test_deck_binding_and_multiplicity(tmp_path, no_library):
    text, deck, rg = module(tmp_path)
    text = _after(text, tmp_path / "f.toml", lambda f: f.replace("w = 7,", "w = 8,"))
    assert any("card M1 records" in p for p in cv.expected(deck, rg, text)["_pvtproblems"])
    text, deck, rg = module(tmp_path)
    text = _after(text, deck, lambda d: d.replace("W=7 L=1", "W=7 L=1 m=2"))
    probs = cv.expected(deck, rg, text)["_pvtproblems"]
    assert any(p.startswith("A7: M1 has m = 2") for p in probs)
    assert any("deck_sha256 is not the deck's" in p for p in probs)


def test_fit_file_pin_and_binding(tmp_path, no_library):
    text, deck, rg = module(tmp_path)
    (tmp_path / "f.toml").write_text((tmp_path / "f.toml").read_text() + "\n# edited\n")
    with pytest.raises(ValueError, match="sha256 differs from the header's"):
        cv.expected(deck, rg, text)
    text, deck, rg = module(tmp_path)
    text = _after(text, tmp_path / "f.toml",
                  lambda f: re.sub(r'deck_sha256 = "\w+"', 'deck_sha256 = "' + "0" * 64 + '"', f))
    assert any("deck_sha256 is not the deck's" in p
               for p in cv.expected(deck, rg, text)["_pvtproblems"])


def test_library_rules_without_pdk_are_not_a_pass(tmp_path, monkeypatch):
    monkeypatch.delenv("PDK_ROOT", raising=False)
    probs = cv.pvt_library_problems(tmp_path / "d.sp", tmp_path / "r.toml")
    assert len(probs) == 1 and "PDK_ROOT is not set" in probs[0] and "environment variable" in probs[0]


def test_gain_module_passes_and_loop_break_rule(tmp_path, no_library):
    """The gain kind on the generator's gain module (loop broken at the fixture's one card)."""
    text, deck, rg = module(tmp_path)
    (tmp_path / "r.toml").write_text((tmp_path / "r.toml").read_text().replace(
        "triode_by_design = []\n", "triode_by_design = []\n[spec.gain]\nbreak = \"M1.g\"\n"
        "min = 1\n"))
    rgl = ranges.load(tmp_path / "r.toml")
    net = netlist.load(deck, models=rgl.models)
    claim = check.Claim(windows={nd: ((1, 2), (3, 2)) for nd in net.nodes},
                        isolation={nd: (1, 1000) for nd in net.nodes})
    body = prove.lean_pvt_body("PvtFix", net, rgl, claim, "NC2 1 1 1 L", gain=True)
    gtext = prove.header(deck, tmp_path / "r.toml", "test", body,
                         extra=prove.pvt_header(rgl)) + body
    assert ca.kind_of(gtext) == "gain_fitpvt"
    assert ca.shape_problems("PvtFix", gtext, "gain_fitpvt") == []
    bad = gtext.replace("Net.MeetsGainFP netlist gainSpec D p v", "Net.MeetsGainFP netlist gainSpec D p v'", 1)
    assert any("not the gain_fitpvt form" in p for p in ca.shape_problems("PvtFix", bad, "gain_fitpvt"))
    exp = cv.expected(deck, tmp_path / "r.toml", gtext)
    assert exp["_pvtproblems"] == [] and exp["gainSpec"].startswith("loop M1 ")
    # the loop-break device with a parallel copy: refused by the audit on the deck
    twin = deck.read_text().replace("M1 G G 0 0 nfet_01v8 W=7 L=1\n",
                                    "M1 G G 0 0 nfet_01v8 W=7 L=1\nM2 G G 0 0 nfet_01v8 W=7 L=1\n")
    deck.write_text(twin)
    probs = cv.expected(deck, tmp_path / "r.toml", gtext)["_pvtproblems"]
    assert any("A7: the loop-break device M1 has parallel copies" in p for p in probs)


def test_acceptance_fitpvt_class_is_not_a_point_module():
    """A fitpvt module has its own cross-check class, never `cli sample` or
    `spicecheck` as a point module: the sampled step runs gen/net/audit_pvt.py (A1-A12, failing
    without PDK_ROOT), the ngspice step gen/net/xcheck_pvt.py (per-leaf ngspice audit)."""
    import subprocess
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    fn = lambda name: re.search(rf"^{name}\(\) \{{\n.*?^\}}\n", script, re.M | re.S).group(0)
    for k in ("dc_fitpvt", "gain_fitpvt", "gain_fitpvts_8"):
        r = subprocess.run(["bash", "-c", fn("xcheck_class") + 'xcheck_class "$1"', "x", k],
                           capture_output=True, text=True, timeout=60)
        assert r.stdout.strip() == "fitpvt", k
    arm = lambda step: fn(step).split("      fitpvt)\n")[1].split(";;")[0]
    for step in ("certs_sampled", "certs_spice"):
        assert "gen.net.cli" not in arm(step), step
    assert '"$PY" -m gen.net.audit_pvt' in arm("certs_sampled")
    assert "PDK_ROOT is not set" in arm("certs_sampled") and "bad=1" in arm("certs_sampled")
    assert '"$PY" -m gen.net.xcheck_pvt "$f" --mode fast --jobs 3 || bad=1' in arm("certs_spice")


# ------------------------------------------------------------------ sharded gain module

_EMPTY = "(NetCheck.GTree.leaf ⟨[], [], [], [], []⟩ ⟨[], [], []⟩)"


def gain_body(tmp_path):
    module(tmp_path)
    (tmp_path / "r.toml").write_text((tmp_path / "r.toml").read_text().replace(
        "triode_by_design = []\n", "triode_by_design = []\n[spec.gain]\nbreak = \"M1.g\"\n"
        "min = 1\n"))
    rgl = ranges.load(tmp_path / "r.toml")
    net = netlist.load(tmp_path / "d.sp", models=rgl.models)
    claim = check.Claim(windows={nd: ((1, 2), (3, 2)) for nd in net.nodes},
                        isolation={nd: (1, 1000) for nd in net.nodes})
    return prove.lean_pvt_body("PvtSh", net, rgl, claim, "NC2 1 1 1 L", gain=True)


def sharded(tmp_path):
    """A sharded PVT-box gain module in the form gen/net/prove.py write_pvt_shards writes (Base,
    two parts split at T = 300 K, final), from the generator's unsharded gain module text."""
    body = gain_body(tmp_path)
    head = body[:body.index("/-- The gain certificate")]
    imports = "".join(f"import {m}\n" for m in ca.PVT_SHARD_BASE_IMPORTS)
    base = imports + head[head.index("\nnamespace "):] + "end PvtSh\n"
    boxes = ["(NetCheck.lowerBox (NetCheck.rootBox ranges) 6 (300000000000000))",
             "(NetCheck.upperBox (NetCheck.rootBox ranges) 6 (300000000000000))"]
    parts = [f"import AnalogLeanCerts.PvtSh.Base\n\nnamespace PvtSh\n\n"
             f'def part_{i} : String := "NC2 1 1 1 L"\n\n'
             f"def ptree_{i} : NetCheck.GTree := (NetCheck.parseGCert part_{i}).getD {_EMPTY}\n\n"
             f"theorem pchecked_{i} : NetCheck.Dev.FitPVT.checkGTree fits netlist spec gainSpec "
             f"(NetCheck.Parse.maxSplits - 1) ptree_{i} {boxes[i]} = true := by\n  native_decide\n\n"
             "end PvtSh\n" for i in range(2)]
    thm = body[body.index("theorem gain :"):body.rindex("end PvtSh")]
    thm = thm[:thm.index(":=\n")] + (":=\n  NetSound.FitPVT.checkCoverGain_soundC fits netlist "
                                     "ranges spec gainSpec tree joined\n")
    final = ("import AnalogLeanCerts.PvtSh.Part0\nimport AnalogLeanCerts.PvtSh.Part1\n\n"
             "namespace PvtSh\n\n"
             "def tree : NetCheck.GTree :=\n"
             "  (NetCheck.GTree.split 6 (300000000000000) ptree_0 ptree_1)\n\n"
             "theorem split_0 : NetCheck.splitOk (NetCheck.rootBox ranges) 6 (300000000000000) "
             "= true := by\n  native_decide\n\n"
             "theorem conds : NetCheck.JoinFitPVT.coverCondsGain fits netlist ranges spec gainSpec "
             "= true := by\n  native_decide\n\n"
             "theorem joined : NetCheck.Dev.FitPVT.checkCoverGain fits netlist ranges spec gainSpec "
             "tree = true :=\n  NetCheck.JoinFitPVT.coverGain conds\n"
             "    (NetCheck.JoinFitPVT.gtree_split split_0 pchecked_0 pchecked_1)\n\n"
             + thm + "\nend PvtSh\n")
    d = tmp_path / "AnalogLeanCerts" / "PvtSh"
    d.mkdir(parents=True)
    rgl = ranges.load(tmp_path / "r.toml")
    hdr = lambda b: prove.header(tmp_path / "d.sp", tmp_path / "r.toml", "test", b,
                                 extra=prove.pvt_header(rgl))
    (d / "Base.lean").write_text(hdr(base) + base)
    for i, p in enumerate(parts):
        (d / f"Part{i}.lean").write_text(hdr(p) + p)
    cert = "NC2 1 1 1 L"
    (d / "cert.nc2").write_bytes(cert.encode())
    pin = f"certificate: PvtSh/cert.nc2 sha256 {hashlib.sha256(cert.encode()).hexdigest()}\n"
    full = hdr(final).replace("body-sha256:", pin + "body-sha256:", 1) + final
    (tmp_path / "AnalogLeanCerts" / "PvtSh.lean").write_text(full)
    return tmp_path


def _sh(root):
    return ca.module_text("PvtSh", root)


def test_sharded_module_passes(tmp_path):
    root = sharded(tmp_path)
    text = _sh(root)
    kind = ca.kind_of(text)
    assert kind == "gain_fitpvts_2"
    assert ca.kind_of((root / "AnalogLeanCerts" / "PvtSh.lean").read_text()) == kind
    assert ca.sharded_file_problems("PvtSh", root) == []
    assert ca.binder_problems("PvtSh", text) == []
    assert ca.shape_problems("PvtSh", text, kind) == []
    # pin (1): the final theorem is the unsharded gain template
    assert ca.STATEMENTS[kind]["gain"] == ca.STATEMENTS["gain_fitpvt"]["gain"]


def test_sharded_axioms_are_the_parts_splits_and_conds_only(tmp_path):
    """Pin (2): `gain` rests on the three standard axioms plus exactly one native axiom of
    each pchecked_i, split_j and conds of this module."""
    kind = ca.kind_of(_sh(sharded(tmp_path)))
    lem = ["pchecked_0", "pchecked_1", "split_0", "conds"]
    std = "propext, Classical.choice, Quot.sound"
    nat = lambda xs, m="PvtSh": ", ".join(f"{m}.{x}._native.native_decide.ax_1_1" for x in xs)
    ok = f"'PvtSh.gain' depends on axioms: [{std}, {nat(lem)}]"
    assert ca.check(ok, ["PvtSh"], {"PvtSh": ca.KINDS[kind]}) == []
    for bad in (f"'PvtSh.gain' depends on axioms: [{std}, {nat(lem[:-1])}]",
                f"'PvtSh.gain' depends on axioms: [{std}, {nat(lem)}, {nat(['checked'], 'Other')}]",
                f"'PvtSh.gain' depends on axioms: [{std}, {nat(lem)}, sorryAx]",
                f"'PvtSh.gain' depends on axioms: [{std}, {nat(lem + ['pchecked_0'])}]"):
        assert ca.check(bad, ["PvtSh"], {"PvtSh": ca.KINDS[kind]}), bad


@pytest.mark.parametrize("where,old,new,msg", [
    ("Part1.lean", "(NetCheck.upperBox (NetCheck.rootBox", "(NetCheck.lowerBox (NetCheck.rootBox",
     "pchecked_1: not the check of ptree_1 on its box"),
    ("Part0.lean", "maxSplits - 1", "maxSplits - 2", "pchecked_0: not the check"),
    ("PvtSh.lean", "ptree_0 ptree_1)", "ptree_1 ptree_0)", "names the parts [1, 0]"),
    ("PvtSh.lean", "splitOk (NetCheck.rootBox ranges) 6 (300000000000000)",
     "splitOk (NetCheck.rootBox ranges) 5 (300000000000000)", "split_0: not `splitOk`"),
    ("Part0.lean", "(NetCheck.parseGCert part_0).getD", "(NetCheck.parseGCert part_1).getD",
     "`ptree_0` is not"),
    ("PvtSh.lean", "checkCoverGain fits netlist ranges spec gainSpec tree = true :=",
     "checkCoverGain fits netlist ranges spec gainSpec ptree_0 = true :=", "joined"),
    ("PvtSh.lean", "Net.MeetsGainFP netlist gainSpec D p v", "Net.MeetsGainFP netlist gainSpec D p v'",
     "gain: the statement is not"),
])
def test_sharded_module_tampers_are_caught(tmp_path, where, old, new, msg):
    root = sharded(tmp_path)
    p = root / "AnalogLeanCerts" / ("PvtSh" if where != "PvtSh.lean" else "") / where
    t = p.read_text()
    assert old in t, old
    p.write_text(t.replace(old, new, 1))
    text = _sh(root)
    probs = ca.shape_problems("PvtSh", text, ca.kind_of(text))
    assert any(msg in x for x in probs), probs


def test_sharded_module_file_set_and_imports(tmp_path):
    root = sharded(tmp_path)
    base = root / "AnalogLeanCerts" / "PvtSh" / "Base.lean"
    base.write_text(base.read_text().replace("import NetCheck.JoinFitPVT\n", "", 1))
    assert any("Base.lean: imports" in p for p in ca.sharded_file_problems("PvtSh", root))
    (root / "AnalogLeanCerts" / "PvtSh" / "Extra.lean").write_text("")
    assert any("holds" in p for p in ca.sharded_file_problems("PvtSh", root))


def test_sharded_certificate_pin(tmp_path, monkeypatch):
    """Pin (3): the final file pins `<Name>/cert.nc2` by sha256 (shape audit: the file set, the
    one pin line, the bytes), and the value audit has Lean print whether `tree` is the parse of
    that file; anything but `true` fails."""
    root = sharded(tmp_path)
    assert ca.sharded_file_problems("PvtSh", root) == []
    cert = root / "AnalogLeanCerts" / "PvtSh" / "cert.nc2"
    # the Lean expression the dump evaluates names the module's tree and the file's text
    monkeypatch.setattr(cv, "ROOT", root)
    ev = cv.treecert_eval("PvtSh")
    assert ev.startswith('#eval IO.println ("AUDIT-VAL PvtSh.treecert " ++ toString (decide '
                         '(PvtSh.tree = ((NetCheck.parseGCert "NC2 1 1 1 L").getD')
    assert "AuditVal" not in ev and "PvtSh.treecert" in cv.lean_dump(
        [("PvtSh", ["tree", "part_0", "netlist"])])
    text = _sh(root)
    defs = sorted(ca.decl_names(text))
    lines = lambda v: f"AUDIT-VAL PvtSh.treecert {v}\n"
    probs = lambda v: [p for p in cv.problems(["PvtSh"], lines(v), {"PvtSh": text},
                                              {"PvtSh": defs}) if ".treecert" in p]
    assert probs("true") == []
    assert any("is not the parse of the pinned certificate" in p for p in probs("false"))
    # a changed certificate file: the shape audit and the value audit both refuse it
    cert.write_bytes(b"NC2 1 1 1 L ")
    assert any("sha256 differs" in p for p in ca.sharded_file_problems("PvtSh", root))
    assert any("sha256 differs" in p for p in probs("true"))
    assert "treecert none" in cv.treecert_eval("PvtSh")
    # a missing file, a missing or doubled pin line
    cert.unlink()
    assert any("holds" in p or "does not exist" in p for p in ca.sharded_file_problems("PvtSh", root))
    final = root / "AnalogLeanCerts" / "PvtSh.lean"
    t = final.read_text()
    line = next(x for x in t.split("\n") if x.startswith("certificate: "))
    final.write_text(t.replace(line + "\n", "", 1))
    assert any("0 `certificate:" in p for p in ca.sharded_file_problems("PvtSh", root))
    final.write_text(t.replace(line, line + "\n" + line, 1))
    assert any("2 `certificate:" in p for p in ca.sharded_file_problems("PvtSh", root))


def test_pvt_audit_calls_take_the_evidence_beside_the_fit_file():
    """Rule A11 reads the evidence logs from `<name>_evidence/` beside `<name>_fit.toml`
    (audit_pvt.evidence_dir) when no --evidence is given: the value audit and acceptance call
    audit_pvt without --evidence, and every committed PVT fit file has that directory with the
    three logs A11 reads."""
    import inspect
    assert "--evidence" not in inspect.getsource(cv.pvt_library_problems)
    acc = (ROOT / "scripts" / "acceptance.sh").read_text()
    calls = [ln for ln in acc.splitlines() if "-m gen.net.audit_pvt" in ln]
    assert calls and not any("--evidence" in ln for ln in calls), calls
    fits = sorted((ROOT / "specs" / "net").glob("*_pvt_fit.toml"))
    for fit in fits:
        ev = fit.with_name(fit.name[:-len("_fit.toml")] + "_evidence")
        for log in ("holdcountB.log", "directB.log", "cornerB_k3.log"):
            assert (ev / log).is_file(), (fit.name, log)
