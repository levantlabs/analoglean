"""Kernel sign-off (gen/net/signoff.py): reading modules and the files it writes. Running Lean on
them is the acceptance smoke step (`signoff` of `Ota5Unity`), not a test here."""
import pathlib
import re
import subprocess

import pytest

from net import signoff

CERTS = signoff.ROOT / "AnalogLeanCerts"


@pytest.mark.parametrize("name,kind,thm", [
    ("Ota5Unity", "dc", "dc"),
    ("Ota5UnityLam", "dc", "dc"),
    ("Ota5UnityGain", "gain", "gain"),
    ("Ota5UnityTf", "gain", "gain"),
    ("Ota5Open", "forced", "gain"),
])
def test_read_module(name, kind, thm):
    n, k, defs, tree = signoff.read_module(CERTS / f"{name}.lean")
    assert (n, k, signoff.KINDS[k][2]) == (name, kind, thm)
    assert defs.startswith("def netlist")
    assert not re.search(r"^def (g|f)?cert", defs, re.M)
    assert "String" not in defs and "theorem" not in defs
    assert ("def solveSpec" in defs) == (kind == "forced")
    assert ("def gainSpec" in defs) == (kind != "dc")
    assert tree[0] == "split"


def test_ota5_unity_files(tmp_path):
    name, kind, defs, tree = signoff.read_module(CERTS / "Ota5Unity.lean")
    steps, n = signoff.write_files(tmp_path, name, kind, defs, tree, 16)
    assert n == 34
    assert steps == ["Signoff.Base", "Signoff.Shard0", "Signoff.Shard1", "Signoff.Shard2",
                     "Signoff.Join", "Signoff.Final"]
    d = tmp_path / "Signoff"
    nodes = signoff.nodes_of(tree)
    assert len(nodes) == 2 * 34 - 1
    base = (d / "Base.lean").read_text()
    assert base.count("def bx_") == len(nodes)
    assert "def bx_r : NetCheck.Box := NetCheck.rootBox ranges" in base
    shards = "".join((d / f"Shard{k}.lean").read_text() for k in range(3))
    assert shards.count("decide +kernel") == 34
    assert "native_decide" not in shards and "sorry" not in shards
    join = (d / "Join.lean").read_text()
    assert join.count("theorem ok_") == len(nodes)
    assert "NetCheck.Join.cover hSg hP hR ok_r" in join
    final = (d / "Final.lean").read_text()
    assert "theorem dc : type_of% Ota5Unity.dc :=" in final
    assert "#print axioms Signoff.dc" in final


def test_forced_files_use_forced_root(tmp_path):
    name, kind, defs, tree = signoff.read_module(CERTS / "Ota5Open.lean")
    signoff.write_files(tmp_path, name, kind, defs, tree, 16)
    d = tmp_path / "Signoff"
    assert "NetCheck.forcedRoot ranges solveSpec" in (d / "Base.lean").read_text()
    join = (d / "Join.lean").read_text()
    assert "NetCheck.Join.coverForced hSg hGm hP hR hS ok_r" in join
    assert "NetCheck.checkForcedLeaf netlist spec gainSpec solveSpec bx_" in \
        (d / "Shard0.lean").read_text()


def test_slice_writes_no_join(tmp_path):
    name, kind, defs, tree = signoff.read_module(CERTS / "Ota5UnityGain.lean")
    steps, n = signoff.write_files(tmp_path, name, kind, defs, tree, 2, slice_k=3)
    assert steps == ["Signoff.Base", "Signoff.Shard0", "Signoff.Shard1"]
    assert n == 60


def test_axioms_line():
    out = "x\n'Signoff.dc' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    assert signoff.axioms_line(out, "dc") == signoff.AXIOMS_OK
    out2 = "'Signoff.gain' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]"
    assert signoff.axioms_line(out2, "gain") != signoff.AXIOMS_OK
    assert signoff.axioms_line("nothing", "dc") is None
    wrapped = ("'Signoff.count' depends on axioms: [propext,\n Classical.choice,\n"
               " CmosLatchStates.schecked._native.native_decide.ax_1_1,\n Quot.sound]\nnext\n")
    got = signoff.axioms_line(wrapped, "count")
    assert got.startswith("[propext, Classical.choice, CmosLatchStates.schecked._native")
    assert got.endswith("Quot.sound]") and got != signoff.AXIOMS_OK


def test_unknown_module_is_refused(tmp_path):
    p = tmp_path / "Foo.lean"
    p.write_text("namespace Foo\n")
    with pytest.raises(signoff.SignoffError):
        signoff.read_module(p)


def test_work_dir_rules(tmp_path, capsys):
    mod = str(CERTS / "Ota5Unity.lean")
    (tmp_path / "x").write_text("")
    assert signoff.main([mod, "--work", str(tmp_path)]) == 1          # not empty, no --resume
    assert "not empty" in capsys.readouterr().err
    empty = tmp_path / "w"
    assert signoff.main([mod, "--work", str(empty), "--resume"]) == 1  # nothing to resume
    (empty).mkdir()
    (empty / "stamp.txt").write_text("other module\n")
    assert signoff.main([mod, "--work", str(empty), "--resume"]) == 1
    assert "holds no sign-off" in capsys.readouterr().err


# ------------------------------------------------------------------ --staged

def _staged(tmp_path, name, k):
    path = CERTS / f"{name}.lean"
    n_, kind, defs, tree = signoff.read_module(path)
    net, rg = signoff.module_inputs(path)
    lits = signoff.stage_literals(net, rg, kind, tree)
    steps, n = signoff.write_files(tmp_path, n_, kind, defs, tree, 16, slice_k=k, lits=lits)
    return kind, steps, lits, tmp_path / "Signoff"


def test_staged_dc_files(tmp_path):
    kind, steps, lits, d = _staged(tmp_path, "Ota5Unity", 2)
    assert steps == ["Signoff.Base", "Signoff.Lits0", "Signoff.Shard0S1", "Signoff.Shard0S2",
                     "Signoff.Shard0S3", "Signoff.Shard0S5", "Signoff.Shard0"]
    assert len(lits) == 34
    for st in ("S1", "S2", "S3", "S5"):
        text = (d / f"Shard0{st}.lean").read_text()
        assert text.count("decide +kernel") == 2 and text.startswith("import Signoff.Lits0")
    lits_text = (d / "Lits0.lean").read_text()
    assert "def b2_0 : List (List Int) := [[" in lits_text and "def rho_1 : List Int" in lits_text
    shard = (d / "Shard0.lean").read_text()
    assert "NetCheck.Join.leaf_of_parts S1_0 S2_0 S3_0 S5_0" in shard
    assert "decide" not in shard


def test_staged_values_are_the_check_leaf_values(tmp_path):
    from net import check
    kind, steps, lits, d = _staged(tmp_path, "Ota5Unity", 1)
    net, rg = signoff.module_inputs(CERTS / "Ota5Unity.lean")
    _, _, _, tree = signoff.read_module(CERTS / "Ota5Unity.lean")
    t, box, path = tree, check.root_box(net, rg), "r"
    while t[0] == "split":                      # the first leaf: always the lower child
        box = list(box); box[t[1]] = (box[t[1]][0], t[2]); t, path = t[3], path + "0"
    mos = [e.name for e in net.mos]
    from net import vectors
    leaf = check.Leaf(box=box, c0=t[1], S=t[2], C=t[3], w=t[4],
                      regions={nm: vectors.REGION_NAME[x] for nm, x in zip(mos, t[5])})
    res = check.check_leaf(net, rg, leaf)
    assert res.ok and res.B2 == lits[path]["B2"] and res.rho2 == lits[path]["rho2"]


def test_staged_gain_and_forced_files(tmp_path):
    kind, steps, lits, d = _staged(tmp_path / "g", "Ota5UnityGain", 1)
    assert kind == "gain" and "Signoff.Shard0S4" in steps and "Signoff.Shard0S6" in steps
    assert "NetCheck.Join.gleaf_of_parts" in (d / "Shard0.lean").read_text()
    assert all("Bg2" in v and "Rg3" in v for v in lits.values())
    kind, steps, lits, d = _staged(tmp_path / "f", "Ota5Open", 1)
    assert kind == "forced" and [s for s in steps if "Shard0S" in s] == \
        [f"Signoff.Shard0S{j}" for j in range(1, 6)]
    s1 = (d / "Shard0S1.lean").read_text()
    assert "NetCheck.offsetOk solveSpec" in s1 and "NetCheck.fTube netlist solveSpec" in s1
    assert "NetCheck.Join.fleaf_of_parts S1_0 S2_0 S3_0 S4_0 S5_0" in (d / "Shard0.lean").read_text()


# ------------------------------------------------------------------ UGF kind

def test_ugf_module_and_files(tmp_path):
    name, kind, defs, tree = signoff.read_module(CERTS / "Ota5UnityUgf.lean")
    assert (kind, signoff.KINDS[kind][2]) == ("ugf", "ugf")
    assert "def ugfSpec" in defs and "ucert" not in defs
    leaves = [t for _, t, _ in signoff.nodes_of(tree) if t[0] == "leaf"]
    assert len(leaves) == 60 and sum(len(t[9]) for t in leaves) == 1295
    steps, n = signoff.write_files(tmp_path, name, kind, defs, tree, 16, slice_k=1,
                                   slices_per_file=8)
    d = tmp_path / "Signoff"
    ws = leaves[0][9]
    n_files = -(-(len(ws) + 1) // 8)
    assert steps == (["Signoff.Base", "Signoff.Lits0", "Signoff.Shard0G"]
                     + [f"Signoff.Shard0U{c}" for c in range(n_files)] + ["Signoff.Shard0"])
    assert f"def ws0 : List Nat := [{', '.join(map(str, ws))}]" in (d / "Lits0.lean").read_text()
    u = "".join((d / f"Shard0U{c}.lean").read_text() for c in range(n_files))
    assert u.count("decide +kernel") == len(ws) + 1
    assert f"(NetCheck.capC netlist) 0 {ws[0]} = true" in u
    shard = (d / "Shard0.lean").read_text()
    assert shard.count("NetCheck.Join.slicesPass_cons") == len(ws)
    assert "NetCheck.Join.uleaf_of_parts" in shard and "G_0" in shard


def test_ugf_full_files_staged(tmp_path):
    path = CERTS / "Ota5UnityUgf.lean"
    name, kind, defs, tree = signoff.read_module(path)
    net, rg = signoff.module_inputs(path)
    lits = signoff.stage_literals(net, rg, kind, tree)
    steps, n = signoff.write_files(tmp_path, name, kind, defs, tree, 16, lits=lits)
    d = tmp_path / "Signoff"
    assert "Signoff.Shard0S4" in steps and "Signoff.Join" in steps
    join = (d / "Join.lean").read_text()
    assert "NetCheck.Join.coverUgf hSg hGm hP hS hR ok_r" in join and "NetCheck.UTree" in join
    final = (d / "Final.lean").read_text()
    assert 'NetSound.checkCoverUgf_sound netlist ranges spec gainSpec ugfSpec "M2" rfl tr_r' in final
    assert "theorem ugf : type_of% Ota5UnityUgf.ugf :=" in final
    assert "NetCheck.Join.gleaf_of_parts" in (d / "Shard0.lean").read_text()


# ------------------------------------------------------------------ guards (no Lean)

@pytest.mark.parametrize("bad", ["set_option maxHeartbeats 0 in\n", "#eval 1\n",
                                 "macro \"x\" : term => `(1)\n", "attribute [simp] foo\n"])
def test_banned_words_in_definitions_are_refused(tmp_path, bad):
    src = (CERTS / "Ota5Unity.lean").read_text()
    p = tmp_path / "Ota5Unity.lean"
    p.write_text(src.replace("def ranges :", bad + "def ranges :", 1))
    with pytest.raises(signoff.SignoffError, match="refusing"):
        signoff.read_module(p)


def test_malformed_records_abort(tmp_path):
    (tmp_path / "timings.tsv").write_text("Signoff.Final\t1.0\t1\t[propext]\n")
    with pytest.raises(signoff.SignoffError, match="malformed"):
        signoff._load_records(tmp_path)


def test_slice_exit_is_distinct():
    assert signoff.SLICE_EXIT not in (0, 1, 3)


# ---- states modules (spec §14 v1, §14.14 v2): files only; no Lean here

@pytest.mark.parametrize("name,kind,leaves", [
    ("LatchStates", "states", 1024),
    ("CmosLatchStates", "states2", 607),
])
def test_states_files(tmp_path, name, kind, leaves):
    n, k, defs, text = signoff.read_module(CERTS / f"{name}.lean")
    assert (n, k, signoff.KINDS[k][2]) == (name, kind, "states")
    assert "def box" in defs and "def windows" in defs and "scert" not in defs
    net, rg, tree = signoff.states_tree(CERTS / f"{name}.lean", text, kind)
    steps, nl = signoff.states_write_files(tmp_path, n, k, defs, net, rg, tree, 64)
    assert nl == leaves
    n_sh = -(-leaves // 64)
    assert steps == (["Signoff.Base"] + [f"Signoff.Shard{i}" for i in range(n_sh)]
                     + ["Signoff.Join", "Signoff.Final"])
    d = tmp_path / "Signoff"
    nodes = signoff.states_nodes(tree)
    assert len(nodes) == 2 * leaves - 1
    base = (d / "Base.lean").read_text()
    assert base.count("def bx_") == len(nodes) and ("def spS" in base) == (kind == "states")
    assert "def wF : List (List NetCheck.States.Iv) := windows.map fun w => " \
        "w.map NetCheck.States.ivFix" in base
    shards = "".join((d / f"Shard{i}.lean").read_text() for i in range(n_sh))
    assert shards.count("decide +kernel") == leaves
    assert shards.count("theorem leafOk") == leaves
    leaf = ("NetCheck.States.checkSLeaf netlist spS wF bF bx_" if kind == "states"
            else "NetCheck.States.checkSLeaf2 netlist wF bF bx_")
    assert shards.count(leaf) == leaves
    assert "native_decide" not in shards and "sorry" not in shards
    sfx = "2" if kind == "states2" else ""
    join = (d / "Join.lean").read_text()
    assert join.count("theorem ok_") == len(nodes)
    assert join.count(f"NetCheck.JoinStates.stree{sfx}_split") == leaves - 1
    assert f"NetCheck.JoinStates.states{sfx}_cover hS ok_r" in join
    assert "NetCheck.States.structOk netlist ranges box windows = true" in join
    final = (d / "Final.lean").read_text()
    assert f"theorem states : type_of% {name}.states :=" in final
    assert f"NetSound.States.checkStates{sfx}_sound netlist ranges box windows tr_r covered" in final
    assert f"theorem count : type_of% {name}.count := by" in final
    assert "Net.AllStates.ncard states hp" in final
    assert "#print axioms Signoff.states\n#print axioms Signoff.count" in final


def test_states_tree_is_the_certificate():
    """The tree the shards carry is the module's own certificate (re-encoded byte for byte)."""
    from net import states, states_v2
    for name, kind, mod in (("LatchStates", "states", states),
                            ("CmosLatchStates", "states2", states_v2)):
        _, _, _, text = signoff.read_module(CERTS / f"{name}.lean")
        net, rg, tree = signoff.states_tree(CERTS / f"{name}.lean", text, kind)
        assert mod.to_text(tree, net, rg).split() == text.split()


def test_states_slice_and_staged(tmp_path, capsys):
    n, k, defs, text = signoff.read_module(CERTS / "CmosLatchStates.lean")
    net, rg, tree = signoff.states_tree(CERTS / "CmosLatchStates.lean", text, k)
    steps, nl = signoff.states_write_files(tmp_path / "a", n, k, defs, net, rg, tree, 4, slice_k=8)
    assert steps == ["Signoff.Base", "Signoff.Shard0", "Signoff.Shard1"] and nl == 607
    rc = signoff.main([str(CERTS / "CmosLatchStates.lean"), "--staged", "--work",
                       str(tmp_path / "b")])
    assert rc == 1 and "--staged is not available for states" in capsys.readouterr().err


@pytest.mark.parametrize("name,needle", [
    ("BetaMultDead", "a dead-state module (spec §15)"),
    ("Miller2UnityPmCox", "a phase-margin module"),
    ("Ota5UnityUgfCox", "an S2 UGF module"),
    ("Miller2UnityUgfCox", "an S2 UGF module"),
])
def test_unsupported_kinds_are_refused_clearly(name, needle):
    with pytest.raises(signoff.SignoffError, match=re.escape(needle)):
        signoff.read_module(CERTS / f"{name}.lean")


def test_every_module_on_disk_is_read_or_refused_clearly():
    """Every committed module is either a kind `signoff` handles, with the audit's kind (S1 UGF
    `ugf`, states `states`/`states2`, …), or one of the refused kinds, never the generic
    error."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("ca", signoff.ROOT / "scripts" /
                                                  "check_cert_axioms.py")
    ca = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ca)
    handled = {"dc", "gain", "forced", "ugf", "states", "states2", "gain_fit", "stab2", "dcx",
               "dcxw", "gainx"}
    for p in sorted(CERTS.glob("*.lean")):
        audit = ca.kind_of(p.read_text())
        if audit == "gainx_loop":         # a loop gain with offsets: signoff kind gainx
            assert signoff.read_module(p)[1] == "gainx", p.name
        elif audit in handled:
            assert signoff.read_module(p)[1] == audit, p.name
        elif audit in ca.DEV_MODELS and audit.split("_")[0] in ("dc", "gain", "forced", "ugf"):
            # over a device-model record: `<kind>dev` (a dead-state module of any model is
            # refused: it is already kernel-only; S2 UGF, PM and crossover are refused as for
            # the reference model)
            assert signoff.read_module(p)[1] == audit.split("_")[0] + "dev", (p.name, audit)
        else:
            with pytest.raises(signoff.SignoffError) as e:
                signoff.read_module(p)
            assert "no `checked`" not in str(e.value), (p.name, audit)


def test_dev_module_writes_generic_files(tmp_path):
    """A DC module over a device-model record (`Ota5UnityLin`, record `level1lin`): leaves by
    `NetCheck.Dev.checkLeaf`, the tree by NetCheck/JoinDev.lean, `Final` by the contract read
    from the module."""
    path = CERTS / "Ota5UnityLin.lean"
    name, kind, defs, tree = signoff.read_module(path)
    assert kind == "dcdev"
    dev = signoff.dev_info(path)
    assert dev == ("NetCheck.Dev.level1lin", "NetCheck.Dev.Level1Lin", "NetSound.level1linContract")
    steps, n = signoff.write_files(tmp_path, name, kind, defs, tree, 16, dev=dev)
    d = tmp_path / "Signoff"
    assert "import NetCheck.Dev.Level1Lin" in (d / "Base.lean").read_text()
    assert "NetCheck.Dev.checkLeaf NetCheck.Dev.level1lin netlist bx_" in \
        (d / "Shard0.lean").read_text()
    join = (d / "Join.lean").read_text()
    assert "import NetCheck.JoinDev" in join and "NetCheck.JoinDev.cover hSg hP hL hR ok_r" in join
    assert "NetCheck.Join." not in join
    final = (d / "Final.lean").read_text()
    assert "NetSound.checkCover_soundM NetSound.level1linContract" in final
    assert steps[-1] == "Signoff.Final" and n > 0


@pytest.mark.parametrize("name,kind,leaf,cover,sound", [
    ("Ota5UnityGainLin", "gaindev", "NetCheck.Dev.checkGLeaf NetCheck.Dev.level1lin netlist bx_",
     "NetCheck.JoinDev.coverGain hSg hGm hP hL hM hR ok_r",
     "NetSound.checkCoverGain_soundM NetSound.level1linContract netlist ranges spec gainSpec"),
    ("Ota5OpenLin", "forceddev",
     "NetCheck.Dev.checkForcedLeaf NetCheck.Dev.level1lin netlist spec gainSpec solveSpec bx_",
     "NetCheck.JoinDev.coverForced hSg hGm hP hL hF hF' hR hS ok_r",
     "NetSound.checkCoverForced_soundM NetSound.level1linContract netlist ranges spec"),
    ("Ota5UnityUgfLin", "ugfdev", "NetCheck.Dev.checkULeaf NetCheck.Dev.level1lin netlist bx_",
     "NetCheck.JoinDev.coverUgf hSg hGm hP hL hM hS hR ok_r",
     'NetSound.checkCoverUgf_soundM NetSound.level1linContract netlist ranges spec gainSpec '
     'ugfSpec "M2" rfl tr_r covered'),
])
def test_dev_gain_forced_ugf_modules_write_generic_files(tmp_path, name, kind, leaf, cover,
                                                         sound):
    """Gain, forced and UGF (S1) modules over the record `level1lin`: leaves over the record,
    the tree and cover by NetCheck/JoinDev.lean, `Final` by the generic cover lemma with the
    module's contract; no level1t check or Join lemma (other than the model-free slice chain)
    appears."""
    path = CERTS / f"{name}.lean"
    nm, k, defs, tree = signoff.read_module(path)
    assert k == kind
    dev = signoff.dev_info(path)
    assert dev == ("NetCheck.Dev.level1lin", "NetCheck.Dev.Level1Lin", "NetSound.level1linContract")
    steps, n = signoff.write_files(tmp_path, nm, k, defs, tree, 16, dev=dev)
    d = tmp_path / "Signoff"
    files = {s.split(".")[1]: (d / f"{s.split('.')[1]}.lean").read_text() for s in steps}
    shards = "".join(t for m, t in files.items() if m.startswith("Shard"))
    assert leaf in shards
    assert re.search(r"NetCheck\.(check|gain)[A-Za-z]*(Leaf|M|R) netlist", shards) is None
    join = files["Join"]
    assert "import NetCheck.JoinDev" in join and cover in join
    assert re.search(r"NetCheck\.Join\.(?!slicesPass)", join + shards) is None
    if kind == "ugfdev":
        assert "NetCheck.JoinDev.uleaf_of_parts" in shards
        assert "(NetCheck.Dev.gainM NetCheck.Dev.level1lin netlist gainSpec bx_" in shards
    assert sound in files["Final"]
    assert steps[-1] == "Signoff.Final" and n > 0


@pytest.mark.parametrize("name,kind,thm,leaves,second", [
    ("Ota5UnityFitGainTt27", "gain_fit", "gain", 1, "NetCheck.Dev.Fit.checkGainLeaf fits netlist"),
    ("Ota5UnityStabCox", "stab2", "stab", 118, "NetCheck.Dev.stabLeafOk NetCheck.Dev.level1t"),
])
def test_fit_and_stab_modules_write_joined_files(tmp_path, name, kind, thm, leaves, second):
    """A fitted gain module and a stability module: each leaf proved from two decide +kernel
    facts (its DC part, then its gain or Y stage), joined with NetCheck/JoinFitStab.lean, and
    Final from the cover-level soundness theorem, tied to the module's statement by type_of%."""
    n, k, defs, tree = signoff.read_module(CERTS / f"{name}.lean")
    assert (k, signoff.KINDS[k][2]) == (kind, thm)
    steps, nl = signoff.write_files(tmp_path, n, k, defs, tree, 16)
    assert nl == leaves and steps[0] == "Signoff.Base" and steps[-2:] == ["Signoff.Join",
                                                                         "Signoff.Final"]
    d = tmp_path / "Signoff"
    sh = (d / "Shard0.lean").read_text()
    assert "import NetCheck.JoinFitStab" in sh and second in sh
    assert sh.count("decide +kernel") == 2 * min(leaves, 16)
    assert "_of_parts dOk0 sOk0" in sh
    j = (d / "Join.lean").read_text()
    assert "theorem covered" in j and "NetCheck.JoinFitStab.cover" in j
    f = (d / "Final.lean").read_text()
    assert f"theorem {thm} : type_of% {name}.{thm}" in f
    assert ("checkCoverGain_soundF" in f) == (kind == "gain_fit")
    assert ("stableAt2M_level1t" in f) == (kind == "stab2")
    if kind == "stab2":
        assert "def y0 : NetCheck.YData := ⟨[" in sh


def test_stab_module_over_another_record_is_refused(tmp_path):
    src = (CERTS / "Ota5UnityStabCox.lean").read_text()
    bad = src.replace("checkStabCert NetCheck.Dev.level1t", "checkStabCert NetCheck.Dev.level1lin")
    assert bad != src
    p = tmp_path / "Ota5UnityStabCox.lean"
    p.write_text(bad)
    with pytest.raises(signoff.SignoffError, match="reference record only"):
        signoff.read_module(p)


@pytest.mark.parametrize("name,kind,thm,leaves,second", [
    ("PtatDiode", "dcx", "dc", 613, None),
    ("Ota5UnityMm", "dcxw", "dc", 1985, "NetCheck.Dev.diffsOk netlist"),
    ("Ota5UnitySzg", "gainx", "gain", 6262, "NetCheck.Dev.checkGainLeafX NetCheck.Dev.level1t"),
])
def test_x_modules_write_joined_files(tmp_path, name, kind, thm, leaves, second):
    """Modules of spec §16/§17 over the reference record: each leaf from `Dev.checkLeafX` (and,
    for dcxw/gainx, its window check or gain stage), joined with NetCheck/JoinX.lean, and Final
    from the cover-level soundness theorem at `level1tContract`, tied by type_of%."""
    path = CERTS / f"{name}.lean"
    if not path.exists():
        pytest.skip(f"{name} is not committed")
    n, k, defs, tree = signoff.read_module(path)
    assert (k, signoff.KINDS[k][2]) == (kind, thm)
    steps, nl = signoff.write_files(tmp_path, n, k, defs, tree, 16)
    assert nl == leaves and steps[0] == "Signoff.Base" and steps[-2:] == ["Signoff.Join",
                                                                         "Signoff.Final"]
    d = tmp_path / "Signoff"
    sh = (d / "Shard0.lean").read_text()
    assert "import NetCheck.JoinX" in sh
    assert "theorem leafOk0 : NetCheck.Dev.checkLeafX NetCheck.Dev.level1t" in sh or second in sh
    assert sh.count("decide +kernel") == (1 if second is None else 2) * min(leaves, 16)
    if second:
        assert second in sh and "_of_parts dOk0 sOk0" in sh
    j = (d / "Join.lean").read_text()
    assert "theorem covered" in j and "NetCheck.JoinX.cover" in j
    f = (d / "Final.lean").read_text()
    assert f"theorem {thm} : type_of% {name}.{thm}" in f
    assert "NetSound.level1tContract" in f and "Net.exists_in_of_rangesOk hR" in f


@pytest.mark.parametrize("old,new", [
    ("checkCertX NetCheck.Dev.level1t NetCheck.Dev.shockleyDio",
     "checkCertX NetCheck.Dev.level1lin NetCheck.Dev.shockleyDio"),
])
def test_x_module_over_another_record_is_refused(tmp_path, old, new):
    src = (CERTS / "PtatDiode.lean").read_text()
    bad = src.replace(old, new)
    assert bad != src
    p = tmp_path / "PtatDiode.lean"
    p.write_text(bad)
    with pytest.raises(signoff.SignoffError, match="reference record only"):
        signoff.read_module(p)


def test_x_module_refuses_staged(tmp_path, capsys):
    rc = signoff.main([str(CERTS / "PtatDiode.lean"), "--staged", "--work", str(tmp_path / "w")])
    assert rc == 1 and "--staged is not available for a dcx module" in capsys.readouterr().err


@pytest.mark.parametrize("name", ["Ota5UnityFitGainTt27", "Ota5UnityStabCox"])
def test_fit_and_stab_modules_refuse_staged(tmp_path, capsys, name):
    rc = signoff.main([str(CERTS / f"{name}.lean"), "--staged", "--work", str(tmp_path / "w")])
    assert rc == 1 and "--staged is not available" in capsys.readouterr().err


def test_dev_module_refuses_staged(tmp_path, capsys):
    rc = signoff.main([str(CERTS / "Ota5UnityLin.lean"), "--staged", "--work", str(tmp_path / "w")])
    assert rc == 1 and "device-model record" in capsys.readouterr().err


def test_states2_node_shard_files(tmp_path):
    """A v2 leaf whose node tree exceeds --node-shard is proved from subtree facts: records and
    pre facts once, each unit subtree on its own box, the tree rebuilt in Join by `ntree_split`
    and the leaf by `sleaf2_of_parts`; every node is in exactly one unit."""
    path = CERTS / "BetaMultStartupNom.lean"
    name, kind, defs, text = signoff.read_module(path)
    net, rg, tree = signoff.states_tree(path, text, kind)
    xt = tree["leaf"]["xtree"]
    cut = signoff.ntree_cut(xt, 2000)
    units = [t for _, t, _, u in cut if u]
    inner = [t for _, t, _, u in cut if not u]
    assert sum(signoff.ntree_size(t) for t in units) + len(inner) == signoff.ntree_size(xt)
    assert max(signoff.ntree_size(t) for t in units) <= 2000
    steps, n = signoff.states_write_files(tmp_path, name, kind, defs, net, rg, tree, 64, None,
                                          2000)
    d = tmp_path / "Signoff"
    shards = "".join((d / f"{s.split('.')[1]}.lean").read_text() for s in steps
                     if s.startswith("Signoff.Shard"))
    assert shards.count("theorem nt0_") == len(units)
    assert "theorem rec0 : NetCheck.States.checkRecs2" in shards
    join = (d / "Join.lean").read_text()
    assert join.count("NetCheck.JoinStates.ntree_split") == len(inner)
    assert "NetCheck.JoinStates.sleaf2_of_parts pre0 len0 dev0 rec0 nok0_n" in join
    # without node sharding: the single fact of today
    steps2, _ = signoff.states_write_files(tmp_path / "plain", name, kind, defs, net, rg, tree,
                                           64, None, 0)
    assert steps2 == ["Signoff.Base", "Signoff.Shard0", "Signoff.Join", "Signoff.Final"]


def test_a_module_outside_the_library_is_refused(tmp_path, capsys):
    """A copy of a library module elsewhere (same name) is refused before any
    file or lake step; the library module itself passes the location check."""
    p = tmp_path / "Ota5Unity.lean"
    p.write_text((CERTS / "Ota5Unity.lean").read_text())
    w = tmp_path / "w"
    assert signoff.main([str(p), "--work", str(w)]) == 1
    err = capsys.readouterr().err
    assert "not a module of the library" in err and "AnalogLeanCerts/Ota5Unity.lean" in err
    assert not w.exists()
    assert signoff.library_problem(CERTS / "Ota5Unity.lean") == ""
    assert signoff.library_problem(CERTS / ".." / "AnalogLeanCerts" / "Ota5Unity.lean") == ""
    assert signoff.library_problem(CERTS / "Ota5Unity.txt") != ""


# ---- sign-off stamps: one committed line per successful sign-off

def test_stamp_line_fields_and_header(tmp_path):
    f = tmp_path / "stamps.tsv"
    rec = dict(module="Ota5Unity", theorems="dc", kind="dc", options="shard_leaves=16",
               date="2026-12-10T12:00:00Z", commit="abc1234", module_sha256="0" * 64,
               lean_s=101.5, wall_s=110.25, peak_gb=6.8, axioms=signoff.AXIOMS_OK)
    signoff.append_stamp(f, rec)
    signoff.append_stamp(f, dict(rec, module="Miller2Unity", wall_s=9.0))
    lines = f.read_text().splitlines()
    assert lines[0].split("\t") == list(signoff.STAMP_FIELDS)
    assert len(lines) == 3                                   # header once, then one line each
    row = dict(zip(signoff.STAMP_FIELDS, lines[1].split("\t")))
    assert row["module"] == "Ota5Unity" and row["wall_s"] == "110.2"
    assert row["axioms"] == signoff.AXIOMS_OK and row["commit"] == "abc1234"
    assert lines[2].startswith("Miller2Unity\t")


def test_stamp_refuses_a_file_with_another_header(tmp_path):
    f = tmp_path / "stamps.tsv"
    f.write_text("something else\n")
    with pytest.raises(signoff.SignoffError, match="header"):
        signoff.append_stamp(f, dict.fromkeys(signoff.STAMP_FIELDS, "x"))


def test_stamp_refuses_tabs_and_newlines(tmp_path):
    rec = dict.fromkeys(signoff.STAMP_FIELDS, "x")
    with pytest.raises(signoff.SignoffError, match="tab or newline"):
        signoff.append_stamp(tmp_path / "s.tsv", dict(rec, options="a\tb"))


def test_commit_marks_uncommitted_inputs(monkeypatch):
    """The stamp's commit says `+dirty` when the module or the Lean sources differ from HEAD."""
    calls = []

    def fake(args, **kw):
        calls.append(args)
        out = "abc1234\n" if "rev-parse" in args else (" M NetCheck/Leaf.lean\n" if dirty else "")
        return subprocess.CompletedProcess(args, 0, out, "")
    monkeypatch.setattr(signoff.subprocess, "run", fake)
    dirty = False
    assert signoff.stamp_commit("Ota5Unity") == "abc1234"
    dirty = True
    assert signoff.stamp_commit("Ota5Unity") == "abc1234+dirty"
    status = [c for c in calls if "status" in c][0]
    assert "AnalogLeanCerts/Ota5Unity.lean" in status and "NetCheck" in status


def test_stamp_is_opt_in_and_the_committed_file_parses(capsys):
    """Acceptance and the tests run signoff without --stamp, so they never touch the committed
    file; the committed file (if any) has the header and one field per column."""
    with pytest.raises(SystemExit):
        signoff.main(["--help"])
    assert "--stamp" in capsys.readouterr().out
    assert "--stamp" not in (signoff.ROOT / "scripts" / "acceptance.sh").read_text()
    f = signoff.ROOT / signoff.STAMPS
    if f.exists():
        lines = f.read_text().splitlines()
        assert lines[0].split("\t") == list(signoff.STAMP_FIELDS)
        assert all(len(l.split("\t")) == len(signoff.STAMP_FIELDS) for l in lines[1:])


def test_stamp_record_of_a_states_module(monkeypatch):
    import argparse
    monkeypatch.setattr(signoff, "stamp_commit", lambda name: "abc1234")
    a = argparse.Namespace(module=str(CERTS / "BetaMultStartupNom.lean"), shard_leaves=16,
                           staged=False, slices_per_file=24, replay=False, node_shard=2000,
                           resume=True)
    kind = signoff.read_module(a.module)[1]
    rec = signoff.stamp_record(a, "BetaMultStartupNom", kind, "states", 25.0, 6.8e9, 31.0,
                               signoff.AXIOMS_OK)
    assert set(rec) == set(signoff.STAMP_FIELDS)
    assert rec["theorems"] == "states,count" and rec["peak_gb"] == 6.8
    assert "node_shard=2000" in rec["options"] and rec["options"].endswith(" resumed")
    assert re.fullmatch(r"[0-9a-f]{64}", rec["module_sha256"])
    assert re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", rec["date"])


# ---- --outside-library (negative tests of tampered copies; never a sign-off)

def _fake_lean(monkeypatch):
    """Every Lean step succeeds: the olean is written and Final prints the three axioms."""
    def run_measured(cmd, env, cwd):
        if "-o" in cmd:
            out = pathlib.Path(cmd[cmd.index("-o") + 1])
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(b"olean")
        return 0, f"'Signoff.dc' depends on axioms: {signoff.AXIOMS_OK}\n", 0.1, 1
    monkeypatch.setattr(signoff, "run_measured", run_measured)
    monkeypatch.setattr(signoff.lakeguard, "require_packages", lambda root: None)
    monkeypatch.setattr(signoff, "_stamp", lambda *a: "stamp\n")


def test_outside_library_pass_is_not_a_signoff(tmp_path, monkeypatch, capsys):
    _fake_lean(monkeypatch)
    copy = tmp_path / "Ota5Unity.lean"
    copy.write_text((CERTS / "Ota5Unity.lean").read_text())
    # without the flag: refused before anything runs
    assert signoff.main([str(copy), "--work", str(tmp_path / "w0")]) == 1
    assert "is not a module of the library" in capsys.readouterr().err
    # with it: a pass exits like a slice and says it is no sign-off
    rc = signoff.main([str(copy), "--outside-library", "--work", str(tmp_path / "w1")])
    out = capsys.readouterr().out
    assert rc == signoff.SLICE_EXIT, out
    assert "PASSED (not a library module; not a sign-off)" in out
    assert "signoff PASSED" not in out
    # the library module itself with the same fake Lean is a sign-off (exit 0)
    rc = signoff.main([str(CERTS / "Ota5Unity.lean"), "--work", str(tmp_path / "w2")])
    assert rc == 0 and "signoff PASSED: Ota5Unity.dc" in capsys.readouterr().out


def test_outside_library_is_never_stamped(tmp_path, monkeypatch, capsys):
    _fake_lean(monkeypatch)
    stamps = tmp_path / "stamps.tsv"
    monkeypatch.setattr(signoff, "STAMPS", stamps)
    copy = tmp_path / "Ota5Unity.lean"
    copy.write_text((CERTS / "Ota5Unity.lean").read_text())
    rc = signoff.main([str(copy), "--outside-library", "--stamp", "--work", str(tmp_path / "w")])
    assert rc == 1 and "cannot be stamped" in capsys.readouterr().err
    assert not stamps.exists()
