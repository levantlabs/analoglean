"""xcheck_pvt (ngspice evidence about the PDK for PVT-box modules): the exits with a stubbed
simulator. No ngspice, no PDK, no lake."""
import hashlib
import os
import tomllib
from fractions import Fraction

import pytest

from gen.net import check, netlist, ranges, vectors
from gen.net import xcheck_pvt as X

SPEC = os.path.join(vectors.ROOT, "specs", "net")
NET = os.path.join(SPEC, "ota5_unity_w7x.sp")
RG_DC = os.path.join(SPEC, "ota5_unity_w7x_pvt.toml")
RG_GAIN = os.path.join(SPEC, "ota5_unity_w7x_pvt_gain.toml")
FIT = os.path.join(SPEC, "ota5_unity_w7x_pvt_fit.toml")

# One operating point recorded from ngspice-47 on the Sky130 MC model, all variables 0, 27 °C,
# vdd 1.8 V, iref 20 µA (xcheck_pvt.Ngspice.run on the W=7 OTA's gain module).
REC_V = {"A": 0.66984, "P": 0.186598, "OUT": 0.898216, "VBN": 0.674702}
REC_DEV = {"M1": (9.35772, 150.294, 1.00794, 31.9557), "M2": (9.29504, 149.835, 0.820091, 31.8578),
           "M3_1": (4.67886, 56.7693, 0.126658, 15.1325), "M3_2": (4.67886, 56.7693, 0.126658, 15.1325),
           "M4_1": (4.64752, 56.4064, 0.149551, 15.0566), "M4_2": (4.64752, 56.4064, 0.149551, 15.0566),
           "M5_1": (9.32638, 145.708, 3.88385, 34.3624), "M5_2": (9.32638, 145.708, 3.88385, 34.3624),
           "MB1_1": (10.0, 156.611, 0.878098, 36.8695), "MB1_2": (10.0, 156.611, 0.878098, 36.8695)}
REC_GAIN = 132.877
KEPT = ["lvtox", "poly_cd", "diff_cd", "lvn_threshold", "lvn_mobility", "lvn_bodyeffect",
        "lvp_threshold", "lvp_mobility", "lvp_subvt", "lvp_saturation"]
POINT = ("vertex", {}, dict.fromkeys(KEPT, 0.0), [27.0], [{"vdd": 1.8, "vcm": 0.9, "iref": 20.0}])


class _Claim:
    def __init__(self, win):
        self.windows = win


def fake_module(gain, w_tube=0.05, win=0.1):
    """A Module on the real W=7 OTA inputs with a one-leaf tree centred on the recorded point."""
    m = object.__new__(X.Module)
    m.path = "fixture"
    m.rg = ranges.load(RG_GAIN if gain else RG_DC)
    m.net = netlist.load(NET, models=m.rg.models)
    m.fit_path = FIT
    with open(FIT, "rb") as f:
        m.fit = tomllib.load(f, parse_float=Fraction)
    m.gain = gain
    m.root = check.root_box(m.net, m.rg)
    n, k = len(m.net.nodes), len(m.rg.param_names) + 1
    D = check.D
    c0 = [int(round(REC_V[nd] * D)) for nd in m.net.nodes]
    m.tree = ("leaf", c0, [[0] * k for _ in range(n)], [[0] * n for _ in range(n)],
              [int(w_tube * D)] * n, [2] * len(m.net.mos))
    m.claim = _Claim({nd: (Fraction(REC_V[nd]) - Fraction(win), Fraction(REC_V[nd]) + Fraction(win))
                      for nd in m.net.nodes})
    return m


class Stub:
    """A simulator returning the recorded point (optionally edited) at every (T, setting)."""

    def __init__(self, V=None, dev=None, gain=REC_GAIN, fail=False, drop=False):
        self.V, self.dev, self.gain, self.fail, self.drop = V or REC_V, dev or REC_DEV, gain, \
            fail, drop

    def run(self, vals, temps, sets):
        if self.fail:
            raise RuntimeError("ngspice: timestep too small")
        out = {}
        for T in temps:
            for j, _ in enumerate(sets):
                if self.drop and j == 0:
                    continue
                r = {"V": dict(self.V), "dev": dict(self.dev)}
                if self.gain is not None:
                    r["gain"] = self.gain
                out[(float(f"{T:.6g}"), j)] = r
        return out


def at_point(monkeypatch, pt=POINT):
    monkeypatch.setattr(X, "draw_points", lambda mod, mode, seed: [pt])


def lines():
    out = []
    return out, out.append


@pytest.mark.parametrize("gain", [False, True])
def test_recorded_point_passes(monkeypatch, gain):
    at_point(monkeypatch)
    out, log = lines()
    assert X.run(fake_module(gain), sim=Stub(gain=REC_GAIN if gain else None), jobs=1, log=log) == 0
    text = "\n".join(out)
    assert "EVIDENCE about the PDK, not a proof" in text and "checked by Lean" in text
    assert "1 simulated operating points, 0 not simulated, 0 violations" in text
    assert "evidence only, not a proof" in text


@pytest.mark.parametrize("edit, what", [
    (lambda V, d: V.update(OUT=V["OUT"] + 0.2), "OUT in its claim window"),
    (lambda V, d: V.update(A=V["A"] + 0.07), "A in its leaf's tube"),
    (lambda V, d: d.update(M1=(d["M1"][0] * 1.2,) + d["M1"][1:]), "M1 I within its band"),
    (lambda V, d: d.update(M4_2=d["M4_2"][:2] + (d["M4_2"][2] + 1.0, d["M4_2"][3])),
     "M4_2 gds within its band"),
])
def test_violation_exits_1(monkeypatch, edit, what):
    at_point(monkeypatch)
    V, d = dict(REC_V), dict(REC_DEV)
    edit(V, d)
    out, log = lines()
    assert X.run(fake_module(False), sim=Stub(V=V, dev=d, gain=None), jobs=1, log=log) == 1
    assert any(ln.startswith(f"  VIOLATION {what}") for ln in out), out
    assert "VIOLATED" in out[-1]


def test_bias_outside_fit_window_exits_1(monkeypatch):
    at_point(monkeypatch)
    V = dict(REC_V, P=REC_V["P"] + 0.04)        # moves vgs of M1/M2 and vds of M5 by 40 mV
    out, log = lines()
    m = fake_module(False, w_tube=0.1)
    assert X.run(m, sim=Stub(V=V, gain=None), jobs=1, log=log) == 1
    assert any("bias in its fit window" in ln for ln in out if ln.startswith("  VIOLATION"))


def test_gain_below_bound_exits_1(monkeypatch):
    at_point(monkeypatch)
    out, log = lines()
    assert X.run(fake_module(True), sim=Stub(gain=99.0), jobs=1, log=log) == 1
    assert any(ln.startswith("  VIOLATION gain meets the bound") for ln in out)


@pytest.mark.parametrize("stub", [Stub(gain=None, fail=True), Stub(gain=None, drop=True)])
def test_unsimulated_point_exits_2(monkeypatch, stub):
    at_point(monkeypatch, POINT[:4] + ([{"vdd": 1.8, "vcm": 0.9, "iref": 19.0},
                                         {"vdd": 1.8, "vcm": 0.9, "iref": 21.0}],))
    out, log = lines()
    assert X.run(fake_module(False), sim=stub, jobs=1, log=log) == 2
    assert any(ln.startswith("  NOT SIMULATED") for ln in out)
    assert "CANNOT CONCLUDE" in out[-1]


def test_gain_module_without_gain_value_exits_2(monkeypatch):
    at_point(monkeypatch)
    out, log = lines()
    assert X.run(fake_module(True), sim=Stub(gain=None), jobs=1, log=log) == 2


def test_missing_pdk_exits_2(monkeypatch, tmp_path, capsys):
    monkeypatch.delenv("PDK_ROOT", raising=False)
    assert X.main([str(tmp_path / "any.lean")]) == 2
    assert "CANNOT RUN: PDK_ROOT is not set" in capsys.readouterr().out
    monkeypatch.setenv("PDK_ROOT", str(tmp_path / "absent"))
    assert X.main([str(tmp_path / "any.lean")]) == 2


def test_library_missing_or_changed_cannot_run(monkeypatch, tmp_path):
    with open(FIT, "rb") as f:
        fit = tomllib.load(f)
    lib = {k: v for k, v in list(fit["library"].items())[:1]}
    monkeypatch.setenv("PDK_ROOT", str(tmp_path))
    with pytest.raises(X.CannotRun, match="missing under PDK_ROOT"):
        X.pdk_files({"library": lib})
    k = next(iter(lib))
    (tmp_path / k).parent.mkdir(parents=True)
    (tmp_path / k).write_text("* not the foundry file\n")
    with pytest.raises(X.CannotRun, match="does not hash"):
        X.pdk_files({"library": lib})
    lib[k] = hashlib.sha256(b"* not the foundry file\n").hexdigest()
    assert X.pdk_files({"library": lib}) == {os.path.basename(k): str(tmp_path / k)}


def _module_text(net_sha, rg_sha, fit_sha, cert='def cert : String := "NC1 4 20 10 L"'):
    return ("/-\n"
            f"netlist: {NET} sha256 {net_sha}\n"
            f"ranges: {RG_DC} sha256 {rg_sha}\n"
            f"device family: PVT-box fitted (spec §18.8); fit file {FIT} sha256 {fit_sha};\n"
            "-/\n" + cert + "\n")


def _sha(p):
    with open(p, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


@pytest.mark.parametrize("which", ["netlist", "ranges", "fit file"])
def test_module_inputs_must_hash_to_the_header(tmp_path, which):
    shas = {"netlist": _sha(NET), "ranges": _sha(RG_DC), "fit file": _sha(FIT)}
    shas[which] = "0" * 64
    p = tmp_path / "m.lean"
    p.write_text(_module_text(shas["netlist"], shas["ranges"], shas["fit file"]))
    with pytest.raises(X.CannotRun, match=f"the module's {which} .* does not hash"):
        X.Module(str(p))


def test_module_without_fit_line_cannot_run(tmp_path):
    p = tmp_path / "m.lean"
    p.write_text(_module_text(_sha(NET), _sha(RG_DC), _sha(FIT)).replace("fit file", "fit"))
    with pytest.raises(X.CannotRun, match="names no PVT-box fit file"):
        X.Module(str(p))


def test_points_are_seeded_and_cover_the_box():
    m = fake_module(False)
    a = X.draw_points(m, "fast", 7)
    assert a == X.draw_points(m, "fast", 7) and a != X.draw_points(m, "fast", 8)
    nv, nf, ng = X.MODES["fast"]
    assert [p[0] for p in a] == ["vertex"] * nv + ["face"] * nf + ["gauss"] * ng
    kept = [k for k, c in m.fit["coords"].items() if isinstance(c, dict)]
    for kind, vals, x, temps, sets in a:
        assert all(-1 <= x[k] <= 1 for k in kept)
        if kind == "vertex":
            assert all(abs(x[k]) == 1 for k in kept)
        sig = {k: float(m.fit["coords"][k]["sigma"]) for k in kept}
        assert all(vals[k] == pytest.approx(x[k] * 3 * sig[k]) for k in kept)
        assert len(temps) == 2 and all(-40 <= T <= 125 for T in temps)
        assert temps[0] in (-40.0, 125.0)
        assert sorted(s["iref"] for s in sets) == [19.0, 21.0]
        assert all(1.71 <= s["vdd"] <= 1.89 and s["vcm"] == 0.9 for s in sets)
        assert not set(kept) & {k for s in sets for k in s}


def test_fit_polynomial_matches_the_recorded_point():
    """The float evaluation of the fit file at the recorded nominal point is inside the bands
    (the same evaluation the check uses; a sign or unit slip in Fits.eval fails here)."""
    m = fake_module(False)
    f = X.Fits(m.fit, m.rg)
    x = {k: 0.0 for k, c in m.fit["coords"].items() if isinstance(c, dict)}
    V = dict(REC_V, vdd=1.8, vcm=0.9)
    V["0"] = 0.0
    for e in m.net.mos:
        d, g, s, b = (V[t] for t in e.terminals)
        sg = 1.0 if e.pol == "n" else -1.0
        exc, poly, eps = f.eval(e.name, 300.15, x, (sg * (g - s), sg * (d - s), sg * (b - s)))
        assert exc <= 1
        assert all(abs(REC_DEV[e.name][k] - poly[k]) <= eps[k] for k in range(4)), e.name


# ---------------------------------------------------------------- ngspice output parsing
NODES = ["A", "P", "OUT", "VBN"]
MOS = ["M1", "M2"]


def _seg(tag, T, j, body):
    return [f"XCB {tag} {T} {j}"] + body


def _op(T, j, v=("0.6", "0.2", "0.9", "0.65"), dev=("-1e-05", "1e-4", "1e-6", "2e-5")):
    return [f"XCOP {T} {j} " + " ".join(v)] + [f"XCDV {T} {j} {m} " + " ".join(dev) for m in MOS]


def test_parse_ops_drops_failed_and_incomplete_points():
    out = "\n".join(
        ["Circuit: * xcheck_pvt"]
        + _seg("OP", -40, 0, ["Doing analysis at TEMP = -40"] + _op(-40, 0))
        + _seg("OP", -40, 1, ["Warning: source stepping failed", "Note: Transient op started",
                              "Note: Transient op finished successfully"] + _op(-40, 1))
        + _seg("OP", 27, 0, _op(27, 0, v=("0.6", "nan", "0.9", "0.65")))
        + _seg("OP", 27, 1, _op(27, 1)[:2])                        # M2's line missing
        + _seg("OP", 125, 0, ["Error: no such vector a"] + _op(125, 0))
        + _seg("OP", 125, 1, ["Warning: Dynamic gmin stepping failed", "Note: Starting source "
                              "stepping", "Note: Source stepping completed"] + _op(125, 1)))
    r = X.parse_ops(out, NODES, MOS)
    assert sorted(r) == [(-40.0, 0), (125.0, 1)]
    assert r[(-40.0, 0)]["V"] == {"A": 0.6, "P": 0.2, "OUT": 0.9, "VBN": 0.65}
    assert r[(-40.0, 0)]["dev"]["M1"] == pytest.approx((10.0, 100.0, 1.0, 20.0))


def test_parse_gains_needs_both_sides_unfailed():
    out = "\n".join(
        _seg("XCP", 27, 0, ["XCP 27 0 0.9"]) + _seg("XCM", 27, 0, ["XCM 27 0 1.1"])
        + _seg("XCP", 27, 1, ["XCP 27 1 0.9"]) + _seg("XCM", 27, 1, ["Note: Transient op started",
                                                                    "XCM 27 1 1.1"])
        + _seg("XCP", -40, 0, ["XCP -40 0 0.9"]))
    g = X.parse_gains(out)
    assert list(g) == [(27.0, 0)] and g[(27.0, 0)] == pytest.approx(-0.2 / (2 * X.DELTA))


# ---------------------------------------------------------------- leaf lookup and tube slope
def split_module(sign):
    """Two leaves split at vdd = 1.8 V: the low leaf's OUT row has slope 1 V/V in vdd and is
    centred so that the recorded point (vdd 1.8) lies on it; the high leaf is 1 V off."""
    m = fake_module(False, w_tube=0.05)
    D = check.D
    jv = m.rg.param_names.index("vdd")
    lo, hi = m.root[jv]
    cut = int(Fraction(18, 10) * D)
    n, k = len(m.net.nodes), len(m.rg.param_names) + 1
    io = m.net.nodes.index("OUT")
    p0 = check.centre(lo, cut)[0] / D
    S = [[0] * k for _ in range(n)]
    S[io][jv] = sign * D
    c0 = [int(round(REC_V[nd] * D)) for nd in m.net.nodes]
    c0[io] = int(round((REC_V["OUT"] - (1.8 - p0)) * D))
    w = [int(0.002 * D)] * n
    low = ("leaf", c0, S, [[0] * n for _ in range(n)], w, [2] * len(m.net.mos))
    high = ("leaf", [x + D for x in c0], S, low[3], w, low[5])
    m.tree = ("split", jv, cut, low, high)
    return m


@pytest.mark.parametrize("sign, rc", [(1, 0), (-1, 1)])
def test_tube_uses_the_leaf_and_its_slope(monkeypatch, sign, rc):
    at_point(monkeypatch)
    out, log = lines()
    assert X.run(split_module(sign), sim=Stub(gain=None), jobs=1, log=log) == rc
    if rc:
        assert any(ln.startswith("  VIOLATION OUT in its leaf's tube") for ln in out)


# ---------------------------------------------------------------- module text against its inputs
@pytest.fixture(scope="module")
def real_module_text():
    from gen.net import prove
    rg = ranges.load(RG_DC)
    net = netlist.load(NET, models=rg.models)
    m = len(rg.param_names)
    txt = (f"NC1 4 {m} 10 L " + " ".join(["650000000000"] * 4 + ["0"] * (4 * (m + 1))
                                         + ["0"] * 16 + ["10000000000"] * 4 + ["2"] * 10))
    r = lambda x: (Fraction(x).numerator, Fraction(x).denominator)
    claim = check.Claim(windows={k: (r("0.1"), r("1.5")) for k in net.nodes},
                        isolation={k: r("0.01") for k in net.nodes})
    body = prove.lean_pvt_body("XcheckFx", net, rg, claim, txt, gain=False)
    return prove.header(NET, RG_DC, "fixture", body, (), prove.model_header(rg),
                        kernel=False) + body


@pytest.mark.parametrize("old, new", [
    (None, None),
    ("⟨(19 / 1 : Rat), (21 / 1 : Rat)⟩", "⟨(19 / 1 : Rat), (22 / 1 : Rat)⟩"),     # ranges
    ('.mos "M1" (.named "fitpvt") .n (.free 0) (.rail 1)',
     '.mos "M1" (.named "fitpvt") .n (.free 0) (.rail 0)'),                          # netlist
    ("(708318505853 / 1000000000000 : Rat)", "(708318505854 / 1000000000000 : Rat)"),  # fit
])
def test_module_text_must_equal_its_inputs(tmp_path, real_module_text, old, new):
    t = real_module_text
    if old is not None:
        assert t.count(old) >= 1
        t = t.replace(old, new, 1)
    p = tmp_path / "m.lean"
    p.write_text(t, encoding="utf-8")
    if old is None:
        assert X.Module(str(p)).tree[0] == "leaf"
    else:
        with pytest.raises(X.CannotRun, match="differ from its input files"):
            X.Module(str(p))


# ---------------------------------------------------------------- sharded gain modules
def _nc2_leaf(m, c0="650000000000"):
    n, k, nm = 4, m + 1, 10
    return " ".join(["L"] + [c0] * n + ["0"] * (n * k) + ["0"] * (n * n) + ["10000000000"] * n
                    + ["2"] * nm + ["0"] * (n * n) + ["0"] * n + ["1000000000000"] * n)


@pytest.fixture(scope="module")
def sharded(tmp_path_factory):
    """A two-part sharded gain module in the layout of `prove --shard` (final, Base, Part0/1),
    split at iref = 20 µA, written under a temporary AnalogLeanCerts directory."""
    from gen.net import prove
    rg = ranges.load(RG_GAIN)
    net = netlist.load(NET, models=rg.models)
    m = len(rg.param_names)
    r = lambda x: (Fraction(x).numerator, Fraction(x).denominator)
    claim = check.Claim(windows={k: (r("0.1"), r("1.5")) for k in net.nodes},
                        isolation={k: r("0.01") for k in net.nodes})
    base_body = prove.lean_pvt_body("Fx", net, rg, claim, f"NC2 4 {m} 10 " + _nc2_leaf(m),
                                    gain=True)
    hdr = lambda body, role: prove.header(NET, RG_GAIN, "fixture", body, (),
                                          prove.model_header(rg) + role, kernel=False)
    root = tmp_path_factory.mktemp("certs") / "AnalogLeanCerts"
    (root / "Fx").mkdir(parents=True)
    (root / "Fx" / "Base.lean").write_text(hdr(base_body, "role: base of Fx\n") + base_body)
    for i, c0 in enumerate(("650000000000", "660000000000")):
        body = (f"import AnalogLeanCerts.Fx.Base\n\nnamespace Fx\n\ndef part_{i} : String := "
                f"\"NC2 4 {m} 10 {_nc2_leaf(m, c0)}\"\n")
        (root / "Fx" / f"Part{i}.lean").write_text(hdr(body, f"role: part {i} of Fx\n") + body)
    jv = rg.param_names.index("iref")
    body = ("import AnalogLeanCerts.Fx.Part0\nimport AnalogLeanCerts.Fx.Part1\n\nnamespace Fx\n\n"
            "def tree : NetCheck.GTree :=\n"
            f"  (NetCheck.GTree.split {jv} (20000000000000) ptree_0 ptree_1)\n\n"
            "theorem joined : True := trivial\n")
    (root / "Fx.lean").write_text(hdr(body, "role: final of Fx (2 parts, 2 leaves)\n") + body)
    return root, jv


def test_sharded_module_reads_its_parts(sharded):
    root, jv = sharded
    m = X.Module(str(root / "Fx.lean"))
    assert m.gain and m.shards == 2 and len(m.leaves) == 2
    assert m.tree[:3] == ("split", jv, 20000000000000)
    assert [t[1][0] for t in m.tree[3:]] == [650000000000, 660000000000]
    assert len(m.files) == 4 and m.files[-1].endswith("Base.lean")


@pytest.mark.parametrize("edit, msg", [
    (("Fx.lean", "(2 parts, 2 leaves)", "(2 parts, 3 leaves)"), "role line says"),
    (("Fx.lean", "ptree_1)", "ptree_2)"), "names 'ptree_2'"),
    (("Fx.lean", "import AnalogLeanCerts.Fx.Part1\n", ""), "names 'ptree_1'"),
    (("Fx/Part1.lean", "NC2 4", "NC9 4"), "literal does not parse"),
    (("Fx/Part0.lean", "fit file", "fit  file"), "names no PVT-box fit file"),
])
def test_sharded_module_refusals(sharded, tmp_path, edit, msg):
    import shutil
    root, _ = sharded
    dst = tmp_path / "AnalogLeanCerts"
    shutil.copytree(root, dst)
    f, old, new = edit
    t = (dst / f).read_text()
    assert old in t
    (dst / f).write_text(t.replace(old, new, 1))
    with pytest.raises(X.CannotRun, match=msg):
        X.Module(str(dst / "Fx.lean"))


def test_sharded_part_with_other_inputs_is_refused(sharded, tmp_path):
    import shutil
    root, _ = sharded
    dst = tmp_path / "AnalogLeanCerts"
    shutil.copytree(root, dst)
    p = dst / "Fx" / "Part1.lean"
    t = p.read_text()
    p.write_text(t.replace(_sha(NET), "1" * 64, 1))
    with pytest.raises(X.CannotRun, match="Part1 names other input files"):
        X.Module(str(dst / "Fx.lean"))


# ---------------------------------------------------------------- coverage
def test_output_states_seed_kinds_and_unvisited_leaves(monkeypatch):
    at_point(monkeypatch)
    out, log = lines()
    X.run(split_module(1), sim=Stub(gain=None), jobs=1, log=log, seed=5)
    text = "\n".join(out)
    assert "seed 5 (rerun with --seed 5" in text
    assert "vertex 1 process points, 1 operating points" in text
    assert "leaves: 2; 1 visited by at least one operating point" in text
    assert "1 leaves NEVER VISITED: this run says nothing about them (full mode visits every " \
           "leaf)" in text


def test_full_mode_visits_every_leaf(monkeypatch):
    monkeypatch.setitem(X.MODES, "full", (1, 0, 0))
    m = split_module(1)
    pts = X.draw_points(m, "full", 3)
    hit = {id(X.locate(m, x, T, st)[3]) for _, _, x, ts, ss in pts for T in ts for st in ss}
    assert hit == {id(lf) for _, lf in X.leaf_boxes(m.tree, m.root)}
    monkeypatch.setitem(X.MODES, "fast", (1, 0, 0))
    a = X.draw_points(m, "fast", 3)
    assert [p[0] for p in a] == ["vertex"]
