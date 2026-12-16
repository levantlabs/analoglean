"""States v2 device functions of level1bd (spec §14.14.9, gen/net/states_bd.py)."""
import pytest
import pathlib
import random
from fractions import Fraction as F

from gen.net import states, states_bd
from gen.net.fixed import D


def _law(k, lam, vt0, K, eta, m, sig, vd, vg, vs, vb):
    """NMOS-normalised Level1BD channel current, exact, symmetric in drain and source."""
    if vs > vd:
        return -_law(k, lam, vt0, K, eta, m, sig, vs, vg, vd, vb)
    x = vd - vs
    a = vg - vs - vt0 + K - eta * (vs - vb) + sig * x
    pos = lambda u: max(u, 0)
    return k / (2 * m) * (1 + lam * x) * (pos(a) ** 2 - pos(a - m * x) ** 2)


def _iv(rng, lo, hi):
    a, b = sorted((rng.uniform(lo, hi), rng.uniform(lo, hi)))
    return (int(a * D), int(b * D))


def _case(rng, m=None, sig=None):
    dv = dict(k=_iv(rng, 0, 400), lam=_iv(rng, 0, 0.1), vt=_iv(rng, 0.3, 0.5),
              eta=_iv(rng, 0, 0.3), K=_iv(rng, -0.1, 0.1),
              m=m or _iv(rng, 1.0, 1.4), sig=sig or _iv(rng, 0.0, 0.05))
    w = rng.choice([0.002, 0.02, 0.2])
    box = [_iv(rng, c - w, c + w) for c in (rng.uniform(0, 1.8) for _ in range(4))]
    return dv, box


def test_corner_and_slopes_enclose_the_law():
    rng = random.Random(1)
    for _ in range(300):
        dv, (d, g, s, b) = _case(rng)
        assert states_bd.ok(dv)
        lo, hi = states_bd.corner(dv, d, g, s, b)
        sl = states_bd.mvt_slopes(dv, d, g, s, b)
        pick = lambda iv: F(rng.randint(iv[0], iv[1]), D)
        for _ in range(10):
            P = [pick(dv[k]) for k in ("k", "lam", "vt", "K", "eta", "m", "sig")]
            pts = [pick(iv) for iv in (d, g, s, b)]
            cur = _law(*P, *pts)
            assert F(lo, D) <= cur <= F(hi, D)
            if sl is None:
                continue
            for t, iv in enumerate((d, g, s)):
                p2 = list(pts)
                p2[t] = pick(iv)
                if p2[t] != pts[t]:
                    q = (_law(*P, *p2) - cur) / (p2[t] - pts[t])
                    assert F(sl[t][0], D) <= q <= F(sl[t][1], D)


def test_reduces_to_level1t_at_m_one_sigma_zero():
    rng = random.Random(2)
    for _ in range(500):
        dv, box = _case(rng, m=(D, D), sig=(0, 0))
        ref = dict(dv)
        del ref["m"], ref["sig"]
        assert states.corner_nmos(ref, *box) == states_bd.corner(dv, *box)
        assert states.mvt_slopes(ref, *box) == states_bd.mvt_slopes(dv, *box)


def test_ok_conditions():
    rng = random.Random(3)
    dv, _ = _case(rng)
    assert states_bd.ok(dv)
    for key, bad in (("m", (D - 1, D)), ("sig", (-1, 0))):
        assert not states_bd.ok(dict(dv, **{key: bad}))


def test_law_is_the_model_module_law():
    """The pos-square form above equals devmodels.level1bd.current (labelled orientation)."""
    from gen.net.devmodels import level1bd
    rng = random.Random(4)
    for _ in range(2000):
        k0, vt0, eta, lam = rng.uniform(0, 400), rng.uniform(0.3, 0.5), rng.uniform(0, 0.3), rng.uniform(0, 0.1)
        kap, T0, T = 0.001, 300.0, rng.uniform(230, 400)
        m, sg = rng.uniform(1, 1.4), rng.uniform(0, 0.05)
        vd, vg, vs, vb = (rng.uniform(-0.2, 1.8) for _ in range(4))
        if vs > vd:
            vd, vs = vs, vd
        want = level1bd.current(k0, vt0, eta, lam, kap, T0, 1.0, T, vg - vs, vd - vs, vs - vb, mp=(m, sg))
        got = float(_law(F(k0), F(lam), F(vt0), F(kap * (T - T0)), F(eta), F(m), F(sg),
                         F(vd), F(vg), F(vs), F(vb)))
        assert abs(got - want) <= 1e-9 * max(1.0, abs(want))


def test_bounds_hold_at_box_corners():
    """Monotone bounds are tight at corners, where a rounding slip would show first."""
    rng = random.Random(5)
    for _ in range(300):
        dv, (d, g, s, b) = _case(rng)
        lo, hi = states_bd.corner(dv, d, g, s, b)
        for _ in range(16):
            P = [F(rng.choice(dv[k]), D) for k in ("k", "lam", "vt", "K", "eta", "m", "sig")]
            pts = [F(rng.choice(iv), D) for iv in (d, g, s, b)]
            assert F(lo, D) <= _law(*P, *pts) <= F(hi, D)


@pytest.mark.deprecated_pyref
def test_emitted_module_over_level1bd(tmp_path):
    """A states v2 module over level1bd (narrowed latch): the audit's kind and statement shape,
    the staleness check, and a reference-model card rejected by the tag pin."""
    import importlib.util
    from gen.net import states_cli, states_emit, states_search, states_v2
    from gen.net.pyref_gen.states_vectors import SPECS
    from gen.net.pyref_gen.states_vectors2bd import narrow_bd
    rgp = tmp_path / "bd.toml"
    rgp.write_text(narrow_bd("C"))
    deck = SPECS / "cmos_latch.sp"
    net, rg = states_search.load(str(deck), str(rgp))
    tree, _ = states_v2.produce(net, rg, time_cap=120)
    assert states_v2.check_states(net, rg, tree).ok
    B, W = states.statement(net, rg)
    mod = states_emit.module("BDX", str(deck), str(rgp), net, rg, B, W,
                             states_v2.to_text(tree, net, rg), v2=True)
    path = tmp_path / "BDX.lean"
    path.write_text(mod)
    assert states_emit.audit(mod) == []
    assert states_cli.lean_check(str(path)) == []
    root = pathlib.Path(__file__).resolve().parents[3]
    spec = importlib.util.spec_from_file_location("check_cert_axioms",
                                                  root / "scripts" / "check_cert_axioms.py")
    ca = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ca)
    assert ca.kind_of(mod) == "states2_level1bd"
    assert ca.shape_problems("BDX", mod, "states2_level1bd") == []
    head, sep, body = mod.partition("\n-/\n")     # the header names the tag too: edit a CARD
    assert '(.named "level1bd")' in head
    bad = head + sep + body.replace('(.named "level1bd")', ".level1t", 1)
    assert bad != mod
    assert ca.shape_problems("BDX", bad, ca.kind_of(bad))
