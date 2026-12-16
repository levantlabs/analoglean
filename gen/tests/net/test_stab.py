"""Closed-loop stability check (spec §19): reference arithmetic, ranges, NC6 text, the OTA
cover and tampers."""
import dataclasses
import random
import tempfile
from fractions import Fraction

import numpy as np
import pytest

from gen.net import cert, check, prove, ranges, search, stab, vectors
from gen.net.fixed import D

DECK = "specs/net/ota5_unity_cl.sp"
RG = "specs/net/ota5_unity_stab_cox.toml"


def F(rows):
    return [[Fraction(x) for x in r] for r in rows]


def test_pd_ok_basic():
    n = 2
    I = stab.unit_lower(n, [0])
    assert stab.pd_ok(F([[2, 1], [1, 2]]), I)
    assert not stab.pd_ok(F([[1, 2], [2, 1]]), I)          # indefinite
    # [[1, 0.9], [0.9, 1]]: PD; dominant after the congruence L = [[1, 0], [-0.9, 1]]
    M = F([[1, Fraction(9, 10)], [Fraction(9, 10), 1]])
    assert stab.pd_ok(M, stab.unit_lower(n, [-9 * D // 10]))
    assert not stab.pd_ok(F([[1, 1], [1, 1]]), stab.unit_lower(n, [-D]))   # singular


def test_pd_ok_never_accepts_indefinite():
    rng = random.Random(1)
    for _ in range(300):
        n = 3
        A = [[Fraction(rng.randint(-9, 9)) for _ in range(n)] for _ in range(n)]
        M = [[A[i][k] + A[k][i] for k in range(n)] for i in range(n)]
        L = stab.unit_lower(n, [rng.randint(-2 * D, 2 * D) for _ in range(3)])
        if stab.pd_ok(M, L):
            assert np.linalg.eigvalsh(np.array(M, dtype=float)).min() > 0


class _AF:
    def __init__(self, c, a, r):
        self.c, self.a, self.r = c, a, r


def test_q_bounds_enclose_samples():
    """|Q(J, C) − Qc| ≤ R for random J in the forms and C in the box."""
    rng = random.Random(2)
    n, Nt = 3, 4
    for _ in range(20):
        J = {(i, k): _AF(rng.randint(-10**15, 10**15), [rng.randint(-10**13, 10**13)
                                                          for _ in range(Nt)],
                         rng.randint(0, 10**12))
             for i in range(n) for k in range(n) if rng.random() < 0.8}
        Cc = [[Fraction(rng.randint(-5, 5), 10**6) for _ in range(n)] for _ in range(n)]
        Cr = [[Fraction(rng.randint(0, 2), 10**7) for _ in range(n)] for _ in range(n)]
        X = stab.sym_from_upper(n, [rng.randint(-10**6, 10**6) for _ in range(6)])
        sigma = (rng.choice([0, 10**7]), 1)
        Qc, R = stab.q_bounds(J, Cc, Cr, X, sigma, n)
        sg = Fraction(*sigma)
        for _ in range(20):
            eps = [Fraction(rng.uniform(-1, 1)) for _ in range(Nt)]
            Jm = [[Fraction(0)] * n for _ in range(n)]
            for (i, k), f in J.items():
                Jm[i][k] = (Fraction(f.c) + sum(e * a for e, a in zip(eps, f.a))
                            + Fraction(rng.uniform(-1, 1)) * f.r) / D
            C = [[Cc[i][k] + Fraction(rng.uniform(-1, 1)) * Cr[i][k] for k in range(n)]
                 for i in range(n)]
            CX = stab._mm(stab._tr(C), X)
            Q = stab._add(stab._sym(stab._mm(CX, Jm)), stab._scale(-2 * sg, stab._mm(CX, C)))
            for i in range(n):
                for k in range(n):
                    assert abs(Q[i][k] - Qc[i][k]) <= R[i][k]


def test_ranges_stab(tmp_path):
    base = open(RG).read()
    rg = ranges.load(RG)
    assert rg.stab is not None and Fraction(*rg.stab.sigma) == 10 ** 8
    p = tmp_path / "neg.toml"
    p.write_text(base.replace("sigma_rad_s = 1e8", "sigma_rad_s = -1"))
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))
    p.write_text(base + '\n[spec.gain]\nbreak = "M2.g"\nmin = 65\n')
    with pytest.raises(ranges.RangesError):
        ranges.load(str(p))


@pytest.fixture(scope="module")
def ota():
    net, rg = prove.load_inputs(DECK, RG)
    rg = dataclasses.replace(rg, stab=ranges.StabSpec(sigma=(0, 1)))      # σ = 0: 38 leaves
    with tempfile.TemporaryDirectory() as d:
        tree, _st, _info = search.build(net, rg, jobs=1, ckpt_dir=d + "/c.parts",
                                        log=lambda *a: None)
        plain = vectors.parse_lean_text(vectors.to_lean_text(tree, net, rg, d))
    mem = vectors.plain_to_tree(plain, rg.param_names, [e.name for e in net.mos])
    tree2, ys, fails = stab.refine(net, rg, mem, log=lambda *a: None)
    assert not fails
    return net, rg, tree2, ys


@pytest.mark.deprecated_pyref
def test_ota_cover_and_text(ota):
    net, rg, tree, ys = ota
    text = stab.to_lean_stab_text(tree, ys, net, rg)
    pt = stab.parse_stab_text(text)
    assert pt is not None and pt[1] == ys
    assert stab.py_stab_verdict(net, rg, text, None) == (True, "")


@pytest.mark.deprecated_pyref
def test_ota_tampers(ota):
    net, rg, tree, ys = ota
    path = sorted(ys)[0]
    leaf = next(dataclasses.replace(lf, box=box) for p, box, lf in
                cert.iter_leaves(rg, tree, check.root_box(net, rg)) if p == path)
    y = ys[path]
    assert stab.check_stab_leaf(net, rg, leaf, y).ok
    # σ beyond the slowest pole (about 2.08e8 rad/s): must fail with the same certificate
    rg_hi = dataclasses.replace(rg, stab=ranges.StabSpec(sigma=(3 * 10**8, 1)))
    assert stab.check_stab_leaf(net, rg_hi, leaf, y).failed == "stab-q"
    # X with a sign flip: not positive definite
    bad = dataclasses.replace(y, X=[-v for v in y.X])
    assert stab.check_stab_leaf(net, rg, leaf, bad).failed in ("stab-x", "stab-q")
    # identity congruences: no longer dominant for this M
    flat = dataclasses.replace(y, LQ=[10 * D] * len(y.LQ))
    assert stab.check_stab_leaf(net, rg, leaf, flat).failed == "stab-q"
    short = dataclasses.replace(y, X=y.X[:-1])
    assert stab.check_stab_leaf(net, rg, leaf, short).failed == "structure"
    text = stab.to_lean_stab_text(tree, ys, net, rg)
    assert stab.parse_stab_text(text.replace(" Y ", " Z ", 1)) is None
    assert stab.parse_stab_text(text + " 0") is None


def test_stab_doc_states_the_fixed_values():
    """The docstring names what is fixed and what is not modelled."""
    from gen.net import prove, stab_emit
    net, rg = prove.load_inputs("specs/net/ota5_unity_cl.sp", "specs/net/ota5_unity_stab_cox.toml")
    doc = " ".join(stab_emit.stab_doc(net, rg).split())
    for words in ("in saturation each Meyer value is a point",
                  "CL, Cc, cox and cgso/cgdo are the deck's fixed values, not ranges",
                  "the rails and the input are AC ground, the current source has no impedance",
                  "wiring and supply impedance are not modelled; their effect is unknown in sign"):
        assert words in doc

    bw_net, bw_rg = prove.load_inputs("specs/net/ota5_unity_cl.sp", "specs/net/ota5_unity_bw_cox.toml")
    bdoc = " ".join(stab_emit.stab_doc(bw_net, bw_rg, bw=True).split())
    assert "the named input source is the only AC drive (zero source impedance)" in bdoc
    assert "the input are AC ground" not in bdoc
