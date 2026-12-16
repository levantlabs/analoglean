"""stab_xcheck's ngspice side: retries, the time-scaled `.pz` deck, pole matching, counts."""
import numpy as np
import pytest

from gen.net import numeric, prove, spicecheck, stab_xcheck as sx

DECK, RG = "specs/net/miller2_unity.sp", "specs/net/miller2_unity_stab_cox.toml"
needs_ngspice = pytest.mark.skipif(spicecheck.ngspice_path() is None, reason="no ngspice")


def _pts():
    net, rg = prove.load_inputs(DECK, RG)
    model = numeric.Model(net, rg)
    pn, _ = numeric.nominal_solution(model)
    return net, rg, model, [pn] + list(numeric.sample_points(rg, 72, 0)[:72])


def test_match_poles():
    ev = np.array([-5e9, -1e9, -6e8, -1.2e8 - 1.7e8j, -1.2e8 + 1.7e8j])
    assert sx.match_poles(list(ev), ev, 1e-5) == ([], True)
    # the give-up artefact: −1.00000e9 against −1.00226e9 matches nothing; slowest still found
    un, slow = sx.match_poles([-1.0e9, -6e8, -1.2e8 - 1.7e8j, -1.2e8 + 1.7e8j],
                              np.array([-5e9, -1.00226e9, -6e8, -1.2e8 - 1.7e8j,
                                        -1.2e8 + 1.7e8j]), 1e-5)
    assert un == [-1.0e9] and slow
    un, slow = sx.match_poles([-5e9, -6e8], ev, 1e-5)          # subset without the slowest
    assert un == [] and not slow
    un, _ = sx.match_poles([-6e8, -6e8], ev, 1e-5)               # one eigenvalue, one pole
    assert len(un) == 1


def test_pz_deck_scales_every_capacitance():
    net, rg, _m, pts = _pts()
    sp = open(DECK).read()
    d1, d2 = sx.pz_deck(net, rg, sp, pts[31], "A"), sx.pz_deck(net, rg, sp, pts[31], "A", 2.0)
    c = lambda d: sorted(l.split()[3] for l in d.splitlines() if l.startswith("C"))
    assert c(d1) == ["1.5p", "2p"] and c(d2) == ["3e-12", "4e-12"]
    tox = lambda d: [float(t[4:]) for t in d.split() if t.startswith("tox=")]
    assert all(abs(b - a / 2) < 1e-9 * a for a, b in zip(tox(d1), tox(d2)))
    ov = lambda d: [float(t[5:]) for t in d.split() if t.startswith(("cgso=", "cgdo="))]
    assert ov(d2) == [2 * x for x in ov(d1)]


@needs_ngspice
def test_gave_up_points_and_nonconverging_op():
    """Points 31 and 45: `.pz` gives up at the plain deck (prints −1.00000e9); the time-scaled
    deck returns all five poles. Point 47: the plain op fails, `.nodeset` converges."""
    net, rg, model, pts = _pts()
    sp, exe = open(DECK).read(), spicecheck.ngspice_path()
    for i in (31, 45, 47):
        x = numeric.solve(net, rg, pts[i], model=model)
        x = x[0] if isinstance(x, tuple) else x
        poles, lv, scaled, gave = sx.spice_poles(net, rg, sp, pts[i], exe, net.nodes[0], x)
        J = model.J(x, pts[i])
        from gen.net import numfreq
        C = numfreq.cap_float_at(net, rg, model, x, pts[i])
        ev = np.linalg.eigvals(-np.linalg.solve(C, J))
        assert len(poles) == 5 and not gave
        assert sx.match_poles(poles, ev, sx.TOL_POLE) == ([], True)
        assert scaled == (i != 47) and lv == (1 if i == 47 else 0)
