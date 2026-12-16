"""Reference producer and checker for confinement (spec §14.16, gen/net/states_confine.py)
on beta_mult_startup_pd at its nominal ranges, the input of NetCheckTests/ConfineV.lean."""
import pytest

from net import confine, states_confine as SC
from net.pyref_gen.confine_vectors import CONFINE
from net.fixed import D
from net.pyref_gen.states_vectors import SPECS, load

# DEPRECATED: unit tests of the Python integer checker (user ruling 2026-12-14; docs/usage.md, Exit codes);
# they call the checker directly and decide nothing about a shipped result
pytestmark = pytest.mark.deprecated_pyref


@pytest.fixture(scope="module")
def nominal():
    text = (SPECS / "beta_mult_startup_pd_nom.toml").read_text() + CONFINE
    net, rg = load(text, SPECS / "beta_mult_startup_pd.sp")
    B, Rg = confine.statement(net, rg)
    B, Rg = [tuple(x) for x in B], [tuple(x) for x in Rg]
    tree, _ = SC.produce(net, rg, B, Rg, time_cap=300)
    return net, rg, B, Rg, tree


def test_statement_reads_the_confine_section(nominal):
    net, _, B, Rg, _ = nominal
    gi = list(net.nodes).index("G")
    assert Rg[gi] == (3 * D // 10, 3 * D // 4)
    assert all(Rg[i] == B[i] for i in range(len(B)) if i != gi)


def test_produced_tree_passes_and_round_trips(nominal):
    net, rg, B, Rg, tree = nominal
    assert SC.check(net, rg, tree, B, Rg).ok
    txt = SC.to_text(tree, net, rg)
    assert txt.startswith("NCF ")
    back = SC.from_text(txt, net, rg)
    assert SC.to_text(back, net, rg) == txt
    assert SC.check(net, rg, back, B, Rg).ok


def test_region_rules_fail_closed(nominal):
    net, rg, B, Rg, tree = nominal
    gi = list(net.nodes).index("G")
    assert SC.conf_rg_ok(B, Rg)
    assert not SC.conf_rg_ok(B, list(B))                      # Rg = B: no claim
    empty = list(Rg)
    empty[gi] = (Rg[gi][1], Rg[gi][0])
    assert not SC.conf_rg_ok(B, empty)                        # lo > hi at G
    assert not SC.check(net, rg, tree, B, list(B)).ok
    assert not SC.check(net, rg, tree, B, empty).ok
    narrow = list(Rg)
    narrow[gi] = (Rg[gi][0], Rg[gi][0] + D // 100)
    assert not SC.check(net, rg, tree, B, narrow).ok
