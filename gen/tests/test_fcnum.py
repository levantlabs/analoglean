import ast
import random

import pytest

from conftest import GEN
import fcnum


def load_lean_A():
    """Load fullcheck.lean_A without running fullcheck's module-level sampling loop."""
    tree = ast.parse((GEN / "fullcheck.py").read_text())
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "lean_A")
    ns = {}
    exec(compile(ast.Module(body=[fn], type_ignores=[]), "fullcheck.py", "exec"), ns)
    return ns["lean_A"]


BOX = {'gm1': (1478, 1999), 'gm5': (714, 966), 'gm7': (1045, 1414), 'gmb5': (107, 242),
       'gmb7': (156, 354), 'gds1': (13, 20), 'gds3': (16, 25), 'gds5': (16, 25),
       'gds7': (13, 20), 'gds9': (6, 10), 'gL': (0, 0.1)}


def test_gain_matches_fullcheck_lean_A():
    lean_A = load_lean_A()
    rng = random.Random(7)
    sets = [{k: lo for k, (lo, hi) in BOX.items()}, {k: hi for k, (lo, hi) in BOX.items()}]
    sets += [{k: rng.uniform(lo, hi) for k, (lo, hi) in BOX.items()} for _ in range(3)]
    for p in sets:
        assert fcnum.gain(p) == pytest.approx(lean_A(p), rel=1e-12)


def test_gain_with_zero_conductance_denominator_is_infinite():
    # gL = 0 and every gds = 0: nothing loads the output, the gain is unbounded
    ss = {"gL": 0.0}
    for k in ("1", "3", "5", "7", "9", "11"):
        ss.update({f"gm{k}": 100.0, f"gds{k}": 0.0, f"gmb{k}": 10.0})
    assert fcnum.gain(ss) == float("inf")
