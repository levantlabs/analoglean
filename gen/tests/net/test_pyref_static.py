"""No shipped code calls the deprecated Python integer checker (user ruling 2026-12-14).

Static: every non-test module under gen/net (subpackages included) and scripts/, and the shell
entry points (`analog`, scripts/*.sh), is scanned; it fails if one imports or uses an entry
point of the checker (pyref.ENTRIES: `module.function`) outside the checker's own modules
(DEPRECATED: the modules that define entry points, plus gain.py, whose stage hook calls
check_leaf). Exempt by name: the package of the deprecated conformance-vector generators
(GENERATORS_DIR, gen/net/pyref_gen/), which wrote the committed, frozen NetCheckTests vectors and
run only by hand."""
import ast
import pathlib
import re

from net import pyref
import net.bw, net.cert, net.check, net.dead, net.freq, net.stab, net.states  # noqa: E401,F401
import net.states_confine, net.states_slope, net.states_v2, net.states_v3, net.vectors  # noqa

ROOT = pathlib.Path(__file__).resolve().parents[3]
NET = ROOT / "gen" / "net"

ENTRY = {}
for _k in pyref.ENTRIES:
    _m, _f = _k.split(".")
    ENTRY.setdefault(_m, set()).add(_f)
DEPRECATED = set(ENTRY) | {"gain"}
GENERATORS_DIR = NET / "pyref_gen"


def uses(path: pathlib.Path) -> list:
    """[(line, "module.function")] of checker entry points imported or used in `path`."""
    tree = ast.parse(path.read_text())
    alias, out = {}, []
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom):
            last = (n.module or "").split(".")[-1]
            for a in n.names:
                if last in ENTRY and a.name in ENTRY[last]:
                    out.append((n.lineno, f"{last}.{a.name}"))
                elif a.name in ENTRY:            # from . import check [as c]
                    alias[a.asname or a.name] = a.name
        elif isinstance(n, ast.Import):
            for a in n.names:
                last = a.name.split(".")[-1]
                if last in ENTRY:
                    alias[a.asname or last] = last
    for n in ast.walk(tree):
        if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name):
            m = alias.get(n.value.id)
            if m and n.attr in ENTRY[m]:
                out.append((n.lineno, f"{m}.{n.attr}"))
    return out


def shipped_python():
    for p in sorted(NET.rglob("*.py")) + sorted((ROOT / "scripts").glob("*.py")):
        if "tests" in p.parts:
            continue
        if p.parent == NET and p.stem in DEPRECATED:
            continue
        if GENERATORS_DIR in p.parents:
            continue
        yield p


def test_registry_is_complete_enough_to_mean_something():
    assert len(pyref.ENTRIES) >= 36
    assert {"check.check_leaf", "cert.check_cover", "vectors.py_verdict",
            "dead.check_any"} <= set(pyref.ENTRIES)


def test_no_shipped_module_calls_the_python_checker():
    bad = [f"{p.relative_to(ROOT)}:{ln}: {e}" for p in shipped_python() for ln, e in uses(p)]
    assert not bad, "the deprecated Python checker is called from shipped code:\n" + "\n".join(bad)


def test_the_scan_sees_a_call():
    """The scanner itself: each import form it must recognise."""
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        p = pathlib.Path(d) / "m.py"
        for src in ("from . import check\ncheck.check_leaf(1, 2, 3)\n",
                    "from .check import check_leaf\n",
                    "from . import cert as c\nc.check_cover(1)\n",
                    "import gen.net.vectors as V\nV.py_verdict(1)\n"):
            p.write_text(src)
            assert uses(p), src


def test_shell_entry_points_do_not_select_or_call_it():
    pat = re.compile(r"check_leaf|check_cover|py_\w*verdict|check_states|check_dead")
    for p in [ROOT / "analog"] + sorted((ROOT / "scripts").glob("*.sh")):
        for i, line in enumerate(p.read_text().splitlines(), 1):
            code = re.sub(r'"[^"]*"', '""', line.split("#", 1)[0])    # messages are not code
            assert not pat.search(code), f"{p.name}:{i}: {line.strip()}"
            assert not re.search(r"ANALOG_GATE=python-reference", code), f"{p.name}:{i}"


def test_the_generators_are_only_in_their_deprecated_package():
    """No `*_vectors` module that calls the checker is left outside gen/net/pyref_gen/."""
    for p in NET.glob("*_vectors*.py"):
        assert not uses(p), f"{p.name} calls the checker: move it to gen/net/pyref_gen/"
    assert len(list(GENERATORS_DIR.glob("*_vectors*.py"))) == 14


def test_the_vector_reference_search_is_reachable_only_from_the_vector_generators():
    """The deprecated conformance-vector generators' reference search (pyref_gen/ref_search.py,
    search._VECTOR_REFERENCE) is allowed by name: only that module sets the hook, only the
    vector generators (pyref_gen/, vectors.py's load_certified) name it, and no shipped
    command, the `analog` wrapper or a script reaches it."""
    allowed = {GENERATORS_DIR / "ref_search.py"}
    for p in sorted(NET.rglob("*.py")):
        tree = ast.parse(p.read_text())
        for n in ast.walk(tree):
            targets = (n.targets if isinstance(n, ast.Assign)
                       else [n.target] if isinstance(n, (ast.AnnAssign, ast.AugAssign)) else [])
            for t in targets:
                if isinstance(t, ast.Attribute) and t.attr == "_VECTOR_REFERENCE":
                    assert p in allowed, f"{p.relative_to(ROOT)}:{n.lineno} sets the hook"
                if isinstance(t, ast.Name) and t.id == "_VECTOR_REFERENCE":
                    assert p == NET / "search.py", f"{p.relative_to(ROOT)}:{n.lineno}"
            names = ([a.name for a in n.names] + [getattr(n, "module", None) or ""]
                     if isinstance(n, (ast.Import, ast.ImportFrom)) else
                     [n.value] if isinstance(n, ast.Constant) and isinstance(n.value, str) else [])
            if any("ref_search" in x for x in names):     # an import or a `-m` module string
                assert p.parent == GENERATORS_DIR or p == NET / "vectors.py", \
                    f"{p.relative_to(ROOT)}:{n.lineno}"
    shells = [ROOT / "analog", *sorted((ROOT / "scripts").glob("*"))]
    for p in shells:
        if p.is_file():
            assert "ref_search" not in p.read_text(errors="replace"), p.relative_to(ROOT)
    src = (NET / "search.py").read_text()
    assert re.search(r"^_VECTOR_REFERENCE = None$", src, re.M)
