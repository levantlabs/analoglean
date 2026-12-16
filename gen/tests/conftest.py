import os
import pathlib
import sys

import pytest

GEN = pathlib.Path(__file__).resolve().parents[1]
ROOT = GEN.parent
DEFAULT_CONFIG = ROOT / "specs" / "folded_cascode.toml"
# The user documentation: the README and the reference pages it links. Tests that pin a
# statement to one page read that page; tests that forbid a statement read all of them.
DOC_PAGES = ("README.md", "docs/tutorial.md", "docs/usage.md", "docs/theorems.md", "docs/trust.md",
             "docs/envelopes.md", "docs/development.md", "docs/glossary.md")


def doc(rel):
    """The text of one documentation page."""
    return (ROOT / rel).read_text(encoding="utf-8")


def section(text, heading, end=None):
    """`text` from the line `heading` (a Markdown heading) up to the next heading of the same
    or a higher level, or up to the first later line starting with `end` when that is given.
    Lines inside fenced code blocks are not headings (a `# comment` in a shell block)."""
    lines = text.split("\n")
    start = lines.index(heading)
    level = len(heading) - len(heading.lstrip("#"))
    fenced, stop = False, len(lines)
    for k in range(start + 1, len(lines)):
        ln = lines[k]
        if ln.startswith("```"):
            fenced = not fenced
        elif not fenced and (ln.startswith(end) if end is not None
                             else ln.startswith("#") and 0 < len(ln) - len(ln.lstrip("#")) <= level
                             and ln.lstrip("#").startswith(" ")):
            stop = k
            break
    return "\n".join(lines[start:stop]) + "\n"


def all_docs():
    """{page: text} of every documentation page."""
    return {rel: doc(rel) for rel in DOC_PAGES}

if str(GEN) not in sys.path:
    sys.path.insert(0, str(GEN))

# The gate of every test is the Lean checker executable, as in every command: the Python integer
# checker is DEPRECATED (user ruling 2026-12-14) and ANALOG_GATE=python-reference is refused.
# The executable: NETCHECK_EXE if set, else this tree's `lake build netcheck`. Tests that need it
# carry the marker `needs_exe` and are skipped, with that reason and counted in the summary,
# only where no built executable exists. The tests do not ask lake whether it is current
# (NETCHECK_EXE_UNCHECKED: a test setting, refused by acceptance and doctor; acceptance builds
# it first).
os.environ.pop("ANALOG_GATE", None)
os.environ.pop("ANALOG_PYREF_UNIT", None)
_EXE = os.environ.get("NETCHECK_EXE") or str(ROOT / ".lake" / "build" / "bin" / "netcheck")
HAVE_EXE = os.path.isfile(_EXE) and os.access(_EXE, os.X_OK)
if HAVE_EXE:
    os.environ["NETCHECK_EXE"] = _EXE
    os.environ["NETCHECK_EXE_UNCHECKED"] = "1"
    os.environ.setdefault("NETCHECK_EXE_REAL", _EXE)     # the real-executable tests run too
NO_EXE = ("no built Lean checker executable (NETCHECK_EXE, or this tree's "
          ".lake/build/bin/netcheck: `lake build netcheck`)")
_SKIPPED_NO_EXE = []
_DEPRECATED_RAN = []


def pytest_configure(config):
    config.addinivalue_line("markers", "slow: checks a generated Lean file with lake env lean (needs a current build)")
    config.addinivalue_line("markers", "lean_gate: runs the search with a stub Lean checker "
                            "executable (the test sets NETCHECK_EXE itself)")
    config.addinivalue_line("markers", "needs_exe: needs the real Lean checker executable; "
                            "skipped, and counted in the summary, where none is built")
    config.addinivalue_line("markers", "deprecated_pyref: a unit test of the DEPRECATED Python "
                            "integer checker (gen/net/pyref.py); it may call the checker "
                            "(ANALOG_PYREF_UNIT=1 for the test)")


# Test modules that start acceptance.sh or `./analog doctor`: both refuse NETCHECK_EXE_UNCHECKED
# (a test setting), so it is not in their environment; every other test keeps it.
_NO_UNCHECKED = {"test_acceptance_lines.py", "test_acceptance_greps.py", "test_doctor.py"}


def pytest_runtest_setup(item):
    if item.path.name in _NO_UNCHECKED:
        os.environ.pop("NETCHECK_EXE_UNCHECKED", None)
    elif HAVE_EXE:
        os.environ["NETCHECK_EXE_UNCHECKED"] = "1"
    if item.get_closest_marker("deprecated_pyref"):
        os.environ["ANALOG_PYREF_UNIT"] = "1"      # before its fixtures, module-scoped ones too
        _DEPRECATED_RAN.append(item.nodeid)
    else:
        os.environ.pop("ANALOG_PYREF_UNIT", None)
    if item.get_closest_marker("needs_exe") and not HAVE_EXE:
        _SKIPPED_NO_EXE.append(item.nodeid)
        pytest.skip(NO_EXE)


def pytest_terminal_summary(terminalreporter):
    terminalreporter.write_line(
        f"deprecated_pyref: {len(_DEPRECATED_RAN)} tests of the DEPRECATED Python integer "
        "checker ran (docs/usage.md)")
    if _SKIPPED_NO_EXE:
        terminalreporter.write_line(
            f"needs_exe: {len(_SKIPPED_NO_EXE)} tests SKIPPED: {NO_EXE}", yellow=True)
    elif HAVE_EXE:
        terminalreporter.write_line(
            f"needs_exe: none skipped (Lean checker executable: {os.environ['NETCHECK_EXE']})")
    else:
        terminalreporter.write_line(f"needs_exe: none skipped ({NO_EXE}; none was selected)")
