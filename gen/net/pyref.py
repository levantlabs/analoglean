"""DEPRECATED: the Python integer checker (the "Python reference").

User ruling 2026-12-14: the Python checker stays in the tree but is deprecated and is not
called by any shipped path. The Lean checker executable (`lake build netcheck`,
gen/net/leanexe.py) decides every verdict: each leaf of a search, each whole certificate and
each generated module (EVAL) before it is written. No result of this project rests on the
Python checker.

What it was: a bit-exact Python mirror of the NetCheck checkers (check.py's leaf check and
cover check, the gain / forced / UGF / PM / stability / bandwidth / states / confinement /
dead-state checks). It was the search's gate and `prove`'s cover check until the executable
served every kind.

This module is the one registry of its entry points. Each entry point is marked with
`@entry`, which on a call:
  - emits a DeprecationWarning and, once per process, a one-line notice on stderr;
  - appends a record to the file named by ANALOG_PYREF_LOG, when set (measurement: which test
    or command reached which entry point from where).
Test gen/tests/test_pyref_deprecated.py fails when a shipped module (gen/net outside the
checker's own modules, scripts/, the `analog` wrapper) references an entry point.
"""
import functools
import json
import os
import sys
import warnings

ENTRIES = {}             # "module.function" -> the undecorated function
_NOTICED = [False]
_SEEN = set()           # records written by this process (ANALOG_PYREF_LOG)
NOTICE = ("analog: DEPRECATED Python integer checker called ({name}); it decides nothing: "
          "the Lean checker executable is the gate (docs/net-checker-spec.md §21)")


def _caller(frame):
    """module:function of the first frame outside this module and the entry points."""
    codes = {f.__code__ for f in ENTRIES.values()}
    f = frame
    while f is not None and (f.f_code in codes or f.f_code.co_filename == __file__):
        f = f.f_back
    if f is None:
        return "?"
    return f"{f.f_globals.get('__name__', '?')}:{f.f_code.co_name}"


def entry(fn):
    """Mark a Python checker entry point (see the module docstring)."""
    name = f"{fn.__module__.rsplit('.', 1)[-1]}.{fn.__name__}"
    ENTRIES[name] = fn

    @functools.wraps(fn)
    def wrapper(*args, **kw):
        warnings.warn(f"{name}: the Python integer checker is deprecated; the Lean checker "
                      "executable decides", DeprecationWarning, stacklevel=2)
        if not _NOTICED[0]:
            _NOTICED[0] = True
            print(NOTICE.format(name=name), file=sys.stderr)
        log = os.environ.get("ANALOG_PYREF_LOG")
        if log:
            rec = (os.environ.get("PYTEST_CURRENT_TEST", "").split(" ")[0],
                   " ".join(sys.argv[:3]), name, _caller(sys._getframe(1)))
            if rec not in _SEEN:
                _SEEN.add(rec)
                with open(log, "a") as fh:
                    fh.write(json.dumps(dict(zip(("test", "argv", "entry", "caller"), rec)))
                             + "\n")
        return fn(*args, **kw)
    wrapper.__pyref_entry__ = name
    return wrapper
