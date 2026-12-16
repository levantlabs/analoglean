"""DEPRECATED (user ruling 2026-12-14): the conformance-vector generators of the Python integer
checker (gen/net/pyref.py). They compute the Python checker's stage values and verdicts and
write them as Lean test files under NetCheckTests/, which are committed, frozen data: `lake build
NetCheckTests` checks every literal in Lean, and the Lean checker executable's own vectors are
committed under gen/tests/net/data/. They run only by hand (`python -m gen.net.vectors <kind>`
with ANALOG_PYREF_UNIT=1); nothing shipped imports them (gen/tests/net/test_pyref_static.py
exempts this package by name) and no test computes vectors with them."""
