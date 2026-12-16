"""Every request kind routing.py's table sends to the Lean checker executable, against the real
executable: the certificate of a committed module is accepted, a damaged control (first leaf's
tube shrunk to w = 1) is rejected, as a whole certificate and as a leaf. The examples of
another device law (Ota5UnityLin, Ota5UnityBD) have no executable route: unsupported (exit 6),
and the client builds no request for them; the deprecated Python checker's own verdict on them
is a `deprecated_pyref` test.

The real-executable tests are marked `needs_exe` (the executable: gen/tests/conftest.py); without
a built one they skip, counted in the summary. Kinds with no committed module to take a certificate
from are listed in NO_COMMITTED_MODULE and are not tested here."""
import os
import pathlib

import pytest

from gen.net import cert, exe_vectors, lean_emit, leanexe, netlist, ranges, routing, vectors


ROOT = pathlib.Path(__file__).resolve().parents[3]
CERTS = ROOT / "AnalogLeanCerts"

# (LEAF kind, CERT kind) -> a committed module whose certificate is of that kind
MODULE_OF = {("dc", "nc1"): "Ota5Unity", ("gain", "nc2"): "Ota5UnityGain",
             ("forced", "nc3"): "Ota5Open", ("fit-gain", "fit-nc2"): "Ota5UnityFitGainTt27",
             ("xdc", "xnc1"): "PtatDiode", ("xwdc", "xwnc1"): "Ota5UnityMm",
             ("xgain", "xnc2"): "Ota5UnitySzg"}
# whole-certificate kinds (routing.FINAL_CERT) -> a committed module stating that checker
FINAL_MODULE_OF = {"nc4": "Ota5UnityUgf", "nc4-2": "Ota5UnityUgfCox", "nc5": "Miller2UnityPmCox",
                   "nc5x": "Miller2UnityXoverCox", "nc6": "Ota5UnityStabCox",
                   "nc7": "Ota5UnityBw25Cox"}
# the process-box modules (device model fitpvt) are not committed in this tree
NO_COMMITTED_MODULE = {("pvt-dc", "pvt-nc1"), ("pvt-gain", "pvt-nc2")}

real = pytest.mark.needs_exe     # NETCHECK_EXE_REAL: set by gen/tests/conftest.py


def table_kinds():
    return {(r.leaf, r.cert) for r in routing.TABLE.values() if r.search == "lean"}


def test_every_executable_kind_of_the_table_has_a_module_or_is_listed():
    assert table_kinds() == set(MODULE_OF) | NO_COMMITTED_MODULE
    assert not set(MODULE_OF) & NO_COMMITTED_MODULE
    assert set(routing.FINAL_CERT.values()) == set(FINAL_MODULE_OF)


def _whole_cert(text):
    """The module's whole certificate string (any `def …cert : String`), whitespace joined."""
    import re
    m = re.search(r'^def (\w*cert) : String := ("(?:[^"\\]|\\.)*")', text, re.S | re.M)
    return " ".join(lean_emit._unq(m.group(2)[1:-1]).split())


def _narrow(claim):
    """The claim with every window shrunk to its lower end plus one fixed-point unit: a spec
    the module's certificate cannot meet (the damaged control of a whole certificate)."""
    import dataclasses
    from fractions import Fraction
    w = {}
    for nd, (lo, hi) in claim.windows.items():
        a = Fraction(*lo)
        b = a + Fraction(1, 10**12)
        w[nd] = ((a.numerator, a.denominator), (b.numerator, b.denominator))
    return dataclasses.replace(claim, windows=w)


ALL_CERT_KINDS = sorted([(c, m) for (_, c), m in MODULE_OF.items()] + list(FINAL_MODULE_OF.items()))


@real
@pytest.mark.parametrize("ckind,mod", ALL_CERT_KINDS)
def test_real_executable_judges_every_cert_kind(ckind, mod, monkeypatch):
    """Every CERT kind the table can send, on the real binary: the committed module's whole
    certificate with its own circuit (the module's definitions, verbatim) is ok; with every spec
    window narrowed to one unit it is fail."""
    monkeypatch.setenv("NETCHECK_EXE", os.environ["NETCHECK_EXE_REAL"])
    monkeypatch.setenv("ANALOG_GATE", "lean")
    text, net, rg, _, _ = _module(mod)
    route = routing.route(net, rg)
    import re
    checker = next(c for c in route.checkers
                   if re.search(r"^theorem \w*checked : " + re.escape(c) + r"\s", text, re.M))
    assert routing.final_cert(net, rg, checker) == ckind
    claim = lean_emit.read_claim_raw(text)
    if rg.solve is not None:            # the circuit source takes radii by unknown
        from gen.net import forced
        claim = forced.claim_by_unknown(net, rg, claim)
    ctext = _whole_cert(text)
    with leanexe.LeanChecker(net, rg, claim=claim) as g:
        assert g.check_cert(ctext, ckind)
    with leanexe.LeanChecker(net, rg, claim=_narrow(claim)) as g:
        assert not g.check_cert(ctext, ckind)


@real
@pytest.mark.parametrize("kinds", sorted(MODULE_OF))
def test_real_executable_accepts_committed_and_rejects_damaged(kinds, tmp_path):
    leaf, ckind = kinds
    V = exe_vectors.module_vectors(CERTS / f"{MODULE_OF[kinds]}.lean")
    got = {(v["req"], v["expect"]) for v in V}
    assert {(f"CERT {ckind}", "ok"), (f"CERT {ckind}", "fail"),
            (f"LEAF {leaf}", "ok"), (f"LEAF {leaf}", "fail")} <= got
    path = tmp_path / "v.jsonl"
    exe_vectors.write(path, [str(CERTS / f"{MODULE_OF[kinds]}.lean")], x=False)   # this module only
    lines = []
    bad = exe_vectors.run(path, exe=os.environ["NETCHECK_EXE_REAL"], log=lines.append)
    assert bad == 0, lines


def _module(mod):
    text = (CERTS / f"{mod}.lean").read_text()
    if hasattr(exe_vectors, "_bind_fit"):      # a fitted module names its fit file
        exe_vectors._bind_fit(text)
    rg = ranges.load(exe_vectors._pin(text, "ranges"))
    net = netlist.load(exe_vectors._pin(text, "netlist"), models=rg.models)
    try:
        which, ctext = exe_vectors._cert_string(text)
    except ValueError:                          # NC4-NC7: read by _whole_cert
        which, ctext = None, None
    return text, net, rg, which == "gcert", ctext


# another device law: no executable route (Ota5UnityMm and Ota5UnitySzg, once in this list,
# are now the executable's xwdc and xgain kinds)
FOUR = [pytest.param("Ota5UnityLin", ("level1lin", "dc")),
        pytest.param("Ota5UnityBD", ("level1bd", "dc"))]


@pytest.mark.parametrize("mod,key", FOUR)
def test_the_examples_of_another_device_law_are_unsupported(mod, key, monkeypatch, tmp_path):
    """No executable route: unsupported (exit 6), never judged by Python; no request is built."""
    text, net, rg, gain, ctext = _module(mod)
    assert (rg.device_model, routing.kind_of(net, rg)) == key
    with pytest.raises(routing.RoutingError, match="unsupported under the Lean gate"):
        routing.route(net, rg)
    assert key in routing.unsupported_under_lean()
    # no request can be built for it, even with an executable present
    exe = tmp_path / "netcheck"
    exe.write_text("#!/bin/sh\necho started >> %s\nexit 0\n" % (tmp_path / "ran"))
    exe.chmod(0o755)
    monkeypatch.setenv("NETCHECK_EXE", str(exe))
    with pytest.raises(leanexe.LeanExeError, match="no CERT kind"):
        leanexe.LeanChecker(net, rg)
    assert not (tmp_path / "ran").exists()


@pytest.mark.deprecated_pyref
@pytest.mark.parametrize("mod,key", FOUR)
def test_the_python_reference_judges_the_examples_of_another_device_law(mod, key):
    """DEPRECATED (the Python checker's own verdict): the committed certificate accepted, the
    damaged one rejected."""
    text, net, rg, gain, ctext = _module(mod)
    names, mos = rg.param_names, [e.name for e in net.mos]
    plain = vectors.parse_gain_text(ctext) if gain else vectors.parse_lean_text(ctext)
    conv = vectors.gain_plain_to_tree if gain else vectors.plain_to_tree
    claim = lean_emit.read_claim_raw(text)
    assert claim is not None
    ok = cert.check_cover(net, rg, conv(plain, names, mos))
    assert ok.ok, ok.failures[:1]
    bad = cert.check_cover(net, rg, conv(exe_vectors._shrink(plain, gain), names, mos))
    assert not bad.ok and "self-map" in bad.failures[0][1]
