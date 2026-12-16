"""Rule A12 of gen/net/audit_pvt.py on a committed PVT-box module:
with `--module`, the module's header pins (netlist, ranges, fit file and, for a sharded module,
its cert.nc2) are compared with the files the audit reads; without a certificate or a module
the rule says that it checked none, instead of a bare "0 certificate(s)"."""
import hashlib
import pathlib

import pytest

from conftest import ROOT
from net import audit_pvt

SPECS = ROOT / "specs" / "net"
DECK = SPECS / "ota5_unity_w7x.sp"
FIT = SPECS / "ota5_unity_w7x_pvt_fit.toml"
DC = (ROOT / "AnalogLeanCerts" / "Ota5UnityW7Pvt.lean", SPECS / "ota5_unity_w7x_pvt.toml")
GAIN = (ROOT / "AnalogLeanCerts" / "Ota5UnityW7PvtGain.lean", SPECS / "ota5_unity_w7x_pvt_gain.toml")


def _need(*paths):
    for p in paths:
        if not p.is_file():
            pytest.skip(f"{p.relative_to(ROOT)} is not in this tree")


def _a12(module, rg, certs=()):
    return audit_pvt.a12_problems(str(DECK), str(rg), str(FIT), {"deck_sha256": _sha(DECK)},
                                  certs, [str(module)] if module else [])


def _sha(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()


@pytest.mark.parametrize("which", [DC, GAIN], ids=["dc", "gain"])
def test_committed_module_pins_match_its_inputs(which):
    module, rg = which
    _need(module, rg, FIT)
    bad, text = _a12(module, rg)
    assert bad == [], bad
    assert module.stem in text and "netlist, ranges, fit file" in text
    if module.stem.endswith("Gain"):
        assert "cert.nc2" in text


def test_module_for_other_ranges_is_refused():
    (module, _), (_, other) = DC, GAIN
    _need(module, other, FIT)
    bad, _ = _a12(module, other)
    assert any("ranges" in b for b in bad), bad


@pytest.mark.parametrize("old,new,what", [
    ("fit file specs/net/ota5_unity_w7x_pvt_fit.toml sha256 5", "fit file specs/net/ota5_unity_w7x_pvt_fit.toml sha256 6", "fit file"),
    ("netlist: specs/net/ota5_unity_w7x.sp sha256 0", "netlist: specs/net/ota5_unity_w7x.sp sha256 1", "netlist"),
])
def test_changed_pin_is_refused(tmp_path, old, new, what):
    module, rg = DC
    _need(module, rg, FIT)
    text = module.read_text()
    assert old in text
    copy = tmp_path / module.name
    copy.write_text(text.replace(old, new, 1))
    bad, _ = _a12(copy, rg)
    assert any(what in b for b in bad), bad


def test_missing_pin_is_refused(tmp_path):
    module, rg = DC
    _need(module, rg, FIT)
    copy = tmp_path / module.name
    copy.write_text("\n".join(ln for ln in module.read_text().splitlines()
                              if not ln.startswith("ranges: ")) + "\n")
    bad, _ = _a12(copy, rg)
    assert any("no `ranges:" in b for b in bad), bad


def test_changed_certificate_is_refused(tmp_path):
    module, rg = GAIN
    _need(module, rg, FIT)
    cert = ROOT / "AnalogLeanCerts" / module.stem / "cert.nc2"
    copy, rg = _gain_copy(tmp_path, cert=cert.read_bytes() + b"\n")
    bad, _ = _a12(copy, rg)
    assert any("cert.nc2" in b for b in bad), bad


def test_nothing_given_says_what_was_not_checked():
    _need(DC[1], FIT)
    bad, text = _a12(None, DC[1])
    assert bad == []
    assert "no certificate or module given" in text and "check_cert_axioms" in text


def test_acceptance_passes_the_module():
    acc = (ROOT / "scripts" / "acceptance.sh").read_text()
    calls = [ln for ln in acc.splitlines() if "-m gen.net.audit_pvt" in ln]
    assert calls and all('--module "$f"' in ln for ln in calls), calls


def _gain_copy(tmp_path, edit=lambda t: t, cert=None):
    """A copy of the sharded gain module's final file (edited) with its cert.nc2 (or `cert`)
    under tmp_path/AnalogLeanCerts."""
    import shutil
    module, rg = GAIN
    _need(module, rg, FIT)
    d = tmp_path / "AnalogLeanCerts"
    shutil.copytree(ROOT / "AnalogLeanCerts" / module.stem, d / module.stem)
    copy = d / module.name
    copy.write_text(edit(module.read_text()))
    if cert is not None:
        (d / module.stem / "cert.nc2").write_bytes(cert)
    return copy, rg


def _cert_line(text):
    return next(ln for ln in text.splitlines() if ln.startswith("certificate: "))


@pytest.mark.parametrize("how", ["missing", "duplicate", "malformed", "other path"])
def test_sharded_module_needs_exactly_one_canonical_certificate_pin(tmp_path, how):
    """The recheck's three edits (A12 passed them) and a pin naming another file: the rule is
    check_cert_axioms.pvt_cert_pin_problems, exactly one `certificate: <Name>/cert.nc2 sha256
    <64 hex>` line, the file hashing to it."""
    def edit(t):
        line = _cert_line(t)
        return {"missing": t.replace(line + "\n", ""),
                "duplicate": t.replace(line, line + "\n" + line),
                "malformed": t.replace(line, line[:-1]),
                "other path": t.replace(line, line.replace("/cert.nc2", "/other.nc2"))}[how]
    copy, rg = _gain_copy(tmp_path, edit)
    bad, _ = _a12(copy, rg)
    assert any("certificate" in b for b in bad), bad


def test_sharded_module_wrong_certificate_hash_is_refused(tmp_path):
    copy, rg = _gain_copy(tmp_path, cert=b"NC2 0\n")
    bad, _ = _a12(copy, rg)
    assert any("cert.nc2" in b for b in bad), bad


def test_unsharded_module_must_not_carry_a_certificate_pin(tmp_path):
    module, rg = DC
    _need(module, rg, FIT)
    copy = tmp_path / module.name
    copy.write_text(module.read_text().replace("\nbody-sha256: ", "\ncertificate: X/cert.nc2 sha256 "
                                               + "0" * 64 + "\nbody-sha256: ", 1))
    bad, _ = _a12(copy, rg)
    assert any("certificate" in b for b in bad), bad


def test_sharded_copy_passes(tmp_path):
    copy, rg = _gain_copy(tmp_path)
    bad, text = _a12(copy, rg)
    assert bad == [] and "cert.nc2" in text, bad


def _ws(t, sep):
    return "\n".join(ln + sep if ln.startswith("import AnalogLeanCerts.") else ln
                     for ln in t.split("\n"))


@pytest.mark.parametrize("sep", [" ", "\t"], ids=["space", "tab"])
@pytest.mark.parametrize("pin", [True, False], ids=["pin", "no-pin"])
def test_whitespace_variant_of_the_part_imports_does_not_hide_the_shape(tmp_path, sep, pin):
    """The fix-quality review: with a trailing space after each Part import the module was no
    longer seen as sharded and a missing certificate pin passed. Sharding is the module's kind
    (check_cert_axioms.kind_of: gain_fitpvts_N); a non-canonical import line is refused, and
    so is the missing pin."""
    def edit(t):
        t = _ws(t, sep)
        return t if pin else t.replace(_cert_line(t) + "\n", "")
    copy, rg = _gain_copy(tmp_path, edit)
    bad, _ = _a12(copy, rg)
    assert any("import" in b for b in bad), bad
    if not pin:
        assert any("certificate" in b for b in bad), bad


def test_missing_part_file_is_refused(tmp_path):
    copy, rg = _gain_copy(tmp_path)
    (copy.parent / copy.stem / "Part7.lean").unlink()
    bad, _ = _a12(copy, rg)
    assert any("Part7" in b or "parts" in b for b in bad), bad


def test_part_count_against_the_kind_is_checked(tmp_path):
    """The kind says 8 parts; an import dropped makes the file set and imports disagree."""
    copy, rg = _gain_copy(tmp_path, lambda t: t.replace(
        "import AnalogLeanCerts.Ota5UnityW7PvtGain.Part7\n", ""))
    bad, _ = _a12(copy, rg)
    assert any("import" in b for b in bad), bad
