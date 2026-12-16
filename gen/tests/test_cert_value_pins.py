"""The value audit's header pins (scripts/check_cert_values.py):
recorded paths are decoded by the generator's own rule (gen/net/header_path.py: spaces, '%',
dashes next to '/', unicode), and a module whose header lacks a deck or ranges pin, or whose
pinned file is missing or changed, is an error, never a skip; only the named SPECIAL list is left
out, and the audit reports how many modules it audited and how many it left out."""
import importlib.util
import pathlib

import pytest

from conftest import ROOT
from net import header_path, prove


def _cv():
    spec = importlib.util.spec_from_file_location(
        "check_cert_values", ROOT / "scripts" / "check_cert_values.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


NAMES = ["plain.toml", "with space.toml", "two  spaces\tand tab.sp", "100%.toml", "%20.toml",
         "%2D-dash.toml", "a-/b", "x/-y", "dé-jà vu.toml", "日本 語.sp", "wide　space.toml",
         "nbsp here.sp", "trailing-"]


@pytest.mark.parametrize("s", NAMES)
def test_encode_decode_round_trip(s):
    e = header_path.encode(s)
    assert header_path.decode(e) == s
    assert not any(c.isspace() for c in e) and "/-" not in e and "-/" not in e


def _inputs(tmp_path, deck_name, rg_name):
    d = tmp_path / "sub dir" / deck_name
    d.parent.mkdir(parents=True, exist_ok=True)
    d.write_text((ROOT / "specs" / "net" / "ota5_unity.sp").read_text())
    r = tmp_path / "sub dir" / rg_name
    r.write_text((ROOT / "specs" / "net" / "ota5_unity.toml").read_text())
    return d, r


@pytest.mark.parametrize("deck_name,rg_name", [("ota 5.sp", "ota 5 ranges.toml"),
                                               ("ota%20.sp", "100% r.toml"),
                                               ("ötä-5.sp", "日本 ranges.toml")])
def test_value_audit_finds_files_with_encoded_names(tmp_path, deck_name, rg_name):
    cv = _cv()
    d, r = _inputs(tmp_path, deck_name, rg_name)
    assert prove.resolve(prove.relpath(d)) == d.resolve()
    import types
    model = prove.model_header(types.SimpleNamespace(device_model="level1t"))
    text = prove.header(d, r, "test", "body\n", (), model) + "body\n"
    assert cv.header_inputs(text) == (d.resolve(), r.resolve())
    assert cv.pin_problems(text) == []
    # a header that does not name the device model is rejected
    bare = prove.header(d, r, "test", "body\n") + "body\n"
    assert any("does not name the device model" in p for p in cv.pin_problems(bare))
    # the expected values are computed from the decoded files (the deck and ranges read)
    exp = cv.expected(*cv.header_inputs(text), text)
    assert "netlist" in exp and "ranges" in exp


def _ota():
    return (ROOT / "AnalogLeanCerts" / "Ota5Unity.lean").read_text(encoding="utf-8")


def _problems(cv, text, name="Ota5Unity"):
    return cv.problems([name], "", {name: text}, {name: []})


def test_missing_ranges_pin_is_an_error_not_a_skip():
    cv = _cv()
    text = _ota()
    lines = text.split("\n")
    gone = "\n".join(x for x in lines if not x.startswith("ranges: "))
    assert gone != text
    ps = _problems(cv, gone)
    assert any("no `ranges: <path> sha256 <hex>` line" in p for p in ps), ps
    assert cv.COUNTS["audited"] == [] and cv.COUNTS["special"] == []
    no_net = "\n".join(x for x in lines if not x.startswith("netlist: "))
    assert any("no `netlist:" in p for p in _problems(cv, no_net))
    assert cv.header_inputs(gone) is None


def test_missing_or_changed_pinned_file_is_an_error(tmp_path):
    cv = _cv()
    text = _ota()
    rec = next(x for x in text.split("\n") if x.startswith("ranges: ")).split()[1]
    moved = text.replace(f"ranges: {rec} ", "ranges: specs/net/no%20such.toml ", 1)
    assert any("does not exist" in p for p in _problems(cv, moved))
    h = next(x for x in text.split("\n") if x.startswith("netlist: ")).split()[3]
    changed = text.replace(h, "0" * 64, 1)
    assert any("netlist" in p and "sha256 differs" in p for p in _problems(cv, changed))


def _named(text):
    """`text` with the reference model's header line (as the generator writes it) if it has no
    model line yet."""
    import types
    if "\ndevice model: " in text.split("\n-/\n")[0]:
        return text
    line = prove.model_header(types.SimpleNamespace(device_model="level1t"))
    return text.replace("\nevaluation: ", "\n" + line + "evaluation: ", 1)


def test_header_must_name_the_device_model_of_the_ranges_file():
    """The value audit rejects a module whose header has no device-model line, two of them, or
    a model other than the pinned ranges file's (never a skip: the module is not audited)."""
    cv = _cv()
    good = _named(_ota())
    assert cv.pin_problems(good) == []
    lines = good.split("\n")
    i = next(k for k, x in enumerate(lines) if x.startswith("device model: "))
    none = "\n".join(lines[:i] + lines[i + 2:])
    assert "device model" not in none.split("\n-/\n")[0]
    ps = _problems(cv, none)
    assert any("does not name the device model" in p for p in ps), ps
    assert cv.COUNTS["audited"] == []
    twice = "\n".join(lines[:i + 2] + lines[i:])
    assert any("does not name the device model" in p for p in cv.pin_problems(twice))
    both = "\n".join(lines[:i] + ["device family: fitted (spec §18); fit file x sha256 "
                                  + "0" * 64 + ";"] + lines[i:])
    assert any("does not name the device model" in p for p in cv.pin_problems(both))
    other = good.replace("device model: level1t (", "device model: level1lin (", 1)
    assert any("names device model level1lin; the pinned ranges file selects level1t" in p
               for p in cv.pin_problems(other))
    # a line in the BODY does not count
    moved = none.replace("\n-/\n", "\n-/\n-- device model: level1t (x)\n", 1)
    assert any("does not name the device model" in p for p in cv.pin_problems(moved))


def test_special_list_is_named_and_counted(monkeypatch):
    cv = _cv()
    text = _ota()
    lines = text.split("\n")
    gone = "\n".join(x for x in lines if not x.startswith("ranges: "))
    monkeypatch.setattr(cv, "SPECIAL", {"Ota5Unity": "test: a module with no ranges file"})
    assert _problems(cv, gone) == []
    assert cv.COUNTS == {"audited": [], "special": ["Ota5Unity"]}
    line = cv.counts_line(["Ota5Unity"])
    assert "0 of 1 modules audited, 1 in the special list" in line
    assert "Ota5Unity: test: a module with no ranges file" in line


def test_every_module_on_disk_has_complete_pins():
    """No committed module needs the special list today: each pins its deck and ranges file."""
    cv = _cv()
    import sys
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_cert_axioms as ca
    assert cv.SPECIAL == {}
    for m in ca.modules_on_disk():
        assert cv.pin_problems(ca.module_text(m)) == [], m


def test_acceptance_cert_inputs_decodes_and_keeps_spaces(tmp_path):
    """acceptance.sh's cert_inputs (the cross-check steps' deck and ranges arguments) decodes the
    recorded paths by the same rule and keeps a name with spaces one argument."""
    import re
    import subprocess
    import sys
    script = (ROOT / "scripts" / "acceptance.sh").read_text()
    fn = re.search(r"^cert_inputs\(\) \{\n.*?^\}\n", script, re.M | re.S).group(0)
    d, r = _inputs(tmp_path, "ota 5 %.sp", "日本 ranges.toml")
    mod = tmp_path / "M.lean"
    mod.write_text(prove.header(d, r, "test", "body\n") + "body\n")
    sh = ('PY=' + sys.executable + '\n' + fn +
          'mapfile -t ins < <(cert_inputs "$1"); printf "<%s>\\n" "${ins[@]}"')
    out = subprocess.run(["bash", "-c", sh, "x", str(mod)], cwd=ROOT, capture_output=True,
                         text=True, timeout=60)
    assert out.returncode == 0, out.stderr
    assert out.stdout.splitlines() == [f"<{d.resolve()}>", f"<{r.resolve()}>"]
