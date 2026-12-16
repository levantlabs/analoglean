"""`prove --check` pins a module's claim (windows and isolation radii) to the one its certificate
supports, derived as `prove` derives it (prove.derived_claim: under the Lean gate one LEAF per leaf
on the Lean checker executable, then cert.claim_from_cover), and requires the written claim to
equal it exactly. Before this pin the Lean gate re-emitted the written claim and its EVAL only
asked whether the certificate meets it, so a widened window (a weaker, true claim) was "current";
the value audit does not compare windows or radii either (scripts/check_cert_values.py: "pinned
by prove --check"), so this pin is the only one.

The real-executable tests need NETCHECK_EXE (or this tree's .lake/build/bin/netcheck) and are
skipped, with that reason, where none is built.

The modules --check cannot pin are named here; acceptance's currency step prints them with their
count. The lists may only change by name, so that a module cannot leave the pin unnoticed: level1lin/level1bd have no
executable LEAF route (pinned nowhere; they fail closed the day the executable serves them); the
PVT-box fitted modules are pinned in acceptance's own step (prove --pin-pvt-claim)."""
import os
import pathlib
import re
import subprocess

import pytest

from net import prove, routing

from test_frontend import _widen_first_window, _zero_rads, rehash

ROOT = pathlib.Path(__file__).resolve().parents[3]
EXE = os.environ.get("NETCHECK_EXE") or str(ROOT / ".lake" / "build" / "bin" / "netcheck")
HAVE_EXE = os.path.isfile(EXE) and os.access(EXE, os.X_OK)
needs_exe = pytest.mark.skipif(not HAVE_EXE, reason="no built Lean checker executable "
                               "(NETCHECK_EXE or .lake/build/bin/netcheck)")

NOT_PINNED_ANYWHERE = {
    "BetaMultLin", "Miller2UnityPmCoxLin", "Miller2UnityXoverCoxLin", "Ota5OpenLin",
    "Ota5UnityBD", "Ota5UnityGainLin", "Ota5UnityLin", "Ota5UnityUgfCoxLin", "Ota5UnityUgfLin",
}
PINNED_IN_OWN_STEP = {"Ota5UnityW7Pvt", "Ota5UnityW7PvtGain"}

OTHER_CHECKS = re.compile(r"^theorem (schecked|joined_0|cchecked(_[0-9]+)?|dchecked)\b", re.M)
HEAD = re.compile(r"^netlist: (\S+) sha256 [0-9a-f]{64}\nranges: (\S+) sha256", re.M)


@pytest.fixture
def lean_gate(monkeypatch):
    monkeypatch.setenv("ANALOG_GATE", "lean")
    monkeypatch.setenv("NETCHECK_EXE", EXE)
    monkeypatch.setenv("NETCHECK_EXE_UNCHECKED", "1")     # a test setting (acceptance refuses it)


def _shift_first_window(t, d):
    return re.sub(r"^(  windows := \[⟨)\((\d+) / (\d+) : Rat\)", lambda m: m.group(1) +
                  f"({int(m.group(2)) + d} / {m.group(3)} : Rat)", t, count=1, flags=re.M)


EDITS = {"widened": _widen_first_window,
         "narrowed": lambda t: _shift_first_window(t, 1000),
         "zero radii": _zero_rads}


def _check(name, edit, tmp_path, capsys):
    out = tmp_path / f"{name}.lean"
    text = (ROOT / "AnalogLeanCerts" / f"{name}.lean").read_text()
    t2 = edit(text)
    assert t2 != text
    out.write_text(t2)
    rehash(out)
    rc = prove.main(["--check", str(out)])
    return rc, capsys.readouterr().out


@needs_exe
@pytest.mark.parametrize("name", ["Ota5Unity", "Ota5UnityGain", "Ota5Open", "Ota5UnityUgf"])
@pytest.mark.parametrize("what", sorted(EDITS))
def test_check_rejects_a_claim_other_than_the_supported_one(lean_gate, name, what, tmp_path,
                                                            capsys):
    rc, msg = _check(name, EDITS[what], tmp_path, capsys)
    want = ("isolation radius not positive" if what == "zero radii" else
            "the module's claim is not the one its certificate supports")
    assert rc == 1 and want in msg, msg


@needs_exe
def test_the_committed_module_is_current(lean_gate):
    assert prove.main(["--check", str(ROOT / "AnalogLeanCerts" / "Ota5Unity.lean")]) == 0


# every other kind `prove --check` pins: one widened window each (the slow ones above 30 s)
_FAST = ["Ota5UnityLam", "Ota5UnityGainLam", "Ota5OpenLam", "Ota5UnityTf", "Ota5UnityStabCox",
         "Ota5UnityUgfCox", "PtatDiode", "Ota5UnityFitGainTt27", "Miller2UnityStabCox",
         "Miller2UnityGain", "Miller2Unity", "BetaMult", "Miller2UnityPmCox",
         "Miller2UnityXoverCox", "Ota5UnityBw25Cox", "Miller2UnityUgfCox"]
_SLOW = ["Ota5UnityMm", "Ota5UnitySzg", "FcUnity", "FcUnityGain", "FcOpen", "FcUnityLam"]


@needs_exe
@pytest.mark.parametrize("name", _FAST + [pytest.param(n, marks=pytest.mark.slow) for n in _SLOW])
def test_check_rejects_a_widened_window_every_kind(lean_gate, name, tmp_path, capsys):
    rc, msg = _check(name, _widen_first_window, tmp_path, capsys)
    assert rc == 1 and "the module's claim is not the one its certificate supports" in msg, msg


@needs_exe
def test_unpinned_modules_say_so(lean_gate, capsys):
    assert prove.main(["--check", str(ROOT / "AnalogLeanCerts" / "Ota5UnityLin.lean")]) == 0
    assert "claim NOT pinned" in capsys.readouterr().out


def _kind(path, monkeypatch):
    """'pvt', 'none' (no executable route) or '' (pinned by the currency step)."""
    monkeypatch.setenv("ANALOG_GATE", "lean")
    text = path.read_text()
    m = HEAD.search(text)
    net, rg = prove.load_inputs(str(ROOT / m.group(1)), str(ROOT / m.group(2)))
    if prove.is_pvt(rg):
        return "pvt"
    try:
        routing.route(net, rg)
    except routing.RoutingError:
        return "none"
    return ""


def test_the_modules_without_a_claim_pin_are_exactly_the_named_ones(monkeypatch):
    kinds = {p.stem: _kind(p, monkeypatch)
             for p in sorted((ROOT / "AnalogLeanCerts").glob("*.lean"))
             if not OTHER_CHECKS.search(p.read_text())}
    assert {k for k, v in kinds.items() if v == "none"} == NOT_PINNED_ANYWHERE
    assert {k for k, v in kinds.items() if v == "pvt"} == PINNED_IN_OWN_STEP


def test_acceptance_has_the_process_box_pin_step_after_the_currency_step():
    lines = subprocess.run(["bash", str(ROOT / "scripts" / "acceptance.sh"), "--list"],
                           capture_output=True, text=True, timeout=60).stdout.splitlines()
    cur = next(i for i, ln in enumerate(lines) if "every certificate module is current" in ln)
    assert "claim pin of the process-box modules" in lines[cur + 1]


@needs_exe
def test_the_claim_pin_reports_progress_every_50_leaves(lean_gate, capsys):
    """A long pin (the PVT-box gain module: 902 leaves, hours) can be told from a hang: the
    executable pass prints a leaf count on stderr every 50 leaves. FcUnity has 506 leaves."""
    assert prove.main(["--check", str(ROOT / "AnalogLeanCerts" / "FcUnity.lean")]) == 0
    err = capsys.readouterr().err
    counts = [int(m) for m in re.findall(r"claim pin: (\d+) leaves checked", err)]
    assert counts == list(range(50, 501, 50)), err[-500:]
