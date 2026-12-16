"""check_cert_axioms.py pins the box and window lengths of a states module; a states module with another
length would otherwise pass the audit with a box the statement does not have."""
import sys

import pytest

from conftest import ROOT

sys.path.insert(0, str(ROOT / "scripts"))
import check_cert_axioms as ca  # noqa: E402

LATCH = (ROOT / "AnalogLeanCerts" / "LatchStates.lean").read_text()
COLD = (ROOT / "AnalogLeanCerts" / "BetaMultStartupCold.lean").read_text()
BOX = "def box : List NetCheck.Interval := [⟨(-1 / 10 : Rat), (39 / 20 : Rat)⟩, ⟨(-1 / 10 : Rat), (39 / 20 : Rat)⟩]"
SHORT = "def box : List NetCheck.Interval := [⟨(-1 / 10 : Rat), (39 / 20 : Rat)⟩]"
WIN = "[⟨(23 / 50 : Rat), (99 / 100 : Rat)⟩, ⟨(23 / 50 : Rat), (99 / 100 : Rat)⟩]]"


def problems(text):
    return ca.states_box_problems("M", ca._strip(text), ca.kind_of(text))


@pytest.mark.parametrize("text", [LATCH, COLD])
def test_committed_states_modules_pass(text):
    assert problems(text) == []
    assert ca.shape_problems("M", text, ca.kind_of(text)) == []


def test_short_box_fails():
    assert BOX in LATCH
    p = problems(LATCH.replace(BOX, SHORT))
    assert len(p) == 1 and "`box` has [1] interval(s)" in p[0] and "⟨0, 0⟩" in p[0]


def test_short_window_fails():
    assert WIN in LATCH
    p = problems(LATCH.replace(WIN, "[⟨(23 / 50 : Rat), (99 / 100 : Rat)⟩]]"))
    assert len(p) == 1 and "`windows` has [2, 2, 1]" in p[0]


def test_not_a_literal_fails():
    p = problems(LATCH.replace(BOX, "def box : List NetCheck.Interval := List.replicate 2 ⟨0, 0⟩"))
    assert any("`box` is not a literal list" in x for x in p)


def test_other_kinds_ignored():
    dc = (ROOT / "AnalogLeanCerts" / "Ota5Unity.lean").read_text()
    assert problems(dc) == []
