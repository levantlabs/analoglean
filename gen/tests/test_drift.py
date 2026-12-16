"""Drift test: every field of the Lean side-condition structures has a Python condition that
evaluates it, and every Python condition names a Lean field (same strictness).

Python conditions are keyed by (name, device); `fits_conditions` names equal the Lean `Fits`
field names, and the `RegionSide`/`GainSide` names follow the per-device patterns in
`REGION_GAIN`. The Python `T0` conditions are the glue's `Config.Side.T0_<k>` fields.
"""
import re

import pytest

import fcconfig
import fcenv
from conftest import DEFAULT_CONFIG, ROOT
from models import level1t, mobdeg

ENV_FC = ROOT / "AnalogLean" / "Env" / "FoldedCascode.lean"
MOBDEG_CONFIG = ROOT / "specs" / "folded_cascode_mobdeg.toml"

# Python condition name -> Lean field name, with {k} the device number (M11 -> 11).
REGION_GAIN = {
    "vtSlopeLo": "s{k}Lo", "vtSlopeHi": "s{k}Hi", "margin": "m{k}",
    "kLo": "kLo{k}", "kHi": "kHi{k}", "dLo": "dLo{k}", "dHi": "dHi{k}",
    "dHi_nonneg": "dHi{k}_nonneg", "head": "head{k}",
    "vsbLo": "vsbLo{k}", "vsbHi": "vsbHi{k}", "vdsHi": "vdsHi{k}",
    "iLo": "i{k}Lo", "rLo": "r{k}Lo", "rHi": "r{k}Hi", "a": "a{k}", "eLo": "e{k}Lo",
}


def lean_fields(path, structure) -> dict:
    """Field name -> strict (`<` and no `≤` in its statement) of `structure` in `path`."""
    lines = path.read_text().splitlines()
    pat = rf"structure {re.escape(structure)}\b"
    start = next(i for i, l in enumerate(lines) if re.match(pat, l))
    fields, cur, in_doc = {}, None, False
    for line in lines[start + 1:]:
        if line and not line[0].isspace():
            break
        if in_doc or line.strip().startswith("/-"):
            in_doc = "-/" not in line
            continue
        if line.strip().startswith("--"):
            continue
        m = re.match(r"^  (\w+) :(.*)$", line)
        if m:
            cur = m.group(1)
            fields[cur] = m.group(2)
        elif cur and line.startswith("    "):
            fields[cur] += line
    return {k: "<" in v and "≤" not in v for k, v in fields.items()}


def python_fields(conds, mapping=None) -> dict:
    """Lean field name -> strict, for conditions mapped through `mapping` (identity if None)."""
    out = {}
    for c in conds:
        if mapping is not None and c.device:
            name = mapping[c.name].format(k=c.device[1:])
        else:
            name = c.name
        assert out.get(name, c.strict) == c.strict, name
        out[name] = c.strict
    return out


def test_parser_finds_known_fields():
    region = lean_fields(ENV_FC, "RegionSide")
    assert region["head11"] is True and region["kLo1"] is False and "head1" in region
    assert lean_fields(ENV_FC, "GainSide")["r7Lo"] is True


def test_region_and_gain_side_match_fcenv():
    cfg = fcconfig.load(DEFAULT_CONFIG)
    conds = fcenv.evaluate(cfg).conditions
    lean = {**lean_fields(ENV_FC, "RegionSide"), **lean_fields(ENV_FC, "GainSide")}
    py = python_fields(conds, REGION_GAIN)
    assert sorted(set(lean) - set(py)) == [], "Lean fields without a Python condition"
    assert sorted(set(py) - set(lean)) == [], "Python conditions without a Lean field"
    assert {k for k in lean if lean[k] != py[k]} == set(), "strictness differs"
    used = {c.name for c in conds if c.device}
    assert sorted(set(REGION_GAIN) - used) == [], "stale mapping entries"


@pytest.mark.parametrize("module,lean_file,glue,config", [
    (level1t, "Models/Level1T.lean", "FC/Ref.lean", DEFAULT_CONFIG),
    (mobdeg, "Models/MobDeg.lean", "FC/MobDeg.lean", MOBDEG_CONFIG),
])
def test_fits_match_model_module(module, lean_file, glue, config):
    cfg = fcconfig.load(config)
    der = module.derived(cfg)
    conds = module.fits_conditions(cfg, der.consts)
    fits = [c for c in conds if c.name != "T0"]
    lean = lean_fields(ROOT / "AnalogLean" / lean_file, "Fits")
    py = python_fields(fits)
    assert sorted(set(lean) - set(py)) == [], "Lean fields without a Python condition"
    assert sorted(set(py) - set(lean)) == [], "Python conditions without a Lean field"
    assert {k for k in lean if lean[k] != py[k]} == set(), "strictness differs"
    # the T0 conditions are Config.Side.T0_<k> of the glue
    side = lean_fields(ROOT / "AnalogLean" / glue, "Config.Side")
    t0 = {f"T0_{c.device[1:]}" for c in conds if c.name == "T0"}
    assert t0 == {k for k in side if k.startswith("T0_")}
