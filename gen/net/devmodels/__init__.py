"""Device models of the netlist checker (one module per model).

A model module holds everything model-specific on the Python side, in the order the Lean
checker record evaluates it (docs/net-checker-spec.md §5.4):

* `int_block(ar, tag, want, dv)`: the device's current (`want == "F"`, residual pass) or its
  partials `(gm, gds, gsb)` (`want == "J"`, tube pass) on any arithmetic `ar` of
  `check.circuit_forms`; bit-exact with the Lean record's `cur` / `der` on the integer
  arithmetic. `dv` carries the forms the generic part computed (`mu`, `eta`, `TH`, `Tm`, `d`,
  `vds`, `wl`, `lam`, `lamf`).
* `partials(k0, vt0, eta, lam, kappa, T0, th, T, vgs, vds, vsb)`: the float model (current,
  partials, region) on a bias in the labelled orientation (`vds ≥ 0` meant).
* `ranges_problem(t_lo, t_hi, t0, mp)`: why the temperature range (K) and the model parameters'
  ranges `mp[pol][key] = (lo, hi)` are not for the model, as (ranges-file key, reason), or ''.
* `int_overdrive(ar, vgs, vsb, vt0, eta, Tm, kap, vds=, mp=)` / `overdrive(..., vds=, mp=)`: the
  first region form (residual and tube pass) and its float value, the form the guards and specs
  read (Level1T, Level1Lin: the overdrive `d = vgs − vt`; Level1BD: `vdsat = d/m`, with `vt`
  depending on `vds`); `mp` the model parameters (`int_block` also gets `vgs`, `vsb`, `vt0`,
  `kap` to recompute what it needs).
* `int_guards(ar, tag, d, vds)`: the region guards of a tag on the tube-pass region forms, in
  check order, as (name, form) (the Lean record's `guards`); the model's region boundaries.
* `int_spec(ar, d, vds)` / `float_spec(d, vds)`: (overdrive, headroom) forms and float values
  for the specs `overdrive ≥ d_min`, `headroom = vds − vdsat ≥ margin` (the Lean record's
  `spec`); the model's vdsat.
* `MEYER`: intrinsic gate capacitance per region tag (S2, the Lean record's `meyer`), and
  `float_meyer(vov, vds, X, phi)`, the float capacitances it encloses (cross-checks).
* `DEAD_RULE` (the Python mirror of the dead-state off rule: `"vtlo"`, both orientations at or
  below the threshold's lower bound; None: no dead-state check) and `DEAD_RECORD` (None: the
  original `NetCheck.Dead.checkDead`, the reference model only; else (`DevCheckD` record,
  `ContractD` instance, Lean imports) for `NetCheck.Dev.checkDeadD`).
* `STATES_V2` (absent for the reference model; states v2, spec §14.14.9–10): a module with
  `KEYS` (the model parameters' names in the per-device dict, as leaf intervals), `ok(dv)`,
  `corner(dv, d, g, s, b)`, `mvt_slopes(dv, d, g, s, b)` and optionally `leaf(dv, box, rg, e, t0)`
  (leaf numbers that differ from Level1T's, e.g. level1lin's `k`), bit-exact with the Lean
  record `LEAN_STATES_RECORD` (contract `LEAN_STATES_CONTRACT`, imports `LEAN_STATES_IMPORTS`).
* region tags are `sat`, `triode`, `cutoff` (at most three; `cutoff` carries zero current);
  what they mean is the model's (`int_guards`, `partials`' region).
* `DESCRIPTION`: what a generated module says about the model (header and `dc` docstring).
* `HAS_NGSPICE`: whether ngspice has a matching model (`spicecheck`, `falsify --spice`).
* the Lean names: `LEAN_MODEL` (the `Net.DevModel`), `LEAN_RECORD` (the checker record),
  `LEAN_CONTRACT` (the contract), `LEAN_IMPORTS`, and `LEAN_TAG`, the model tag written on
  every MOS card (`.level1t` for the reference model, `(.named "<name>")` for another; the
  record's `tag`, which `layoutOk` checks).

The model of a netlist is selected by the ranges file's top-level `device_model` key (default
`level1t`); one model for every MOS of a netlist, since a check takes one record.
"""
from . import fit, fitpvt, level1bd, level1lin, level1t

MODELS = {m.NAME: m for m in (level1t, level1lin, level1bd, fit, fitpvt)}
DEFAULT = level1t.NAME


def require_default(rg, what):
    """Refuse (`ranges.RangesError` on `device_model`) a ranges file whose device model is not
    the reference one, for a command that is Level1T-only (`what`)."""
    name = getattr(rg, "device_model", DEFAULT)
    if name != DEFAULT:
        from ..ranges import RangesError
        raise RangesError("device_model", f"{what} supports only device_model = {DEFAULT!r} "
                          f"(this ranges file selects {name!r})")


def about(rg) -> str:
    """The model line of every verdict: which device model, and that the
    ranges are hand-entered, not fitted to a PDK."""
    name = getattr(rg, "device_model", DEFAULT)
    import os
    src = os.path.basename(getattr(rg, "path", "") or "") or "the ranges file"
    if name == "fit":
        return (f"model: fit (device family fitted by sampling a simulator model, fit file "
                f"{os.environ.get('FIT_TOML', 'not set')}); ranges {src}; the bands are sampled "
                "evidence, not proven")
    if name == "fitpvt":
        return (f"model: fitpvt (PVT-box device family fitted by sampling a simulator model over a "
                f"process box, fit file {getattr(rg, 'fit_file', '') or 'not set'}); ranges {src}; "
                "the bands are sampled evidence, not proven")
    return (f"model: {name} ({get(name).DESCRIPTION}), hand-entered ranges ({src}); not fitted "
            "to a PDK, not a statement about silicon")


def get(name):
    """The model module called `name`."""
    if name not in MODELS:
        raise KeyError(f"unknown device model {name!r} (known: {', '.join(sorted(MODELS))})")
    return MODELS[name]
