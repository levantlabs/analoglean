"""Load and validate a folded-cascode config (TOML) into exact `Fraction`s.

Units: µA, V, µS, K; gain factor k in µA/V². Temperatures are given in °C in the file
(`lo_c`, `hi_c`, `ref_c`) and converted exactly to kelvin.
"""
import dataclasses
import hashlib
import tomllib
from dataclasses import dataclass
from fractions import Fraction

DEVICES = ("M1", "M3", "M5", "M7", "M9", "M11")
POLARITIES = ("n", "p")
KELVIN_OFFSET = Fraction(27315, 100)


class ConfigError(Exception):
    def __init__(self, key: str, message: str):
        super().__init__(f"{key}: {message}")
        self.key = key
        self.message = message


Range = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class Temperature:
    lo: Fraction
    hi: Fraction
    ref: Fraction


@dataclass(frozen=True)
class Supply:
    vdd: Range


@dataclass(frozen=True)
class Bias:
    vcm: Range
    vout: Range
    vb2: tuple[Fraction, Fraction, Fraction]   # (lo, hi, tc) at the reference temperature
    vb3: tuple[Fraction, Fraction, Fraction]


@dataclass(frozen=True)
class Load:
    gl: Range


@dataclass(frozen=True)
class Region:
    margin: Fraction


@dataclass(frozen=True)
class Process:
    mucox: Range
    vt0: Range
    eta: Range
    kappa: Fraction
    lambda0: Fraction
    theta_mob: Range = (Fraction(0), Fraction(0))   # mobility degradation, 1/V; required by
                                                    # models listing it in REQUIRED_PROCESS_KEYS


@dataclass(frozen=True)
class Device:
    pol: str
    wl: Range
    l: Range
    i: Range


@dataclass(frozen=True)
class DevRange:
    pol: str
    k0: Range        # mucox * W/L
    lam: Range       # lambda0 / L
    vt0: Range
    eta: Range
    kappa: Fraction
    i: Range
    T0: Fraction
    theta_mob: Range = (Fraction(0), Fraction(0))


@dataclass(frozen=True)
class Config:
    model: str
    gain_min: Fraction
    temperature: Temperature
    supply: Supply
    bias: Bias
    load: Load
    region: Region
    process: dict          # pol -> Process
    devices: dict          # name -> Device
    sha256: str

    def device_ranges(self, name: str) -> DevRange:
        dev = self.devices[name]
        pr = self.process[dev.pol]
        return DevRange(
            pol=dev.pol,
            k0=(pr.mucox[0] * dev.wl[0], pr.mucox[1] * dev.wl[1]),
            lam=(pr.lambda0 / dev.l[1], pr.lambda0 / dev.l[0]),
            vt0=pr.vt0, eta=pr.eta, kappa=pr.kappa, i=dev.i, T0=self.temperature.ref,
            theta_mob=pr.theta_mob)

    def bias_at(self, name: str, T) -> tuple:
        """Allowed range of bias voltage `name` ("vb2" or "vb3") at temperature T (kelvin)."""
        lo, hi, tc = getattr(self.bias, name)
        shift = tc * (T - self.temperature.ref)
        return (lo + shift, hi + shift)

    def at_reference(self) -> "Config":
        """The same config with the temperature range collapsed to the reference temperature."""
        t = self.temperature
        return dataclasses.replace(self, temperature=Temperature(t.ref, t.ref, t.ref))


# ---------------------------------------------------------------- parsing helpers

def _get(table: dict, key: str, path: str):
    full = f"{path}.{key}" if path else key
    if not isinstance(table, dict):
        raise ConfigError(path, "expected a table")
    if key not in table:
        raise ConfigError(full, "missing")
    return table[key], full


def _table(table, key, path):
    v, full = _get(table, key, path)
    if not isinstance(v, dict):
        raise ConfigError(full, "expected a table")
    return v, full


def _num(v, key) -> Fraction:
    if isinstance(v, bool) or not isinstance(v, (int, Fraction)):
        raise ConfigError(key, f"expected a number, got {v!r}")
    return Fraction(v)


def _scalar(table, key, path) -> Fraction:
    v, full = _get(table, key, path)
    return _num(v, full)


def _range(table, key, path, *, min_lo=None, positive=False) -> Range:
    v, full = _get(table, key, path)
    if not isinstance(v, list) or len(v) != 2:
        raise ConfigError(full, f"expected [lo, hi], got {v!r}")
    lo, hi = (_num(x, full) for x in v)
    if lo > hi:
        raise ConfigError(full, f"low end {float(lo):g} exceeds high end {float(hi):g}")
    if positive and lo <= 0:
        raise ConfigError(full, f"must be positive, got low end {lo}")
    if min_lo is not None and lo < min_lo:
        raise ConfigError(full, f"low end {lo} below {min_lo}")
    return (lo, hi)


def _positive(table, key, path) -> Fraction:
    x = _scalar(table, key, path)
    if x <= 0:
        raise ConfigError(f"{path}.{key}", f"must be positive, got {x}")
    return x


def _nonneg(table, key, path) -> Fraction:
    x = _scalar(table, key, path)
    if x < 0:
        raise ConfigError(f"{path}.{key}", f"must be non-negative, got {x}")
    return x


# ---------------------------------------------------------------- known keys

_PROCESS_KEYS = {"mucox": None, "vt0": None, "eta": None, "kappa": None, "lambda0": None,
                 "theta_mob": None}
_DEVICE_KEYS = {"pol": None, "wl": None, "l": None, "i": None}
_VB_KEYS = {"at_ref": None, "tc": None}
# Every key a config may hold: nested dict for a table, None for a value.
SCHEMA = {
    "model": None,
    "spec": {"gain_min": None},
    "temperature": {"lo_c": None, "hi_c": None, "ref_c": None},
    "supply": {"vdd": None},
    "bias": {"vcm": None, "vout": None, "vb2": _VB_KEYS, "vb3": _VB_KEYS},
    "load": {"gl": None},
    "region": {"margin": None},
    "process": {pol: _PROCESS_KEYS for pol in POLARITIES},
    "devices": {name: _DEVICE_KEYS for name in DEVICES},
}


def _check_keys(table: dict, schema: dict, path: str = "") -> None:
    """Raise ConfigError naming the first key of `table` that `schema` does not know."""
    for key, value in table.items():
        full = f"{path}.{key}" if path else key
        if key not in schema:
            raise ConfigError(full, "unknown key (misspelt?)")
        if schema[key] is not None and isinstance(value, dict):
            _check_keys(value, schema[key], full)


# ---------------------------------------------------------------- loader

def _temperature(doc) -> Temperature:
    t, p = _table(doc, "temperature", "")
    lo = _scalar(t, "lo_c", p) + KELVIN_OFFSET
    hi = _scalar(t, "hi_c", p) + KELVIN_OFFSET
    ref = _scalar(t, "ref_c", p) + KELVIN_OFFSET
    if lo <= 0:
        raise ConfigError("temperature.lo_c", "must be above absolute zero (-273.15 °C)")
    if hi < lo:
        raise ConfigError("temperature.hi_c", "below temperature.lo_c")
    if not lo <= ref <= hi:
        raise ConfigError("temperature.ref_c", "outside [lo_c, hi_c]")
    return Temperature(lo, hi, ref)


def _vb(bias, name) -> tuple:
    t, p = _table(bias, name, "bias")
    lo, hi = _range(t, "at_ref", p)
    return (lo, hi, _scalar(t, "tc", p))


def _process(doc, pol, required=()) -> Process:
    """Process table `pol`. Keys in `required` (the model's `REQUIRED_PROCESS_KEYS`) must be
    present; `theta_mob` defaults to [0, 0] only for a model that does not require it."""
    t, p = _table(doc, "process", "")
    t, p = _table(t, pol, p)
    given = "theta_mob" in t or "theta_mob" in required
    theta_mob = _range(t, "theta_mob", p, min_lo=0) if given else (Fraction(0), Fraction(0))
    return Process(mucox=_range(t, "mucox", p, positive=True), vt0=_range(t, "vt0", p),
                   eta=_range(t, "eta", p, min_lo=0), kappa=_scalar(t, "kappa", p),
                   lambda0=_nonneg(t, "lambda0", p), theta_mob=theta_mob)


def _device(doc, name) -> Device:
    t, p = _table(doc, "devices", "")
    t, p = _table(t, name, p)
    pol, full = _get(t, "pol", p)
    if pol not in POLARITIES:
        raise ConfigError(full, f"expected one of {POLARITIES}, got {pol!r}")
    return Device(pol=pol, wl=_range(t, "wl", p, positive=True),
                  l=_range(t, "l", p, positive=True), i=_range(t, "i", p, positive=True))


def load(path: str) -> Config:
    import models
    from models import MODELS

    with open(path, "rb") as f:
        raw = f.read()
    try:
        doc = tomllib.loads(raw.decode("utf-8"), parse_float=Fraction)
    except (tomllib.TOMLDecodeError, ValueError, UnicodeDecodeError) as e:
        raise ConfigError("<file>", f"cannot parse {path}: {e}") from e
    _check_keys(doc, SCHEMA)

    model, full = _get(doc, "model", "")
    if model not in MODELS:
        raise ConfigError(full, f"unknown model {model!r}; known: {', '.join(MODELS)}")
    required = getattr(models.get(model), "REQUIRED_PROCESS_KEYS", ())
    spec, sp = _table(doc, "spec", "")
    supply, sup = _table(doc, "supply", "")
    bias, bp = _table(doc, "bias", "")
    load_, lp = _table(doc, "load", "")
    region, rp = _table(doc, "region", "")
    return Config(
        model=model,
        gain_min=_positive(spec, "gain_min", sp),
        temperature=_temperature(doc),
        supply=Supply(vdd=_range(supply, "vdd", sup, positive=True)),
        bias=Bias(vcm=_range(bias, "vcm", bp), vout=_range(bias, "vout", bp),
                  vb2=_vb(bias, "vb2"), vb3=_vb(bias, "vb3")),
        load=Load(gl=_range(load_, "gl", lp, min_lo=0)),
        region=Region(margin=_positive(region, "margin", rp)),
        process={pol: _process(doc, pol, required) for pol in POLARITIES},
        devices={name: _device(doc, name) for name in DEVICES},
        sha256=hashlib.sha256(raw).hexdigest(),
    )
