"""Ranges file (TOML) for the netlist checker. Numbers are kept exact as (num, den) ints.

Keys: [temperature] lo_c, hi_c, ref_c; [process.n], [process.p] with mucox, vt0, eta as
[lo, hi], kappa a scalar, lambda0 a scalar or [lo, hi] (ranged: external parameter
lambda0_<pol> after the sources, spec §4.2); [sources.<name>] value = [lo, hi]; [spec] margin,
d_min, triode_by_design; optional [spec.gain] (docs/net-checker-spec.md §9.2): break =
"<MOS>.g", min, or from = "<ranged source>", to = "<node>", min; optional inverting; optional
[solve] (spec §12, output-forced solve): free, ref, force = {node, value = [lo, hi]},
offset_max; optional [states] (spec §14): box = [lo, hi] or {node = [lo, hi], ...},
windows = [{node = [lo, hi], ...}, ...], optional sample_n (the float cross-check's parameter
points, `states --lean-sample`; default 2000; in the ranges file so it is hashed into the
module's header and visible); optional [confine] (`cli confine`): box as [states],
region = {node = [lo, hi], ...} for the confined nodes; [models] <name> = {pol = "n"|"p"}. Units µA, V, µS, °C.

Ranged element values and per-device parameters (spec §16; refused by every checker path but
the DC check, `netlist.checker_support`): [params] <name> = [lo, hi] (a global ranged
variable); [elements] <R card> = [lo, hi] in ohms (a fresh variable `g.<R>`, the conductance in
µS over [10⁶/hi, 10⁶/lo]); [devices.<MOS>] dvt0 = [lo, hi] (a fresh variable `<MOS>.dvt0`) or
an expression string over [params] names with + - * (gen/net/pexpr.py), added to the polarity's
vt0. The variables follow the sources and ranged λ0 in parameter order: [params] in file order,
then the fresh ones.

Diodes (spec §17; the DC check and the dead check with branches): [diodes.<model>] the
saturation current per unit area at T0 as exactly one of `is0_a` (amperes, SPICE's IS; times
10⁶ exactly before the log) or `is0_ua` (µA), a number or [lo, hi], > 0; n (> 0), xti, eg (eV)
for the deck's `D` cards of that model. A plain `is0` is rejected (its unit would be a guess). The checker takes ln(is0): a constant is rounded to the nearest multiple of 1/D (a
stated rational, part of the model); a range becomes the external parameter `lnis_<model>` over
[ln lo, ln hi] rounded outward at 1/D, after every other external parameter.

[start] <node> = <volts> (optional, untrusted, front end only): the start of the nominal float
solve (numeric.nominal_solution), for a self-biased circuit whose plain solve finds a dead
state. The checker never reads it; it is hashed into a module's header like every key.
"""
import dataclasses
import hashlib
import pathlib
import tomllib
from dataclasses import dataclass, field
from fractions import Fraction

PROCESS_RANGED = ("mucox", "vt0", "eta")
PROCESS_SCALAR = ("kappa", "lambda0")
PROCESS_OVERLAP = ("cgso", "cgdo", "cox")   # optional, >= 0: overlaps F per µm of gate width
#                                             (§13.2); cox F/µm² (S2 intrinsic, §13.10)
LAMBDA_NAMES = {"n": "lambda0_n", "p": "lambda0_p"}    # ranged lambda0 parameters (spec §4.2)
DEVICE_KEYS = ("dvt0", "dbeta")    # [devices.<MOS>] keys: vt0 offset (V, added) and gain
                                   # factor δβ (µCox·(1 + δβ), dimensionless)
KELVIN = Fraction(27315, 100)


class RangesError(Exception):
    def __init__(self, key: str, message: str):
        self.key = key
        super().__init__(f"{key}: {message}")


def _q(v, key) -> Fraction:
    if isinstance(v, bool) or not isinstance(v, (int, Fraction)):
        raise RangesError(key, f"expected a number, got {v!r}")
    return Fraction(v)


DIODE_KEYS = ("is0_a", "is0_ua", "n", "xti", "eg")
IS0_KEYS = ("is0_a", "is0_ua")


@dataclass(frozen=True)
class DiodeModel:
    """[diodes.<model>] (spec §17): n, xti, eg as (num, den); lnis the ln of is0 (µA) as
    (num, den) at 1/D (nearest), or None when is0 is ranged (external parameter `lnis_<model>`);
    is0 the value in µA (`is0_a` × 10⁶ exactly, or `is0_ua`): ((num, den),) or the range
    ((num, den), (num, den))."""
    n: tuple
    xti: tuple
    eg: tuple
    lnis: tuple
    is0: tuple


def ln_at_d(q: Fraction, mode: str) -> Fraction:
    """ln(q) for q > 0 as a multiple of 1/D: mode 'near' (nearest), 'down' (≤ ln q) or 'up'
    (≥ ln q). Decimal at 60 digits; the outward modes step one more unit away, so the result is
    on the stated side whatever the last digit's rounding."""
    import math
    from decimal import Decimal, localcontext
    from .fixed import D
    with localcontext() as ctx:
        ctx.prec = 60
        x = (Decimal(q.numerator) / Decimal(q.denominator)).ln() * D
    k = int(x.to_integral_value())               # round half even
    if mode == "near":
        return Fraction(k, D)
    k = math.floor(x) - 1 if mode == "down" else math.ceil(x) + 1
    return Fraction(k, D)


def lnis_name(model: str) -> str:
    return f"lnis_{model}"


def parse_diodes(data, sources) -> dict:
    """[diodes.<model>] -> {model: DiodeModel}; a ranged is0 adds `lnis_<model>` to `sources`."""
    out = {}
    for name, m in (data.get("diodes") or {}).items():
        key = f"diodes.{name}"
        if not isinstance(m, dict):
            raise RangesError(key, "expected a table")
        if "is0" in m:
            raise RangesError(f"{key}.is0", "give the unit: is0_a (amperes, SPICE's IS) or "
                              "is0_ua (µA)")
        extra = set(m) - set(DIODE_KEYS)
        if extra:
            raise RangesError(key, f"unknown keys {sorted(extra)}")
        given = [k for k in IS0_KEYS if k in m]
        if len(given) != 1:
            raise RangesError(f"{key}.is0_a", "give exactly one of is0_a (amperes) and is0_ua "
                              f"(µA); got {given or 'neither'}")
        ik = given[0]
        scale = Fraction(10**6) if ik == "is0_a" else Fraction(1)
        for k in ("n", "xti", "eg"):
            if k not in m:
                raise RangesError(f"{key}.{k}", "missing")
        n = _q(m["n"], f"{key}.n")
        if n <= 0:
            raise RangesError(f"{key}.n", "must be positive")
        xti, eg = _q(m["xti"], f"{key}.xti"), _q(m["eg"], f"{key}.eg")
        if isinstance(m[ik], list):
            lo, hi = _pair(m[ik], f"{key}.{ik}")
            if lo <= 0:
                raise RangesError(f"{key}.{ik}", "must be positive")
            lo, hi = lo * scale, hi * scale
            is0 = (r(lo), r(hi))
            if lo < hi:
                if lnis_name(name) in sources:
                    raise RangesError(key, f"the name {lnis_name(name)} is already a parameter")
                sources[lnis_name(name)] = (r(ln_at_d(lo, "down")), r(ln_at_d(hi, "up")))
                lnis = None
            else:
                lnis = r(ln_at_d(lo, "near"))
        else:
            v = _q(m[ik], f"{key}.{ik}") * scale
            if v <= 0:
                raise RangesError(f"{key}.{ik}", "must be positive")
            is0, lnis = (r(v),), r(ln_at_d(v, "near"))
        out[name] = DiodeModel(n=r(n), xti=r(xti), eg=r(eg), lnis=lnis, is0=is0)
    return out


def _pair(v, key):
    if not isinstance(v, list) or len(v) != 2:
        raise RangesError(key, "expected [lo, hi]")
    lo, hi = _q(v[0], key), _q(v[1], key)
    if lo > hi:
        raise RangesError(key, "lo > hi")
    return lo, hi


def r(q: Fraction) -> tuple:
    return (q.numerator, q.denominator)


@dataclass(frozen=True)
class GainSpec:
    """[spec.gain] (spec §9.2). kind 'loop': dev = MOS whose gate is broken (form 1);
    kind 'transfer': src = ranged source, out = unknown node (form 2). min = (num, den)."""
    kind: str
    min: tuple
    dev: str = ""
    src: str = ""
    out: str = ""
    inverting: bool = False          # bound −gain instead of gain


@dataclass(frozen=True)
class SolveSpec:
    """[solve] (spec §12.2): the value of ranged source `free` is solved for, node `node` is
    forced to every value in [lo, hi], and |u_free − u_ref| <= offset_max is checked.
    lo, hi, offset_max = (num, den)."""
    free: str
    ref: str
    node: str
    lo: tuple
    hi: tuple
    offset_max: tuple


SOLVE_KEYS = {"free", "ref", "force", "offset_max"}


@dataclass(frozen=True)
class StatesSpec:
    """[states] (spec §14.2): search box and one window per DC state, as exact
    rationals (Fraction pairs). box: (lo, hi) for every node, or {node: (lo, hi)}; windows: list
    of {node: (lo, hi)}. Exactness at D, node names and every other §14.3 item are checked by
    gen/net/states.py itself, not here."""
    box: object
    windows: tuple
    sample_n: int = None     # optional: parameter points of `states --lean-sample` (default 2000)


def _qpair(v, key):
    """[lo, hi] as two exact rationals; lo <= hi is checked by states.py (§14.3 items 8-9)."""
    if not isinstance(v, list) or len(v) != 2:
        raise RangesError(key, "expected [lo, hi]")
    return _q(v[0], key), _q(v[1], key)


def _node_table(t, key):
    if not isinstance(t, dict) or not t:
        raise RangesError(key, "expected a table {node = [lo, hi], ...}")
    return {str(k): _qpair(v, f"{key}.{k}") for k, v in t.items()}


def parse_states(s) -> StatesSpec:
    if not isinstance(s, dict) or not {"box", "windows"} <= set(s) <= {"box", "windows",
                                                                         "sample_n"}:
        raise RangesError("states", "keys must be 'box' and 'windows', optionally 'sample_n'")
    sn = s.get("sample_n")
    if sn is not None and (type(sn) is not int or sn < 1):
        raise RangesError("states.sample_n", "expected a positive integer")
    b = s["box"]
    box = _qpair(b, "states.box") if isinstance(b, list) else _node_table(b, "states.box")
    w = s["windows"]
    if not isinstance(w, list):
        raise RangesError("states.windows", "expected a list of tables")
    wins = tuple(_node_table(t, f"states.windows[{k}]") for k, t in enumerate(w))
    return StatesSpec(box=box, windows=wins, sample_n=sn)


@dataclass(frozen=True)
class ConfineSpec:
    """[confine]: the search box and the region(s) of `cli confine`, exact rationals.
    box: (lo, hi) for every node, or {node: (lo, hi)}. Either `region` (Lean `Net.Confined`):
    {node: (lo, hi)} for the confined nodes only (every other node takes its box interval); or
    `slices` (Lean `Net.ConfinedSliced`): a list of [[confine.slices]] tables, each with its
    `region` and the parameter ranges it overrides (`temperature_c = [lo, hi]` in °C, or a
    parameter name such as "n.vt0" or a ranged source, in its own units); every other parameter
    keeps its range. Node and parameter names, exactness, region inside box and narrower, and
    the cover of the ranges are checked by gen/net/confine.py, not here."""
    box: object
    region: dict = None
    slices: tuple = None     # ((overrides {name: (lo, hi)}, region {node: (lo, hi)}), ...)


def parse_confine(s) -> ConfineSpec:
    if not isinstance(s, dict) or set(s) not in ({"box", "region"}, {"box", "slices"}):
        raise RangesError("confine", "keys must be 'box' and either 'region' or 'slices'")
    b = s["box"]
    box = _qpair(b, "confine.box") if isinstance(b, list) else _node_table(b, "confine.box")
    if "region" in s:
        return ConfineSpec(box=box, region=_node_table(s["region"], "confine.region"))
    sl = s["slices"]
    if not isinstance(sl, list) or not sl:
        raise RangesError("confine.slices", "expected a non-empty list of tables")
    out = []
    for k, t in enumerate(sl):
        key = f"confine.slices[{k}]"
        if not isinstance(t, dict) or "region" not in t:
            raise RangesError(key, "expected a table with 'region'")
        ov = {str(name): _qpair(v, f"{key}.{name}") for name, v in t.items() if name != "region"}
        out.append((ov, _node_table(t["region"], f"{key}.region")))
    return ConfineSpec(box=box, slices=tuple(out))


def parse_solve(s) -> SolveSpec:
    if not isinstance(s, dict):
        raise RangesError("solve", "expected a table")
    if set(s) != SOLVE_KEYS:
        raise RangesError("solve", f"keys must be exactly {sorted(SOLVE_KEYS)}, got {sorted(s)}")
    for k in ("free", "ref"):
        if not isinstance(s[k], str) or not s[k]:
            raise RangesError(f"solve.{k}", "expected a source name")
    f = s["force"]
    if not isinstance(f, dict) or set(f) != {"node", "value"}:
        raise RangesError("solve.force", "expected {node = \"<node>\", value = [lo, hi]}")
    if not isinstance(f["node"], str) or not f["node"]:
        raise RangesError("solve.force.node", "expected a node name")
    lo, hi = _pair(f["value"], "solve.force.value")
    y = _q(s["offset_max"], "solve.offset_max")
    if y < 0:
        raise RangesError("solve.offset_max", "must be >= 0")
    return SolveSpec(free=s["free"], ref=s["ref"], node=f["node"], lo=r(lo), hi=r(hi),
                     offset_max=r(y))


def parse_gain(g) -> GainSpec:
    if not isinstance(g, dict):
        raise RangesError("spec.gain", "expected a table")
    keys = set(g) - {"inverting"}
    if keys not in ({"break", "min"}, {"from", "to", "min"}):
        raise RangesError("spec.gain", "keys must be exactly {break, min} or {from, to, min} "
                          f"(each optionally with inverting), got {sorted(set(g))}")
    inv = g.get("inverting", False)
    if type(inv) is not bool:
        raise RangesError("spec.gain.inverting", "expected true or false")
    mn = r(_q(g["min"], "spec.gain.min"))
    if keys == {"break", "min"}:
        b = g["break"]
        if not isinstance(b, str) or not b.endswith(".g") or len(b) <= 2:
            raise RangesError("spec.gain.break", 'expected "<device>.g" (only gate breaks are '
                              "defined)")
        return GainSpec(kind="loop", min=mn, dev=b[:-2], inverting=inv)
    for k in ("from", "to"):
        if not isinstance(g[k], str) or not g[k]:
            raise RangesError(f"spec.gain.{k}", "expected a name")
    return GainSpec(kind="transfer", min=mn, src=g["from"], out=g["to"], inverting=inv)


@dataclass
class UgfSpec:
    """[spec.ugf] (spec §13): |T(jω)| >= 1 for every ω in [0, 2π·f], T the loop gain
    broken at `dev`'s gate (the same break as [spec.gain]); f in Hz, (num, den)."""
    dev: str
    f: tuple


def parse_ugf(u, gain) -> UgfSpec:
    if not isinstance(u, dict) or set(u) != {"break", "min_hz"}:
        raise RangesError("spec.ugf", "keys must be exactly {break, min_hz}")
    b = u["break"]
    if not isinstance(b, str) or not b.endswith(".g") or len(b) <= 2:
        raise RangesError("spec.ugf.break", 'expected "<device>.g"')
    f = _q(u["min_hz"], "spec.ugf.min_hz")
    if f <= 0:
        raise RangesError("spec.ugf.min_hz", "must be positive")
    if gain is None or gain.kind != "loop" or gain.dev != b[:-2] or gain.inverting:
        raise RangesError("spec.ugf", "needs [spec.gain] with the same break (a loop gain, "
                          "not inverting): the frequency theorem extends that gain theorem")
    return UgfSpec(dev=b[:-2], f=r(f))


@dataclass
class StabSpec:
    """[spec.stab] (spec §19): closed-loop stability at the proven DC solution with decay
    margin σ (rad/s, (num, den), σ ≥ 0): every natural frequency s of the linearisation, for
    every admissible capacitance matrix, has Re s < −σ (`Net.StableAt2`)."""
    sigma: tuple


@dataclass
class BwSpec:
    """[spec.bw] (spec §20): the transfer function from ranged source `source` to node
    `out` keeps |H(jω)| >= a·|z₀| on [0, 2π·f] and |H(jω)| <= b·|z₀| for every ω >= 0 (z₀ the DC
    transfer at the same operating point); f in Hz, a and b exact (num, den) from the dB values
    as written (`droop_db`, `peak_db`, decimal strings)."""
    source: str
    out: str
    f: tuple
    a: tuple
    b: tuple
    droop_db: str
    peak_db: str


def _pow10_cmp(q: int, num: int, den: int) -> int:
    """sign(q − 10^(num/den)) for an integer q >= 0 and a rational exponent num/den (den > 0),
    exactly: compare q^den with 10^num."""
    if num >= 0:
        lhs, rhs = q ** den, 10 ** num
    else:
        lhs, rhs = q ** den * 10 ** (-num), 1
    return (lhs > rhs) - (lhs < rhs)


def db_ratio(x: Fraction, up: bool) -> tuple:
    """⌈10^(−x/20)·10⁴⌉/10⁴ (up = True: the band ratio a of a droop of x dB) or ⌊10^(x/20)·10⁴⌋/10⁴
    (up = False: the peaking ratio b of x dB), exact, as (num, den) in lowest terms."""
    e = (-x if up else x) / 20 + 4                   # 10^e·... = the ratio times 10⁴
    num, den = e.numerator, e.denominator
    import math as _m
    q = int(_m.floor(10 ** float(e)))
    q = max(q - 2, 0)
    while _pow10_cmp(q + 1, num, den) <= 0:        # largest q with q <= 10^e
        q += 1
    if up and _pow10_cmp(q, num, den) != 0:
        q += 1                                       # ceiling
    r = Fraction(q, 10 ** 4)
    return (r.numerator, r.denominator)


def parse_bw(u, sources) -> BwSpec:
    keys = {"source", "out", "f_hz", "droop_db", "peak_db"}
    if not isinstance(u, dict) or set(u) != keys:
        raise RangesError("spec.bw", f"keys must be exactly {{{', '.join(sorted(keys))}}}")
    for k in ("source", "out"):
        if not isinstance(u[k], str) or not u[k]:
            raise RangesError(f"spec.bw.{k}", "expected a name")
    if u["source"] not in sources:
        raise RangesError("spec.bw.source", "must be a ranged source of [sources]")
    f = _q(u["f_hz"], "spec.bw.f_hz")
    x, y = _q(u["droop_db"], "spec.bw.droop_db"), _q(u["peak_db"], "spec.bw.peak_db")
    if f <= 0:
        raise RangesError("spec.bw.f_hz", "must be positive")
    if x < 0 or y < 0:
        raise RangesError("spec.bw", "droop_db and peak_db must be >= 0")
    return BwSpec(source=u["source"], out=u["out"], f=r(f), a=db_ratio(x, True),
                  b=db_ratio(y, False), droop_db=str(u["droop_db"]), peak_db=str(u["peak_db"]))


def parse_stab(u) -> StabSpec:
    if not isinstance(u, dict) or set(u) != {"sigma_rad_s"}:
        raise RangesError("spec.stab", "keys must be exactly {sigma_rad_s}")
    s = _q(u["sigma_rad_s"], "spec.stab.sigma_rad_s")
    if s < 0:
        raise RangesError("spec.stab.sigma_rad_s", "must not be negative (0 is allowed)")
    return StabSpec(sigma=r(s))


@dataclass
class OffsetSpec:
    """[spec.offset] (spec §16.8): one difference window −max <= V(a) − V(b) <= max at
    the DC solution (Lean `NetCheck.DiffWin ⟨a, b, −max, max⟩`, `Net.MeetsDiff`); a, b node
    names of the deck (an unknown node, a V-source node or "0"), a != b, at least one an unknown
    node (checked against the netlist); max in V, (num, den), > 0."""
    a: str
    b: str
    max: tuple

    @property
    def lo(self):
        return (-self.max[0], self.max[1])

    @property
    def hi(self):
        return self.max


def parse_sizing(u, xvars, dev_off):
    """[sizing] params = ["s", ...]: [params] variables used as widths
    through the gain-factor slot. A device reads a sizing variable s only as `dbeta = "s"`, or
    with a gain-factor mismatch d as `dbeta = "s + d + s*d"` ((1+s)(1+d) − 1); the additive
    `s + d` and any other use (vt0 offsets, conductances, other shapes) are refused."""
    if u is None:
        return None
    if not isinstance(u, dict) or set(u) != {"params"} or not isinstance(u["params"], list):
        raise RangesError("sizing", "expected exactly params = [names of [params] variables]")
    ps = u["params"]
    if not ps or len(set(ps)) != len(ps) or any(p not in xvars for p in ps):
        raise RangesError("sizing.params", "distinct names of [params] variables")
    from . import pexpr
    sz = set(ps)
    for (dev, k), e in dev_off.items():
        used = sz & set(pexpr.names(e))
        if not used:
            continue
        key = f"devices.{dev}.{k}"
        if k != "dbeta":
            raise RangesError(key, "a sizing variable may be read only by a gain factor dbeta")
        if e[0] == "var":
            continue
        ok = False
        if e[0] == "add" and e[1][0] == "add" and e[2][0] == "mul":
            (_, a, b), (_, c, d) = e[1], e[2]
            if a[0] == b[0] == c[0] == d[0] == "var":
                s_, d_ = a[1], b[1]
                ok = (s_ in sz and d_ not in sz and {c[1], d[1]} == {s_, d_})
        if not ok:
            raise RangesError(key, 'with a sizing variable s, dbeta must be "s" or '
                                   '"s + d + s*d" (d a mismatch variable); the additive '
                                   '"s + d" is refused')
    return {"params": list(ps)}


def parse_offset(u, sources=None) -> OffsetSpec:
    if not isinstance(u, dict) or set(u) != {"a", "b", "max_v"}:
        raise RangesError("spec.offset", "keys must be exactly {a, b, max_v}")
    for k in ("a", "b"):
        if not isinstance(u[k], str) or not u[k]:
            raise RangesError(f"spec.offset.{k}", "expected a node name")
    if u["a"] == u["b"]:
        raise RangesError("spec.offset", "a and b must be different nodes")
    y = _q(u["max_v"], "spec.offset.max_v")
    if y <= 0:
        raise RangesError("spec.offset.max_v", "must be positive")
    return OffsetSpec(a=u["a"], b=u["b"], max=r(y))


@dataclass
class PmSpec:
    """[spec.pm] (spec §13.11): wherever |T(jω)| >= 1, |arg(−T)| >= arctan t, T the loop
    gain broken at `dev`'s gate (the same break as [spec.gain]). `min_deg` (num, den) as written;
    t = ceil(tan(min_deg°)·1e4)/1e4 (num, den) chosen here, so arctan t >= min_deg° (ordinary
    arithmetic, not part of the theorem)."""
    dev: str
    min_deg: tuple
    t: tuple


PM_T_DIGITS = 4


def pm_t(deg: Fraction) -> Fraction:
    """t = ceil(tan(deg°)·10⁴ + 10⁻³⁰)/10⁴ in 50-digit arithmetic (spec §13.11)."""
    import mpmath
    with mpmath.workdps(50):
        x = mpmath.tan(mpmath.mpf(deg.numerator) / deg.denominator * mpmath.pi / 180)
        k = int(mpmath.ceil(x * 10**PM_T_DIGITS + mpmath.mpf(10) ** -30))
    return Fraction(k, 10**PM_T_DIGITS)


def parse_pm(u, gain) -> PmSpec:
    if not isinstance(u, dict) or set(u) != {"break", "min_deg"}:
        raise RangesError("spec.pm", "keys must be exactly {break, min_deg}")
    b = u["break"]
    if not isinstance(b, str) or not b.endswith(".g") or len(b) <= 2:
        raise RangesError("spec.pm.break", 'expected "<device>.g"')
    d = _q(u["min_deg"], "spec.pm.min_deg")
    if not 0 < d < 90:
        raise RangesError("spec.pm.min_deg", "must be in (0, 90)")
    if gain is None or gain.kind != "loop" or gain.dev != b[:-2] or gain.inverting:
        raise RangesError("spec.pm", "needs [spec.gain] with the same break (a loop gain, "
                          "not inverting): the phase-margin theorem extends that gain theorem")
    if Fraction(*gain.min) < 1:
        raise RangesError("spec.pm", "needs [spec.gain] min >= 1 (with |T(0)| < 1 the phase "
                          "margin statement could hold with no crossover at all)")
    return PmSpec(dev=b[:-2], min_deg=r(d), t=r(pm_t(d)))


@dataclass
class XoverSpec:
    """[spec.xover] (spec §13.13): every ω ≥ 2π·fhi has |T| < 1 and a crossing lies in
    [2π·f, 2π·fhi] (f from [spec.ugf]); with [spec.pm], the margin in degrees θ = min_deg
    (`NetCheck.XSpec`: fhi, θ, the halving witnesses `us` of `degOk`). `[spec.pm]`'s t is raised
    to `degrees.xover_t` so that degOk t θ us holds."""
    dev: str
    fhi: tuple                       # Hz, (num, den)
    deg: tuple                       # θ, degrees, (num, den) = [spec.pm] min_deg
    us: list                         # [(num, den)] × HALVINGS


def parse_xover(u, ugf, pm):
    """(XoverSpec, PmSpec with t raised for degOk)."""
    from . import degrees
    if not isinstance(u, dict) or set(u) != {"break", "max_hz"}:
        raise RangesError("spec.xover", "keys must be exactly {break, max_hz}")
    b = u["break"]
    if not isinstance(b, str) or not b.endswith(".g") or len(b) <= 2:
        raise RangesError("spec.xover.break", 'expected "<device>.g"')
    if ugf is None or pm is None or ugf.dev != b[:-2] or pm.dev != b[:-2]:
        raise RangesError("spec.xover", "needs [spec.ugf] and [spec.pm] with the same break (the "
                          "bracket's lower end is the UGF bound; the margin is in degrees)")
    fhi = _q(u["max_hz"], "spec.xover.max_hz")
    if fhi < Fraction(*ugf.f):
        raise RangesError("spec.xover.max_hz", "must be at least [spec.ugf] min_hz")
    deg = Fraction(*pm.min_deg)
    got = degrees.xover_t(deg, Fraction(*pm.t))
    if got is None:
        raise RangesError("spec.pm.min_deg", "no t found for which degOk holds (spec §13.13)")
    t, us = got
    return (XoverSpec(dev=b[:-2], fhi=r(fhi), deg=r(deg), us=[r(x) for x in us]),
            dataclasses.replace(pm, t=r(t)))


@dataclass
class Ranges:
    path: str
    sha256: str
    t_lo: tuple                      # K, (num, den)
    t_hi: tuple
    t0: tuple
    process: dict                    # pol -> {mucox: ((n,d),(n,d)), ..., kappa: (n,d), lambda0: (n,d)
                                     # or None when ranged}
    sources: dict                    # external parameters: name -> ((n,d),(n,d)); the deck's ranged
                                     # sources in file order, then the ranged lambda0_n, lambda0_p
    margin: tuple
    d_min: tuple
    triode_by_design: list
    models: dict                     # model name -> pol
    param_names: list = field(default_factory=list)
    gain: GainSpec = None            # [spec.gain] or None
    solve: SolveSpec = None          # [solve] (spec §12) or None
    lambdas: dict = field(default_factory=dict)   # pol -> external parameter name (ranged λ0)
    ugf: UgfSpec = None              # [spec.ugf] (spec §13) or None
    states: StatesSpec = None        # [states] (spec §14) or None
    confine: ConfineSpec = None      # [confine] (`cli confine`) or None
    pm: PmSpec = None                # [spec.pm] (spec §13.11) or None
    xover: XoverSpec = None          # [spec.xover] (spec §13.13) or None
    stab: StabSpec = None            # [spec.stab] (spec §19) or None
    offset: OffsetSpec = None        # [spec.offset] or None
    sizing: dict = None              # [sizing] (gen/net/sizing.py record; no semantics)
    mismatch: dict = None            # [mismatch] (gen/net/pelgrom.py provenance; no semantics:
                                     # the [devices] tables carry the ranges, prove audits them)
    bw: BwSpec = None                # [spec.bw] (spec §20; with [spec.stab]) or None
    device_model: str = "level1t"    # top-level `device_model` (gen/net/devmodels/)
    vars: list = field(default_factory=list)       # [params] and fresh element/device variables
    elem_g: dict = field(default_factory=dict)     # R element -> conductance expression (µS)
    dev_off: dict = field(default_factory=dict)    # (MOS, key) -> offset expression
    # the device model's parameters (spec §5.4): pol -> [(num, den) or None when ranged], in the
    # model's `PARAMS` order; a ranged one is the external parameter model_exts[(pol, key)]
    model_params: dict = field(default_factory=dict)
    model_exts: dict = field(default_factory=dict)
    diodes: dict = field(default_factory=dict)     # [diodes.<model>] -> DiodeModel (spec §17)
    start: dict = field(default_factory=dict)      # [start] node -> volts (float solve only)
    fit_file: str = ""               # [fit] file (spec §18.7): the fit file, from the repository root

    def uses_expressions(self):
        """True when the file ranges element values or device parameters (not in the checker)."""
        return bool(self.vars or self.elem_g or self.dev_off)

    def lambda_name(self, pol):
        """The external parameter of polarity `pol`'s λ0 if it is ranged, else None."""
        return self.lambdas.get(pol)

    def deck_sources(self):
        """The external parameters that are sources of the deck (not ranged λ0)."""
        return [s for s in self.sources if s not in self.lambdas.values() and s not in self.vars
                and s not in self.model_exts.values() and not s.startswith("lnis_")]

    def model_param(self, pol, i):
        """Model parameter `i` of polarity `pol`: ("q", (num, den)) or ("ext", name)."""
        from . import devmodels
        key = devmodels.get(self.device_model).PARAMS[i]
        v = self.model_params[pol][i]
        return ("q", v) if v is not None else ("ext", self.model_exts[(pol, key)])

    def param_range(self, name):
        """Range of a parameter as ((num, den), (num, den))."""
        if name == "T":
            return (self.t_lo, self.t_hi)
        if name in self.sources:
            return self.sources[name]
        pol, key = name.split(".")
        return self.process[pol][key]

    def box_range(self, name):
        """Range of a box coordinate: param_range, except that with [solve] the coordinate of
        the free source carries the forced node's value (spec §12.3)."""
        if self.solve is not None and name == self.solve.free:
            return (self.solve.lo, self.solve.hi)
        return self.param_range(name)


TEMPERATURE_KEYS = ("lo_c", "hi_c", "ref_c")
SPEC_KEYS = ("margin", "d_min", "triode_by_design", "gain", "ugf", "pm", "xover", "stab", "bw",
             "offset")
MISMATCH_KEYS = ("avt_mv_um", "abeta_pct_um", "k", "devices")      # gen/net/pelgrom.py KEYS


def _no_extra(t: dict, known, key: str):
    """Every key of table `t` must be one of `known`: a misspelt key or sub-table is an error,
    never silently dropped (a dropped [spec.gain] would state a weaker theorem)."""
    extra = sorted(set(t) - set(known))
    if extra:
        name = f"{key}.{extra[0]}"
        raise RangesError(name, f"unknown key (known keys of [{key}]: {', '.join(known)})")


def _check_mismatch(mm):
    """[mismatch] (read by gen/net/pelgrom.py): its keys, and the per-polarity tables of the
    Pelgrom coefficients."""
    if not isinstance(mm, dict):
        raise RangesError("mismatch", "expected a table")
    _no_extra(mm, MISMATCH_KEYS, "mismatch")
    for k in ("avt_mv_um", "abeta_pct_um"):
        if k in mm:
            if not isinstance(mm[k], dict):
                raise RangesError(f"mismatch.{k}", "expected a table {n = ..., p = ...}")
            _no_extra(mm[k], ("n", "p"), f"mismatch.{k}")


def parse(text: str, path: str = "<string>") -> Ranges:
    data = tomllib.loads(text, parse_float=Fraction)
    allowed = {"temperature", "process", "sources", "spec", "models", "solve", "states", "confine",
               "device_model", "params", "elements", "devices", "diodes", "start", "fit",
               "mismatch", "sizing"}
    for k in data:
        if k not in allowed:
            raise RangesError(k, "unknown key")
    t = data.get("temperature") or {}
    if not isinstance(t, dict):
        raise RangesError("temperature", "expected a table")
    for k in ("lo_c", "hi_c", "ref_c"):
        if k not in t:
            raise RangesError(f"temperature.{k}", "missing")
    _no_extra(t, TEMPERATURE_KEYS, "temperature")
    tlo, thi, tref = (_q(t[k], f"temperature.{k}") + KELVIN for k in ("lo_c", "hi_c", "ref_c"))
    if tlo > thi or tlo <= 0:
        raise RangesError("temperature", "need 0 K < lo <= hi")
    from . import devmodels
    dmodel = data.get("device_model", devmodels.DEFAULT)
    if not isinstance(dmodel, str) or dmodel not in devmodels.MODELS:
        raise RangesError("device_model", f"unknown model {dmodel!r} (known: "
                          f"{', '.join(sorted(devmodels.MODELS))})")
    dm = devmodels.get(dmodel)
    fit = data.get("fit")
    if dmodel in ("fit", "fitpvt"):
        if not isinstance(fit, dict) or set(fit) != {"file"} or not isinstance(fit["file"], str) \
                or not fit["file"]:
            raise RangesError("fit", f'device_model "{dmodel}" needs [fit] file = "<fit file path '
                              'from the repository root>" and nothing else')
        if dmodel == "fitpvt":                 # the model parameters are the fit file's coordinates
            import pathlib
            try:
                dm.params_from(pathlib.Path(dm.ROOT) / fit["file"])
            except (OSError, ValueError, KeyError) as e:
                raise RangesError("fit.file", f"cannot read the pvt-box fit file: {e}")
    elif fit is not None:
        raise RangesError("fit", f"only for device_model = \"fit\" or \"fitpvt\" (this file: {dmodel})")
    process, lam_ranges = {}, {}
    model_params, mp_ranges = {}, {}       # pol -> [value or None]; (pol, key) -> range
    # [process.shared] (PROTOTYPE, PVT box, spec §18.8): a model parameter read by both polarities as
    # ONE external parameter named <key> (no _n/_p suffix); it must not also be set per polarity
    ptab = data.get("process") or {}
    if not isinstance(ptab, dict):
        raise RangesError("process", "expected tables [process.n] and [process.p]")
    _no_extra(ptab, ("n", "p", "shared"), "process")
    shared = ptab.get("shared") or {}
    if not isinstance(shared, dict):
        raise RangesError("process.shared", "expected a table")
    shared_rng = {}
    for k, v in shared.items():
        if k not in dm.PARAMS:
            raise RangesError(f"process.shared.{k}", f"not a model parameter of {dmodel}")
        lo, hi = _pair(v, f"process.shared.{k}")
        if not lo < hi:
            raise RangesError(f"process.shared.{k}", "a shared parameter must be a proper range")
        shared_rng[k] = (lo, hi)
    for pol in ("n", "p"):
        pr = ptab.get(pol)
        if pr is not None and not isinstance(pr, dict):
            raise RangesError(f"process.{pol}", "expected a table")
        if pr is not None:
            pr = dict(pr)
            for k in shared_rng:
                if k in pr:
                    raise RangesError(f"process.{pol}.{k}", "set in [process.shared]")
                pr[k] = list(shared_rng[k])
        if pr is None:
            raise RangesError(f"process.{pol}", "missing")
        if not isinstance(pr, dict):
            raise RangesError(f"process.{pol}", "expected a table")
        entry = {}
        for k in PROCESS_RANGED:
            lo, hi = _pair(pr.get(k), f"process.{pol}.{k}")
            entry[k] = (r(lo), r(hi))
        entry["kappa"] = r(_q(pr.get("kappa"), f"process.{pol}.kappa"))
        lam = pr.get("lambda0")
        if isinstance(lam, list):
            lo, hi = _pair(lam, f"process.{pol}.lambda0")
            # a point range is the constant (spec §4.2): same integers as `lambda0 = v`
            entry["lambda0"] = r(lo) if lo == hi else None
            if lo < hi:
                lam_ranges[pol] = (r(lo), r(hi))
        else:
            entry["lambda0"] = r(_q(lam, f"process.{pol}.lambda0"))
        for k in PROCESS_OVERLAP:
            v = _q(pr[k], f"process.{pol}.{k}") if k in pr else Fraction(0)
            if v < 0:
                raise RangesError(f"process.{pol}.{k}", "must not be negative (0 is allowed)")
            entry[k] = r(v)
        # the device model's own parameters (spec §5.4 "Model parameters"), in its order
        model_params[pol] = []
        for k in dm.PARAMS:
            key = f"process.{pol}.{k}"
            if k not in pr:
                raise RangesError(key, f"missing (device_model {dmodel} reads it)")
            if isinstance(pr[k], list):
                lo, hi = _pair(pr[k], key)
                if lo < hi:
                    mp_ranges[(pol, k)] = (lo, hi)
                    model_params[pol].append(None)
                else:                      # a point range is the constant (as for lambda0)
                    model_params[pol].append(r(lo))
            else:
                model_params[pol].append(r(_q(pr[k], key)))
        extra = (set(pr) - set(PROCESS_RANGED) - set(PROCESS_SCALAR) - set(PROCESS_OVERLAP)
                 - set(dm.PARAMS))
        if extra:
            raise RangesError(f"process.{pol}", f"unknown keys {sorted(extra)}")
        if any(Fraction(*q) < 0 for q in ([entry["lambda0"]] if entry["lambda0"] is not None
                                          else lam_ranges[pol])):
            raise RangesError(f"process.{pol}.lambda0", "must not be negative (0 is allowed)")
        if entry["mucox"][0][0] <= 0:
            raise RangesError(f"process.{pol}.mucox", "must be positive")
        process[pol] = entry
    sources = {}
    stab_ = data.get("sources") or {}
    if not isinstance(stab_, dict):
        raise RangesError("sources", "expected tables [sources.<name>]")
    for name, s in stab_.items():
        if not isinstance(s, dict) or set(s) != {"value"}:
            raise RangesError(f"sources.{name}", "only `value = [lo, hi]` is allowed")
        lo, hi = _pair(s["value"], f"sources.{name}.value")
        if name in LAMBDA_NAMES.values():
            raise RangesError(f"sources.{name}", "the name is reserved for a ranged lambda0")
        if any(name == f"{k}_{pol}" for k in dm.PARAMS for pol in ("n", "p")) or name in shared_rng:
            raise RangesError(f"sources.{name}", "the name is reserved for a ranged model "
                              "parameter")
        if name.startswith("lnis_"):
            raise RangesError(f"sources.{name}", "the prefix lnis_ is reserved for a ranged "
                              "diode saturation current")
        sources[name] = (r(lo), r(hi))
    lambdas = {}
    for pol in ("n", "p"):
        if pol in lam_ranges:
            lambdas[pol] = LAMBDA_NAMES[pol]
            sources[LAMBDA_NAMES[pol]] = lam_ranges[pol]
    model_exts = {}                        # (pol, key) -> external parameter of a ranged one
    for pol in ("n", "p"):
        for k in dm.PARAMS:
            if (pol, k) in mp_ranges:
                lo, hi = mp_ranges[(pol, k)]
                name = k if k in shared_rng else f"{k}_{pol}"
                model_exts[(pol, k)] = name
                sources[name] = (r(lo), r(hi))
    xvars, elem_g, dev_off = parse_expressions(data, sources)
    diodes = parse_diodes(data, sources)          # spec §17: lnis_<model> after everything
    sp = data.get("spec") or {}
    if not isinstance(sp, dict):
        raise RangesError("spec", "expected a table")
    _no_extra(sp, SPEC_KEYS, "spec")
    for k in ("margin", "d_min"):
        if k not in sp:
            raise RangesError(f"spec.{k}", "missing")
    tbd = sp.get("triode_by_design", [])
    if not isinstance(tbd, list) or not all(isinstance(x, str) for x in tbd):
        raise RangesError("spec.triode_by_design", "expected a list of device names")
    gain = parse_gain(sp["gain"]) if "gain" in sp else None
    solve = parse_solve(data["solve"]) if "solve" in data else None
    ugf = parse_ugf(sp["ugf"], gain) if "ugf" in sp else None
    if ugf is not None and solve is not None:
        raise RangesError("spec.ugf", "not with [solve]")
    pm = parse_pm(sp["pm"], gain) if "pm" in sp else None
    if pm is not None and solve is not None:
        raise RangesError("spec.pm", "not with [solve]")
    xover = None
    if "xover" in sp:
        xover, pm = parse_xover(sp["xover"], ugf, pm)
    states = parse_states(data["states"]) if "states" in data else None
    if states is not None and (solve is not None or gain is not None or ugf is not None
                               or pm is not None):
        raise RangesError("states", "not with [solve], [spec.gain] or [spec.ugf]")
    confine = parse_confine(data["confine"]) if "confine" in data else None
    stab = parse_stab(sp["stab"]) if "stab" in sp else None
    bw = parse_bw(sp["bw"], sources) if "bw" in sp else None
    if bw is not None and stab is None:
        raise RangesError("spec.bw", "needs [spec.stab] sigma_rad_s (spec §20)")
    if stab is not None and any(x is not None for x in (gain, solve, ugf, pm, states, confine)):
        raise RangesError("spec.stab", "not with [spec.gain], [spec.ugf], [spec.pm], [solve], "
                          "[states] or [confine] (a stability module states DC and stability)")
    offset = parse_offset(sp["offset"], sources) if "offset" in sp else None
    if offset is not None and any(x is not None for x in (gain, solve, ugf, pm, states, confine,
                                                          stab)):
        raise RangesError("spec.offset", "for now only with the DC spec (not with [spec.gain], "
                          "[spec.ugf], [spec.pm], [solve], [states], [confine] or [spec.stab])")
    mm = data.get("mismatch")
    if mm is not None:
        _check_mismatch(mm)
    st_ = data.get("start") or {}
    if not isinstance(st_, dict):
        raise RangesError("start", "expected a table {node = value, ...}")
    models = {}
    mtab = data.get("models") or {}
    if not isinstance(mtab, dict):
        raise RangesError("models", "expected tables [models.<name>]")
    for name, m in mtab.items():
        if not isinstance(m, dict) or m.get("pol") not in ("n", "p") or set(m) != {"pol"}:
            raise RangesError(f"models.{name}", 'expected {pol = "n"} or {pol = "p"}')
        models[name] = m["pol"]
    if not models:
        raise RangesError("models", "missing")
    names = [f"{pol}.{k}" for pol in ("n", "p") for k in PROCESS_RANGED] + ["T"] + list(sources)
    mp_box = {pol: {k: (mp_ranges[(pol, k)] if (pol, k) in mp_ranges
                        else (Fraction(*v), Fraction(*v)))
                    for k, v in zip(dm.PARAMS, model_params[pol])} for pol in ("n", "p")}
    why = dm.ranges_problem(tlo, thi, tref, mp_box)
    if why:
        raise RangesError(*why)
    return Ranges(path=path, sha256=hashlib.sha256(text.encode()).hexdigest(),
                  t_lo=r(tlo), t_hi=r(thi), t0=r(tref), process=process, sources=sources,
                  margin=r(_q(sp["margin"], "spec.margin")),
                  d_min=r(_q(sp["d_min"], "spec.d_min")), triode_by_design=list(tbd),
                  models=models, param_names=names, gain=gain, solve=solve, lambdas=lambdas,
                  ugf=ugf, states=states, confine=confine, pm=pm, xover=xover, stab=stab, bw=bw,
                  offset=offset, mismatch=data.get("mismatch"),
                  sizing=parse_sizing(data.get("sizing"), list((data.get("params") or {}).keys()),
                                     dev_off),
                  device_model=dmodel, vars=xvars,
                  elem_g=elem_g, dev_off=dev_off, model_params=model_params,
                  model_exts=model_exts, diodes=diodes,
                  start={k: _q(v, f"start.{k}") for k, v in (data.get("start") or {}).items()},
                  fit_file=fit["file"] if dmodel in ("fit", "fitpvt") else "")


def parse_expressions(data, sources):
    """([params], [elements], [devices.*]) -> (variable names, elem_g, dev_off); the variables
    are added to `sources` (after the sources and ranged λ0) so that every parameter-range
    lookup sees them."""
    from . import pexpr
    xvars, elem_g, dev_off = [], {}, {}

    def new_var(name, lo, hi, key):
        if name in sources:
            raise RangesError(key, f"parameter name {name!r} is already used")
        sources[name] = (r(lo), r(hi))
        xvars.append(name)

    params = data.get("params") or {}
    if not isinstance(params, dict):
        raise RangesError("params", "expected a table {name = [lo, hi], ...}")
    for name, v in params.items():
        lo, hi = _pair(v, f"params.{name}")
        new_var(name, lo, hi, f"params.{name}")
    elements = data.get("elements") or {}
    if not isinstance(elements, dict):
        raise RangesError("elements", "expected a table {R card = [lo, hi], ...}")
    for name, v in elements.items():
        key = f"elements.{name}"
        if not name[:1].upper() == "R":
            raise RangesError(key, "only resistor values (R cards, ohms) can be ranged here")
        lo, hi = _pair(v, key)
        if lo <= 0:
            raise RangesError(key, "resistance must be positive")
        g = f"g.{name}"
        new_var(g, Fraction(10**6) / hi, Fraction(10**6) / lo, key)   # conductance, µS
        elem_g[name] = ("var", g)
    devices = data.get("devices") or {}
    if not isinstance(devices, dict):
        raise RangesError("devices", "expected tables [devices.<MOS>]")
    for dev, t in devices.items():
        if not isinstance(t, dict):
            raise RangesError(f"devices.{dev}", "expected a table")
        for k, v in t.items():
            key = f"devices.{dev}.{k}"
            if k not in DEVICE_KEYS:
                raise RangesError(key, f"unknown key (known: {', '.join(DEVICE_KEYS)})")
            if isinstance(v, list):
                lo, hi = _pair(v, key)
                new_var(f"{dev}.{k}", lo, hi, key)
                dev_off[(dev, k)] = ("var", f"{dev}.{k}")
            elif isinstance(v, str):
                try:
                    e = pexpr.parse(v)
                except pexpr.ExprError as ex:
                    raise RangesError(key, str(ex))
                unknown = [n for n in pexpr.names(e) if n not in params]
                if unknown:
                    raise RangesError(key, f"unknown names {unknown} (an expression reads "
                                           "[params] names)")
                dev_off[(dev, k)] = e
            else:
                raise RangesError(key, "expected [lo, hi] or an expression string")
    return xvars, elem_g, dev_off


def load(path) -> Ranges:
    p = pathlib.Path(path)
    # bytes decoded without newline translation, so sha256 is the hash of the raw file bytes
    return parse(p.read_bytes().decode("utf-8"), str(p))


def to_float(q: tuple) -> float:
    return q[0] / q[1]
