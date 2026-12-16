"""Mismatch ranges from device sizes by Pelgrom's law (front end; nothing here is proven).

A base ranges file carries

    [mismatch]
    avt_mv_um = { n = 5.0, p = 6.0 }     # A_vt per polarity, mV·µm
    abeta_pct_um = { n = 1.0, p = 1.0 }  # A_β per polarity, %·µm
    k = 3                                # the box is ±k·σ per device
    devices = "all"                      # or a list of MOS names

and `python -m gen.net.pelgrom <deck> <base.toml> -o <derived.toml>` writes the ranges file the
theorem uses: the base text (its [mismatch] table kept as the record) followed by one
`[devices.<MOS>] dvt0 = [−k·σ_vt, k·σ_vt]` (V) and `dbeta = [−k·σ_β, k·σ_β]` (fraction) per
device, so mismatch ranges are generated from sizes, never typed. `--check` regenerates and
compares byte for byte; `audit` (called by prove) recomputes the ranges from the deck and
refuses any [devices] entry that differs.

Convention (stated in the derived file and printed): per DEVICE
    σ_vt = A_vt / √(2·W·L),   σ_β = A_β / √(2·W·L),
W·L in µm² from the deck card ((W/L)·L·L). A/√(W·L) is the σ of the difference
of a matched PAIR; each device carries 1/√2 of it, independently. The bounds are rounded
outward to 1 µV and 10⁻⁶.
"""
import argparse
import hashlib
import math
import pathlib
import sys
import tomllib
from fractions import Fraction

from . import netlist as _netlist

STEP_V = Fraction(1, 10 ** 6)      # outward rounding of ±k·σ_vt, V
STEP_B = Fraction(1, 10 ** 6)      # outward rounding of ±k·σ_β


class PelgromError(Exception):
    pass


def _ceil_sqrt_to(x2: Fraction, step: Fraction) -> Fraction:
    """The smallest multiple of `step` whose square is at least x2 (exact, x2 >= 0)."""
    q = max(0, math.isqrt(int(x2 / step / step)) - 1)
    while (q * step) ** 2 < x2:
        q += 1
    return q * step


def _dec(q: Fraction) -> str:
    """Exact decimal text of a multiple of 10⁻⁶."""
    s = f"{q.numerator * (10 ** 6 // q.denominator):d}"
    neg = s.startswith("-")
    s = s.lstrip("-").rjust(7, "0")
    return ("-" if neg else "") + s[:-6] + "." + s[-6:]


KEYS = ("avt_mv_um", "abeta_pct_um", "k", "devices")


def _q(x) -> Fraction:
    return Fraction(str(x))


def device_ranges(net, mm):
    """{MOS: dict(wl, svt, sb, hv, hb)} for the devices of `mm` (a [mismatch] table): W·L (µm²,
    exact), σ_vt (V) and σ_β (fraction) as floats for the record, and the exact half-widths
    hv = ⌈k·A_vt/√(2·W·L)⌉ (1 µV steps), hb = ⌈k·A_β/√(2·W·L)⌉ (1e-6 steps)."""
    for key in KEYS:
        if key not in mm:
            raise PelgromError(f"mismatch.{key}: missing")
    extra = set(mm) - set(KEYS)
    if extra:
        raise PelgromError(f"mismatch: unknown keys {sorted(extra)}")
    k = _q(mm["k"])
    if k <= 0:
        raise PelgromError("mismatch.k must be positive")
    devs = mm["devices"]
    names = [e.name for e in net.mos]
    if devs == "all":
        devs = names
    if not isinstance(devs, list) or any(d not in names for d in devs) or len(set(devs)) != len(devs):
        raise PelgromError('mismatch.devices: "all" or a list of distinct MOS names of the deck')
    out = {}
    for e in net.mos:
        if e.name not in devs:
            continue
        av, ab = mm["avt_mv_um"].get(e.pol), mm["abeta_pct_um"].get(e.pol)
        if av is None or ab is None or _q(av) < 0 or _q(ab) < 0:
            raise PelgromError(f"mismatch: A_vt and A_β for polarity {e.pol} (>= 0)")
        av, ab = _q(av) / 1000, _q(ab) / 100                  # V·µm, fraction·µm
        wl = Fraction(*e.wl) * Fraction(*e.l) * Fraction(*e.l)
        r = math.sqrt(2 * float(wl))
        out[e.name] = dict(pol=e.pol, wl=wl, svt=float(av) / r, sb=float(ab) / r,
                           hv=_ceil_sqrt_to(k * k * av * av / (2 * wl), STEP_V),
                           hb=_ceil_sqrt_to(k * k * ab * ab / (2 * wl), STEP_B))
    return out


def convention(mm) -> str:
    return (f"Pelgrom per device: σ_vt = A_vt/√(2·W·L), σ_β = A_β/√(2·W·L) (W·L in µm² from the "
            f"deck card; A/√(W·L) is the σ of a matched pair's difference), box ±k·σ with "
            f"k = {_q(mm['k'])}, A_vt = {_fmt_pol(mm['avt_mv_um'])} mV·µm, A_β = "
            f"{_fmt_pol(mm['abeta_pct_um'])} %·µm; bounds rounded outward to 1 µV and 1e-6")


def _fmt_pol(d) -> str:
    return ", ".join(f"{pol} {float(_q(v)):g}" for pol, v in sorted(d.items()))


def table_lines(rs, k) -> list:
    return [f"{name:6s} W·L {float(d['wl']):8.3f} µm²  σ_vt {d['svt'] * 1e3:7.4f} mV  "
            f"±{k}σ {float(d['hv']) * 1e3:7.4f} mV   σ_β {d['sb'] * 100:7.4f} %  "
            f"±{k}σ {float(d['hb']) * 100:7.4f} %" for name, d in rs.items()]


def audit(net, rg) -> list:
    """With a [mismatch] table in the ranges: the per-device ranges recomputed from the deck
    sizes must be exactly the [devices] tables (each a fresh variable `<MOS>.dvt0` /
    `<MOS>.dbeta` with range [−h, h]), and no other [devices] entry may exist. Returns the
    table lines; raises PelgromError on any difference."""
    mm = getattr(rg, "mismatch", None)
    if mm is None:
        return []
    rs = device_ranges(net, mm)
    offs = dict(getattr(rg, "dev_off", {}))
    for name, d in rs.items():
        for key, h in (("dvt0", d["hv"]), ("dbeta", d["hb"])):
            var = f"{name}.{key}"
            if offs.pop((name, key), None) != ("var", var):
                raise PelgromError(f"devices.{name}.{key}: missing or not its own variable")
            lo, hi = (Fraction(*x) for x in rg.param_range(var))
            if (lo, hi) != (-h, h):
                raise PelgromError(f"devices.{name}.{key}: range [{lo}, {hi}] is not the "
                                   f"Pelgrom range ±{h} (regenerate with gen.net.pelgrom)")
    if offs:
        raise PelgromError(f"[devices] entries not generated from [mismatch]: {sorted(offs)}")
    return table_lines(rs, _q(mm["k"]))


def derive(deck_path, base_path):
    """(derived ranges text, table lines): the base text (its [mismatch] table kept as the
    record) followed by one generated [devices.<MOS>] table per device."""
    base = pathlib.Path(base_path).read_bytes().decode("utf-8")
    data = tomllib.loads(base)
    mm = data.get("mismatch")
    if not isinstance(mm, dict):
        raise PelgromError("the base ranges file has no [mismatch] table")
    if "devices" in data:
        raise PelgromError("the base ranges file already has [devices] tables")
    models = {m: v["pol"] for m, v in (data.get("models") or {}).items()}
    net = _netlist.load(deck_path, models=models)
    rs = device_ranges(net, mm)
    sha = hashlib.sha256(base.encode("utf-8")).hexdigest()
    head = [f"# Generated by `python -m gen.net.pelgrom` from {pathlib.Path(base_path).name} "
            f"(sha256 {sha})",
            f"# and {pathlib.Path(deck_path).name}. Do not edit; regenerate. "
            + convention(mm).replace("; ", ";\n# ").replace("\n", "\n"), ""]
    head = [h for line in head for h in line.split("\n")]
    devs = []
    for name, d in rs.items():
        devs.append(f"[devices.{name}]   # W·L = {float(d['wl']):g} µm²: σ_vt = "
                    f"{d['svt'] * 1e3:.4f} mV, σ_β = {d['sb'] * 100:.4f} %\n"
                    f"dvt0 = [{_dec(-d['hv'])}, {_dec(d['hv'])}]\n"
                    f"dbeta = [{_dec(-d['hb'])}, {_dec(d['hb'])}]\n")
    text = "\n".join(head) + base.rstrip("\n") + "\n\n" + "\n".join(devs)
    return text, table_lines(rs, _q(mm["k"]))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m gen.net.pelgrom")
    ap.add_argument("netlist")
    ap.add_argument("base")
    ap.add_argument("-o", "--out", required=True)
    ap.add_argument("--check", action="store_true", help="compare with the existing output")
    a = ap.parse_args(argv)
    from . import outguard
    why = "" if a.check else outguard.problem(
        "pelgrom", [("the derived ranges file (-o)", a.out)],
        [("the netlist", a.netlist), ("the base ranges file", a.base)]
        + outguard.ranges_inputs(a.base))
    if why:
        print(why)
        return 2
    try:
        text, table = derive(a.netlist, a.base)
    except (PelgromError, _netlist.NetlistError) as e:
        print(f"pelgrom: {e}")
        return 1
    print(convention(tomllib.loads(pathlib.Path(a.base).read_text("utf-8"))["mismatch"]))
    for t in table:
        print("  " + t)
    out = pathlib.Path(a.out)
    if a.check:
        ok = out.exists() and out.read_bytes() == text.encode("utf-8")
        print(f"{a.out}: {'current' if ok else 'STALE'}")
        return 0 if ok else 1
    out.write_bytes(text.encode("utf-8"))
    print(f"pelgrom: wrote {a.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
