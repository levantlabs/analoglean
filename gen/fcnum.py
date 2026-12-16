"""Folded-cascode numerics on the true device model (model-independent).

Wiring (sign-normalised bias (vgs, vds, vsb); gates marked free are set by unmodelled mirrors):

    M1   vgs = vcm - vP   vds = vF - vP     vsb = vP
    M11  free             vds = vP          vsb = 0
    M3   free             vds = vdd - vF    vsb = 0
    M5   vgs = vF - vb2   vds = vF - vout   vsb = vdd - vF
    M7   vgs = vb3 - vX   vds = vout - vX   vsb = vX
    M9   free             vds = vX          vsb = 0

Every device sits on its saturation equation with its own current (no KCL tie). The `model`
argument is a model module (see `models`), providing `current`, `small_signal`, `vdsat`,
`solve_vgs` and `sample_params`.
"""
from dataclasses import dataclass

from scipy.optimize import brentq

import fcconfig


@dataclass(frozen=True)
class OpPoint:
    vP: float
    vF: float
    vX: float
    bias: dict            # device name -> (vgs, vds, vsb)


def draw_sample(cfg, model, rng, corner=False, T=None) -> dict:
    """One point of the hypothesis box: every value uniform in its range, or (corner=True) at a
    random end. `T` fixes the temperature (kelvin)."""
    def draw(lo, hi):
        lo, hi = float(lo), float(hi)
        return (lo if rng.random() < 0.5 else hi) if corner else rng.uniform(lo, hi)

    if T is None:
        T = draw(cfg.temperature.lo, cfg.temperature.hi)
    T = float(T)
    s = {"T": T, "vdd": draw(*cfg.supply.vdd), "vcm": draw(*cfg.bias.vcm),
         "vout": draw(*cfg.bias.vout), "gL": draw(*cfg.load.gl),
         "vb2": draw(*cfg.bias_at("vb2", T)), "vb3": draw(*cfg.bias_at("vb3", T))}
    s["p"] = {n: model.sample_params(cfg, n, draw) for n in fcconfig.DEVICES}
    s["I"] = {n: draw(*cfg.devices[n].i) for n in fcconfig.DEVICES}
    return s


class _NoSolution(Exception):
    pass


def _root(f, lo, hi):
    """The root of f in [lo, hi], or None if f does not change sign there."""
    flo, fhi = f(lo), f(hi)
    if flo == 0:
        return lo
    if fhi == 0:
        return hi
    if (flo > 0) == (fhi > 0):
        return None
    return brentq(f, lo, hi, xtol=1e-14, maxiter=200)


def operating_point(model, sample) -> OpPoint | None:
    """Node voltages and biases from the wiring; each gate voltage solved from the device's
    current on its saturation branch. None if no solution with node voltages in [0, vdd]."""
    T, p, I = sample["T"], sample["p"], sample["I"]
    vdd, vb2, vb3, vcm, vout = (sample[k] for k in ("vdd", "vb2", "vb3", "vcm", "vout"))

    def sv(n, vds, vsb):
        try:
            return model.solve_vgs(p[n], T, I[n], vds, vsb)
        except (ValueError, ZeroDivisionError) as e:   # e.g. sqrt of a negative
            raise _NoSolution from e

    try:
        vF = _root(lambda v: (v - vb2) - sv("M5", v - vout, vdd - v), 0.0, vdd)
        vX = _root(lambda v: (vb3 - v) - sv("M7", vout - v, v), 0.0, vdd)
        if vF is None or vX is None:
            return None
        vP = _root(lambda v: (vcm - v) - sv("M1", vF - v, v), 0.0, vdd)
        if vP is None:
            return None
        bias = {
            "M1": (vcm - vP, vF - vP, vP),
            "M11": (sv("M11", vP, 0.0), vP, 0.0),
            "M3": (sv("M3", vdd - vF, 0.0), vdd - vF, 0.0),
            "M5": (vF - vb2, vF - vout, vdd - vF),
            "M7": (vb3 - vX, vout - vX, vX),
            "M9": (sv("M9", vX, 0.0), vX, 0.0),
        }
    except _NoSolution:
        return None
    return OpPoint(vP=vP, vF=vF, vX=vX, bias=bias)


def headroom(model, sample, op, margin) -> dict:
    """vds - vdsat - margin per device (the region condition is headroom > 0)."""
    return {n: op.bias[n][1] - model.vdsat(sample["p"][n], sample["T"], op.bias[n]) - margin
            for n in fcconfig.DEVICES}


def region_ok(model, sample, op, margin) -> dict:
    """Per device: vdsat > 0 and vdsat + margin < vds."""
    T = sample["T"]
    return {n: model.vdsat(sample["p"][n], T, op.bias[n]) > 0 and h > 0
            for n, h in headroom(model, sample, op, margin).items()}


def small_signals(model, sample, op) -> dict:
    """gm/gds/gmb per device (keys gm1, gds1, gmb1, ...) plus gL."""
    ss = {"gL": sample["gL"]}
    for n in fcconfig.DEVICES:
        gm, gds, gmb = model.small_signal(sample["p"][n], sample["T"], op.bias[n])
        k = n[1:]
        ss.update({f"gm{k}": gm, f"gds{k}": gds, f"gmb{k}": gmb})
    return ss


def gain(ss: dict) -> float:
    """Differential gain gm1·X·Y/D (as FC.D_norton), X = gm5+gmb5+gds5,
    Y = gm7+gmb7+gds7+gds9, g = gds1+gds3. Infinite when D = 0 (no load, no output
    conductance)."""
    X = ss["gm5"] + ss["gmb5"] + ss["gds5"]
    Y = ss["gm7"] + ss["gmb7"] + ss["gds7"] + ss["gds9"]
    g = ss["gds1"] + ss["gds3"]
    D = ss["gL"] * (X + g) * Y + ss["gds5"] * g * Y + ss["gds7"] * ss["gds9"] * (X + g)
    if D == 0:
        return float("inf")
    return ss["gm1"] * X * Y / D
