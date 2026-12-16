"""PVT-box fitted device family in the Python reference (spec §18.8; trusted text: the Lean
definitions `Net.FitsAllFP` and `NetCheck.FitDataC.atPt` in AnalogLean/Net/Dev/LocalFit.lean;
the type `FitDataC` in NetCheck/Dev/FitPVTData.lean). Per MOS card a fit whose window centre and coefficients are
polynomials (`CPoly`) in normalised coordinates: the temperature and the card's own process
externals (model parameters of its polarity, ranged in the ranges file, some shared by both
polarities through `[process.shared]`).

Fit file (`kind = "pvt-box"`, named by the ranges file's `[fit] file`): per card `coords` (names:
"T" or a process coordinate), `g0 d0 b0` and `terms` as [[exponents], "coefficient"] lists over
`coords`, `half` (V), `eps` (I uA; gm, gds, gmb uS), all exact decimals; top-level `[coords]`
with each process coordinate's external parameter name. Coordinates are normalised as
(T − 315.65 K) / 82.5 K and (x − 0) / 1 (the box is x ∈ [−1, 1]); the audit requires these to be
the ranges' intervals (rule A6).

Device forms (spec §18.8 items 2–7), on any arithmetic `ar` of `check.circuit_forms`:
coordinate forms s; `cpoly`; bias x = vgs − cpoly(g0), y = vds − cpoly(d0), z = −vsb − cpoly(b0);
I = Σ cpoly(q)·x^i y^j z^k widened by epsI; partials likewise, widened by their bands; guards
|x| < hg etc. on the moving window."""
from fractions import Fraction
import os
import tomllib

from ..fixed import D
from . import level1t

NAME = "fitpvt"
LEAN_MODEL = LEAN_RECORD = LEAN_CONTRACT = None   # theorem over every family (FitsAllFP)
LEAN_TAG, LEAN_IMPORTS = '(.named "fitpvt")', []


def _lean_fits_source(net, rg):
    from .. import prove_fitpvt
    return prove_fitpvt.lean_fits(net, rg)


# the Lean checker executable (leanexe.py): LEAF pvt-dc / pvt-gain and CERT pvt-nc1 / pvt-nc2
# run the coordinate-fit checker on the circuit with `fits`, the text the module writes
LEAN_GATE = {"prefix": "pvt-", "source": _lean_fits_source}
DEAD_RULE = DEAD_RECORD = None
HAS_NGSPICE = False
DESCRIPTION = ("PVT-box fitted device family: per MOS card a cubic polynomial of the drain terminal "
               "current whose window centre and coefficients are polynomials in the temperature and "
               "the card's process coordinates, with sampled error bands, from the fit file")
MEYER, float_meyer = level1t.MEYER, level1t.float_meyer
T_MID, T_HALF = Fraction(31565, 100), Fraction(165, 2)       # K: the box −40..125 °C

# The repository root: the ranges' `[fit] file` is a path from it, and the generator refuses
# inputs outside it (tests point it at their own directory).
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
PARAMS = ()          # set by `use`: the fit file's process coordinates, in file order
_T = {}
_CUR = [None]
_PT = [None]


def _dec(x):
    return Fraction(str(x))


def use(path):
    """Load the fit file `path`; PARAMS becomes its process coordinates."""
    global PARAMS
    import hashlib
    with open(path, "rb") as f:
        raw = f.read()
    t = tomllib.loads(raw.decode("utf-8"))
    if t.get("kind") != "pvt-box":
        raise ValueError(f"{path}: not a pvt-box fit file")
    _T.clear()
    _T["path"] = str(path)
    _T["sha256"] = hashlib.sha256(raw).hexdigest()    # the bytes the table was read from
    _T["toml"] = t                                     # their parse, for the evidence text
    _T["coords"] = dict(t["coords"])
    _T["ext"] = {k: v["external"] for k, v in t["coords"].items() if isinstance(v, dict)}
    dev = {}
    for nm, F in t["device"].items():
        G = {"pol": F["card"]["pol"], "coords": list(F["coords"]),
             "half": [_dec(x) for x in F["half"]], "eps": [_dec(x) for x in F["eps"]],
             "card": F["card"]}
        for key in ("g0", "d0", "b0"):
            G[key] = [(tuple(e), _dec(c)) for e, c in F[key]]
        G["terms"] = [(tuple(e), [(tuple(m), _dec(c)) for m, c in q]) for e, q in F["terms"]]
        dev[nm] = G
    _T["dev"] = dev
    PARAMS = tuple(k for k, v in t["coords"].items() if isinstance(v, dict))
    return t


def params_from(path):
    """The model parameters (process coordinates) a ranges file must give, from its fit file."""
    use(path)                       # always re-read: the table must be the file's current bytes
    return PARAMS


def problems(net=None) -> str:
    """Fit-table conditions of spec §18.8 item 1 that the reference checks ('' when they hold)."""
    for nm, F in _T.get("dev", {}).items():
        nc = len(F["coords"])
        vals = list(F["half"]) + list(F["eps"]) + [c for k in ("g0", "d0", "b0") for _, c in F[k]] \
            + [c for _, q in F["terms"] for _, c in q]
        if any((v * D).denominator != 1 for v in vals):
            return f"fitpvt: {nm} has values that are not multiples of 1e-12"
        if any(v < 0 for v in F["eps"]) or any(h <= 0 for h in F["half"]):
            return f"fitpvt: {nm} has a negative band or a half-width <= 0"
        for k in ("g0", "d0", "b0"):
            if any(len(e) != nc or sum(e) > 1 for e, _ in F[k]):
                return f"fitpvt: {nm}.{k} is not affine over its {nc} coordinates"
        if any(len(m) != nc for _, q in F["terms"] for m, _ in q):
            return f"fitpvt: {nm} has an exponent list of the wrong length"
        if len({e for e, _ in F["terms"]}) != len(F["terms"]):
            return f"fitpvt: {nm} has repeated bias monomials"
        if F["coords"][:1] != ["T"] or any(c not in _T["ext"] for c in F["coords"][1:]):
            return f"fitpvt: {nm} coords must be T then process coordinates of [coords]"
    if net is not None:
        for e in net.mos:
            if e.name not in _T.get("dev", {}):
                return f"fitpvt: MOS {e.name} has no window"
            card = _T["dev"][e.name]["card"]
            want = (Fraction(str(card["w"])) / Fraction(str(card["l"])), Fraction(str(card["l"])))
            if (Fraction(*e.wl), Fraction(*e.l)) != want or e.model != card["model"]:
                return (f"fitpvt: MOS {e.name} is not the fit file's card {card} (m != 1 is refused: "
                        "write copies as separate elements, rule A7)")
    return ""


def a5_problems(rg) -> str:
    """Audit rule A5 (spec §18.8): each process coordinate is an external parameter of the model
    list of exactly the polarities that read it (the fit file's `read_by`, computed from
    montecarlo.spice by the fitter) and a constant elsewhere; a coordinate read by both polarities
    is ONE external (`[process.shared]`). '' when it holds."""
    for k, c in _T.get("coords", {}).items():
        if not isinstance(c, dict):
            continue
        i = PARAMS.index(k)
        for pol in ("n", "p"):
            kind, v = rg.model_param(pol, i)
            if pol in c["read_by"]:
                if kind != "ext" or v != c["external"]:
                    return (f"A5: {k} is read by {pol} (montecarlo.spice) and must be the external "
                            f"{c['external']} in that model list (ranges file: {kind} {v})")
            elif kind == "ext":
                return f"A5: {k} is not read by {pol} but is ranged in its model list"
    return ""


def set_device(name):
    _CUR[0] = name


def set_point(names, p):
    _PT[0] = dict(zip(names, p))


def ranges_problem(t_lo, t_hi, t0, mp):
    return ""


# ---------------------------------------------------------------- integer forms (spec §18.8)
def _sc(ar, A, q):
    q = Fraction(q)
    return ar.scale(A, q.numerator, q.denominator)


def _cq(ar, q):
    q = Fraction(q)
    return ar.const_q(q.numerator, q.denominator)


def _cD(q):
    v = Fraction(q) * D
    assert v.denominator == 1
    return v.numerator


def _coords(ar, F, P):
    out = []
    for c in F["coords"]:
        if c == "T":
            v, mid, half = P["T"], T_MID, T_HALF
        else:
            v, mid, half = P[_T["ext"][c]], Fraction(0), Fraction(1)
        out.append(ar.scale(ar.add_const(v, -_cD(mid)), half.denominator, half.numerator))
    return out


def _prod(ar, factors):
    acc = factors[0]
    for f in factors[1:]:
        acc = ar.mul(acc, f)
    return acc


def _cpoly(ar, q, s, memo=None):
    """Σ c·Π s_i^e_i as spec §18.8 orders it. `memo` (exponent tuple -> form of the monomial,
    one per device evaluation) reuses a monomial's form; the arithmetic is pure, so the values
    are those of recomputing it."""
    acc = None
    for e, c in q:
        if not any(e):
            m = _cq(ar, c)
        else:
            mono = memo.get(e) if memo is not None else None
            if mono is None:
                mono = _prod(ar, [s[i] for i, k in enumerate(e) for _ in range(k)])
                if memo is not None:
                    memo[e] = mono
            m = _sc(ar, mono, c)
        acc = m if acc is None else ar.add(acc, m)
    return acc if acc is not None else _cq(ar, 0)


def _bias(ar, F, s, vgs, vds, vsb):
    return (ar.sub(vgs, _cpoly(ar, F["g0"], s)), ar.sub(vds, _cpoly(ar, F["d0"], s)),
            ar.sub(ar.neg(vsb), _cpoly(ar, F["b0"], s)))


def _widen(ar, A, e):
    from . import fit as _fit
    return _fit._widen(ar, A, e)


def int_overdrive(ar, vgs, vsb, vt0, eta, Tm, kap, vds=None, mp=()):
    return vgs


def overdrive(vt0, eta, kappa, T0, T, vgs, vsb, vds=None, mp=()):
    return 1.0


def int_spec(ar, d, vds):
    one = ar.add_const(ar.scale(d, 0, 1), D)
    return one, one


def float_spec(d, vds):
    return 1.0, 1.0


def int_block(ar, tag, want, dv):
    F = _T["dev"][dv["name"]]
    s = _coords(ar, F, dv["P"])
    x = _bias(ar, F, s, dv["vgs"], dv["vds"], dv["vsb"])
    memo = {}
    a = [_cpoly(ar, q, s, memo) for _, q in F["terms"]]

    def mono(e):
        fac = [x[i] for i in range(3) for _ in range(e[i])]
        return _prod(ar, fac) if fac else None

    if want == "F":
        I = None
        for (e, _), ak in zip(F["terms"], a):
            m = mono(e)
            t = ak if m is None else ar.mul(ak, m)
            I = t if I is None else ar.add(I, t)
        return _widen(ar, I if I is not None else _cq(ar, 0), F["eps"][0])
    outs = []
    for j in range(3):
        acc = None
        for (e, _), ak in zip(F["terms"], a):
            if e[j] == 0:
                continue
            e2 = list(e); e2[j] -= 1
            m = mono(e2)
            t = ar.scale(ak, e[j], 1) if m is None else ar.mul(ar.scale(ak, e[j], 1), m)
            acc = t if acc is None else ar.add(acc, t)
        outs.append(acc if acc is not None else _cq(ar, 0))
    gm, gds, gb = outs
    e = F["eps"]
    return _widen(ar, gm, e[1]), _widen(ar, gds, e[2]), _widen(ar, ar.neg(gb), e[3])


def int_guards_rec(ar, tag, rec, nm):
    F = _T["dev"][nm]
    s = _coords(ar, F, rec["P"])
    out = []
    for name, u, h in zip(("ug", "ud", "ub"), _bias(ar, F, s, rec["vgs"], rec["vds"], rec["vsb"]), F["half"]):
        out.append((f"{name} > -{float(h)}", ar.add_const(u, _cD(h))))
        out.append((f"{name} < {float(h)}", ar.add_const(ar.neg(u), _cD(h))))
    return tuple(out)


def int_guards(ar, tag, d, vds):
    raise RuntimeError("fitpvt: guards need the device record (int_guards_rec)")


# ---------------------------------------------------------------- floats
def _feval(q, s):
    return sum(float(c) * _fprod([s[i] for i, k in enumerate(e) for _ in range(k)]) for e, c in q)


def _fprod(f):
    r = 1.0
    for v in f:
        r *= v
    return r


def _arrays(F):
    """Float arrays of a fit, built once: the process-monomial basis shared by every CPoly of the
    fit, the coefficient matrix of the terms over it, the centre vectors, the bias exponents."""
    import numpy as np
    A = F.get("_np")
    if A is None:
        basis = sorted({e for k in ("g0", "d0", "b0") for e, _ in F[k]}
                       | {e for _, q in F["terms"] for e, _ in q})
        ix = {e: i for i, e in enumerate(basis)}

        def vec(q):
            v = np.zeros(len(basis))
            for e, c in q:
                v[ix[e]] += float(c)
            return v
        A = {"B": np.array(basis, dtype=float).reshape(len(basis), -1),
             "C": np.array([vec(q) for _, q in F["terms"]]),
             "c0": np.array([vec(F[k]) for k in ("g0", "d0", "b0")]),
             "E": np.array([e for e, _ in F["terms"]], dtype=float)}
        F["_np"] = A
    return A


def float_eval(nm, pt, vgs, vds, vsb):
    """(I, gm, gds, gsb) of card nm's polynomial at the parameter point pt (vectorised)."""
    import numpy as np
    F = _T["dev"][nm]
    A = _arrays(F)
    s = np.array([((pt["T"] - float(T_MID)) / float(T_HALF)) if c == "T" else pt[_T["ext"][c]]
                  for c in F["coords"]])
    bv = np.prod(s[None, :] ** A["B"], axis=1)
    a = A["C"] @ bv
    cg, cd, cb = A["c0"] @ bv
    x = np.array([vgs - cg, vds - cd, -vsb - cb])
    E = A["E"]
    P = x[None, :] ** E                                  # per term, per variable
    I = float(a @ np.prod(P, axis=1))
    g = []
    for j in range(3):
        Ej = E.copy()
        Ej[:, j] = np.maximum(Ej[:, j] - 1, 0)
        Pj = x[None, :] ** Ej
        g.append(float(a @ (E[:, j] * np.prod(Pj, axis=1))))
    return I, g[0], g[1], -g[2]


def float_eval_ref(nm, pt, vgs, vds, vsb):
    """(I, gm, gds, gsb) of card nm's polynomial at the parameter point pt (dict name -> value)."""
    F = _T["dev"][nm]
    s = [((pt["T"] - float(T_MID)) / float(T_HALF)) if c == "T" else pt[_T["ext"][c]] for c in F["coords"]]
    x = [vgs - _feval(F["g0"], s), vds - _feval(F["d0"], s), -vsb - _feval(F["b0"], s)]
    I, g = 0.0, [0.0, 0.0, 0.0]
    for e, q in F["terms"]:
        a = _feval(q, s)
        I += a * _fprod([x[i] for i in range(3) for _ in range(e[i])])
        for j in range(3):
            if e[j]:
                e2 = list(e); e2[j] -= 1
                g[j] += a * e[j] * _fprod([x[i] for i in range(3) for _ in range(e2[i])])
    return I, g[0], g[1], -g[2]


def current(k0, vt0, eta, lam, kappa, T0_, th, T, vgs, vds, vsb, mp=()):
    return float_eval(_CUR[0], _PT[0], vgs, vds, vsb)[0]


def partials(k0, vt0, eta, lam, kappa, T0_, th, T, vgs, vds, vsb, mp=()):
    I, gm, gds, gsb = float_eval(_CUR[0], _PT[0], vgs, vds, vsb)
    return I, gm, gds, gsb, "sat"
