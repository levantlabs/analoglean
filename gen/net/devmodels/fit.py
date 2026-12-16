"""The fitted device family in the Python reference (spec §18; Lean checker
`NetCheck.Dev.Fit`, trusted statement `Net.LocalFit`). Per MOS card a quadratic P in u = (vgs, vds, vbs) − centre (NMOS-normalised) with
bands eps = (I, gm, gds, gmb) from the fit TOML, keyed by card name: the file FIT_TOML names
at import (generation), or the one a module header names (`use_header`: `prove --check`, `cli
sample --lean`, `cli spicecheck --lean`).

Law forms: I = P(u) widened by epsI; gm = ∂P/∂ug ± eps_gm; gds = ∂P/∂ud ± eps_gds;
gsb = ∂I/∂vsb = −∂P/∂ub ± eps_gmb (vbs = −vsb). `widen` adds ceil(eps·D) to the remainder.
One tag `sat` (the name only; it means "inside the fit window"): six guards, the window bounds.
Specs: none of their own (the window guards are the device spec); int_spec returns constant
forms that always pass. Process slots, tech constants and temperature are not read."""
from fractions import Fraction
import math
import os
import tomllib

from ..fixed import D
from . import level1t

NAME = "fit"
# A fitted module states its theorem over every family meeting the fit table (`Net.DevFam`,
# `Net.FitsAllF`), not over one `Net.DevModel`: there is no model, record or contract name for
# the generic emitters, and `prove` writes fitted modules through its own branch (gain only;
# every other kind refused); `cli dead` and `cli states` refuse the model (no DEAD_RECORD, no
# STATES_V2). None makes any other use fail instead of writing a wrong name.
LEAN_MODEL = LEAN_RECORD = LEAN_CONTRACT = None
LEAN_TAG, LEAN_IMPORTS = '(.named "fit")', []


def _gate_source(net, rg):
    """The `fits : NetCheck.FitTable` definition of the theorem module, for the CIRCUIT request
    of the Lean checker executable (leanexe.circuit_source, spec §21)."""
    from .. import prove
    return prove.lean_fits(net)


# the circuit source carries `fits`; the request kinds (fit-gain, fit-nc2) are routing.py's
LEAN_GATE = {"source": _gate_source}
PARAMS = ()
DEAD_RULE = DEAD_RECORD = None
HAS_NGSPICE = False          # no ngspice law of the polynomials; fitspice.py runs the simulator
                             # model the fit file was made from instead (spicecheck dispatches)
DESCRIPTION = ("fitted device family: per MOS card a quadratic polynomial of the drain terminal "
               "current on a bias window with sampled error bands, from the fit file; the float "
               "cross-checks sample the polynomials, not the simulator model")
MEYER, float_meyer = level1t.MEYER, level1t.float_meyer
MON = ["c0", "c_g", "c_d", "c_b", "c_gg", "c_gd", "c_dd", "c_gb", "c_db", "c_bb"]


def _load():
    path = os.environ.get("FIT_TOML")
    if not path:
        return {}, None
    with open(path, "rb") as f:
        t = tomllib.load(f, parse_float=lambda s: Fraction(s))
    return t["device"], [Fraction(x) for x in t["half"]]


DEV, HALF = _load()
DEV = dict(DEV)
HALF = list(HALF) if HALF is not None else []
_CUR = [None]
_STASH = {}


def use(path):
    """Load the fit file `path` (what FIT_TOML names at import) in place of the current one."""
    os.environ["FIT_TOML"] = str(path)
    dev, half = _load()
    DEV.clear()
    DEV.update(dev)
    HALF[:] = half if half is not None else []


FIT_HEADER = r"^device family: fitted \(spec §18\); fit file (\S+) sha256 ([0-9a-f]{64});"


def use_header(lean_text, root) -> str:
    """A generated fitted module names its fit file in its header: load it (after checking its
    sha256); '' when done or when the module is not a fitted one, else the reason."""
    import hashlib, re
    m = re.search(FIT_HEADER, lean_text, re.M)
    if m is None:
        return ""
    from .. import header_path
    path = os.path.join(str(root), header_path.decode(m.group(1)))
    try:
        data = open(path, "rb").read()
    except OSError as e:
        return f"fit file {m.group(1)}: {e}"
    if hashlib.sha256(data).hexdigest() != m.group(2):
        return f"fit file {m.group(1)} changed (header {m.group(2)[:12]})"
    use(path)
    return ""


def bind_ranges(rg, root) -> str:
    """Load the fit file a fitted ranges file names (`[fit] file`, from the repository root
    `root`). FIT_TOML, when set, must name the same file. '' when done, else the reason."""
    if getattr(rg, "device_model", "") != "fit":
        return ""
    path = os.path.realpath(os.path.join(str(root), rg.fit_file))
    env = os.environ.get("FIT_TOML")
    if env and os.path.realpath(env) != path:
        return (f"FIT_TOML={env} is not the ranges file's [fit] file {rg.fit_file}")
    if not os.path.exists(path):
        return f"the ranges file's [fit] file {rg.fit_file} does not exist"
    use(path)
    return ""


def cover_problems(net, claim=None) -> str:
    """The cover preconditions of spec §18.2 that read the fit table (`fitsOk`, a window for
    every MOS card) and the claim's radii (`rads` of length n); '' when they hold. Names are
    distinct and each card has one window by the fit file's structure (TOML keys)."""
    for nm, F in DEV.items():
        h = F.get("half", HALF)
        vals = list(F["centre"]) + list(h) + [F[k] for k in MON] + list(F["eps"])
        if any((Fraction(x) * D).denominator != 1 for x in vals):
            return f"fit: {nm} has values that are not multiples of 1e-12"
        if any(Fraction(x) < 0 for x in F["eps"]):
            return f"fit: {nm} has a negative band"
    for e in net.mos:
        if e.name not in DEV:
            return f"fit: MOS {e.name} has no window"
    if claim is not None and any(nd not in claim.isolation for nd in net.nodes):
        return "fit: the claim has no radius for some node (rads shorter than the node count)"
    return ""


def set_device(name):
    _CUR[0] = name


def ranges_problem(t_lo, t_hi, t0, mp):
    return ""


def _q(ar, A, q):
    return ar.scale(A, q.numerator, q.denominator)


def _cq(ar, q):
    """constQ(q) (spec §18.3)."""
    return ar.const_q(q.numerator, q.denominator)


def _cD(x):
    """x·D as an integer (exact for the fit file's ≤ 12-decimal values)."""
    v = x * D
    return v.numerator // v.denominator if v.denominator == 1 else round(v)


def _u(ar, vgs, vds, vsb, F):
    cg, cd, cb = F["centre"]
    return (ar.add_const(vgs, -_cD(cg)), ar.add_const(vds, -_cD(cd)),
            ar.add_const(ar.neg(vsb), -_cD(cb)))


def _widen(ar, A, e):
    from .. import affine
    w = float(e) * D if isinstance(A.c, float) else _cD(e)          # spec §18.3: exact e·D
    if isinstance(A, affine.QF):
        return affine.QF(A.c, list(A.a), list(A.b), A.r + w)
    return affine.AF(A.c, list(A.a), A.r + w)


def int_overdrive(ar, vgs, vsb, vt0, eta, Tm, kap, vds=None, mp=()):
    return vgs                                   # not read for this model (guards use the stash)


def overdrive(vt0, eta, kappa, T0, T, vgs, vsb, vds=None, mp=()):
    return 1.0


def int_spec(ar, d, vds):
    one = ar.add_const(ar.scale(d, 0, 1), D)     # 1 V: the specs are the window guards
    return one, one


def float_spec(d, vds):
    return 1.0, 1.0


def int_block(ar, tag, want, dv):
    nm = dv["name"]
    F = DEV[nm]
    ug, ud, ub = _u(ar, dv["vgs"], dv["vds"], dv["vsb"], F)
    c = {k: F[k] for k in MON}
    if want == "F":
        terms = [_cq(ar, c["c0"]), _q(ar, ug, c["c_g"]),
                 _q(ar, ud, c["c_d"]), _q(ar, ub, c["c_b"]),
                 _q(ar, ar.mul(ug, ug), c["c_gg"]), _q(ar, ar.mul(ug, ud), c["c_gd"]),
                 _q(ar, ar.mul(ud, ud), c["c_dd"]), _q(ar, ar.mul(ug, ub), c["c_gb"]),
                 _q(ar, ar.mul(ud, ub), c["c_db"]), _q(ar, ar.mul(ub, ub), c["c_bb"])]
        I = terms[0]
        for t in terms[1:]:
            I = ar.add(I, t)
        return _widen(ar, I, F["eps"][0])

    def lin(c0, a, b, e):                        # c0 + a·x + b·y + e·z
        return ar.add(ar.add(ar.add(_cq(ar, c0), _q(ar, ug, a)),
                             _q(ar, ud, b)), _q(ar, ub, e))
    gm = lin(c["c_g"], 2 * c["c_gg"], c["c_gd"], c["c_gb"])
    gds = lin(c["c_d"], c["c_gd"], 2 * c["c_dd"], c["c_db"])
    gb = lin(c["c_b"], c["c_gb"], c["c_db"], 2 * c["c_bb"])
    eps = F["eps"]
    return _widen(ar, gm, eps[1]), _widen(ar, gds, eps[2]), _widen(ar, ar.neg(gb), eps[3])


def int_guards_rec(ar, tag, rec, nm):
    ug, ud, ub = _u(ar, rec["vgs"], rec["vds"], rec["vsb"], DEV[nm])
    out = []
    hh = [Fraction(x) for x in DEV[nm]["half"]] if "half" in DEV[nm] else HALF
    for name, u, h in (("ug", ug, hh[0]), ("ud", ud, hh[1]), ("ub", ub, hh[2])):
        out.append((f"{name} > -{float(h)}", ar.add_const(u, _cD(h))))
        out.append((f"{name} < {float(h)}", ar.add_const(ar.neg(u), _cD(h))))
    return tuple(out)


def int_guards(ar, tag, d, vds):
    raise RuntimeError("fit: guards need the device name (int_guards_rec)")


def _P(F, vgs, vds, vsb):
    cg, cd, cb = (float(x) for x in F["centre"])
    ug, ud, ub = vgs - cg, vds - cd, -vsb - cb
    c = {k: float(F[k]) for k in MON}
    I = (c["c0"] + c["c_g"] * ug + c["c_d"] * ud + c["c_b"] * ub + c["c_gg"] * ug * ug
         + c["c_gd"] * ug * ud + c["c_dd"] * ud * ud + c["c_gb"] * ug * ub + c["c_db"] * ud * ub
         + c["c_bb"] * ub * ub)
    gm = c["c_g"] + 2 * c["c_gg"] * ug + c["c_gd"] * ud + c["c_gb"] * ub
    gds = c["c_d"] + c["c_gd"] * ug + 2 * c["c_dd"] * ud + c["c_db"] * ub
    gb = c["c_b"] + c["c_gb"] * ug + c["c_db"] * ud + 2 * c["c_bb"] * ub
    return I, gm, gds, -gb


def current(k0, vt0, eta, lam, kappa, T0_, th, T, vgs, vds, vsb, mp=()):
    return _P(DEV[_CUR[0]], vgs, vds, vsb)[0]


def partials(k0, vt0, eta, lam, kappa, T0_, th, T, vgs, vds, vsb, mp=()):
    I, gm, gds, gsb = _P(DEV[_CUR[0]], vgs, vds, vsb)
    return I, gm, gds, gsb, "sat"
