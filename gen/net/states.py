"""All DC states (spec §14): DEPRECATED Python integer check (decides nothing; the Lean checker
executable is the gate, pyref.py). Its leaf-choosing helpers (`region_check`, `inside_ok`,
`excl_ok`) are used by the producer and decide no result.

Every value is a Python int at scale D = 10^12 (fixed.py) unless stated; the arithmetic follows
docs/net-checker-spec.md §14.5–§14.9 in its normative order. The DC records of each parameter
leaf are checked with the §6 leaf check (check.check_leaf) under the minimal spec S_min (§14.2).

Certificate JSON (`format = "states-1"`):
  ptree := {"split": {"param": name, "at": int}, "lo": ptree, "hi": ptree}
         | {"leaf": {"states": [rec, ...], "xtree": xtree}}
  rec   := {"c0", "S", "C", "w", "regions", "wide"}          (decimal strings, as cert.py)
  xtree := {"split": {"node": name, "at": int}, "lo": xtree, "hi": xtree}
         | {"excl": node} | {"inside": k}
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import json
from dataclasses import dataclass, field
from fractions import Fraction

from . import check
from .fixed import D, ceil_div, floor_div
from .netlist import GROUND

FORMAT = "states-1"
MAGIC = "NS1"
MAX_DEPTH = 200
D2, D4 = D * D, D ** 4


class StatesError(Exception):
    pass


@dataclass
class StatesResult:
    ok: bool
    reason: str = ""
    failed: str = ""                     # structure | split | dc | region-* | xsplit | excl | inside
    path: str = ""
    leaves: int = 0                      # parameter leaves
    xnodes: int = 0                      # node-tree nodes over all leaves
    detail: dict = field(default_factory=dict)


# ------------------------------------------------------------------ structure (§14.2–§14.3)

def statement_values(net, rg):
    """(Bq, Wq): the [states] box and windows as rational pairs in node order (the Lean
    statement values). Raises StatesError if a table does not name exactly the free nodes."""
    st = rg.states
    if st is None:
        raise StatesError("the ranges file has no [states] table")
    nodes = list(net.nodes)

    def per_node(t, what):
        if isinstance(t, tuple):
            return [t] * len(nodes)
        if set(t) != set(nodes):
            raise StatesError(f"{what} must name exactly the free nodes {nodes}, got {sorted(t)}")
        return [t[nd] for nd in nodes]

    return (per_node(st.box, "states.box"),
            [per_node(w, f"states.windows[{k}]") for k, w in enumerate(st.windows)])


def _q(x):
    return x if isinstance(x, Fraction) else Fraction(*x)


def _fix_exact(q, what):
    v = Fraction(q) * D
    if v.denominator != 1:
        raise StatesError(f"{what}: {q} is not exact at D = 10^12 (spec §14.3 item 7)")
    return v.numerator


def statement(net, rg, box=None, windows=None):
    """§14.3 items 1-10 in order (Lean `structOk`), performed here, not by the loaders.
    `box`, `windows`: rational pairs in node order (default: `statement_values`). Returns
    (B, W) in fixed ints; raises StatesError (failure `structure`) on a violated item."""
    if box is None or windows is None:
        Bq, Wq = statement_values(net, rg)
        box = Bq if box is None else box
        windows = Wq if windows is None else windows
    n = len(net.nodes)
    # 1. rangesOk (the external-parameter count holds by construction of rg.param_names)
    for name in rg.param_names:
        lo, hi = rg.param_range(name)
        if _q(lo) > _q(hi):
            raise StatesError(f"range of {name} is empty (§14.3 item 1)")
    # 2. mosOk
    for e in net.mos:
        if not (e.l[1] > 0 and e.l[0] > 0 and e.wl[1] > 0 and e.wl[0] > 0):
            raise StatesError(f"{e.name}: needs l > 0 and W/L > 0 (§14.3 item 2)")
        if e.terminals[3] in net.nodes:
            raise StatesError(f"{e.name}: bulk {e.terminals[3]} is a free node (§14.3 item 2)")
    # 3. t0Ok
    t0 = check.from_ratio_dn(*rg.t0)
    if not (rg.t0[1] > 0 and t0 > 0 and t0 * rg.t0[1] == rg.t0[0] * D):
        raise StatesError("T0 must be > 0 and exact at D (§14.3 item 3)")
    # 4. rails: every V source from a non-ground node to ground, one per node
    seen = set()
    for e in net.elements:
        if e.kind == "V":
            a, b = e.terminals
            if b != GROUND or a == GROUND or a in net.nodes or a in seen:
                raise StatesError(f"{e.name}: not a rail (a distinct non-ground node to ground; "
                                  "§14.3 item 4)")
            seen.add(a)
    # 5. resistors
    for e in net.elements:
        if e.kind == "R" and not (e.value[0] > 0 and e.value[1] > 0):
            raise StatesError(f"{e.name}: conductance must be > 0 (§14.3 item 5)")
    # 6. procOk, lamOk
    for pol in ("n", "p"):
        pr = rg.process[pol]
        if _q(pr["mucox"][0]) < 0:
            raise StatesError(f"process.{pol}.mucox: lower end must be >= 0 (§14.3 item 6)")
        if _q(pr["eta"][0]) < 0:
            raise StatesError(f"process.{pol}.eta: lower end must be >= 0 (§14.3 item 6)")
        lam = pr["lambda0"]
        lam_lo = _q(lam) if lam is not None else _q(rg.param_range(rg.lambda_name(pol))[0])
        if lam_lo < 0:
            raise StatesError(f"process.{pol}.lambda0: must be >= 0 (§14.3 item 6)")
    # 7. lengths and exactness
    if len(box) != n:
        raise StatesError(f"states.box has {len(box)} entries, expected {n} (§14.3 item 7)")
    for k, w in enumerate(windows):
        if len(w) != n:
            raise StatesError(f"states.windows[{k}] has {len(w)} entries, expected {n} "
                              "(§14.3 item 7)")
    B = [(_fix_exact(lo, "states.box"), _fix_exact(hi, "states.box")) for lo, hi in box]
    W = [[(_fix_exact(lo, f"states.windows[{k}]"), _fix_exact(hi, f"states.windows[{k}]"))
          for lo, hi in w] for k, w in enumerate(windows)]
    nodes = list(net.nodes)
    # 8. box non-empty
    for i, (lo, hi) in enumerate(B):
        if lo > hi:
            raise StatesError(f"states.box: empty at node {nodes[i]} (§14.3 item 8)")
    # 9. windows inside
    for k, w in enumerate(W):
        for i, (lo, hi) in enumerate(w):
            if not (B[i][0] <= lo <= hi <= B[i][1]):
                raise StatesError(f"states.windows[{k}] is not inside the box at node {nodes[i]} "
                                  "(§14.3 item 9)")
    # 10. pairwise apart
    for a in range(len(W)):
        for b in range(a + 1, len(W)):
            if not any(W[a][i][1] < W[b][i][0] or W[b][i][1] < W[a][i][0] for i in range(n)):
                raise StatesError(f"states.windows[{a}] and [{b}] are not apart (§14.3 item 10)")
    return B, W


# ------------------------------------------------------------------ per-leaf numbers (§14.5)

class LeafNums:
    """The §14.5 numbers of one parameter box."""

    def __init__(self, net, rg, box):
        self.net, self.rg, self.box = net, rg, box
        names = rg.param_names
        self.idx = {nd: i for i, nd in enumerate(net.nodes)}
        jT = names.index("T")
        tlo, thi = box[jT]
        t0 = check.from_ratio_dn(*rg.t0)
        if t0 * rg.t0[1] != rg.t0[0] * D:
            raise StatesError("T0 must be exact at D")
        self.thL, self.thH = check.theta_bounds(tlo, thi, t0)
        self.thm = (self.thL + self.thH) // 2
        K = {}
        for pol in ("n", "p"):
            kn, kd = rg.process[pol]["kappa"]
            a, b = kn * (tlo - t0), kn * (thi - t0)
            K[pol] = (floor_div(min(a, b), kd), ceil_div(max(a, b), kd))
        self.dev = []
        for e in net.mos:
            pol = e.pol
            mu = box[names.index(f"{pol}.mucox")]
            vt = box[names.index(f"{pol}.vt0")]
            eta = box[names.index(f"{pol}.eta")]
            wn, wd = e.wl
            ln, ld = e.l
            kL = floor_div(mu[0] * wn * self.thL, wd * D)
            kH = ceil_div(mu[1] * wn * self.thH, wd * D)
            lam0 = rg.process[pol]["lambda0"]
            if lam0 is not None:
                an, ad = lam0
                lL, lH = floor_div(an * ld * D, ad * ln), ceil_div(an * ld * D, ad * ln)
            else:
                LL, LH = box[names.index(rg.lambda_name(pol))]
                lL, lH = floor_div(LL * ld, ln), ceil_div(LH * ld, ln)
            dv = dict(e=e, sg=1 if pol == "n" else -1, k=(kL, kH), lam=(lL, lH),
                      vt=vt, eta=eta, K=K[pol])
            sf = _states_fns(rg)
            if sf is not None:                   # the model's states v2 numbers (its STATES_V2)
                mp = []
                for j in range(len(sf.KEYS)):
                    q = rg.model_param(pol, j)
                    if q[0] == "q":
                        n_, d_ = q[1]
                        mp.append((floor_div(n_ * D, d_), ceil_div(n_ * D, d_)))
                    else:
                        mp.append(tuple(box[names.index(q[1])]))
                dv.update(zip(sf.KEYS, mp), fns=sf)
                if hasattr(sf, "leaf"):          # the model's own leaf numbers (level1lin: f, k)
                    sf.leaf(dv, box, rg, e, t0)
            self.dev.append(dv)
        self.rail = {}
        for e in net.elements:
            if e.kind == "V":
                if e.name in names:
                    self.rail[e.terminals[0]] = box[names.index(e.name)]
                else:
                    vn, vd = e.value
                    self.rail[e.terminals[0]] = (floor_div(vn * D, vd), ceil_div(vn * D, vd))

    def tv(self, nd, YL, YH):
        """Terminal value interval of node `nd` on the node box [YL, YH]."""
        if nd == GROUND:
            return (0, 0)
        if nd in self.idx:
            i = self.idx[nd]
            return (YL[i], YH[i])
        return self.rail[nd]

    def norm(self, dv, YL, YH):
        """NMOS-normalised (d, g, s, b) intervals of a device."""
        ivs = [self.tv(t, YL, YH) for t in dv["e"].terminals]
        if dv["sg"] < 0:
            ivs = [(-hi, -lo) for lo, hi in ivs]
        return ivs

    def centre_hull(self, rec):
        """(cmin, cmax) per node of LeafCert.centre over the box (§14.5)."""
        m = len(self.box)
        p0 = [(lo + hi) // 2 for lo, hi in self.box]
        tL, tH = self.thL - self.thm, self.thH - self.thm
        cmin, cmax = [], []
        for i in range(len(self.net.nodes)):
            lo = hi = rec["c0"][i] * D
            for j, (pl, ph) in enumerate(self.box):
                s = rec["S"][i][j]
                a, b = s * (pl - p0[j]), s * (ph - p0[j])
                lo += min(a, b)
                hi += max(a, b)
            s = rec["S"][i][m]
            a, b = s * tL, s * tH
            lo += min(a, b)
            hi += max(a, b)
            cmin.append(floor_div(lo, D))
            cmax.append(ceil_div(hi, D))
        return cmin, cmax


# ------------------------------------------------------------------ corner current (§14.6)

def eta_u(dv, v, b):
    eL, eH = dv["eta"]
    uL, uH = v - b[1], v - b[0]
    pr = (eL * uL, eL * uH, eH * uL, eH * uH)
    return floor_div(min(pr), D), ceil_div(max(pr), D)


def ov_up(dv, g, v, b):
    return g[1] - v - dv["vt"][0] + dv["K"][1] - eta_u(dv, v, b)[0]


def ov_dn(dv, g, v, b):
    return g[0] - v - dv["vt"][1] + dv["K"][0] - eta_u(dv, v, b)[1]


def _core_num(k, d, x, lam):
    if d <= 0:
        return 0
    if x < d:
        return k * (2 * d * x - x * x) * (D2 + lam * x)
    return k * d * d * (D2 + lam * x)


def core_up(k, d, x, lam):
    return ceil_div(_core_num(k, d, x, lam), 2 * D4)


def core_dn(k, d, x, lam):
    return floor_div(_core_num(k, d, x, lam), 2 * D4)


def _states_fns(rg):
    """The device model's states v2 functions (its module's `STATES_V2`), or None for Level1T."""
    from . import devmodels
    dm = devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT))
    return None if dm.NAME == devmodels.DEFAULT else getattr(dm, "STATES_V2", None)


def dev_ok(dv):
    """§14.3 item 6 per MOS (Level1T: kL, lL, eL ≥ 0; another model: its `ok`)."""
    if "fns" in dv:
        return dv["fns"].ok(dv)
    return dv["k"][0] >= 0 and dv["lam"][0] >= 0 and dv["eta"][0] >= 0


def corner_nmos(dv, d, g, s, b):
    """(lo, hi) of the NMOS-normalised channel current on the box (Mono.cornerLo/cornerHi;
    another model: its `corner`)."""
    if "fns" in dv:
        return dv["fns"].corner(dv, d, g, s, b)
    kL, kH = dv["k"]
    lL, lH = dv["lam"]
    dL, dH = d
    sL, sH = s
    if sL <= dH:
        hi = core_up(kH, ov_up(dv, g, sL, b), dH - sL, lH)
    else:
        hi = -core_dn(kL, ov_dn(dv, g, dH, b), sL - dH, lL)
    if sH <= dL:
        lo = core_dn(kL, ov_dn(dv, g, sH, b), dL - sH, lL)
    else:
        lo = -core_up(kH, ov_up(dv, g, dL, b), sH - dL, lH)
    return lo, hi


def drain_current(ln, dv, YL, YH):
    d, g, s, b = ln.norm(dv, YL, YH)
    lo, hi = corner_nmos(dv, d, g, s, b)
    return (lo, hi) if dv["sg"] > 0 else (-hi, -lo)


def row_interval(ln, i, YL, YH):
    """§14.7: interval of KCL row i on the node box."""
    net = ln.net
    nd = net.nodes[i]
    lo = hi = 0
    mos_it = iter(ln.dev)
    for e in net.elements:
        if e.kind == "M":
            dv = next(mos_it)
            d_, s_ = e.terminals[0], e.terminals[2]
            if (d_ == nd) == (s_ == nd):
                continue
            a, b = drain_current(ln, dv, YL, YH)
            if d_ == nd:
                lo, hi = lo + a, hi + b
            else:
                lo, hi = lo - b, hi - a
        elif e.kind == "R":
            ta, tb = e.terminals
            if (ta == nd) == (tb == nd):
                continue
            gn, gd = e.value
            va, vb = ln.tv(ta, YL, YH), ln.tv(tb, YL, YH)
            c = (floor_div(gn * (va[0] - vb[1]), gd), ceil_div(gn * (va[1] - vb[0]), gd))
            if ta == nd:
                lo, hi = lo + c[0], hi + c[1]
            else:
                lo, hi = lo - c[1], hi - c[0]
        elif e.kind == "I":
            ta, tb = e.terminals
            if (ta == nd) == (tb == nd):
                continue
            if e.name in ln.rg.param_names:
                c = ln.box[ln.rg.param_names.index(e.name)]
            else:
                vn, vd = e.value
                c = (floor_div(vn * D, vd), ceil_div(vn * D, vd))
            if ta == nd:
                lo, hi = lo + c[0], hi + c[1]
            else:
                lo, hi = lo - c[1], hi - c[0]
    return lo, hi


def excl_ok(ln, i, YL, YH):
    lo, hi = row_interval(ln, i, YL, YH)
    return lo > 0 or hi < 0


# ------------------------------------------------------------------ region (§14.8)

def slope_L(ln, dv, HL, HH):
    d, g, s, b = ln.norm(dv, HL, HH)
    Dv = max(0, ov_up(dv, g, s[0], b), ov_up(dv, g, d[0], b))
    X = max(0, d[1] - s[0], s[1] - d[0])
    kH, lH, eH = dv["k"][1], dv["lam"][1], dv["eta"][1]
    return ceil_div(kH * Dv * ((D2 + 2 * lH * Dv) * D + (D + eH) * (D2 + lH * X)), D4)


SLOPES = ("mvt", "lsl", "dhull")
# mvt: the contract (spec §14.8; the per-terminal formulas, the intervals its mean-value
#      lemma justifies). The only rule of the certificate format and the default everywhere.
# lsl (global L, Slope.Lsl; does not contract on the latch, §14.13) and dhull (the round 3
# prototype's derivative hull) are kept for comparison in tests only.


def _imul(a, b):
    """Interval product of D-scaled intervals, rounded outward."""
    pr = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return floor_div(min(pr), D), ceil_div(max(pr), D)


def _iadd(a, b):
    return a[0] + b[0], a[1] + b[1]


def _isub(a, b):
    return a[0] - b[1], a[1] - b[0]


def _ineg(a):
    return -a[1], -a[0]


def _hull(a, b):
    return b if a is None else (min(a[0], b[0]), max(a[1], b[1]))


def dhull(dv, d, g, s, b):
    """Comparison only (not the contract): the round 3 prototype's per-terminal derivative hull
    of the NMOS-normalised channel current on the box: the hull over both orientations and every
    region the box allows of (gds, gm, −(1 + η)·gm − gds), outward rounded. Bulk fixed."""
    k = dv["k"]
    lam = dv["lam"]
    vt0e = (dv["vt"][0] - dv["K"][1], dv["vt"][1] - dv["K"][0])
    eta = dv["eta"]
    one = (D, D)
    out = [None, None, None]
    for orient in (1, -1):
        Dn, Sn = (d, s) if orient == 1 else (s, d)
        vds = _isub(Dn, Sn)
        if vds[1] < 0:
            continue
        vds = (max(vds[0], 0), vds[1])
        vt = _iadd(vt0e, _imul(eta, _isub(Sn, b)))
        dd = _isub(_isub(g, Sn), vt)
        vmd = _isub(vds, dd)
        cand = []
        if dd[0] <= 0:
            cand.append(((0, 0), (0, 0)))
        if dd[1] > 0:
            dp = (max(dd[0], 0), dd[1])
            s1 = _iadd(one, _imul(lam, vds))
            if vmd[1] >= 0:                                   # saturation possible
                gm = _imul(_imul(k, dp), s1)
                gds = _imul(_imul(k, _imul(dp, dp)), (lam[0] // 2, ceil_div(lam[1], 2)))
                cand.append((gm, gds))
            if vmd[0] < 0:                                    # triode possible
                vx = (vds[0], min(vds[1], dp[1]))
                gm = _imul(_imul(k, vx), s1)
                q = _isub(_imul(dp, vx), _imul(_imul(vx, vx), (D // 2, D // 2)))
                gds = _imul(k, _iadd(_imul(_isub(dp, vx), s1), _imul(lam, q)))
                cand.append((gm, gds))
        for gm, gds in cand:
            js = _isub(_ineg(_imul(eta, gm)), _iadd(gm, gds))
            pd, pg, ps = (gds, gm, js) if orient == 1 else (_ineg(js), _ineg(gm), _ineg(gds))
            out = [_hull(out[0], pd), _hull(out[1], pg), _hull(out[2], ps)]
    return [o if o is not None else (0, 0) for o in out]


def _pos(u):
    return max(u, 0)


def _gm_gd(k, lam, xL, xH, aL, aH, cL, cH):
    """[GmL, GmH], [GdL, GdH] of the formulas (scale D, outward)."""
    kL, kH = k
    lL, lH = lam
    mL, mH = _pos(min(aL, xL)), _pos(min(aH, xH))
    qL, qH = _pos(cL), _pos(cH)
    gm = (floor_div(kL * (D2 + lL * xL) * mL, D ** 3), ceil_div(kH * (D2 + lH * xH) * mH, D ** 3))
    gd = (floor_div(kL * (2 * (D2 + lL * xL) * qL + lL * mL * (mL + 2 * qL)), 2 * D ** 3),
          ceil_div(kH * (2 * (D2 + lH * xH) * qH + lH * mH * (mH + 2 * qH)), 2 * D ** 3))
    return gm, gd


def mvt_fwd(dv, d, g, s, b):
    """§14.8.3 forward orientation (source s): (drain, gate, source) slope intervals."""
    dL, dH = d
    gL, gH = g
    sL, sH = s
    tL, tH = dv["vt"]
    KL, KH = dv["K"]
    eL, eH = dv["eta"]
    aH, aL = ov_up(dv, g, sL, b), ov_dn(dv, g, sH, b)
    cH = gH - dL - tL + KH - eta_u(dv, sL, b)[0]
    cL = gL - dH - tH + KL - eta_u(dv, sH, b)[1]
    gm, gd = _gm_gd(dv["k"], dv["lam"], max(0, dL - sH), dH - sL, aL, aH, cL, cH)
    return [gd, gm, (-gd[1] - ceil_div((D + eH) * gm[1], D),
                     -gd[0] - floor_div((D + eL) * gm[0], D))]


def mvt_rev(dv, d, g, s, b):
    """§14.8.3 reverse orientation (source d)."""
    dL, dH = d
    gL, gH = g
    sL, sH = s
    tL, tH = dv["vt"]
    KL, KH = dv["K"]
    eL, eH = dv["eta"]
    aH, aL = ov_up(dv, g, dL, b), ov_dn(dv, g, dH, b)
    cH = gH - sL - tL + KH - eta_u(dv, dL, b)[0]
    cL = gL - sH - tH + KL - eta_u(dv, dH, b)[1]
    gm, gd = _gm_gd(dv["k"], dv["lam"], max(0, sL - dH), sH - dL, aL, aH, cL, cH)
    return [(gd[0] + floor_div((D + eL) * gm[0], D), gd[1] + ceil_div((D + eH) * gm[1], D)),
            (-gm[1], -gm[0]), (-gd[1], -gd[0])]


def mvt_slopes(dv, d, g, s, b):
    """Spec §14.8: per-terminal slope intervals (drain, gate, source) of the NMOS-normalised
    channel current on the box, the formulas of 2026-12-10, from
    core(k, a, x, λ) = k/2·(1 + λx)·(pos(a)² − pos(a − x)²); hull over the possible
    orientations (forward iff sL ≤ dH, reverse iff dL ≤ sH); outward rounded. None if neither
    orientation is possible (only on a malformed box; the region then fails, `region-orient`).
    Another model: its `mvt_slopes` (level1bd: spec §14.14.9)."""
    if "fns" in dv:
        return dv["fns"].mvt_slopes(dv, d, g, s, b)
    out = None
    if s[0] <= d[1]:
        out = mvt_fwd(dv, d, g, s, b)
    if d[0] <= s[1]:
        rv = mvt_rev(dv, d, g, s, b)
        out = rv if out is None else [_hull(a, b_) for a, b_ in zip(out, rv)]
    return out


def slope_bounds(ln, HL, HH, slope="mvt"):
    """(Slo, Shi) of §14.8.4 on the box [HL, HH], or None if some MOS has no possible
    orientation there."""
    net = ln.net
    n = len(net.nodes)
    idx = ln.idx
    if slope != "mvt" and any("fns" in dv for dv in ln.dev):
        raise StatesError(f"slope rule {slope!r} is Level1T's (comparison only); a device model's "
                          "states functions have the `mvt` rule only")
    Slo = [[0] * n for _ in range(n)]
    Shi = [[0] * n for _ in range(n)]
    on = lambda x, j: 1 if idx.get(x) == j else 0
    mos_it = iter(ln.dev)
    for e in net.elements:
        if e.kind == "M":
            dv = next(mos_it)
            d_, g_, s_, _ = e.terminals
            if slope == "lsl":
                Lm = slope_L(ln, dv, HL, HH)
                for i in range(n):
                    sig = on(d_, i) - on(s_, i)
                    if sig == 0:
                        continue
                    for j in range(n):
                        al = -Lm * (on(g_, j) + on(s_, j))
                        be = Lm * (on(d_, j) + on(g_, j))
                        Slo[i][j] += min(sig * al, sig * be)
                        Shi[i][j] += max(sig * al, sig * be)
            else:
                parts = (dhull if slope == "dhull" else mvt_slopes)(dv, *ln.norm(dv, HL, HH))
                if parts is None:
                    return None                       # no orientation possible (§14.8.3)
                for i in range(n):
                    sig = on(d_, i) - on(s_, i)
                    if sig == 0:
                        continue
                    for t, (lo, hi) in zip((d_, g_, s_), parts):
                        if t in idx:
                            j = idx[t]
                            a, b = (lo, hi) if sig > 0 else (-hi, -lo)
                            Slo[i][j] += a
                            Shi[i][j] += b
        elif e.kind == "R":
            a, b = e.terminals
            gn, gd = e.value
            for i in range(n):
                for j in range(n):
                    c = on(a, i) * (on(a, j) - on(b, j)) + on(b, i) * (on(b, j) - on(a, j))
                    if c:
                        Slo[i][j] += floor_div(c * gn * D, gd)
                        Shi[i][j] += ceil_div(c * gn * D, gd)
    return Slo, Shi


def region_check(ln, rec, win, cmin, cmax, slope="mvt"):
    """§14.8 for one state; returns '' or the failure name."""
    n = len(ln.net.nodes)
    w = rec["wide"]
    if any(w[i] <= 0 or rec["w"][i] > w[i] for i in range(n)):
        return "region-exist"
    if any(win[i][0] > cmin[i] - w[i] or cmax[i] + w[i] > win[i][1] for i in range(n)):
        return "region-window"
    HL = [cmin[i] - w[i] for i in range(n)]
    HH = [cmax[i] + w[i] for i in range(n)]
    sb = slope_bounds(ln, HL, HH, slope)
    if sb is None:
        return "region-orient"
    Slo, Shi = sb
    C = rec["C"]
    for i in range(n):
        tot = 0
        for k in range(n):
            mid = sum(C[i][j] * (Slo[j][k] + Shi[j][k]) for j in range(n))
            rad = sum(abs(C[i][j]) * (Shi[j][k] - Slo[j][k]) for j in range(n))
            M = abs((2 * D2 if i == k else 0) - mid) + rad
            tot += M * w[k]
        if not tot < 2 * D2 * w[i]:
            return "region-contract"
    return ""


def inside_ok(rec, cmin, cmax, YL, YH):
    w = rec["wide"]
    return all(cmax[i] - w[i] <= YL[i] and YH[i] <= cmin[i] + w[i] for i in range(len(w)))


# ------------------------------------------------------------------ the check (§14.10)

def min_spec(net, rg, B):
    """(rg0, claim): the §14.2 minimal spec S_min (Lean `States.minSpec N B`): margin 0, d_min 0,
    every MOS triode by design, claim windows = the box B (fixed ints, as rationals), isolation
    radius 0. The ranges file's [spec] is ignored."""
    import dataclasses
    rg0 = dataclasses.replace(rg, margin=(0, 1), d_min=(0, 1),
                              triode_by_design=[e.name for e in net.mos])
    q = lambda v: (Fraction(v, D).numerator, Fraction(v, D).denominator)
    claim = check.Claim(windows={nd: (q(B[i][0]), q(B[i][1])) for i, nd in enumerate(net.nodes)},
                        isolation={nd: (0, 1) for nd in net.nodes})
    return rg0, claim


def _leaf_obj(rec, box):
    return check.Leaf(box=list(box), c0=rec["c0"], S=rec["S"], C=rec["C"], w=rec["w"],
                      regions=rec["regions"])


@_pyref_entry
def check_xtree(ln, recs, hulls, xt, YL, YH, path, depth, res):
    res.xnodes += 1
    if depth > MAX_DEPTH:
        return "xsplit", f"{path}: node tree deeper than {MAX_DEPTH}"
    if "split" in xt:
        nd, at = xt["split"]["node"], xt["split"]["at"]
        if nd not in ln.idx:
            return "xsplit", f"{path}: unknown node {nd}"
        j = ln.idx[nd]
        if not (YL[j] <= at <= YH[j]):
            return "xsplit", f"{path}: cut {at} of {nd} outside [{YL[j]}, {YH[j]}]"
        h1 = list(YH); h1[j] = at
        l2 = list(YL); l2[j] = at
        f = check_xtree(ln, recs, hulls, xt["lo"], YL, h1, path + "0", depth + 1, res)
        if f:
            return f
        return check_xtree(ln, recs, hulls, xt["hi"], l2, YH, path + "1", depth + 1, res)
    if "excl" in xt:
        nd = xt["excl"]
        if nd not in ln.idx or not excl_ok(ln, ln.idx[nd], YL, YH):
            return "excl", f"{path}: row {nd} does not exclude 0"
        return None
    if "inside" in xt:
        k = xt["inside"]
        if not (type(k) is int and 0 <= k < len(recs)):
            return "inside", f"{path}: no state {k}"
        if not inside_ok(recs[k], *hulls[k], YL, YH):
            return "inside", f"{path}: box not inside the certain core of state {k}"
        return None
    return "xsplit", f"{path}: malformed node-tree node"


@_pyref_entry
def check_param_leaf(net, rg, box, leaf, B, W, path, res, slope="mvt"):
    """§14.10 for one parameter leaf; returns (failed, reason) or None."""
    # §14.3 items 11-13 in the Lean order (leafPre, record count, devsOk)
    tlo, thi = box[rg.param_names.index("T")]
    if not tlo > 0:
        return "structure", f"{path}: the leaf's lowest temperature must be > 0 (§14.3 item 11)"
    try:
        ln = LeafNums(net, rg, box)
    except (StatesError, ValueError) as ex:
        return "structure", f"{path}: theta certificate: {ex} (§14.3 item 11)"
    if not check.theta_cert_ok(ln.thL, ln.thH, tlo, thi, check.from_ratio_dn(*rg.t0)):
        return "structure", f"{path}: theta certificate fails (§14.3 item 11)"
    recs = leaf.get("states")
    if type(recs) is not list or len(recs) != len(W):
        return "structure", f"{path}: expected {len(W)} state records (§14.3 item 12)"
    if any(dv["k"][0] < 0 or dv["lam"][0] < 0 or dv["eta"][0] < 0 for dv in ln.dev):
        return "structure", f"{path}: kL, lL and eL must be >= 0 (§14.3 item 13)"
    rg0, claim = min_spec(net, rg, B)
    hulls = []
    for k, rec in enumerate(recs):
        r = check.check_leaf(net, rg0, _leaf_obj(rec, box), claim=claim)
        if not r.ok:
            return "dc", f"{path}: state {k}: {r.failed}: {r.reason}"
        if len(rec["wide"]) != len(net.nodes):
            return "structure", f"{path}: state {k}: wide has the wrong length"
        cmin, cmax = ln.centre_hull(rec)
        f = region_check(ln, rec, W[k], cmin, cmax, slope)
        if f:
            return f, f"{path}: state {k}"
        hulls.append((cmin, cmax))
    BL = [lo for lo, hi in B]
    BH = [hi for lo, hi in B]
    return check_xtree(ln, recs, hulls, leaf["xtree"], BL, BH, path + "/x", 0, res)


@_pyref_entry
def check_states(net, rg, tree, slope="mvt") -> StatesResult:
    """The §14 check of a parsed tree (`from_json`). `slope` is "mvt" (the spec); the other
    rules exist for comparisons in tests only."""
    try:
        return _check_states(net, rg, tree, slope)
    except Exception as ex:                  # fail closed: no error escapes (spec §14.3)
        return StatesResult(ok=False, failed="structure",
                            reason=f"input the check cannot evaluate: {type(ex).__name__}: {ex}")


def _check_states(net, rg, tree, slope):
    res = StatesResult(ok=False)
    from . import devmodels
    if getattr(rg, "device_model", devmodels.DEFAULT) != devmodels.DEFAULT:
        res.failed, res.reason = "structure", "states v1 is Level1T-only (use v2, spec §14.14)"
        return res
    from .check import plain_vals
    if plain_vals(net, rg):                  # spec §16.6
        res.failed, res.reason = "structure", plain_vals(net, rg)
        return res
    if slope not in SLOPES:
        res.failed, res.reason = "structure", f"unknown slope rule {slope!r}"
        return res
    try:
        B, W = statement(net, rg)
    except StatesError as ex:
        res.failed, res.reason = "structure", str(ex)
        return res
    root = check.root_box(net, rg)
    stack = [(tree, root, "", 0)]
    while stack:
        t, box, path, depth = stack.pop()
        if depth > MAX_DEPTH:
            res.failed, res.reason, res.path = "split", f"{path}: deeper than {MAX_DEPTH}", path
            return res
        if "split" in t:
            sp = t["split"]
            if sp.get("param") not in rg.param_names:
                res.failed, res.reason, res.path = "split", f"{path}: unknown parameter", path
                return res
            j = rg.param_names.index(sp["param"])
            at, (lo, hi) = sp["at"], box[j]
            if not lo < at < hi:
                res.failed, res.reason, res.path = "split", f"{path}: cut not inside", path
                return res
            b1 = list(box); b1[j] = (lo, at)
            b2 = list(box); b2[j] = (at, hi)
            stack += [(t["hi"], b2, path + "1", depth + 1), (t["lo"], b1, path + "0", depth + 1)]
            continue
        f = check_param_leaf(net, rg, box, t["leaf"], B, W, path, res, slope)
        res.leaves += 1
        if f:
            res.failed, res.reason, res.path = f[0], f[1], path
            return res
    res.ok = True
    return res


# ------------------------------------------------------------------ JSON

def _dec(x, what):
    if type(x) is not str:
        raise StatesError(f"{what}: expected a decimal string")
    body = x[1:] if x.startswith("-") else x
    if not body.isdigit() or len(body) > 40 or (body[0] == "0" and len(body) > 1):
        raise StatesError(f"{what}: bad decimal {x!r}")
    return int(x)


def _xt_from(js, path):
    if type(js) is not dict:
        raise StatesError(f"{path}: node-tree node must be an object")
    if set(js) == {"split", "lo", "hi"}:
        sp = js["split"]
        if type(sp) is not dict or set(sp) != {"node", "at"} or type(sp["node"]) is not str:
            raise StatesError(f"{path}: split must have exactly node and at")
        return {"split": {"node": sp["node"], "at": _dec(sp["at"], path)},
                "lo": _xt_from(js["lo"], path + "0"), "hi": _xt_from(js["hi"], path + "1")}
    if set(js) == {"excl"} and type(js["excl"]) is str:
        return {"excl": js["excl"]}
    if set(js) == {"inside"} and type(js["inside"]) is int and not isinstance(js["inside"], bool):
        return {"inside": js["inside"]}
    raise StatesError(f"{path}: unknown node-tree node {sorted(js)}")


REC_KEYS = {"c0", "S", "C", "w", "regions", "wide"}


def _rec_from(js, path):
    if type(js) is not dict or set(js) != REC_KEYS:
        raise StatesError(f"{path}: a state record has exactly {sorted(REC_KEYS)}")
    def vec(v, w):
        if type(v) is not list:
            raise StatesError(f"{path}.{w}: expected a list")
        return [_dec(x, f"{path}.{w}") for x in v]

    def mat(v, w):
        if type(v) is not list:
            raise StatesError(f"{path}.{w}: expected a list of rows")
        return [vec(r, w) for r in v]

    reg = js["regions"]
    if type(reg) is not dict:
        raise StatesError(f"{path}.regions: expected an object")
    return {"c0": vec(js["c0"], "c0"), "S": mat(js["S"], "S"), "C": mat(js["C"], "C"),
            "w": vec(js["w"], "w"), "regions": dict(reg), "wide": vec(js["wide"], "wide")}


def _pt_from(js, path="t"):
    if type(js) is not dict:
        raise StatesError(f"{path}: tree node must be an object")
    if set(js) == {"split", "lo", "hi"}:
        sp = js["split"]
        if type(sp) is not dict or set(sp) != {"param", "at"}:
            raise StatesError(f"{path}: split must have exactly param and at")
        return {"split": {"param": sp["param"], "at": _dec(sp["at"], path)},
                "lo": _pt_from(js["lo"], path + "0"), "hi": _pt_from(js["hi"], path + "1")}
    if set(js) == {"leaf"} and type(js["leaf"]) is dict and set(js["leaf"]) == {"states", "xtree"}:
        lf = js["leaf"]
        if type(lf["states"]) is not list:
            raise StatesError(f"{path}: states must be a list")
        return {"leaf": {"states": [_rec_from(r, f"{path}.states[{k}]")
                                    for k, r in enumerate(lf["states"])],
                         "xtree": _xt_from(lf["xtree"], path + "/x")}}
    raise StatesError(f"{path}: unknown tree node {sorted(js)}")


def from_json(doc):
    if type(doc) is not dict or doc.get("format") != FORMAT or set(doc) != {"format", "tree"}:
        raise StatesError(f"certificate must be {{'format': '{FORMAT}', 'tree': ...}}")
    return _pt_from(doc["tree"])


def _xt_to(xt):
    if "split" in xt:
        return {"split": {"node": xt["split"]["node"], "at": str(xt["split"]["at"])},
                "lo": _xt_to(xt["lo"]), "hi": _xt_to(xt["hi"])}
    return dict(xt)


def to_json(tree):
    def pt(t):
        if "split" in t:
            return {"split": {"param": t["split"]["param"], "at": str(t["split"]["at"])},
                    "lo": pt(t["lo"]), "hi": pt(t["hi"])}
        s = lambda v: [str(x) for x in v]
        return {"leaf": {"states": [{"c0": s(r["c0"]), "S": [s(x) for x in r["S"]],
                                     "C": [s(x) for x in r["C"]], "w": s(r["w"]),
                                     "regions": r["regions"], "wide": s(r["wide"])}
                                    for r in t["leaf"]["states"]],
                         "xtree": _xt_to(t["leaf"]["xtree"])}}
    return {"format": FORMAT, "tree": pt(tree)}


def write(path, tree):
    with open(path, "w") as f:
        json.dump(to_json(tree), f, separators=(",", ":"))


def read(path):
    with open(path) as f:
        return from_json(json.load(f))


# ------------------------------------------------------------------ NS1 text (§14.11)

REGION_CODE = {"cutoff": 0, "triode": 1, "sat": 2}


def to_text(tree, net, rg, K=None) -> str:
    """NS1 text; K (records per leaf) defaults to the number of windows."""
    n, m = len(net.nodes), len(rg.param_names)
    mos = [e.name for e in net.mos]
    nodes = {nd: i for i, nd in enumerate(net.nodes)}
    K = len(rg.states.windows) if K is None else K
    out = [MAGIC, str(n), str(m), str(len(mos)), str(K)]

    def xt(t):
        if "split" in t:
            out.extend(["S", str(nodes[t["split"]["node"]]), str(t["split"]["at"])])
            xt(t["lo"]); xt(t["hi"])
        elif "excl" in t:
            out.extend(["E", str(nodes[t["excl"]])])
        else:
            out.extend(["I", str(t["inside"])])

    def pt(t):
        if "split" in t:
            out.extend(["S", str(rg.param_names.index(t["split"]["param"])),
                        str(t["split"]["at"])])
            pt(t["lo"]); pt(t["hi"])
            return
        out.append("P")
        recs = t["leaf"]["states"]
        if len(recs) != K:
            raise StatesError("wrong number of state records")
        for r in recs:
            if (len(r["c0"]) != n or len(r["S"]) != n or any(len(x) != m + 1 for x in r["S"])
                    or len(r["C"]) != n or any(len(x) != n for x in r["C"]) or len(r["w"]) != n
                    or len(r["wide"]) != n or set(r["regions"]) != set(mos)):
                raise StatesError("state record of the wrong shape")
            out.extend(str(v) for v in r["c0"])
            out.extend(str(v) for row in r["S"] for v in row)
            out.extend(str(v) for row in r["C"] for v in row)
            out.extend(str(v) for v in r["w"])
            out.extend(str(REGION_CODE[r["regions"][nm]]) for nm in mos)
            out.extend(str(v) for v in r["wide"])
        xt(t["leaf"]["xtree"])

    pt(tree)
    return " ".join(out) + "\n"


def from_text(s: str, net, rg):
    """NS1 text -> the tree `check_states` reads (names from the netlist and ranges), or None if
    the reference decoder rejects the text. Header counts are not compared here (§14.11): a
    record of the header's shape that differs from the netlist fails the §6 structure check, a
    node or parameter index past the netlist's names becomes a name no table knows (`xsplit`,
    `split`), extra tags become tags of no MOS (§6 structure)."""
    p = parse_text(s)
    if p is None:
        return None
    _, _, _, _, ptree = p
    nodes, params, mos = list(net.nodes), list(rg.param_names), [e.name for e in net.mos]
    name = lambda xs, i, what: xs[i] if i < len(xs) else f"<{what} {i}>"
    codes = {v: k for k, v in REGION_CODE.items()}

    def xt(t):
        if t[0] == "S":
            return {"split": {"node": name(nodes, t[1], "node"), "at": t[2]},
                    "lo": xt(t[3]), "hi": xt(t[4])}
        if t[0] == "E":
            return {"excl": name(nodes, t[1], "node")}
        return {"inside": t[1]}

    def pt(t):
        if t[0] == "S":
            return {"split": {"param": name(params, t[1], "param"), "at": t[2]},
                    "lo": pt(t[3]), "hi": pt(t[4])}
        recs = [{"c0": c0, "S": S, "C": C, "w": w, "wide": wide,
                 "regions": {name(mos, j, "mos"): codes[g] for j, g in enumerate(tags)}}
                for c0, S, C, w, tags, wide in t[1]]
        return {"leaf": {"states": recs, "xtree": xt(t[2])}}

    return pt(ptree)


def parse_text(s: str):
    """Reference decoder of NS1: (n, m, nmos, K, ptree) in plain data, or None if malformed.
    ptree: ('S', dim, cut, lo, hi) | ('P', [rec...], xtree); rec = (c0, S, C, w, tags, wide);
    xtree: ('S', node, cut, lo, hi) | ('E', node) | ('I', k)."""
    toks = s.split()
    pos = [0]

    def tok():
        if pos[0] >= len(toks):
            raise ValueError
        t = toks[pos[0]]
        pos[0] += 1
        return t

    def num(nat=False):
        t = tok()
        body = t[1:] if t.startswith("-") and not nat else t
        if not body or len(body) > 40 or not all("0" <= c <= "9" for c in body) or \
                (body[0] == "0" and len(body) > 1):
            raise ValueError
        return int(t)

    try:
        if tok() != MAGIC:
            return None
        n, m, nmos, K = num(True), num(True), num(True), num(True)

        def xt(depth):
            if depth > MAX_DEPTH:
                raise ValueError
            t = tok()
            if t == "S":
                return ("S", num(True), num(), xt(depth + 1), xt(depth + 1))
            if t == "E":
                return ("E", num(True))
            if t == "I":
                return ("I", num(True))
            raise ValueError

        def pt(depth):
            if depth > MAX_DEPTH:
                raise ValueError
            t = tok()
            if t == "S":
                return ("S", num(True), num(), pt(depth + 1), pt(depth + 1))
            if t != "P":
                raise ValueError
            recs = []
            for _ in range(K):
                c0 = [num() for _ in range(n)]
                S = [[num() for _ in range(m + 1)] for _ in range(n)]
                C = [[num() for _ in range(n)] for _ in range(n)]
                w = [num() for _ in range(n)]
                tags = [num(True) for _ in range(nmos)]
                if any(x > 2 for x in tags):
                    raise ValueError
                wide = [num() for _ in range(n)]
                recs.append((c0, S, C, w, tags, wide))
            return ("P", recs, xt(0))

        tree = pt(0)
        if pos[0] != len(toks):
            return None
        return (n, m, nmos, K, tree)
    except ValueError:
        return None


# ------------------------------------------------------------------ CLI

def main(argv=None):
    import argparse
    import sys
    import time
    from . import netlist, ranges
    ap = argparse.ArgumentParser(description="Check an all-DC-states certificate (spec §14)")
    ap.add_argument("deck")
    ap.add_argument("ranges")
    ap.add_argument("cert")
    a = ap.parse_args(argv)
    rg = ranges.load(a.ranges)
    net = netlist.load(a.deck, models=rg.models)
    netlist.validate_ranges(net, rg)
    t0 = time.time()
    res = check_states(net, rg, read(a.cert))
    print(f"{'PASS' if res.ok else 'FAIL'}: {res.leaves} parameter leaves, {res.xnodes} node-tree "
          f"nodes, {time.time() - t0:.1f} s" + ("" if res.ok else f"; {res.failed}: {res.reason}"))
    return 0 if res.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
