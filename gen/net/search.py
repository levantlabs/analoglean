"""Certificate search for the netlist checker (untrusted; floats allowed).

For a parameter box: solve the operating point at the box centre (θ at the middle of its
certified interval), take the tangent sensitivity S = −J⁻¹·[∂F/∂p, ∂F/∂θ] as the affine
centre and C = J⁻¹ as preconditioner, tag every MOS with its region at the centre, then
choose tube half-widths w by iterating w ← (ρ + B(w)·w)/κ on a float twin of the integer
check (same symbols, same evaluation order, same product rule, no rounding). If the twin
fails, the box is split on the parameter whose halving helps most. A leaf the twin accepts
goes to the gate and is accepted only if the gate passes it. The gate is the Lean checker
executable (leanexe.py, NETCHECK_EXE), the only gate: the Python integer checker is
DEPRECATED and ANALOG_GATE=python-reference is refused (routing.py, exit 7).
"""
import json
import math
import multiprocessing as mp
import os
import time
from fractions import Fraction
from dataclasses import dataclass, field

import numpy as np

from . import affine, cert, check, leanexe, numeric
from .affine import AF
from .fixed import D

TUBE_TARGET = 0.86      # twin must reach ρ + B·w ≤ TUBE_TARGET·w (check needs ≤ (1 − η)·w = 0.9·w)
W_FLOOR = 1e-7          # V


# ------------------------------------------------------------------ float twin of the check

class FloatAr:
    """Float backend of check.circuit_forms' arithmetic interface (D-scaled units, no rounding)."""

    def __init__(self, N, rule, naux=0):
        self.N, self.rule, self.Nt = N, rule, N + naux

    def const_q(self, num, den, total=False):
        return AF(num * D / den, [0.0] * (self.Nt if total else self.N), 0.0)

    def sqr(self, A):
        if self.rule != "tight":
            return self.mul(A, A)
        a0, aa, ra = A.c, A.a, A.r
        R = sum(abs(x) for x in aa) + ra
        return AF((a0 * a0 + R * R / 2) / D, [2 * a0 * x / D for x in aa],
                  (2 * abs(a0) * ra + R * R / 2) / D)

    def lift(self, A, k=None):
        a = A.a + [0.0] * (self.Nt - len(A.a))
        if k is None:
            return AF(A.c, a, A.r)
        a[k] = A.r
        return AF(A.c, a, 0.0)

    def combo(self, c, terms, r=0.0):
        a = [0.0] * self.N
        for s, f, g in terms:
            a[s] += f * g / D
        return AF(float(c), a, float(r))

    add = staticmethod(affine.add)
    sub = staticmethod(affine.sub)
    neg = staticmethod(affine.neg)
    lo = staticmethod(affine.lo)
    hi = staticmethod(affine.hi)

    @staticmethod
    def add_const(A, k):
        return AF(A.c + k, list(A.a), A.r)

    @staticmethod
    def scale(A, num, den):
        f = num / den
        return AF(A.c * f, [x * f for x in A.a], abs(f) * A.r)

    def mul(self, A, B):
        a0, b0, aa, bb, ra, rb = A.c, B.c, A.a, B.a, A.r, B.r
        sa = sum(abs(x) for x in aa)
        sb = sum(abs(x) for x in bb)
        cross = [(a0 * y + b0 * x) / D for x, y in zip(aa, bb)]
        if self.rule == "plain":
            rem = abs(a0) * rb + abs(b0) * ra + (sa + ra) * (sb + rb)
            return AF(a0 * b0 / D, cross, rem / D)
        t = [x * y for x, y in zip(aa, bb)]
        P = sum(v for v in t if v > 0)
        Nn = sum(v for v in t if v < 0)
        st = P - Nn
        rem = abs(a0) * rb + abs(b0) * ra + sa * sb - st + sa * rb + sb * ra + ra * rb + st / 2
        return AF((a0 * b0 + (P + Nn) / 2) / D, cross, rem / D)

    def zero(self, total=False):
        return AF(0.0, [0.0] * (self.Nt if total else self.N), 0.0)

    @staticmethod
    def una(f, A):
        from . import unary
        return unary.float_una(f, A)


class FloatQAr:
    """Float twin of check.QIntAr (quadratic forms, D-scaled units, no rounding)."""

    def __init__(self, K, naux=0):
        self.N, self.Nt, self.K = K, K + naux, K
        self.nb = K * (K + 1) // 2
        self.diag = affine.diag_index(K)
        self.dset = set(self.diag)

    def const_q(self, num, den, total=False):
        return affine.QF(num * D / den, [0.0] * (self.Nt if total else self.N), [0.0] * self.nb, 0.0)

    def combo(self, c, terms, r=0.0):
        a = [0.0] * self.N
        for s_, f, g in terms:
            a[s_] += f * g / D
        return affine.QF(float(c), a, [0.0] * self.nb, float(r))

    @staticmethod
    def add(A, B):
        return affine.QF(A.c + B.c, [x + y for x, y in zip(A.a, B.a)],
                         [x + y for x, y in zip(A.b, B.b)], A.r + B.r)

    @staticmethod
    def sub(A, B):
        return affine.QF(A.c - B.c, [x - y for x, y in zip(A.a, B.a)],
                         [x - y for x, y in zip(A.b, B.b)], A.r + B.r)

    @staticmethod
    def neg(A):
        return affine.QF(-A.c, [-x for x in A.a], [-x for x in A.b], A.r)

    @staticmethod
    def add_const(A, k):
        return affine.QF(A.c + k, list(A.a), list(A.b), A.r)

    @staticmethod
    def scale(A, num, den):
        f = num / den
        return affine.QF(A.c * f, [x * f for x in A.a], [x * f for x in A.b], abs(f) * A.r)

    def mul(self, A, B):
        K = self.K
        cA, cB, aA, aB, bA, bB, rA, rB = A.c, B.c, A.a, B.a, A.b, B.b, A.r, B.r
        lin = [(cA * y + cB * x) / D for x, y in zip(aA, aB)]
        quad = [cA * y + cB * x for x, y in zip(bA, bB)]
        k = 0
        for s_ in range(K):
            xs, ys = aA[s_], aB[s_]
            quad[k] += xs * ys
            k += 1
            for t in range(s_ + 1, K):
                quad[k] += xs * aB[t] + aA[t] * ys
                k += 1
        SaA = sum(abs(x) for x in aA); SaB = sum(abs(x) for x in aB)
        SbA = sum(abs(x) for x in bA); SbB = sum(abs(x) for x in bB)
        MA = abs(cA) + SaA + SbA
        MB = abs(cB) + SaB + SbB
        rem = SaA * SbB + SbA * SaB + SbA * SbB + MA * rB + MB * rA + rA * rB
        return affine.QF(cA * cB / D, lin, [v / D for v in quad], rem / D)

    def sqr(self, A):
        return self.mul(A, A)

    def lift(self, A, k=None):
        a = A.a + [0.0] * (self.Nt - len(A.a))
        if k is None:
            return affine.QF(A.c, a, list(A.b), A.r)
        a[k] = A.r
        return affine.QF(A.c, a, list(A.b), 0.0)

    def _bounds(self, A):
        pp = sum(A.b[k] for k in self.diag if A.b[k] > 0)
        pn = sum(A.b[k] for k in self.diag if A.b[k] < 0)
        S = sum(abs(x) for x in A.a) + sum(abs(v) for k, v in enumerate(A.b) if k not in self.dset) + A.r
        return A.c + pn - S, A.c + pp + S

    def lo(self, A):
        return self._bounds(A)[0]

    def hi(self, A):
        return self._bounds(A)[1]

    def zero(self, total=False):
        return affine.QF(0.0, [0.0] * (self.Nt if total else self.N), [0.0] * self.nb, 0.0)

    @staticmethod
    def una(f, A):
        from . import unary
        return unary.float_una(f, A)


def forms_to_arrays(forms, N):
    c = np.array([f.c for f in forms]) / D
    a = np.array([f.a for f in forms]).reshape(len(forms), N) / D
    r = np.array([f.r for f in forms]) / D
    return c, a, r


@dataclass
class Twin:
    guard_fail: tuple = None          # (device, guard, lower bound V)
    B: np.ndarray = None              # bound of |I − C J|
    Bsym: np.ndarray = None           # per-symbol share: (n, n, N) |C J_s|
    BR: np.ndarray = None             # remainder share |C| R
    rho: np.ndarray = None
    rho_sym: np.ndarray = None        # (n, N)
    rho_r: np.ndarray = None
    head: dict = field(default_factory=dict)    # device -> lower bound of vds − d (V)
    over: dict = field(default_factory=dict)    # device -> lower bound of d (V)
    head_coef: dict = field(default_factory=dict)
    offset: tuple = None              # with [solve]: (lo, hi) of u − u_ref (V)


TARGET_EXTRA = 0.001   # V: the search targets margin + 1 mV (cli --target-extra-mv)


GATES = ("lean",)


def lean_claim(net, rg, out, log=print, args=None) -> int:
    """After a complete search with the Lean gate: the claim from the Lean checker's own
    windows (every leaf once more through LEAF), then the whole certificate with that claim
    through CERT. The claim file is written only when the Lean checker accepts the
    certificate with it. Returns 0 on acceptance, else 1; the reason a claim is refused before
    the Lean checker sees it (a radius of 0) goes to `args.claim_problem`."""
    tree2, _, base = cert.read(out, net, rg, allow_non_normative=True)
    with leanexe.LeanChecker(net, rg) as g:
        cr = leanexe.lean_cover(g, net, rg, tree2, base)
    if not cr.ok:
        log(f"  no claim: the Lean checker rejects {len(cr.failures)} leaves, e.g. "
            f"{cr.failures[0]}")
        return 1
    doc = cert.claim_from_cover(net, rg, cr)
    zero = [nd for nd, r in doc["isolation"].items() if Fraction(r) <= 0]
    if zero:                    # the isolation clause would be vacuous
        why = (f"isolation radius rounds to 0 at {', '.join(zero)} (below 1 µV): the isolation "
               "clause would be vacuous; no module written (split finer or loosen the spec)")
        log(f"  no claim: {why}")
        if args is not None:
            args.claim_problem = why
        return 1
    cert.write_claim(out + ".claim.json.pending", doc)
    claim = cert.read_claim(out + ".claim.json.pending", net, rg)
    kind, text = leanexe.cert_text(tree2, net, rg, base)
    with leanexe.LeanChecker(net, rg, claim=claim) as g:
        ok = g.check_cert(text, kind)
    if not ok:
        os.remove(out + ".claim.json.pending")
        log("  no claim: the Lean checker rejects the certificate with the claim")
        return 1
    os.replace(out + ".claim.json.pending", out + ".claim.json")
    log(f"  claim written to {out}.claim.json (Lean checker: certificate accepted with it)")
    return 0


# The DEPRECATED conformance-vector generators' reference search (maintainer tooling that
# compares the Python integer checker with the Lean checker over the demonstration models
# level1lin and level1bd). Only gen/net/pyref_gen/ref_search.py sets it, for its own process;
# no shipped command or ./analog path imports that module (gen/tests/net/test_pyref_static.py).
# None, or an object with leaf_check(ctx, leaf) -> check result and
# claim(net, rg, out, args, log) -> exit status.
_VECTOR_REFERENCE = None


def gate_for(rg, net) -> str:
    """The gate of this circuit's leaves in the search: the row of (device model, kind) in
    routing.py's table: "lean" (a pair without an executable row is an error, never a
    default). Only inside the deprecated vector generators' reference search
    (`_VECTOR_REFERENCE`) is a row naming the Python reference run on it."""
    from . import routing
    if _VECTOR_REFERENCE is not None:
        return routing.table_route(net, rg).search
    return routing.route(net, rg).search


def gate_mode() -> str:
    from . import routing
    return routing.gate_mode()


def lean_gate(ctx):
    """This process's Lean checker for ctx's circuit (started on first use; a forked worker
    starts its own)."""
    if (ctx.lean is None or ctx.lean_pid != os.getpid()
            or ctx.lean.exe != leanexe.exe_path() or ctx.lean.proc.poll() is not None):
        if ctx.lean is not None and ctx.lean_pid == os.getpid():
            ctx.lean.close()
        ctx.lean = leanexe.LeanChecker(ctx.net, ctx.rg)
        ctx.lean_pid = os.getpid()
        _GATES.append((os.getpid(), ctx.lean))
    return ctx.lean


_GATES = []          # (pid, LeanChecker) of every checker process started by lean_gate


def close_gates():
    """Close every Lean checker process this process started through `lean_gate` (a forked
    worker's own end when the pool ends: its checker reads end of input and exits). A context
    that is used again starts a new one. The real checker holds about 500 MB; before this, each
    search left its checkers running until the Python process exited."""
    me = os.getpid()
    mine = [g for pid, g in _GATES if pid == me]
    _GATES[:] = []
    for g in mine:
        g.close()


class Ctx:
    """Per-process cache of netlist, ranges and float model."""

    def __init__(self, net, rg, rule, theta_col=True, aux=True, quad=True, xm=TARGET_EXTRA):
        self.net, self.rg, self.rule, self.theta_col, self.aux = net, rg, rule, theta_col, aux
        self.quad = quad
        self.settings = check.Settings(rule=rule, aux=aux, quad=quad)
        self.gate = gate_for(rg, net)
        self.lean, self.lean_pid = None, None
        self.rng = np.random.default_rng(12345)
        self.root, self.spill, self.spill_count = check.root_box(net, rg), None, 0
        if rg.solve is not None:
            from .forced_num import ForcedModel
            self.model = ForcedModel(net, rg)       # forced coordinates (spec §12)
        else:
            self.model = numeric.Model(net, rg)
        self.n, self.m = len(net.nodes), len(rg.param_names)
        # the search aims at margin + xm (V) so that accepted leaves keep slack above the
        # checked margin (the check itself uses the margin of the ranges file)
        self.margin = rg.margin[0] / rg.margin[1] + xm
        self.dmin = rg.d_min[0] / rg.d_min[1]
        self.N = self.m + 1 + self.n


def twin_F(ctx, box, c0, S, C, regions):
    """ρ (residual along the centre) and its per-symbol parts."""
    net, rg = ctx.net, ctx.rg
    m, N, pr, th = check.leaf_symbols(net, rg, box)
    naux = len(net.mos) + len(net.diodes) if ctx.aux else 0      # MOS, then diodes (§17.3)
    ar = FloatQAr(m + 1, naux) if ctx.quad else FloatAr(N, ctx.rule, naux)
    P, TH, X = check.leaf_inputs(ar, net, rg, box, c0, S, None, pr, th)
    F, _, dev = check.circuit_forms(ar, net, rg, X, P, TH, regions, "F")
    f0, fa, fr = forms_to_arrays(F, ar.Nt)
    Cf = np.asarray(C, float) / D
    rho_sym = np.abs(Cf @ fa)
    if ctx.quad:
        fb = np.array([f.b for f in F]) / D
        g = Cf @ fb
        c = Cf @ f0
        dg = g[:, ar.diag]
        off = np.abs(g).sum(1) - np.abs(dg).sum(1)
        rho = (np.maximum(np.abs(c + np.clip(dg, 0, None).sum(1)),
                          np.abs(c + np.clip(dg, None, 0).sum(1)))
               + rho_sym.sum(1) + off + np.abs(Cf) @ fr)
    else:
        rho = np.abs(Cf @ f0) + rho_sym.sum(1) + np.abs(Cf) @ fr
    ctx.guard0 = guard_fail(ar, net, dev, regions)
    return rho, rho_sym, np.abs(Cf) @ fr


def guard_fail(ar, net, dev, regions):
    """Worst unverified region guard (device, guard, lower bound V) or None."""
    worst = None
    for e in net.mos:
        rec, tag = dev[e.name], regions[e.name]
        for gname, gf in (rec["dm"].int_guards_rec(ar, tag, rec, e.name) if hasattr(rec["dm"], "int_guards_rec")
                          else rec["dm"].int_guards(ar, tag, rec["d"], rec["vds"])):
            lo = ar.lo(gf) / D
            if lo <= 0 and (worst is None or lo < worst[2]):
                worst = (e.name, gname, lo)
    return worst


def twin_J(ctx, box, c0, S, C, w, regions):
    net, rg, n = ctx.net, ctx.rg, ctx.n
    m, N, pr, th = check.leaf_symbols(net, rg, box)
    ar = FloatAr(N, ctx.rule, 3 * len(net.mos) + len(net.diodes) if ctx.aux else 0)
    N = ar.Nt
    P, TH, X = check.leaf_inputs(ar, net, rg, box, c0, S, w, pr, th)
    _, J, dev = check.circuit_forms(ar, net, rg, X, P, TH, regions, "J")
    tw = Twin()
    if rg.solve is not None:
        from . import forced
        dl = forced.offset_form(ar, rg, P)
        tw.offset = (ar.lo(dl) / D, ar.hi(dl) / D)
        J = check.dc_jacobian(ar, net, rg, J, dev)
    elif getattr(rg, "offset", None) is not None:          # [spec.offset]: V(node) − source
        dl = ar.sub(X[rg.offset.a], X[rg.offset.b])
        tw.offset = (ar.lo(dl) / D, ar.hi(dl) / D)
    tw.guard_fail = guard_fail(ar, net, dev, regions)
    for e in net.mos:
        rec = dev[e.name]
        d, h = rec["dm"].int_spec(ar, rec["d"], rec["vds"])     # overdrive, vds − vdsat
        tw.head[e.name] = ar.lo(h) / D
        tw.over[e.name] = ar.lo(d) / D
        tw.head_coef[e.name] = (np.abs(np.array(h.a)) / D, h.r / D, np.abs(np.array(d.a)) / D,
                                d.r / D)
    J0 = np.zeros((n, n)); Ja = np.zeros((n, n, N)); JR = np.zeros((n, n))
    for (i, k), f in J.items():
        J0[i, k] = f.c / D
        Ja[i, k] = np.array(f.a) / D
        JR[i, k] = f.r / D
    Cf = np.asarray(C, float) / D
    CJ0 = Cf @ J0
    tw.Bsym = np.abs(np.einsum("il,lks->iks", Cf, Ja))
    tw.BR = np.abs(Cf) @ JR
    tw.B = np.abs(np.eye(n) - CJ0) + tw.Bsym.sum(2) + tw.BR
    return tw


# ------------------------------------------------------------------ one box

def quantize(v):
    return [int(round(x * D)) for x in v]


def theta_mid(ctx, box):
    jT = ctx.rg.param_names.index("T")
    lo, hi = check.theta_bounds(box[jT][0], box[jT][1], check.from_ratio_dn(*ctx.rg.t0))
    return (lo + hi) / 2 / D


def setup_box(ctx, box, xguess):
    """Float centre data for a box: x0, S (n × (m+1)), C, regions."""
    model = ctx.model
    p0 = np.array([(lo + hi) / 2 / D for lo, hi in box])
    th = theta_mid(ctx, box)
    x0 = None
    if ctx.rg.solve is not None:
        x0 = model.solve(p0, th, xguess)
        if x0 is None:
            from .forced_num import nominal_solution
            x0 = model.solve(p0, th, nominal_solution(model)[1])
        if x0 is None:
            return None
    if xguess is not None and x0 is None:
        x0 = numeric.newton(model, xguess, p0, th)
    if x0 is None:
        pn, xn = numeric.nominal_solution(model)
        x0 = numeric.newton(model, xn, p0, th)
        if x0 is None:
            x0 = numeric.continuation(model, p0, pn, xn, th)
    if x0 is None:
        return None
    _, J, regions, _ = model.eval(x0, p0, th)
    Fp, Fth = model.sens(x0, p0, th)
    Jinv = np.linalg.inv(J)
    S = -Jinv @ np.column_stack([Fp, Fth])
    if not ctx.theta_col:
        S[:, -1] = 0.0
    return dict(p0=p0, th=th, x0=x0, S=S, C=Jinv, regions=regions)


def fit_tube(ctx, box, c0, S, C, regions, rho, iters=12):
    """Iterate w until ρ + B(w)·w ≤ TUBE_TARGET·w. Returns (w ints, twin, status)."""
    n = ctx.n
    w = np.maximum(rho / 0.5, W_FLOOR)
    tw = None
    for _ in range(iters):
        wi = [max(1, int(math.ceil(x * D))) for x in w]
        tw = twin_J(ctx, box, c0, S, C, wi, regions)
        if tw.guard_fail:
            return wi, tw, "region"
        wf = np.array(wi) / D
        lhs = rho + tw.B @ wf
        if np.all(lhs <= TUBE_TARGET * wf):
            return wi, tw, "ok"
        sr = max(abs(np.linalg.eigvals(tw.B)))
        if sr >= 0.95 * TUBE_TARGET:
            return wi, tw, "contraction"
        try:
            wn = np.linalg.solve(0.97 * TUBE_TARGET * np.eye(n) - tw.B, rho)
        except np.linalg.LinAlgError:
            return wi, tw, "contraction"
        if np.any(wn <= 0) or not np.all(np.isfinite(wn)):
            return wi, tw, "contraction"
        w = np.maximum(np.maximum(wn, W_FLOOR), 0.5 * wf)
        if np.max(w) > 0.5:
            return wi, tw, "contraction"
    return wi, tw, "self-map"


def offset_excess(ctx, tw):
    """With [solve] or [spec.offset]: how far (V) the twin's offset interval exceeds its bound
    (> 0 fails)."""
    y = ctx.rg.solve.offset_max if ctx.rg.solve is not None else ctx.rg.offset.max
    y = y[0] / y[1]
    return max(tw.offset[1] - y, -y - tw.offset[0])


def spec_ok(ctx, tw):
    for nm in tw.head:
        if nm in ctx.rg.triode_by_design:
            continue
        if tw.over[nm] < ctx.dmin * (1 + 1e-9) + 1e-9 or tw.head[nm] < ctx.margin + 1e-9:
            return False, nm
    return True, None


# Search defaults (PVT box, spec §18.8; untrusted, search only). Each can be switched off by its
# environment variable for comparison runs: SECANT=0, REGION_REWIDTH=0.
SECANT_STEPS = int(os.environ.get("SECANT", "2"))
REGION_REWIDTH = os.environ.get("REGION_REWIDTH", "1") not in ("0", "")


class vector_settings:
    """The search settings the checked-in conformance vectors were generated with (before the
    defaults above and gain_search.R_INFL = 1e-4): no secant step, no region re-widening,
    R_INFL = 1e-7. `vectors.main` runs under it, so the vectors (and the Lean files checked
    against them) stay byte-identical; circuit searches use the defaults."""

    def __enter__(self):
        from . import gain_search
        self.old = (SECANT_STEPS, REGION_REWIDTH, gain_search.R_INFL)
        _set_settings(0, False, 1e-7)
        return self

    def __exit__(self, *exc):
        _set_settings(*self.old)
        return False


def _set_settings(secant, rewidth, r_infl):
    global SECANT_STEPS, REGION_REWIDTH
    from . import gain_search
    SECANT_STEPS, REGION_REWIDTH, gain_search.R_INFL = secant, rewidth, r_infl


def secant_step(ctx, box, c0, S, C, regions):
    """One Newton step of the centre and of the parameter columns of S on the affine forms of F over
    the box (the secant slopes the check sees), instead of the float tangent at the centre. Used
    when the tangent predictor's tube fails. Untrusted: the leaf is checked as any other."""
    net, rg = ctx.net, ctx.rg
    mm, N, pr, th = check.leaf_symbols(net, rg, box)
    naux = len(net.mos) + len(net.diodes) if ctx.aux else 0
    ar = FloatQAr(mm + 1, naux) if ctx.quad else FloatAr(N, ctx.rule, naux)
    P, TH, X = check.leaf_inputs(ar, net, rg, box, c0, S, None, pr, th)
    F, _, dev = check.circuit_forms(ar, net, rg, X, P, TH, regions, "F")
    f0, fa, fr = forms_to_arrays(F, ar.Nt)
    Cf = np.asarray(C, float) / D
    g = Cf @ fa[:, :mm]
    rad = np.array([(hi - lo) / 2 / D for lo, hi in box])
    Sn = [row[:] for row in S]
    for i in range(len(S)):
        for j in range(mm):
            if rad[j] > 0:
                Sn[i][j] = S[i][j] - int(round(g[i, j] / rad[j] * D))
    cn = [c - int(round(x * D)) for c, x in zip(c0, Cf @ f0)]
    return cn, Sn


def try_box(ctx, box, xguess):
    """Returns (leaf or None, info dict)."""
    sb = setup_box(ctx, box, xguess)
    if sb is None:
        return None, dict(status="nosolve")
    c0 = quantize(sb["x0"])
    m = ctx.m
    rad = np.array([(hi - lo) / 2 / D for lo, hi in box] + [0.0])
    S = [[int(round(v * D)) for v in row] for row in sb["S"]]
    C = [[int(round(v * D)) for v in row] for row in sb["C"]]
    rho, rho_sym, rho_r = twin_F(ctx, box, c0, S, C, sb["regions"])
    guard0 = ctx.guard0
    w, tw, status = fit_tube(ctx, box, c0, S, C, sb["regions"], rho)
    if status != "ok" and SECANT_STEPS > 0:           # predictor from the check's own forms
        c1, S1 = c0, S
        for _ in range(SECANT_STEPS):
            c1, S1 = secant_step(ctx, box, c1, S1, C, sb["regions"])
        rho1, rs1, rr1 = twin_F(ctx, box, c1, S1, C, sb["regions"])
        w1, tw1, st1 = fit_tube(ctx, box, c1, S1, C, sb["regions"], rho1)
        if st1 == "ok" or np.max(np.array(w1) / np.maximum(1, np.array(w))) < 1:
            c0, S, rho, rho_sym, rho_r, w, tw, status = c1, S1, rho1, rs1, rr1, w1, tw1, st1
            guard0 = ctx.guard0
    info = dict(status=status, x0=sb["x0"], rho=rho, rho_sym=rho_sym, rho_r=rho_r, tw=tw,
                w=np.array(w) / D, sb=sb, c0=c0, S=S, C=C, guard0=guard0)
    if status != "ok":
        return None, info
    ok, dev = spec_ok(ctx, tw)
    if not ok:
        info["status"] = "spec"
        info["device"] = dev
        return None, info
    if (ctx.rg.solve is not None or getattr(ctx.rg, "offset", None) is not None) \
            and offset_excess(ctx, tw) > -1e-9:
        info["status"] = "offset"
        return None, info
    leaf = check.Leaf(box=list(box), c0=c0, S=S, C=C, w=w, regions=dict(sb["regions"]))
    return leaf, info


def make_leaf(net, rg, box, rule=check.DEFAULT_RULE, theta_col=True, xguess=None, aux=True,
              quad=True, xm=TARGET_EXTRA):
    """Float search for one box (no splitting). Returns (Leaf or None, info)."""
    ctx = Ctx(net, rg, rule, theta_col, aux, quad, xm)
    return try_box(ctx, box, xguess)


# ------------------------------------------------------------------ split choice

def split_scores(ctx, box, info):
    """Score per parameter: how much halving its radius improves the failing quantity,
    measured on the twin with the same centre data (C, S, w; box halved around p0)."""
    status = info["status"]
    m = ctx.m
    base = None
    scores = np.zeros(m)
    sb = info["sb"]
    regions = sb["regions"]
    w = [max(1, int(math.ceil(x * D))) for x in info["w"]]
    wf = np.array(w) / D

    def rewidth(bx):
        """The tube a half would get (one fixed-point step from its residual with the parent's
        B), for the forced problem's spec and offset failures, which the tube width dominates."""
        rho, _, _ = twin_F(ctx, bx, info["c0"], info["S"], info["C"], regions)
        B = info["tw"].B
        try:
            wn = np.linalg.solve(TUBE_TARGET * np.eye(ctx.n) - B, rho)
        except np.linalg.LinAlgError:
            return w
        if not np.all(np.isfinite(wn)) or np.any(wn <= 0):
            return w
        wn = np.minimum(np.maximum(wn, W_FLOOR), wf)
        return [max(1, int(math.ceil(x * D))) for x in wn]

    def measure(bx):
        if status in ("contraction", "self-map", "nosolve"):
            rho, _, _ = twin_F(ctx, bx, info["c0"], info["S"], info["C"], regions)
            tw = twin_J(ctx, bx, info["c0"], info["S"], info["C"], w, regions)
            return np.max((rho + tw.B @ wf) / wf)
        wb = (rewidth(bx) if (ctx.rg.solve is not None and status in ("spec", "offset"))
              or status == "offset" or (status == "region" and REGION_REWIDTH) else w)
        tw = twin_J(ctx, bx, info["c0"], info["S"], info["C"], wb, regions)
        if status == "region":
            return -min(-1.0 if tw.guard_fail is None else tw.guard_fail[2], 0.0) \
                if tw.guard_fail else 0.0
        if status == "offset":
            return offset_excess(ctx, tw)
        dev = info["device"]
        return -min(tw.head[dev] - ctx.margin, tw.over[dev] - ctx.dmin)

    base = measure(box)
    for j in range(m):
        lo, hi = box[j]
        if hi - lo < 4:
            scores[j] = -np.inf
            continue
        q = (hi - lo) // 4
        bx = list(box)
        bx[j] = (lo + q, hi - q)
        scores[j] = base - measure(bx)
    return scores


# ------------------------------------------------------------------ recursive search

@dataclass
class Stats:
    leaves: int = 0
    boxes: int = 0
    int_rejected: int = 0
    split_region: int = 0          # region guard failed on the tube
    split_region_centre: int = 0   # ... and already on the centre forms (w = 0): true ambiguity
    split_contraction: int = 0
    split_selfmap: int = 0
    split_spec: int = 0
    split_nosolve: int = 0
    split_gain: int = 0            # DC passed, gain stage did not (only with [spec.gain])
    split_offset: int = 0          # offset bound not met (only with [solve])
    open_boxes: int = 0
    ops: int = 0
    check_cpu: float = 0.0
    fails: list = field(default_factory=list)

    def add(self, o):
        for k in ("leaves", "boxes", "int_rejected", "split_region", "split_region_centre",
                  "split_contraction",
                  "split_selfmap", "split_spec", "split_nosolve", "split_gain",
                  "split_offset", "open_boxes",
                  "ops"):
            setattr(self, k, getattr(self, k) + getattr(o, k))
        self.check_cpu += o.check_cpu
        self.fails += o.fails[:50]


def process_box(ctx, box, xguess, st: Stats):
    """One step: returns ('leaf', leaf) or ('split', j, at, x0)."""
    st.boxes += 1
    leaf, info = try_box(ctx, box, xguess)
    dc_leaf = None
    if leaf is not None and ctx.rg.gain is not None:
        # gain stage (spec §9): choose Cg, xg, wg on the twin; split if the bound misses min
        from . import gain_search
        gd, pred = gain_search.make_gain(ctx, leaf)
        info["gain_pred"] = pred
        if gd is None or pred < gain_search.target(ctx):
            info["status"], dc_leaf, leaf = "gain", leaf, None
        else:
            leaf.gain = gd
    if leaf is not None:
        if ctx.gate == "lean":
            t = time.perf_counter()
            ok, stage, win = lean_gate(ctx).check_leaf(box, leaf)
            st.check_cpu += time.perf_counter() - t
            res = leanexe.leaf_result(ctx.net, ok, stage, win, leaf, ctx.rg)
        else:                   # the deprecated vector generators' reference search only
            t = time.process_time()
            res = _VECTOR_REFERENCE.leaf_check(ctx, leaf)
            st.check_cpu += time.process_time() - t
        if res.ok:
            st.leaves += 1
            st.ops += res.ops
            return ("leaf", leaf, res)
        st.int_rejected += 1
        st.fails.append(("int-rejected", res.reason))
        if res.failed.startswith("gain"):
            res.failed, dc_leaf = "gain", leaf
        info["status"] = {"region": "region", "spec": "spec", "gain": "gain",
                          "offset": "offset"}.get(res.failed, "self-map")
        if res.failed == "spec":
            info["device"] = res.detail.get("device")      # none from the Lean gate
        if res.failed == "region":
            info["tw"] = info["tw"]
    status = info["status"]
    key = {"region": "split_region", "contraction": "split_contraction",
           "self-map": "split_selfmap", "spec": "split_spec",
           "gain": "split_gain", "offset": "split_offset"}.get(status, "split_nosolve")
    setattr(st, key, getattr(st, key) + 1)
    if status == "region" and info.get("guard0"):
        st.split_region_centre += 1
    if status == "nosolve":
        sc = np.array([(hi - lo) / max(1, abs(hi + lo)) for lo, hi in box])
    elif status == "gain":
        from . import gain_search
        sc = gain_search.split_scores(ctx, dc_leaf, info)
    else:
        sc = split_scores(ctx, box, info)
    j = int(np.argmax(sc))
    lo, hi = box[j]
    if hi - lo < 4:
        return ("stuck", status)
    return ("split", j, (lo + hi) // 2, info.get("x0"))


SPILL_LEAVES = 3000      # a worker writes a subtree with this many leaves to its own part file
TASK_BOXES = 1500        # boxes a worker tries per task before handing the rest back


_CLOCK = time.time      # the deadline's clock; build(clock=time.process_time) with jobs = 1


def search_subtree(ctx, box, xguess, st, deadline, depth, max_depth):
    """Depth-first search of one box within the task's budget. Returns (tree, leaves not yet
    spilled, covered volume relative to ctx.root). When the budget is used up, the box becomes
    a new task: a `part` node naming the file that task will write (ctx.pending)."""
    if _CLOCK() > deadline:
        st.open_boxes += 1
        return {"open": list(box)}, 0, 0.0
    if ctx.budget <= 0:
        ctx.child_count += 1
        tid = f"{ctx.task_id}_{ctx.child_count}"
        ctx.pending.append((tid, list(box), xguess, depth))
        return {"part": task_ref(ctx.parts, tid)}, 0, 0.0
    ctx.budget -= 1
    r = process_box(ctx, box, xguess, st)
    if r[0] == "leaf":
        return {"leaf": r[1]}, 1, box_volume(box, ctx.root)
    if r[0] == "stuck" or depth >= max_depth:
        st.open_boxes += 1
        st.fails.append(("gave up", f"depth {depth} status {r[1] if r[0] == 'stuck' else 'depth'}"))
        return {"open": list(box)}, 0, 0.0
    _, j, at, x0 = r
    b1 = list(box); b1[j] = (box[j][0], at)
    b2 = list(box); b2[j] = (at, box[j][1])
    name = ctx.rg.param_names[j]
    # visit the halves in a random (seeded) order, so that the part covered when the time
    # cap stops a search is a less biased sample of the box (used for the coverage estimate)
    if ctx.rng.random() < 0.5:
        t1, n1, v1 = search_subtree(ctx, b1, x0, st, deadline, depth + 1, max_depth)
        t2, n2, v2 = search_subtree(ctx, b2, x0, st, deadline, depth + 1, max_depth)
    else:
        t2, n2, v2 = search_subtree(ctx, b2, x0, st, deadline, depth + 1, max_depth)
        t1, n1, v1 = search_subtree(ctx, b1, x0, st, deadline, depth + 1, max_depth)
    tree = {"split": {"param": name, "at": at}, "lo": t1, "hi": t2}
    nl = n1 + n2
    if nl >= SPILL_LEAVES:
        ctx.spill_count += 1
        tree = write_part(ctx.parts, f"{ctx.task_id}.s{ctx.spill_count}", tree)
        nl = 0
    return tree, nl, v1 + v2


def task_ref(parts, tid):
    """Part reference (relative to the certificate's directory) of task or spill `tid`."""
    return f"{os.path.basename(parts)}/{tid}.json"


def write_part(parts, tid, tree):
    with open(os.path.join(parts, f"{tid}.json"), "w") as f:
        json.dump(tree_to_json(tree), f)
    return {"part": task_ref(parts, tid)}


def box_volume(box, root):
    """Volume of box relative to root, over the parameters with non-zero root width."""
    v = 1.0
    for (lo, hi), (rlo, rhi) in zip(box, root):
        if rhi > rlo:
            v *= (hi - lo) / (rhi - rlo)
    return v


_WCTX = {}


def _worker(args):
    """One task: search `box` for at most TASK_BOXES boxes, write the subtree to
    <parts>/<task id>.json, return the boxes left over as new tasks."""
    (net, rg, rule, theta_col, aux, quad, xm, tid, box, xguess, deadline, depth, max_depth, parts,
     root) = args
    key = (net.sha256, rg.sha256, rg.t_lo, rg.t_hi, rule, theta_col, aux, quad, xm)
    if key not in _WCTX:
        _WCTX.clear()
        _WCTX[key] = Ctx(net, rg, rule, theta_col, aux, quad, xm)
    ctx = _WCTX[key]
    ctx.root, ctx.parts, ctx.task_id = root, parts, tid
    ctx.budget, ctx.pending, ctx.child_count, ctx.spill_count = TASK_BOXES, [], 0, 0
    st = Stats()
    t0, c0 = time.time(), time.process_time()
    tree, _, vol = search_subtree(ctx, box, xguess, st, deadline, depth, max_depth)
    write_part(parts, tid, tree)
    return tid, st, time.process_time() - c0, time.time() - t0, vol, ctx.pending


def build(*args, **kw):
    """`_build`, then every Lean checker process the search started in this process is closed,
    also when the search raises (see close_gates)."""
    try:
        return _build(*args, **kw)
    finally:
        close_gates()


def _build(net, rg, jobs=1, t_slice=None, rule=check.DEFAULT_RULE, theta_col=True,
           time_cap=3 * 3600, max_depth=40, log=print, ckpt_dir=None, aux=True, quad=True,
           xm=TARGET_EXTRA, clock=time.time, t_cuts=()):
    """Search a cover tree of the ranges' box (apply a temperature slice to rg before calling;
    `t_slice` is kept for the interface). Subtrees are written to part files in `ckpt_dir`
    (a temporary directory if None); the returned tree refers to them by
    '<basename of ckpt_dir>/<task>.json', relative to ckpt_dir's parent. Returns
    (tree, Stats, info). `clock`: the clock of `time_cap` (time.process_time: CPU seconds of
    this process, independent of machine load; only with jobs = 1). `t_cuts`: forced temperature
    cuts (fixed-point K, strictly inside the root's T range): the tree's top splits are on T at
    these values (a balanced tree over the slices), and each slice is searched below them (PVT
    box, spec §18.8; the check sees an ordinary tree)."""
    import queue
    import tempfile
    global _CLOCK
    if clock is not time.time and jobs != 1:
        raise ValueError("a CPU-time cap needs jobs = 1")
    t_start = time.time()
    _CLOCK = clock
    deadline = clock() + time_cap
    if ckpt_dir is None:
        ckpt_dir = tempfile.mkdtemp(prefix="netcert-") + "/cert.json.parts"
    os.makedirs(ckpt_dir, exist_ok=True)
    ctx = Ctx(net, rg, rule, theta_col, aux, quad, xm)
    root = check.root_box(net, rg)
    st = Stats()
    # breadth-first in this process until there are enough boxes for the workers
    frontier = [((), root, None, 0)]      # (path, box, xguess, depth)
    done = {}                             # path -> subtree
    splits = {}                           # path -> (name, at)
    if t_cuts:
        jT = rg.param_names.index("T")
        cuts = sorted(set(int(c) for c in t_cuts))
        if not all(root[jT][0] < c < root[jT][1] for c in cuts):
            raise ValueError("t_cuts must lie strictly inside the temperature range")
        frontier = []

        def presplit(path, box, cs):
            if not cs:
                frontier.append((path, box, None, len(path)))
                return
            k = len(cs) // 2
            at = cs[k]
            splits[path] = ("T", at)
            b1 = list(box); b1[jT] = (box[jT][0], at)
            b2 = list(box); b2[jT] = (at, box[jT][1])
            presplit(path + (0,), b1, cs[:k])
            presplit(path + (1,), b2, cs[k + 1:])
        presplit((), root, cuts)
    want = 4 * jobs if jobs > 1 else 1
    cpu_main = time.process_time()
    covered = 0.0
    while frontier and len(frontier) < want:
        path, box, xg, dep = frontier.pop(0)
        r = process_box(ctx, box, xg, st)
        if r[0] == "leaf":
            done[path] = {"leaf": r[1]}
            covered += box_volume(box, root)
            continue
        if r[0] == "stuck":
            done[path] = {"open": list(box)}
            st.open_boxes += 1
            continue
        _, j, at, x0 = r
        splits[path] = (rg.param_names[j], at)
        b1 = list(box); b1[j] = (box[j][0], at)
        b2 = list(box); b2[j] = (at, box[j][1])
        frontier += [(path + (0,), b1, x0, dep + 1), (path + (1,), b2, x0, dep + 1)]
    cpu_main = time.process_time() - cpu_main
    log(f"search: {len(frontier)} tasks after {st.boxes} boxes in the main process")
    cpu_workers = 0.0
    tasks = []
    for k, (path, box, xg, dep) in enumerate(frontier):
        tid = f"t{k}"
        done[path] = {"part": task_ref(ckpt_dir, tid)}
        tasks.append((net, rg, rule, theta_col, aux, quad, xm, tid, box, xg, deadline, dep, max_depth,
                      ckpt_dir, root))
    ntasks, last_log = 0, time.time()

    def absorb(res):
        nonlocal cpu_workers, covered, ntasks
        tid, s2, cpu, _, vol, pending = res
        st.add(s2)
        cpu_workers += cpu
        covered += vol
        ntasks += 1
        return [(net, rg, rule, theta_col, aux, quad, xm, ctid, cbox, cxg, deadline, cdep, max_depth,
                 ckpt_dir, root) for ctid, cbox, cxg, cdep in pending]

    if jobs > 1:
        q = queue.Queue()
        with mp.get_context("fork").Pool(jobs) as pool:
            outstanding = 0
            for t in tasks:
                pool.apply_async(_worker, (t,), callback=q.put, error_callback=q.put)
                outstanding += 1
            while outstanding:
                res = q.get()
                outstanding -= 1
                if isinstance(res, BaseException):
                    raise res
                for t in absorb(res):
                    pool.apply_async(_worker, (t,), callback=q.put, error_callback=q.put)
                    outstanding += 1
                if time.time() - last_log > 60:
                    last_log = time.time()
                    log(f"  {ntasks} tasks done, {outstanding} queued; leaves {st.leaves}, "
                        f"covered {100 * covered:.3f} %, elapsed {time.time() - t_start:.0f} s")
    else:
        while tasks:
            tasks += absorb(_worker(tasks.pop()))

    def assemble(path):
        if path in done:
            return done[path]
        name, at = splits[path]
        return {"split": {"param": name, "at": at}, "lo": assemble(path + (0,)),
                "hi": assemble(path + (1,))}

    _CLOCK = time.time
    tree = assemble(())
    info = dict(wall=time.time() - t_start, cpu=cpu_main + cpu_workers, covered=covered,
                tasks=ntasks, base=os.path.dirname(os.path.abspath(ckpt_dir)))
    return tree, st, info


# ------------------------------------------------------------------ certificate JSON
# Reading, validation and the cover check live in cert.py (int-only); these wrappers keep the
# search's in-memory trees (part references may be absolute paths while building).

tree_to_json = cert.tree_to_json


def _map_parts(tree, f):
    if "part" in tree:
        return {"part": f(tree["part"])}
    if "split" in tree:
        return {"split": tree["split"], "lo": _map_parts(tree["lo"], f),
                "hi": _map_parts(tree["hi"], f)}
    return tree


def write_cert(path, net, rg, tree, settings=None, extra=None):
    base = os.path.dirname(os.path.abspath(path))
    tree = _map_parts(tree, lambda p: os.path.relpath(p, base) if os.path.isabs(p) else p)
    cert.write(path, net, rg, tree, settings, extra)


def covered_fraction(rg, tree, root):
    """Volume fraction (over the parameters with non-zero width) covered by leaves."""
    W = [hi - lo for lo, hi in root]

    def vol(box):
        v = 1.0
        for (lo, hi), w in zip(box, W):
            if w > 0:
                v *= (hi - lo) / w
        return v

    tot = 0.0
    for path, box, leaf in check.iter_leaves(rg, tree, root):
        if box is not None and leaf is not None and not isinstance(leaf, str):
            tot += vol(box)
    return tot


# ------------------------------------------------------------------ CLI entry

def t_cuts_fixed(cuts_c):
    """Forced temperature cuts in °C (exact Fractions) as fixed-point kelvin."""
    from fractions import Fraction
    out = []
    for c in cuts_c or ():
        k = (Fraction(c) + Fraction(27315, 100)) * D
        if k.denominator != 1:
            raise ValueError(f"temperature cut {c} °C is not a multiple of 1e-12 K")
        out.append(int(k))
    return tuple(out)


def main(net, rg, args):
    out = args.out
    log_f = open(args.log, "a") if args.log else None

    def log(s):
        print(s, flush=True)
        if log_f:
            log_f.write(s + "\n")
            log_f.flush()

    ckpt = None
    if out:
        ckpt = os.path.abspath(out) + ".parts"
        os.makedirs(ckpt, exist_ok=True)
    theta_col = not args.no_theta_column
    log(f"search {net.path} {rg.path} T=[{rg.t_lo[0] / rg.t_lo[1] - 273.15:.2f}, "
        f"{rg.t_hi[0] / rg.t_hi[1] - 273.15:.2f}] C rule={args.rule} theta_column={theta_col} "
        f"aux={args.aux} quad={args.quad} target margin +{args.target_extra_mv} mV "
        f"jobs={args.jobs}")
    tree, st, info = build(net, rg, args.jobs, rule=args.rule, theta_col=theta_col,
                           time_cap=args.time_cap, max_depth=args.max_depth, log=log,
                           ckpt_dir=ckpt, aux=args.aux, quad=args.quad,
                           xm=args.target_extra_mv / 1000, t_cuts=t_cuts_fixed(getattr(args, "t_cuts", None)))
    frac = info["covered"]
    args.stats, args.covered = st, frac      # read by `prove` for its failure message
    log(f"search done: leaves {st.leaves}, boxes tried {st.boxes}, open {st.open_boxes}, "
        f"covered {100 * frac:.4f} %, wall {info['wall']:.1f} s, cpu {info['cpu']:.1f} s "
        f"(of which {'Lean gate (wall)' if gate_for(rg, net) == 'lean' else 'integer re-check'} "
        f"{st.check_cpu:.1f} s)")
    log(f"  total ops {st.ops}, ops/leaf {st.ops // max(1, st.leaves)}")
    log(f"  splits: region {st.split_region} (of which ambiguous on the centre forms "
        f"{st.split_region_centre}), contraction {st.split_contraction}, "
        f"self-map {st.split_selfmap}, spec {st.split_spec}, no-solve {st.split_nosolve}; "
        f"float-accepted leaves rejected by the gate ({gate_for(rg, net)}): {st.int_rejected}")
    if rg.gain is not None:
        log(f"  gain: leaves that passed DC but were split for the gain: {st.split_gain}")
    if rg.solve is not None:
        log(f"  offset: splits for the offset bound: {st.split_offset}")
    for kind, msg in st.fails[:10]:
        log(f"  {kind}: {msg}")
    if out:
        extra = dict(wall=info["wall"], cpu=info["cpu"], leaves=st.leaves,
                     boxes=st.boxes, open=st.open_boxes, covered=frac,
                     int_rejected=st.int_rejected, split_region=st.split_region,
                     split_region_centre=st.split_region_centre,
                     split_contraction=st.split_contraction,
                     split_selfmap=st.split_selfmap, split_spec=st.split_spec,
                     theta_column=theta_col, target_extra_mv=str(args.target_extra_mv),
                     gate=gate_for(rg, net))
        if rg.gain is not None:
            extra["split_gain"] = st.split_gain
        write_cert(out, net, rg, tree, check.Settings(rule=args.rule, aux=args.aux,
                                                     quad=args.quad), extra=extra)
        log(f"  certificate written to {out}")
        if st.open_boxes == 0 and gate_for(rg, net) != "lean":
            return _VECTOR_REFERENCE.claim(net, rg, out, args, log)
        if st.open_boxes == 0:
            return lean_claim(net, rg, out, log, args)
    return 0 if st.open_boxes == 0 else 1
