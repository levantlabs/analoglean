"""Closed-loop stability (docs/net-checker-spec.md §19): untrusted producer, and the
stability check of the DEPRECATED Python integer checker (decides nothing; the Lean checker
executable is the gate, pyref.py). `make_y` chooses leaf data and decides no result.

A stability certificate is a DC certificate (§8.1) whose every leaf also carries a Lyapunov
certificate `Y`: a symmetric integer matrix X and two unit lower-triangular matrices LX, LQ
(fixed point at scale D). Per leaf the check is the §6 DC leaf check, then, in exact rationals
(`Fraction`; the Lean checker uses core `Rat`, so the verdicts agree without an operation
order):

1. `X ≻ 0`: `LX·X·LXᵀ` strictly diagonally dominant with positive diagonal (`pd_ok`);
2. `Q(J, C) = CᵀXJ + JᵀXC − 2σ·CᵀXC ≻ 0` for every `J` in the leaf's tube-pass Jacobian forms
   (§6.2, one shared symbol vector) and every `C` in the capacitance box `Cc ± Cr` (§13.10):
   `Q ⪰ M := Q_c − diag(d)` (`q_bounds`) and `pd_ok(M, LQ)`.

Why it is sound (proven in Lean: `NetSound.checkStabCert_soundM`, spec §19.8): at the leaf's DC solution `v`, `J = DF(v)` lies in the
forms and every admissible `C` in the box; `(J + sC)y = 0`, `y ≠ 0` gives
`y*Qy = −2(Re s + σ)·(Cy)*X(Cy)`, `Q ≻ 0` forces `Cy ≠ 0` (so `C` is invertible) and then
`X ≻ 0` gives `Re s < −σ`.

The producer (`make_y`) is untrusted floats: X from the Lyapunov equation of the leaf's
midpoint pencil, LX and LQ from float LDL factorisations of X and of the exact M.
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
from dataclasses import dataclass, replace
from fractions import Fraction

from . import check, freq, vectors
from .fixed import D

SMAGIC = "NC6"


# ---------------------------------------------------------------- exact matrix helpers

def _mm(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][l] * B[l][k] for l in range(m)), Fraction(0)) for k in range(p)]
            for i in range(n)]


def _tr(A):
    return [list(r) for r in zip(*A)]


def _abs(A):
    return [[abs(x) for x in r] for r in A]


def _add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def _sym(A):
    """A + Aᵀ."""
    return _add(A, _tr(A))


def _scale(c, A):
    return [[c * x for x in r] for r in A]


def unit_lower(n, ints):
    """The unit lower-triangular matrix with strict lower entries `ints` (row-major, i > k),
    each at scale D."""
    L = [[Fraction(int(i == k)) for k in range(n)] for i in range(n)]
    it = iter(ints)
    for i in range(n):
        for k in range(i):
            L[i][k] = Fraction(next(it), D)
    return L


def sym_from_upper(n, ints):
    """The symmetric integer matrix with upper triangle `ints` (row-major, i ≤ k)."""
    X = [[Fraction(0)] * n for _ in range(n)]
    it = iter(ints)
    for i in range(n):
        for k in range(i, n):
            X[i][k] = X[k][i] = Fraction(next(it))
    return X


def dominant(K) -> bool:
    """Every row: K_ii > Σ_{j≠i} (|K_ij| + |K_ji|)/2 (so xᵀKx > 0 for x ≠ 0)."""
    n = len(K)
    return all(K[i][i] > sum((abs(K[i][j]) + abs(K[j][i]) for j in range(n) if j != i),
                             Fraction(0)) / 2 for i in range(n))


def pd_ok(M, L) -> bool:
    """M ≻ 0, certified by the congruence K = L·M·Lᵀ (L unit lower triangular, so invertible)
    being strictly diagonally dominant."""
    return dominant(_mm(_mm(L, M), _tr(L)))


# ---------------------------------------------------------------- the Q enclosure

def jac_parts(J, n):
    """From the tube-pass Jacobian forms ((i, k) -> AF at scale D; a missing entry is 0):
    (Jc, [J_s], Jr, Jabs), exact: J_ik = Jc_ik + Σ_s ε_s·J_s,ik + ρ_ik, |ρ_ik| ≤ Jr_ik, and
    |J_ik| ≤ Jabs_ik."""
    Nt = max((len(f.a) for f in J.values()), default=0)
    Jc = [[Fraction(0)] * n for _ in range(n)]
    Jr = [[Fraction(0)] * n for _ in range(n)]
    Ja = [[Fraction(0)] * n for _ in range(n)]
    Js = [[[Fraction(0)] * n for _ in range(n)] for _ in range(Nt)]
    for (i, k), f in J.items():
        Jc[i][k] = Fraction(f.c, D)
        Jr[i][k] = Fraction(f.r, D)
        Ja[i][k] = Fraction(abs(f.c) + sum(abs(a) for a in f.a) + f.r, D)
        for s, a in enumerate(f.a):
            Js[s][i][k] = Fraction(a, D)
    return Jc, Js, Jr, Ja


def q_bounds(J, Cc, Cr, X, sigma, n):
    """(Qc, R): Q(J, C) − Qc lies entrywise in [−R, R] for every J in the forms and every C with
    |C − Cc| ≤ Cr entrywise. With E = C − Cc and P the forms' remainders:
      Qc = CcᵀX·Jc + (CcᵀX·Jc)ᵀ − 2σ·CcᵀX·Cc
      R  = Σ_s |CcᵀX·J_s + (CcᵀX·J_s)ᵀ|                       (symbols)
         + |CcᵀX|·Jr + (|CcᵀX|·Jr)ᵀ                            (remainders P)
         + Crᵀ·|X|·Jabs + (Crᵀ·|X|·Jabs)ᵀ                      (EᵀXJ + JᵀXE)
         + 2σ·(Crᵀ·|X·Cc| + |CcᵀX|·Cr + Crᵀ·|X|·Cr)           (σ terms with E)."""
    Jc, Js, Jr, Ja = jac_parts(J, n)
    Cc = [[Fraction(x) for x in r] for r in Cc]
    Cr = [[Fraction(x) for x in r] for r in Cr]
    sg = Fraction(*sigma) if isinstance(sigma, tuple) else Fraction(sigma)
    CX = _mm(_tr(Cc), X)
    Qc = _add(_sym(_mm(CX, Jc)), _scale(-2 * sg, _mm(CX, Cc)))
    R = [[Fraction(0)] * n for _ in range(n)]
    for Jsym in Js:
        R = _add(R, _abs(_sym(_mm(CX, Jsym))))
    aCX, aX = _abs(CX), _abs(X)
    R = _add(R, _sym(_mm(aCX, Jr)))
    R = _add(R, _sym(_mm(_mm(_tr(Cr), aX), Ja)))
    if sg:
        t = _add(_add(_mm(_tr(Cr), _abs(_mm(X, Cc))), _mm(aCX, Cr)), _mm(_mm(_tr(Cr), aX), Cr))
        R = _add(R, _scale(2 * sg, t))
    return Qc, R


def q_margin(Qc, R):
    """M = Qc − diag(d), d_i = Σ_k (R_ik + R_ki)/2: Q ⪰ M whenever |Q − Qc| ≤ R."""
    n = len(Qc)
    M = [list(r) for r in Qc]
    for i in range(n):
        M[i][i] -= sum((R[i][k] + R[k][i] for k in range(n)), Fraction(0)) / 2
    return M


# ---------------------------------------------------------------- leaf and cover

@dataclass
class YData:
    X: list        # n(n+1)/2 ints, upper triangle row-major
    LX: list       # n(n−1)/2 ints at scale D, strict lower triangle row-major
    LQ: list       # n(n−1)/2 ints at scale D


@dataclass
class StabLeafResult:
    ok: bool
    failed: str = ""
    reason: str = ""


def stab_structure(net, rg, y) -> str:
    """'' or the reason (failure `structure`): [spec.stab], n > 0, cox ≥ 0, the Y shapes."""
    n = len(net.nodes)
    if rg.stab is None:
        return "no [spec.stab]"
    if Fraction(*rg.stab.sigma) < 0:
        return "sigma < 0"
    if n == 0:
        return "no free node (n = 0)"
    for pol in ("n", "p"):
        if freq.cox_of(rg, pol) < 0:
            return f"cox of {pol} < 0"
    if y is None:
        return "no Y data"
    if (len(y.X) != n * (n + 1) // 2 or len(y.LX) != n * (n - 1) // 2
            or len(y.LQ) != n * (n - 1) // 2
            or not all(type(v) is int for v in (*y.X, *y.LX, *y.LQ))):
        return "Y data of the wrong shape"
    return ""


def stab_stages(net, rg, leaf, y, settings=None):
    """(X, Qc, R, M) of a leaf whose DC structure passes, or a str reason."""
    st = settings or check.Settings()
    why, syms = check.leaf_structure(net, rg, leaf, st)
    if why:
        return why
    N, pr, th = syms
    n = len(net.nodes)
    _ar, _X, J, _dev = check.tube_pass(net, rg, leaf, st, N, pr, th)
    Cc, Cr = freq.leaf_caps(net, rg, leaf)
    X = sym_from_upper(n, y.X)
    Qc, R = q_bounds(J, Cc, Cr, X, rg.stab.sigma, n)
    return X, Qc, R, q_margin(Qc, R)


@_pyref_entry
def check_stab_leaf(net, rg, leaf, y, settings=None, claim=None) -> StabLeafResult:
    """§19.4: the §6 DC leaf check (with the claim), the structure, X ≻ 0, then Q ≻ 0."""
    res = check.check_leaf(net, rg, leaf, settings or check.Settings(), claim=claim)
    if not res.ok:
        return StabLeafResult(False, res.failed, res.reason)
    why = stab_structure(net, rg, y)
    if why:
        return StabLeafResult(False, "structure", why)
    stg = stab_stages(net, rg, leaf, y, settings)
    if isinstance(stg, str):
        return StabLeafResult(False, "structure", stg)
    X, Qc, R, M = stg
    n = len(net.nodes)
    if not pd_ok(X, unit_lower(n, y.LX)):
        return StabLeafResult(False, "stab-x", "LX·X·LXᵀ not strictly diagonally dominant")
    if not pd_ok(M, unit_lower(n, y.LQ)):
        return StabLeafResult(False, "stab-q", "LQ·M·LQᵀ not strictly diagonally dominant")
    return StabLeafResult(True)


@_pyref_entry
def check_stab_cover(net, rg, tree, ys_by_path, base=None, settings=None, claim=None):
    """(ok, leaves, failures): every leaf of the DC cover with its Y data."""
    from . import cert
    import dataclasses
    ok, nl, fails = True, 0, []
    why = check.spec_signs(net, claim, rg) if claim is not None else ""
    if why:
        return False, 0, [("", "spec-signs", why)]
    for path, box, lf in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base):
        if box is None:
            ok = False
            fails.append((path, "cover", lf))
            continue
        leaf = dataclasses.replace(lf, box=box)
        res = check_stab_leaf(net, rg, leaf, ys_by_path.get(path), settings, claim)
        nl += 1
        if not res.ok:
            ok = False
            fails.append((path, res.failed, res.reason))
    return ok, nl, fails


# ---------------------------------------------------------------- NC6 text (§19.5)

def to_lean_stab_text(tree, ys_by_path, net, rg, base=None) -> str:
    """`NC6`: the `NC1` text with every leaf followed by "Y" X[n(n+1)/2] LX[n(n−1)/2]
    LQ[n(n−1)/2]."""
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    toks = vectors.to_lean_text(tree, net, rg, base).split()
    leaf_len = n + n * (m + 1) + n * n + n + nmos
    out, pos = [SMAGIC] + toks[1:4], [4]

    def walk(path):
        t = toks[pos[0]]
        if t == "S":
            out.extend(toks[pos[0]:pos[0] + 3])
            pos[0] += 3
            walk(path + "0")
            walk(path + "1")
            return
        out.extend(toks[pos[0]:pos[0] + 1 + leaf_len])
        pos[0] += 1 + leaf_len
        y = ys_by_path[path]
        out.append("Y")
        out.extend(str(v) for v in (*y.X, *y.LX, *y.LQ))

    walk("")
    assert pos[0] == len(toks)
    return " ".join(out)


def parse_stab_text(s: str):
    """(plain DC tree as vectors.parse_lean_text returns it, Y data by leaf path) of an `NC6`
    text, or None if malformed (numbers as §8.1)."""
    toks = [t for t in "".join(" " if ch in vectors.WHITESPACE else ch for ch in s).split(" ")
            if t]
    if len(toks) < 4 or toks[0] != SMAGIC:
        return None
    dims = [vectors._dec(x, nat=True) for x in toks[1:4]]
    if None in dims:
        return None
    n, m, nmos = dims
    leaf_len = n + n * (m + 1) + n * n + n + nmos
    ylen = n * (n + 1) // 2 + n * (n - 1)
    out, ys, pos = [], {}, [4]

    def walk(path, depth):
        if pos[0] >= len(toks) or depth > vectors.MAX_SPLITS:
            return False
        t = toks[pos[0]]
        if t == "S":
            out.extend(toks[pos[0]:pos[0] + 3])
            pos[0] += 3
            return walk(path + "0", depth + 1) and walk(path + "1", depth + 1)
        if t != "L" or pos[0] + 1 + leaf_len + 1 + ylen > len(toks):
            return False
        out.extend(toks[pos[0]:pos[0] + 1 + leaf_len])
        pos[0] += 1 + leaf_len
        if toks[pos[0]] != "Y":
            return False
        vals = [vectors._dec(v) for v in toks[pos[0] + 1:pos[0] + 1 + ylen]]
        if None in vals:
            return False
        a, b = n * (n + 1) // 2, n * (n - 1) // 2
        ys[path] = YData(vals[:a], vals[a:a + b], vals[a + b:])
        pos[0] += 1 + ylen
        return True

    if not walk("", 0) or pos[0] != len(toks):
        return None
    t = vectors.parse_lean_text(" ".join([vectors.MAGIC] + toks[1:4] + out))
    return None if t is None else (t, ys)


@_pyref_entry
def py_stab_verdict(net, rg, text, claim):
    """(ok, reason) of the whole `NC6` certificate under the reference check."""
    from . import routing as _routing
    _routing.require_reference("py_stab_verdict")
    pt = parse_stab_text(text)
    if pt is None:
        return False, "parse"
    tree = vectors.plain_to_tree(pt[0], rg.param_names, [e.name for e in net.mos])
    ok, nl, fails = check_stab_cover(net, rg, tree, pt[1], claim=claim)
    return ok, ("" if ok else f"{len(fails)} of {nl} leaves fail: {fails[:3]}")


# ---------------------------------------------------------------- producer (untrusted)

def _flt(A):
    import numpy as np
    return np.array([[float(x) for x in r] for r in A])


def _ldl_inv_ints(M):
    """Strict lower entries (scale D) of L⁻¹ for the float LDL factorisation M = L·D·Lᵀ, or
    None if a pivot is not positive."""
    import numpy as np
    n = len(M)
    A = np.array(M, dtype=float)
    L = np.eye(n)
    d = np.zeros(n)
    for j in range(n):
        d[j] = A[j, j] - sum(L[j, k] ** 2 * d[k] for k in range(j))
        if not d[j] > 0:
            return None
        for i in range(j + 1, n):
            L[i, j] = (A[i, j] - sum(L[i, k] * L[j, k] * d[k] for k in range(j))) / d[j]
    Li = np.linalg.inv(L)
    return [int(round(Li[i, k] * D)) for i in range(n) for k in range(i)]


def make_y(net, rg, leaf, settings=None, xmax=10 ** 15):
    """A Y certificate for the leaf (floats, untrusted), or None. X from the Lyapunov
    equation (A + σI)ᵀP + P(A + σI) = −I with A = −Cc⁻¹Jc at the forms' centre, then
    X = Cc⁻ᵀ·P·Cc⁻¹ (so Q − 2σ·CᵀXC = I at the centre), scaled to max |X_ij| ≈ xmax."""
    import numpy as np
    from scipy.linalg import solve_continuous_lyapunov
    st = settings or check.Settings()
    why, syms = check.leaf_structure(net, rg, leaf, st)
    if why:
        return None
    N, pr, th = syms
    n = len(net.nodes)
    _ar, _X, J, _dev = check.tube_pass(net, rg, leaf, st, N, pr, th)
    Jc = np.zeros((n, n))
    for (i, k), f in J.items():
        Jc[i, k] = f.c / D
    Cc, _Cr = freq.leaf_caps(net, rg, leaf)
    C0 = _flt(Cc)
    sg = float(Fraction(*rg.stab.sigma))
    try:
        Ci = np.linalg.inv(C0)
        A = -Ci @ Jc + sg * np.eye(n)
        P = solve_continuous_lyapunov(A.T, -np.eye(n))
    except (np.linalg.LinAlgError, ValueError):
        return None
    Xf = Ci.T @ ((P + P.T) / 2) @ Ci
    Xf = Xf * (xmax / np.abs(Xf).max())
    Xi = [int(round(Xf[i, k])) for i in range(n) for k in range(i, n)]
    X = sym_from_upper(n, Xi)
    lx = _ldl_inv_ints(_flt(X))
    if lx is None:
        return None
    Qc, R = q_bounds(J, Cc, _Cr, X, rg.stab.sigma, n)
    lq = _ldl_inv_ints(_flt(q_margin(Qc, R)))
    if lq is None:
        return None
    return YData(Xi, lx, lq)


def _margin_score(net, rg, leaf, settings=None):
    """λ_min of the diagonally normalised M for the producer's X (floats; larger is better),
    or −inf."""
    import numpy as np
    y = _x_only(net, rg, leaf, settings)
    if y is None:
        return float("-inf")
    X, Qc, R = y
    M = _flt(q_margin(Qc, R))
    dq = np.sqrt(np.abs(np.diag(_flt(Qc))))
    if not dq.all():
        return float("-inf")
    return float(np.linalg.eigvalsh(M / np.outer(dq, dq)).min())


def _x_only(net, rg, leaf, settings=None, xmax=10 ** 15):
    import numpy as np
    from scipy.linalg import solve_continuous_lyapunov
    st = settings or check.Settings()
    why, syms = check.leaf_structure(net, rg, leaf, st)
    if why:
        return None
    N, pr, th = syms
    n = len(net.nodes)
    _ar, _X, J, _dev = check.tube_pass(net, rg, leaf, st, N, pr, th)
    Jc = np.zeros((n, n))
    for (i, k), f in J.items():
        Jc[i, k] = f.c / D
    Cc, Cr = freq.leaf_caps(net, rg, leaf)
    sg = float(Fraction(*rg.stab.sigma))
    try:
        Ci = np.linalg.inv(_flt(Cc))
        P = solve_continuous_lyapunov((-Ci @ Jc + sg * np.eye(n)).T, -np.eye(n))
    except (np.linalg.LinAlgError, ValueError):
        return None
    Xf = Ci.T @ ((P + P.T) / 2) @ Ci
    Xf = Xf * (xmax / np.abs(Xf).max())
    X = sym_from_upper(n, [int(round(Xf[i, k])) for i in range(n) for k in range(i, n)])
    return (X, *q_bounds(J, Cc, Cr, X, rg.stab.sigma, n))


def refine(net, rg, tree, settings=None, max_depth=8, log=print, ckpt=None, ckpt_every=60.0,
           extra=None, extras=None):
    """(tree, ys_by_path, failures): every leaf of the in-memory DC tree (leaves `{"leaf":
    Leaf}` with boxes filled in, splits `{"split", "lo", "hi"}`) with a Y certificate; a leaf
    without one is split at the midpoint of the parameter whose halves have the best worst
    margin (each half a fresh DC leaf from search.make_leaf), up to max_depth levels.
    `ckpt`: a file to which every refined leaf of the input tree (its subtree, Ys and
    failures) is written at most every `ckpt_every` seconds and at the end; a run given the
    same file resumes, reusing those leaves (the caller keeps net, ranges and σ the same).
    `extra(leaf, y)`: a further per-leaf producer (e.g. bandwidth slices) run after the Y check;
    None counts as a failure (the leaf is split), a value is stored in `extras[path]`."""
    import os
    import pickle
    import time
    from . import search
    ys, fails = {}, []
    done = {}
    ctx = search.Ctx(net, rg, check.DEFAULT_RULE)   # one context: one checker process

    def y_ok(leaf, y):
        """The leaf's Y check: LEAF stab of the Lean checker executable (the DC check, the
        structure, X ≻ 0, Q ≻ 0; §19.4)."""
        text = to_lean_stab_text({"leaf": leaf}, {"": y}, net, rg)
        return search.lean_gate(ctx).check_leaf_text("stab", leaf.box, text)[0]

    if ckpt and os.path.exists(ckpt):
        with open(ckpt, "rb") as f:
            done = pickle.load(f)
        log(f"resume: {len(done)} refined leaves from {ckpt}")
    last = [time.time()]

    def save(force=False):
        if ckpt and (force or time.time() - last[0] >= ckpt_every):
            tmp = ckpt + ".tmp"
            with open(tmp, "wb") as f:
                pickle.dump(done, f)
            os.replace(tmp, ckpt)
            last[0] = time.time()

    def go(t, box, path, depth):
        if ckpt and depth == 0 and "leaf" in t:
            if path in done:
                sub, y_sub, f_sub = done[path][:3]
                ys.update(y_sub)
                fails.extend(f_sub)
                if extras is not None and len(done[path]) > 3:
                    extras.update(done[path][3])
                return sub
            n_f = len(fails)
            before = set(ys)
            ex_before = set(extras) if extras is not None else set()
            sub = go1(t, box, path, depth)
            done[path] = (sub, {k: v for k, v in ys.items() if k not in before}, fails[n_f:],
                          {k: v for k, v in (extras or {}).items() if k not in ex_before})
            save()
            return sub
        return go1(t, box, path, depth)

    def go1(t, box, path, depth):
        if "leaf" not in t:
            j = rg.param_names.index(t["split"]["param"])
            at = t["split"]["at"]
            b1 = list(box); b1[j] = (box[j][0], at)
            b2 = list(box); b2[j] = (at, box[j][1])
            return {"split": t["split"], "lo": go(t["lo"], b1, path + "0", depth),
                    "hi": go(t["hi"], b2, path + "1", depth)}
        leaf = replace(t["leaf"], box=list(box))
        y = make_y(net, rg, leaf, settings)
        if y is not None and y_ok(leaf, y):
            e = extra(leaf, y) if extra is not None else True
            if e is not None:
                ys[path] = y
                if extra is not None:
                    extras[path] = e
                return {"leaf": leaf}
        if depth >= max_depth:
            fails.append(path)
            return {"leaf": leaf}
        best = None
        for j, (lo, hi) in enumerate(box):
            if hi - lo < 2:
                continue
            at = (lo + hi) // 2
            halves = []
            for b in ((lo, at), (at, hi)):
                bb = list(box); bb[j] = b
                lf, _info = search.try_box(ctx, bb, None)
                halves.append(lf)
            if None in halves:
                continue
            sc = min(_margin_score(net, rg, h, settings) for h in halves)
            if best is None or sc > best[0]:
                best = (sc, j, at, halves)
        if best is None:
            fails.append(path)
            return {"leaf": leaf}
        _sc, j, at, (h1, h2) = best
        log(f"split {path} at {rg.param_names[j]} (worst half margin {_sc:.3f})")
        return {"split": {"param": rg.param_names[j], "at": at},
                "lo": go({"leaf": h1}, h1.box, path + "0", depth + 1),
                "hi": go({"leaf": h2}, h2.box, path + "1", depth + 1)}

    try:
        out = go(tree, check.root_box(net, rg), "", 0)
    finally:
        search.close_gates()            # the checker process of ctx
    save(force=True)
    return out, ys, fails
