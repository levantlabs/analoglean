"""
certgen.py — reusable Handelman certificate generator.

Given a polynomial P (sympy) and a box {var: (lo, hi)}, find nonnegative rational
weights c_k such that  P = sum_k c_k * prod(edge distances)  EXACTLY, then emit a
Lean theorem (over ℝ, Mathlib) whose proof is: each term >= 0 from the box, and
`linear_combination` checks the
identity. The solver is untrusted; Lean re-checks everything.

usage (from Python):
    from certgen import certify
    lean_src = certify(P, box, deg, thm_name, lean_names, concl)
"""
import itertools, sympy as sp, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog


def _lit(q):
    q = Fr(q)
    return f"({q.numerator}/{q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"


def certify(P, box, deg, thm_name, lean_names, concl, prelude=""):
    V = list(box)
    lo = {v: sp.Rational(box[v][0]) for v in V}
    hi = {v: sp.Rational(box[v][1]) for v in V}
    U = [sp.Symbol("u_%d" % i) for i in range(len(V))]
    Pu = sp.Poly(sp.expand(P.subs({v: lo[v] + (hi[v] - lo[v]) * u for v, u in zip(V, U)})), *U)
    scale = max(abs(c) for c in Pu.coeffs())
    facs = []
    for u in U:
        facs += [u, 1 - u]
    cols = [c for d in range(deg + 1) for c in itertools.combinations_with_replacement(range(len(facs)), d)]
    polys = []
    for c in cols:
        e = sp.Integer(1)
        for i in c:
            e *= facs[i]
        polys.append(sp.Poly(sp.expand(e), *U).as_dict())
    mons = sorted(set(m for p in polys for m in p) | set(Pu.as_dict()))
    idx = {m: i for i, m in enumerate(mons)}
    A = np.zeros((len(mons), len(cols)))
    for j, p in enumerate(polys):
        for m, c in p.items():
            A[idx[m], j] = float(c)
    b = np.zeros(len(mons))
    for m, c in Pu.as_dict().items():
        b[idx[m]] = float(c / scale)
    res = linprog(np.ones(len(cols)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
    if res.status != 0:
        raise RuntimeError("no certificate at this degree: " + res.message)
    supp = [j for j in range(len(cols)) if res.x[j] > 1e-10]
    # exact re-solve on the support
    rows = [[Fr(int(polys[j].get(m, 0))) for j in supp] for m in mons]
    rhs = []
    for m in mons:
        q = sp.Rational(Pu.as_dict().get(m, 0) / scale)
        rhs.append(Fr(int(q.p), int(q.q)))
    n = len(supp)
    M = [r + [x] for r, x in zip(rows, rhs)]
    r = 0
    piv = []
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * bb for a, bb in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    if not all(all(v == 0 for v in M[i]) for i in range(r, len(M))) or len(piv) != n:
        raise RuntimeError("exact re-solve failed")
    sol = [M[i][-1] for i in range(n)]
    if any(s < 0 for s in sol):
        raise RuntimeError("negative weight after exact solve")
    # ---- emit Lean
    sc = Fr(int(sp.Rational(scale).p), int(sp.Rational(scale).q))
    lf = []
    for v in V:
        nm = lean_names[v]
        lf.append((f"({nm} - {_lit(box[v][0])})", f"hlo_{nm}", Fr(box[v][1]) - Fr(box[v][0])))
        lf.append((f"({_lit(box[v][1])} - {nm})", f"hhi_{nm}", Fr(box[v][1]) - Fr(box[v][0])))
    L = [f"/-- Generated Handelman certificate: {n} terms, degree ≤ {deg}, exact rationals. -/"]
    L.append(f"theorem {thm_name} ({' '.join(lean_names[v] for v in V)} : ℝ)")
    for v in V:
        nm = lean_names[v]
        L.append(f"    (b_{nm} : {_lit(box[v][0])} ≤ {nm} ∧ {nm} ≤ {_lit(box[v][1])})")
    L.append(f"    : {concl} := by")
    if prelude:
        L.append("  " + prelude)
    for v in V:
        nm = lean_names[v]
        L.append(f"  have hlo_{nm} : 0 ≤ {lf[V.index(v)*2][0]} := by grind")
        L.append(f"  have hhi_{nm} : 0 ≤ {lf[V.index(v)*2+1][0]} := by grind")
    for k, (coef, j) in enumerate(zip(sol, supp)):
        W = Fr(1)
        for i in cols[j]:
            W *= lf[i][2]
        d = coef * sc / W
        expr = _lit(d)
        prf = f"(show (0:ℝ) ≤ {_lit(d)} by grind)"
        for i in cols[j]:
            expr = f"({expr} * {lf[i][0]})"
            prf = f"(mul_nonneg {prf} {lf[i][1]})"
        L.append(f"  have hc{k} : 0 ≤ {expr} := {prf}")
    L.append("  linear_combination " + " + ".join(f"hc{k}" for k in range(n)))
    return "\n".join(L) + "\n", n
