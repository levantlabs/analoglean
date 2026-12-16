"""Closed-loop bandwidth and peaking (spec §20): the `NC7` text, a producer, and the
DEPRECATED Python integer mirror of `NetCheck.Dev.checkBWCert` (NetCheck/Dev/BW.lean; decides
nothing, the Lean checker executable is the gate, pyref.py).

Per leaf: the §19 leaf check (stab.check_stab_leaf), the slice lists, the source-coupling box
(`cu_cr`, Lean `Dev.cuCR`), then every ω slice (`freq.slice_system` with the S2 box = `sliceA2`,
right-hand side `sliceB` plus `cuOmega`) and every μ slice (`freq.mu_slice_system` = `muA2`,
`muB` plus `cuMu`), each enclosed by `freq.pm_encl` after Gauss–Jordan on its own centre
matrix; the verdicts on (ℓ, h) (`mag_lh`, Lean `BW.magLH`) at scale D².
"""
from .pyref import entry as _pyref_entry   # DEPRECATED Python checker (pyref.py)
import dataclasses
from dataclasses import dataclass
from fractions import Fraction

from . import affine, check, freq, gain as _gain, ranges as _ranges, stab, vectors
from .affine import AF
from .fixed import D, ceil_div

WMAGIC = "NC7"


# ------------------------------------------------------------------ structure (§20.2)

def structure(net, rg) -> str:
    """'' or the reason: the cover's structure items beyond §19's (`checkCoverBW`)."""
    w = rg.bw
    if w is None or rg.stab is None:
        return "no [spec.bw] with [spec.stab]"
    if check.plain_vals(net, rg):
        return check.plain_vals(net, rg)
    if w.out not in net.nodes:
        return f"spec.bw.out: {w.out!r} is not an unknown node"
    fn, fd = w.f
    if not fn > 0:
        return "f must be positive"
    a, b = Fraction(*w.a), Fraction(*w.b)
    if not (0 < a <= 1):
        return "a must satisfy 0 < a <= 1"
    if not b >= 1:
        return "b must be >= 1"
    # bwSrcOk: a ranged source used by exactly one rail or current source (extUses = 1), not a
    # ranged λ0 (lamExt), not a parameter of the device model (modelFree)
    if w.source not in rg.sources:
        return f"spec.bw.source: {w.source} is not a ranged source"
    if w.source in _ranges.LAMBDA_NAMES.values():
        return f"spec.bw.source: {w.source} is a ranged lambda0, not a source"
    if w.source in rg.model_exts.values():
        return f"spec.bw.source: {w.source} is a model parameter, not a source"
    els = [e for e in net.elements if e.name == w.source and e.kind in ("V", "I")]
    if len(els) != 1:
        return f"spec.bw.source: {w.source} must be exactly one V or I element of the deck"
    return freq.cap_fields(net, rg)


# ------------------------------------------------------------------ the system (§20.3)

def leaf_system(net, rg, leaf, settings=None):
    """(M, r, Lt): the unbroken tube jac and srcR of the source (as gain form 2)."""
    st = settings or check.Settings()
    why, syms = check.leaf_structure(net, rg, leaf, st)
    if why:
        return why
    N, pr, th = syms
    ar, X, J, dev = check.tube_pass(net, rg, leaf, st, N, pr, th)
    g = _ranges.GainSpec(kind="transfer", src=rg.bw.source, out=rg.bw.out, dev=None,
                         inverting=False, min=(1, 1))
    rg2 = dataclasses.replace(rg, gain=g)
    M, r, _s, _o = _gain.leaf_system(net, rg2, leaf, ar, J, dev, pr, th)
    return M, r, ar.Nt


def cu_cr(net, rg, regions):
    """(cuc, cur): n exact µF Fractions each (Lean `Dev.cuCR`): over the capacitors of
    `freq.two_terminal_caps` (= `capsR`, same tags), Σ 10⁶·c·(w_a(i) − w_b(i))·(ρ_a − ρ_b) and
    Σ 10⁶·r·|w_a(i) − w_b(i)|·|ρ_a − ρ_b|, ρ = 1 on the rail driven by the source."""
    n = len(net.nodes)
    src = rg.bw.source
    rail = {e.terminals[0] for e in net.elements if e.kind == "V" and e.name == src}
    cuc, cur = [Fraction(0)] * n, [Fraction(0)] * n
    for a, b, c, r in freq.two_terminal_caps(net, rg, regions):
        rho = (1 if a in rail else 0) - (1 if b in rail else 0)
        if not rho:
            continue
        for i, nd in enumerate(net.nodes):
            w = (1 if a == nd else 0) - (1 if b == nd else 0)
            if w:
                cuc[i] += 10 ** 6 * c * w * rho
                cur[i] += 10 ** 6 * r * abs(w) * abs(rho)
    return cuc, cur


def _with_rows(b, rows):
    """b (dense forms) with the listed (row, form) entries in place of its zero rows."""
    b = list(b)
    for i, f in rows:
        if b[i].c or any(b[i].a) or b[i].r:
            raise AssertionError("cu row over a nonzero right-hand-side entry")
        b[i] = f
    return b


def cu_omega(n, Lt, cuc, cur, wa, wb):
    """`BW.cuOmega`: (n + i, neg W) for every i with cuc_i or cur_i nonzero."""
    Nt = Lt + 1
    wc, wr = Fraction(wa + wb, 2), Fraction(wb - wa, 2)
    out = []
    for i in range(n):
        c, cr = Fraction(cuc[i]), Fraction(cur[i])
        if c == 0 and cr == 0:
            continue
        W = affine.add(freq._qc(wc * c, Nt), freq._qw(wr * c, Lt, Nt))
        if cr:
            W = AF(W.c, W.a, W.r + ceil_div(wb * cr.numerator * D, cr.denominator))
        out.append((n + i, affine.neg(W)))
    return out


def cu_mu(n, Lt, cuc, cur):
    """`BW.cuMu`: (i, neg W), W = qc(cuc_i), remainder + ⌈cur_i·D⌉."""
    Nt = Lt + 1
    out = []
    for i in range(n):
        c, cr = Fraction(cuc[i]), Fraction(cur[i])
        if c == 0 and cr == 0:
            continue
        W = freq._qc(c, Nt)
        if cr:
            W = AF(W.c, W.a, W.r + ceil_div(cr.numerator * D, cr.denominator))
        out.append((i, affine.neg(W)))
    return out


def _iabs(x):
    return -x if x < 0 else x


def mag_lh(n, o, x, u):
    """`BW.magLH`: (ℓ, h) at scale D²."""
    dr, di = freq._dist(x[o], u[o]), freq._dist(x[n + o], u[n + o])
    hr, hi = _iabs(x[o]) + u[o], _iabs(x[n + o]) + u[n + o]
    return dr * dr + di * di, hr * hr + hi * hi


def slice_mag(A, bv, Nt, m2, n, o):
    """`BW.sliceMag`: (ℓ, h) or None (preconditioner or tube failure)."""
    Ac = [[A[(i, k)].c if (i, k) in A else 0 for k in range(m2)] for i in range(m2)]
    K = freq.gauss_jordan(Ac)
    if K is None:
        return None
    B2, _ = check.bound_B(freq._Ar(Nt), A, K, m2)
    xu = freq.pm_encl(A, bv, Nt, m2, K, B2)
    if xu is None:
        return None
    return mag_lh(n, o, *xu)


def omega_mag(M, r, Cc, Cr, cuc, cur, n, Lt, o, wa, wb):
    A, b, Nt = freq.slice_system(M, r, Cc, n, Lt, wa, wb, Cr)
    return slice_mag(A, _with_rows(b, cu_omega(n, Lt, cuc, cur, wa, wb)), Nt, 2 * n, n, o)


def mu_mag(M, r, Cc, Cr, cuc, cur, n, Lt, o, ma, mb):
    A, b, Nt = freq.mu_slice_system(M, r, Cc, n, Lt, ma, mb, Cr)
    return slice_mag(A, _with_rows(b, cu_mu(n, Lt, cuc, cur)), Nt, 2 * n, n, o)


def band_ok(a, h0, l):
    an, ad = a
    return an * an * h0 <= ad * ad * l


def peak_ok(b, l0, h):
    bn, bd = b
    return bd * bd * h <= bn * bn * l0


def in_band_prefix(f, wa) -> bool:
    """`inUgfPrefix f wa`: the slice starting at wa starts below 2·3.1416·f."""
    fn, fd = f
    return wa * freq.PI_HI[1] * fd < 2 * freq.PI_HI[0] * fn


# ------------------------------------------------------------------ the leaf (§20.4)

@dataclass
class BwLeafResult:
    ok: bool
    failed: str = ""
    reason: str = ""
    slice: int = None
    l0: int = None
    h0: int = None
    mags: list = None             # [(kind, a, b, (ℓ, h) or None)] of every slice checked


def bw_stage(net, rg, leaf, ws, mus, settings=None, all_slices=False) -> BwLeafResult:
    """Steps 2–6 of §20.4 (after the §19 leaf check)."""
    why = freq.slices_ok(ws, rg.bw.f) or freq.pm_slices_ok(ws, mus)
    if why:
        return BwLeafResult(False, "bw-slices", why)
    sysm = leaf_system(net, rg, leaf, settings)
    if isinstance(sysm, str):
        return BwLeafResult(False, "structure", sysm)
    M, r, Nt = sysm
    Lt = Nt
    n, o = len(net.nodes), net.nodes.index(rg.bw.out)
    Cc, Cr = freq.leaf_caps(net, rg, leaf)
    cuc, cur = cu_cr(net, rg, leaf.regions)
    w = rg.bw
    res = BwLeafResult(False, mags=[])
    first = True
    ends = [0] + list(ws)
    for k, (wa, wb) in enumerate(zip(ends, ends[1:])):
        lh = omega_mag(M, r, Cc, Cr, cuc, cur, n, Lt, o, wa, wb)
        res.mags.append(("omega", wa, wb, lh))
        if lh is None:
            res.failed, res.reason, res.slice = "bw-encl", f"omega slice [{wa}, {wb}]", k
            if not all_slices:
                return res
            continue
        if first:
            res.l0, res.h0 = lh
            first = False
            if not res.l0 > 0:
                res.failed, res.reason, res.slice = "bw-z0", "the DC transfer may be 0", k
                return res
        if in_band_prefix(w.f, wa) and not band_ok(w.a, res.h0, lh[0]):
            if not res.failed:
                res.failed, res.reason, res.slice = "bw-band", f"omega slice [{wa}, {wb}]", k
            if not all_slices:
                return res
        if not peak_ok(w.b, res.l0, lh[1]):
            if not res.failed:
                res.failed, res.reason, res.slice = "bw-peak", f"omega slice [{wa}, {wb}]", k
            if not all_slices:
                return res
    if res.l0 is None:
        return res
    ends = [0] + list(mus)
    for k, (ma, mb) in enumerate(zip(ends, ends[1:])):
        lh = mu_mag(M, r, Cc, Cr, cuc, cur, n, Lt, o, ma, mb)
        res.mags.append(("mu", ma, mb, lh))
        if lh is None or not peak_ok(w.b, res.l0, lh[1]):
            if not res.failed:
                res.failed = "bw-encl" if lh is None else "bw-peak"
                res.reason, res.slice = f"mu slice [{ma}, {mb}]", len(ws) + k
            if not all_slices:
                return res
    res.ok = not res.failed
    return res


@_pyref_entry
def check_bw_leaf(net, rg, leaf, y, ws, mus, settings=None, claim=None) -> BwLeafResult:
    sres = stab.check_stab_leaf(net, rg, leaf, y, settings, claim=claim)
    if not sres.ok:
        return BwLeafResult(False, sres.failed, sres.reason)
    return bw_stage(net, rg, leaf, ws, mus, settings)


@_pyref_entry
def check_bw_cover(net, rg, tree, ys_by_path, slices_by_path, base=None, settings=None,
                   claim=None):
    """(ok, leaves, failures)."""
    from . import cert
    why = structure(net, rg)
    if why:
        return False, 0, [("", "structure", why)]
    if claim is not None:
        why = check.spec_signs(net, claim, rg)
        if why:
            return False, 0, [("", "spec-signs", why)]
    ok, nl, fails = True, 0, []
    for path, box, lf in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base):
        if box is None:
            ok = False
            fails.append((path, "cover", lf))
            continue
        leaf = dataclasses.replace(lf, box=box)
        ws, mus = slices_by_path.get(path, ([], []))
        res = check_bw_leaf(net, rg, leaf, ys_by_path.get(path), ws, mus, settings, claim)
        nl += 1
        if not res.ok:
            ok = False
            fails.append((path, res.failed, res.reason))
    return ok, nl, fails


# ------------------------------------------------------------------ NC7 text (§20.5)

def to_lean_bw_text(tree, ys_by_path, slices_by_path, net, rg, base=None) -> str:
    """`NC7`: the `NC6` text with every leaf's Y block followed by "W" m ω… "U" k μ…."""
    toks = stab.to_lean_stab_text(tree, ys_by_path, net, rg, base).split()
    n, m, nmos = len(net.nodes), len(rg.param_names), len(net.mos)
    leaf_len = n + n * (m + 1) + n * n + n + nmos
    ylen = 1 + n * (n + 1) // 2 + n * (n - 1)
    out, pos = [WMAGIC] + toks[1:4], [4]

    def walk(path):
        if toks[pos[0]] == "S":
            out.extend(toks[pos[0]:pos[0] + 3])
            pos[0] += 3
            walk(path + "0")
            walk(path + "1")
            return
        k = 1 + leaf_len + ylen
        out.extend(toks[pos[0]:pos[0] + k])
        pos[0] += k
        ws, mus = slices_by_path[path]
        out.extend(["W", str(len(ws))] + [str(w) for w in ws])
        out.extend(["U", str(len(mus))] + [str(v) for v in mus])

    walk("")
    assert pos[0] == len(toks)
    return " ".join(out)


def parse_bw_text(s: str):
    """(plain DC tree, Y by path, (ws, mus) by path) of an `NC7` text, or None."""
    toks = [t for t in "".join(" " if ch in vectors.WHITESPACE else ch for ch in s).split(" ")
            if t]
    if len(toks) < 4 or toks[0] != WMAGIC:
        return None
    dims = [vectors._dec(x, nat=True) for x in toks[1:4]]
    if None in dims:
        return None
    n, m, nmos = dims
    leaf_len = n + n * (m + 1) + n * n + n + nmos
    ylen = n * (n + 1) // 2 + n * (n - 1)
    out, sl, pos = [], {}, [4]

    def nat_list(tag):
        if pos[0] >= len(toks) or toks[pos[0]] != tag:
            return None
        k = vectors._dec(toks[pos[0] + 1], nat=True) if pos[0] + 1 < len(toks) else None
        if k is None or pos[0] + 2 + k > len(toks):
            return None
        vals = [vectors._dec(v, nat=True) for v in toks[pos[0] + 2:pos[0] + 2 + k]]
        if None in vals:
            return None
        pos[0] += 2 + k
        return vals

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
        out.extend(toks[pos[0]:pos[0] + 1 + leaf_len + 1 + ylen])
        pos[0] += 1 + leaf_len + 1 + ylen
        ws = nat_list("W")
        if ws is None:
            return False
        mus = nat_list("U")
        if mus is None:
            return False
        sl[path] = (ws, mus)
        return True

    if not walk("", 0) or pos[0] != len(toks):
        return None
    st = stab.parse_stab_text(" ".join([stab.SMAGIC] + toks[1:4] + out))
    if st is None:
        return None
    return st[0], st[1], sl


@_pyref_entry
def py_bw_verdict(net, rg, text, claim):
    from . import routing as _routing
    _routing.require_reference("py_bw_verdict")
    pt = parse_bw_text(text)
    if pt is None:
        return False, "parse"
    tree = vectors.plain_to_tree(pt[0], rg.param_names, [e.name for e in net.mos])
    ok, nl, fails = check_bw_cover(net, rg, tree, pt[1], pt[2], claim=claim)
    return ok, ("" if ok else f"{len(fails)} of {nl} leaves fail: {fails[:3]}")


# ------------------------------------------------------------------ producer (untrusted)

def default_slices():
    """The slice lists that pass ota5_unity_cl at σ = 10⁸ (a hand certificate):
    ω = 10³, 10⁶, 5·10⁶ … 4·10⁸ (step 5·10⁶), 5, 6, 8·10⁸, 10⁹, 2, 5·10⁹, 10¹⁰; μ = 10⁵."""
    ws = [1000, 10 ** 6] + list(range(5 * 10 ** 6, 4 * 10 ** 8 + 1, 5 * 10 ** 6)) + \
        [5 * 10 ** 8, 6 * 10 ** 8, 8 * 10 ** 8, 10 ** 9, 2 * 10 ** 9, 5 * 10 ** 9, 10 ** 10]
    return ws, [10 ** 5]


def refine_slices(net, rg, leaf, ws, mus, settings=None, max_rounds=6):
    """(ws, mus) with failing slices halved (ω: midpoint; μ: midpoint), up to max_rounds rounds;
    or None. The first ω slice is halved toward 0 when the z₀ rectangle (ℓ₀, h₀) is loose."""
    for _ in range(max_rounds):
        res = bw_stage(net, rg, leaf, ws, mus, settings)
        if res.ok:
            return ws, mus
        if res.failed in ("bw-slices", "structure", "bw-z0") or res.slice is None:
            return None
        k = res.slice
        if k < len(ws):
            ends = [0] + list(ws)
            wa, wb = ends[k], ends[k + 1]
            if wb - wa < 2:
                return None
            ws = sorted(set(ws + [(wa + wb) // 2]))
            if res.failed == "bw-peak" and k > 0 and ws[0] > 1:
                ws = sorted(set(ws + [ws[0] // 2]))      # a tighter z₀
        else:
            k -= len(ws)
            ends = [0] + list(mus)
            ma, mb = ends[k], ends[k + 1]
            if mb - ma < 2:
                return None
            mus = sorted(set(mus + [(ma + mb) // 2]))
    return None


def slices_for_cover(net, rg, tree, ys, base=None, settings=None, log=print):
    """({path: (ws, mus)}, failing paths): per leaf of a stability cover, the default lists
    refined by `refine_slices`."""
    from . import cert
    out, fails = {}, []
    ws0, mus0 = default_slices()
    for path, box, lf in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base):
        leaf = dataclasses.replace(lf, box=box)
        r = refine_slices(net, rg, leaf, list(ws0), list(mus0), settings)
        if r is None:
            fails.append(path)
            log(f"  leaf {path or 'root'}: no slice lists pass")
            continue
        out[path] = r
    return out, fails


def make_bw_cover(net, rg, tree, settings=None, log=print, ckpt=None, max_depth=8):
    """(tree, ys, slices, fails): stab.refine with the slice producer as its per-leaf extra; a
    leaf whose slices do not pass (e.g. the per-leaf spread of z₀ against b) is split."""
    ws0, mus0 = default_slices()
    extras = {}

    def extra(leaf, y):
        return refine_slices(net, rg, leaf, list(ws0), list(mus0), settings)
    tree2, ys, fails = stab.refine(net, rg, tree, settings, max_depth=max_depth, log=log,
                                   ckpt=ckpt, extra=extra, extras=extras)
    return tree2, ys, extras, fails
