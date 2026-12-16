"""DEPRECATED generator of the Python integer checker's vectors (gen/net/pyref_gen/__init__.py).

Conformance vectors for the phase-margin checker (spec §13.11; `NetCheck/FreqPM.lean`):
`vectors.py freqpm`. Every value is the Python reference's (`gen/net/freq.py`); the cover comes
from the reference gain search and the PM producer (`freq_search.produce_pm`), run here."""
import dataclasses
import os
from fractions import Fraction

from .. import cert, check, freq as _freq, freq_search as _fs, netlist as _netlist
from .. import ranges as _ranges, search as _search
from ..affine import AF
from ..fixed import D
from .. import vectors as V

PM_CIRCUIT = ("Miller", "miller2_unity", "miller2_unity_pm_cox", (25, 26))
PM_WE = 63 * 10**9          # ω_m target of the producer (rad/s), as the measurements


def _rg_slice(rgname, t_slice):
    rg = _ranges.load(os.path.join(V.ROOT, "specs", "net", rgname + ".toml"))
    lo, hi = (Fraction(v) + _ranges.KELVIN for v in t_slice)
    return dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                               t_hi=(hi.numerator, hi.denominator))


def load_pm_certified(deck, rgname, t_slice, work):
    """(net, rg, tree, slices, claim): gain cover by the reference search (jobs 1, cached as
    work/<tag>/cert.json), (ω, μ) lists by the PM producer, the claim of its gain cover."""
    rg = _rg_slice(rgname, t_slice)
    net = _netlist.load(os.path.join(V.ROOT, "specs", "net", deck + ".sp"), models=rg.models)
    _netlist.validate_ranges(net, rg)
    d = os.path.join(work, f"{rgname}_{t_slice[0]}_{t_slice[1]}")
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "cert.json")
    if not os.path.exists(path):
        tree, st, _ = _search.build(net, rg, jobs=1, log=lambda s: None,
                                    ckpt_dir=path + ".parts")
        if st.open_boxes:
            raise ValueError(f"{rgname}: the search left {st.open_boxes} open boxes")
        _search.write_cert(path, net, rg, tree, check.Settings())
    tree, _, base = cert.read(path, net, rg)
    tree, slices, st, fails = _fs.produce_pm(net, rg, tree, rg.pm.t, PM_WE, base=base, jobs=1,
                                             log=lambda s: None)
    if fails:
        raise ValueError(f"{rgname}: the PM producer failed on {len(fails)} leaves")
    cr = cert.check_cover(net, rg, tree)
    if not cr.ok:
        raise ValueError(f"{rgname}: the reference rejects the gain cover")
    cpath = os.path.join(d, "pm.claim.json")
    cert.write_claim(cpath, cert.claim_from_cover(net, rg, cr))
    claim = cert.read_claim(cpath, net, rg)
    ok, _, _, f2 = _freq.check_pm_cover(net, rg, tree, slices, claim=claim)
    if not ok:
        raise ValueError(f"{rgname}: the reference rejects the PM cover: {f2[:1]}")
    return net, rg, tree, slices, claim


def lpm(name, rg) -> str:
    f = "none" if rg.ugf is None else f"some {V.lrat(rg.ugf.f)}"
    return f"def {name} : NetCheck.PMSpec := ⟨{V.lrat(rg.pm.t)}, {f}⟩\n"


def lb(x) -> str:
    return "true" if x else "false"


def lopt_xu(e) -> str:
    return "none" if e is None else f"some ({V.llist(e[0])}, {V.llist(e[1])})"


def lentries(ents) -> str:
    return "[" + ", ".join(f"({i}, {k}, {V.lform(F)})" for i, k, F in ents) + "]"


def mu_cap_entries_ref(n, Lt, Cc, Cr):
    """`muCapEntries` in its order: (i, k, W), (n + i, n + k, W) for i, then k."""
    A, _, _ = _freq.mu_slice_system({}, [AF(0, [0] * Lt, 0)] * n, Cc, n, Lt, 0, 1, Cr)
    out = []
    for i in range(n):
        for k in range(n):
            if (i, k) in A:
                out += [(i, k, A[(i, k)]), (n + i, n + k, A[(n + i, n + k)])]
    return out


def slice_examples(n, Lt, sigma, o, t, ugf, kind, a, b, M, r, Cc, Cr, An, bn, sysn):
    """Values of one PM slice: Ac, B2, pmEncl, ugfOk (if `ugf`), pmAxisOk, and when the axis
    verdict fails rotPair, rotB's enclosure and pmRotOk; then pmSliceOk. Returns (text, ok,
    used_rotation)."""
    m2 = 2 * n
    sysf = _freq.slice_system if kind == "omega" else _freq.mu_slice_system
    A, bb, Nt = sysf(M, r, Cc, n, Lt, a, b, Cr)
    res = _freq.enclose(A, bb, Nt, m2)
    Ac = [[A[(i, k)].c if (i, k) in A else 0 for k in range(m2)] for i in range(m2)]
    unit = "rad/s" if kind == "omega" else "·1e-15 s"
    out = [f"example : NetCheck.centreMat {m2} {An} = {V.lrows(Ac)} := by native_decide\n"]
    ok, rot = False, False
    if res.K is None:
        out.append(f"example : NetCheck.gaussJordan {m2} (NetCheck.centreMat {m2} {An}) = none "
                   ":= by native_decide\n")
    else:
        Kn, Bn = V.lrows(res.K), V.lrows(res.B2)
        out.append(f"example : NetCheck.boundBOf {m2} ({Lt} + 1) {Kn} {An} = {Bn} := "
                   "by native_decide\n")
        e = _freq.pm_encl(A, bb, Nt, m2, res.K, res.B2)
        if (e is None) != bool(res.failed):
            raise ValueError("pm_encl and enclose disagree")
        out.append(f"example : NetCheck.pmEncl {m2} {Lt} {Kn} {Bn} {An} {bn} = {lopt_xu(e)} := "
                   "by native_decide\n")
        if e is not None:
            x, u = e
            ugf_ok = True
            if ugf:
                dr = _freq._dist(sigma * x[o], u[o])
                di = _freq._dist(sigma * x[n + o], u[n + o])
                ugf_ok = dr * dr + di * di >= D * D
                out.append(f"example : NetCheck.ugfOk {n} {o} {V.lint(sigma)} {V.llist(x)} "
                           f"{V.llist(u)} = {lb(ugf_ok)} := by native_decide\n")
            ax = _freq.pm_verdict(sigma, o, n, x, u, t)
            out.append(f"example : NetCheck.pmAxisOk {n} {o} {V.lint(sigma)} {V.lrat(t)} "
                       f"{V.llist(x)} {V.llist(u)} = {lb(ax)} := by native_decide\n")
            rv = False
            if not ax:
                ab = _freq.rot_ab(sigma, o, n, x)
                pa, pb = ab if ab is not None else (0, 0)
                out.append(f"example : NetCheck.rotPair {n} {o} {V.lint(sigma)} {V.llist(x)} = "
                           f"({V.lint(pa)}, {V.lint(pb)}) := by native_decide\n")
                if ab is not None:
                    rb = f"(NetCheck.rotB {n} {V.lint(pa)} {V.lint(pb)} {bn})"
                    e2 = _freq.pm_encl(A, _freq.rot_rhs(bb, n, pa, pb), Nt, m2, res.K, res.B2)
                    out.append(f"example : NetCheck.pmEncl {m2} {Lt} {Kn} {Bn} {An} {rb} = "
                               f"{lopt_xu(e2)} := by native_decide\n")
                    if e2 is not None:
                        y, v = e2
                        yr, yi = sigma * y[o], sigma * y[n + o]
                        rv = _freq.rot_ok(pa, pb, yr - v[o], yr + v[o], yi - v[n + o],
                                          yi + v[n + o], t)
                        out.append(f"example : NetCheck.pmRotOk {n} {o} {V.lint(sigma)} "
                                   f"{V.lint(pa)} {V.lint(pb)} {V.lrat(t)} {V.llist(y)} "
                                   f"{V.llist(v)} = {lb(rv)} := by native_decide\n")
                rot = rv
            ok = ugf_ok and (ax or rv)
    # the reference's own verdict must agree with the pieces
    if kind == "omega":
        sr = _freq.pm_omega_slice(M, r, sigma, o, Cc, n, Lt, a, b, t, ugf, Cr)
    else:
        sr = _freq.pm_slice_check(M, r, sigma, o, Cc, n, Lt, a, b, "mu", t, Cr)
    if sr.ok != ok:
        raise ValueError(f"{kind} slice [{a}, {b}]: pieces {ok}, reference {sr.ok}")
    head = (f"\n/-! {kind} slice [{a}, {b}] {unit}{' (UGF prefix)' if ugf else ''}: reference "
            f"{'passes' + (' by the rotated verdict' if rot else '') if ok else 'fails at ' + sr.failed} -/\n\n")
    Mn, rn, Cn, Rn = sysn
    out.append(f"example : NetCheck.pmSliceOk {n} {Lt} {o} {V.lint(sigma)} {V.lrat(t)} {lb(ugf)} "
               f"{An} {bn} = {lb(ok)} := by native_decide\n")
    return head + "".join(out), ok, rot


def omega_names(n, Lt, sysn, a, b):
    Mn, rn, Cn, Rn = sysn
    return (f"(NetCheck.sliceA2 {n} {Lt} {Mn} {Cn} {Rn} {a} {b})", f"(NetCheck.sliceB {Lt} {rn})")


def mu_names(n, Lt, sysn, a, b):
    Mn, rn, Cn, Rn = sysn
    return (f"(NetCheck.muA2 {n} {Lt} {Mn} {Cn} {Rn} {a} {b})", f"(NetCheck.muB {n} {Lt} {rn} {a} {b})")


def pm_section(work) -> str:
    ns, deck, rgname, t_slice = PM_CIRCUIT
    net, rg, tree, slices, claim = load_pm_certified(deck, rgname, t_slice, work)
    if rg.ugf is None or not any(_freq.cox_of(rg, pol) for pol in ("n", "p")):
        raise ValueError(f"{rgname}: the PM section needs [spec.ugf] and cox > 0")
    n = len(net.nodes)
    mos = [e.name for e in net.mos]
    t = rg.pm.t
    text = _freq.to_lean_pm_text(tree, slices, net, rg)
    ok, why = V.py_pm_verdict(net, rg, text, claim)
    if not ok:
        raise ValueError(f"the reference rejects its NC5 text: {why}")
    items = [(p, dataclasses.replace(l, box=b))
             for p, b, l in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", None)]
    nsl = sum(len(w) + len(m) for w, m in slices.values())
    q = f"NetCheckTests.FreqPM.{ns}"
    rg_pmonly = dataclasses.replace(rg, ugf=None)
    out = [f"\n/-! ## {deck} with {rgname}.toml, temperature slice {t_slice[0]}–{t_slice[1]} °C: "
           f"{len(items)} leaves, {nsl} slices (ω and μ), {len(text)} characters; t = "
           f"{t[0]}/{t[1]}, f = {rg.ugf.f[0]}/{rg.ugf.f[1]} Hz -/\n\nnamespace {q}\n\n",
           V.lean_inputs(net, rg), "\n", V.lean_spec("spec", net, rg, claim), "\n",
           V.lean_gain("gain", net, rg), "\n", lpm("pm", rg), lpm("pmOnly", rg_pmonly),
           f"def pmZero : NetCheck.PMSpec := ⟨0, some {V.lrat(rg.ugf.f)}⟩\n\n",
           "example : NetCheck.pmStructureOk2 netlist gain pm = true := by native_decide\n",
           "example : NetCheck.pmStructureOk2 netlist gain pmOnly = true := by native_decide\n",
           "example : NetCheck.pmStructureOk2 netlist gain pmZero = false := by native_decide\n"]
    # gain min ≥ 1 is part of the structure check (a pm2/pmugf2 module with min < 1 is rejected)
    for nm, mn in (("gainHalf", (1, 2)), ("gainOne", (1, 1))):
        rgm = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, min=mn))
        ok_ = _freq.pm_structure(net, rgm) == ""
        if ok_ != (mn[0] >= mn[1]):
            raise ValueError(f"pm_structure with gain min {mn}")
        out.append("\n" + V.lean_gain(nm, net, rgm) +
                   f"example : NetCheck.pmStructureOk2 netlist {nm} pm = {lb(ok_)} := "
                   "by native_decide\n")
    if _freq.pm_structure(net, rg) or _freq.pm_structure(net, rg_pmonly):
        raise ValueError("structure fails in the reference")
    # the UGF prefix boundary: wa·10⁴·fd < 2·31416·fn
    fn, fd = rg.ugf.f
    thr = -(-2 * _freq.PI_HI[0] * fn // (_freq.PI_HI[1] * fd))     # smallest wa not in the prefix
    for wa in (thr - 1, thr):
        out.append(f"example : NetCheck.inUgfPrefix {V.lrat(rg.ugf.f)} {wa} = "
                   f"{lb(_freq._in_ugf_prefix(rg, wa))} := by native_decide\n")
    if not _freq._in_ugf_prefix(rg, thr - 1) or _freq._in_ugf_prefix(rg, thr):
        raise ValueError("prefix boundary")
    # leaf 0
    path, leaf = items[0]
    ws, mus = slices[path]
    M, r, sigma, o, Lt = _freq.leaf_system(net, rg, leaf)
    Cc, Cr = _freq.leaf_caps(net, rg, leaf)
    out.append(f"\n/-! Leaf 0 (path `{path or 'root'}`, {len(ws)} ω and {len(mus)} μ slices, tags "
               f"{[leaf.regions[m] for m in mos]}) -/\n\n"
               f"def box0 : NetCheck.Box := {V.lbox(leaf.box)}\n\n"
               f"def leaf0 : NetCheck.LeafData := {V.lleaf(leaf, mos)}\n\n"
               f"def gdata0 : NetCheck.GainData := {V.lgain(leaf.gain)}\n\n"
               f"def ws0 : List Nat := {V.llist(ws)}\n"
               f"def mus0 : List Nat := {V.llist(mus)}\n\n"
               "def sysM : List (Nat × Nat × NetCheck.Form) := "
               "NetCheck.gainM netlist gain box0 leaf0\n"
               "def sysR : List (Nat × NetCheck.Form) := NetCheck.gainR netlist gain box0 leaf0\n"
               "def capCc : List (List Rat) := (NetCheck.capCR netlist leaf0.regions).1\n"
               "def capCr : List (List Rat) := (NetCheck.capCR netlist leaf0.regions).2\n\n"
               f"example : capCc = {V.lratrows(Cc)} := by native_decide\n"
               f"example : capCr = {V.lratrows(Cr)} := by native_decide\n"
               f"example : NetCheck.tubeLt netlist = {Lt} := by native_decide\n"
               f"example : NetCheck.gainOut netlist gain = {o} := by native_decide\n"
               f"example : NetCheck.gainSg gain = {V.lint(sigma)} := by native_decide\n")
    # list checks
    bad_mu = mus[:-1] if len(mus) > 1 else [mus[0] - 1] if mus[0] > 1 else None
    lists = [("leaf 0's lists", ws, mus), ("μ list without its last end (μ_k·ω_m < 1e15)", ws, bad_mu),
             ("ω list not rising", [ws[0], ws[0]] + ws[1:], mus), ("no μ slices", ws, [])]
    for desc, w_, m_ in lists:
        if m_ is None:
            continue
        v = _freq.pm_slices_ok(w_, m_) == ""
        out.append(f"/-- {desc} -/\nexample : NetCheck.pmSlicesOk {V.llist(w_)} {V.llist(m_)} = "
                   f"{lb(v)} := by native_decide\n")
        if (desc == "leaf 0's lists") != v:
            raise ValueError(f"list check {desc}")
    # μ entries and μ·F
    ents = mu_cap_entries_ref(n, Lt, Cc, Cr)
    out.append("\n/-- muCapEntries: qc(Cc), remainder + ⌈Cr·D⌉, at (i, k) and (n + i, n + k). -/\n"
               f"example : NetCheck.muCapEntries {n} {Lt} capCc capCr = {lentries(ents)} := "
               "by native_decide\n")
    endsm_ = [0] + mus
    ma, mb = 0, mus[0]
    mc, mr = Fraction(ma + mb, 2 * _freq.MU_SCALE), Fraction(mb - ma, 2 * _freq.MU_SCALE)
    (ik, F0), = list(M.items())[:1]
    ri = next(i for i, f in enumerate(r) if f.c or any(f.a) or f.r)
    for desc, F in ((f"M entry {ik}", F0), (f"r entry {ri}", r[ri])):
        out.append(f"/-- μ·F on μ slice [{ma}, {mb}] for the {desc} -/\n"
                   f"example : NetCheck.muMulF {Lt} {V.lrat((mc.numerator, mc.denominator))} "
                   f"{V.lrat((mr.numerator, mr.denominator))} {V.lform(F)} = "
                   f"{V.lform(_freq._mul_mu(F, Lt + 1, mc, mr))} := by native_decide\n")
    # per-position sums before μ (§13.11): mergeM / mergeRAt equal the reference's dict M and
    # dense r (exact sums of the contributions); the μ centre at a position with several
    # contributions is rnd of the sum, not the sum of per-entry rnd
    out.append("\n/-- M summed per position (exact Form.add), in (i, k) order. -/\n"
               f"example : NetCheck.mergeM {n} {Lt} sysM = "
               + lentries([(i, k, M[(i, k)]) for i, k in sorted(M)]) + " := by native_decide\n")
    for i in range(n):
        out.append(f"example : NetCheck.mergeRAt {Lt} sysR {i} = {V.lform(r[i])} := "
                   "by native_decide\n")
    if mus[0] < 465 < 945 <= mus[-1] and (0, 0) in M:
        ma2, mb2 = 465, 945
    else:
        ma2, mb2 = endsm_[len(mus) // 2], endsm_[len(mus) // 2 + 1]
    Amu, _, _ = _freq.mu_slice_system(M, r, Cc, n, Lt, ma2, mb2, Cr)
    i0, k0 = min(M)
    out.append(f"/-- μ slice [{ma2}, {mb2}]: the centre at ({i0}, {n + k0}) is rnd(μc·Σ) of the "
               f"summed M entry at ({i0}, {k0}) (leaf 0 has three contributions at (0, 0) in "
               "gainM; per-entry rounding would give a different centre). -/\n"
               f"example : NetCheck.centreAt (NetCheck.muA2 {n} {Lt} sysM capCc capCr {ma2} "
               f"{mb2}) {i0} {n + k0} = {Amu[(i0, n + k0)].c} := by native_decide\n")
    if (i0, k0) == (0, 0):
        out.append("example : (sysM.filter (fun e => e.1 = 0 ∧ e.2.1 = 0)).length = 3 := "
                   "by native_decide\n")
    sysn = ("sysM", "sysR", "capCc", "capCr")
    # ω slices of leaf 0: first, middle, last, the first after the prefix, and the whole band
    ends = [0] + ws
    picks = {0, len(ws) // 2, len(ws) - 1}
    after = next((k for k in range(len(ws)) if not _freq._in_ugf_prefix(rg, ends[k])), None)
    if after is not None:
        picks |= {after - 1, after}
    used_rot = False
    for k in sorted(picks):
        a, b = ends[k], ends[k + 1]
        An, bn = omega_names(n, Lt, sysn, a, b)
        txt, ok_, rot = slice_examples(n, Lt, sigma, o, t, _freq._in_ugf_prefix(rg, a), "omega",
                                       a, b, M, r, Cc, Cr, An, bn, sysn)
        if not ok_:
            raise ValueError(f"ω slice {k} of leaf 0 fails")
        used_rot |= rot
        out.append(txt)
    endsm = [0] + mus
    for k in sorted({0, len(mus) // 2, len(mus) - 1}):
        a, b = endsm[k], endsm[k + 1]
        An, bn = mu_names(n, Lt, sysn, a, b)
        txt, ok_, rot = slice_examples(n, Lt, sigma, o, t, False, "mu", a, b, M, r, Cc, Cr, An,
                                       bn, sysn)
        if not ok_:
            raise ValueError(f"μ slice {k} of leaf 0 fails")
        used_rot |= rot
        out.append(txt)
    # a slice that passes only by the rotated verdict (leaf 0 first, else none is emitted)
    if not used_rot:
        for kind, e_ in (("omega", ends), ("mu", endsm)):
            for k in range(len(e_) - 1):
                a, b = e_[k], e_[k + 1]
                pre = kind == "omega" and _freq._in_ugf_prefix(rg, a)
                An, bn = (omega_names if kind == "omega" else mu_names)(n, Lt, sysn, a, b)
                txt, ok_, rot = slice_examples(n, Lt, sigma, o, t, pre, kind, a, b, M, r, Cc,
                                               Cr, An, bn, sysn)
                if rot:
                    out.append(txt)
                    used_rot = True
                    break
            if used_rot:
                break
    if not used_rot:
        raise ValueError("no slice of leaf 0 passes by the rotated verdict")
    # the whole μ range as one slice (its verdict as computed); failing: the whole band as one
    # ω slice, and one μ slice reaching down to ω_1 (μ up to 1e15/ω_1)
    An, bn = mu_names(n, Lt, sysn, 0, mus[-1])
    txt, _, _ = slice_examples(n, Lt, sigma, o, t, False, "mu", 0, mus[-1], M, r, Cc, Cr, An, bn,
                               sysn)
    out.append(txt)
    for kind, a, b in (("omega", 0, ws[-1]), ("mu", 0, -(-_freq.MU_SCALE // ws[0]))):
        An, bn = (omega_names if kind == "omega" else mu_names)(n, Lt, sysn, a, b)
        txt, ok_, _ = slice_examples(n, Lt, sigma, o, t, kind == "omega", kind, a, b, M, r, Cc,
                                     Cr, An, bn, sysn)
        if ok_:
            raise ValueError(f"the failing {kind} example [{a}, {b}] passes")
        out.append(txt)
    # rotB on a right-hand side with both b_i and b_{n+i} nonzero at one node: the ω slice's
    # real rows plus the μ slice's imaginary rows (rotB's two entries per input entry summed
    # by xTilde/gainRg must equal the reference's dense add(a·F, b·G))
    a, b = 0, ws[0]
    A, bw, Nt = _freq.slice_system(M, r, Cc, n, Lt, a, b, Cr)
    _, bmu, _ = _freq.mu_slice_system(M, r, Cc, n, Lt, 0, mus[0], Cr)
    bmix = bw[:n] + bmu[n:]
    if not any((bmix[i].c or any(bmix[i].a)) and (bmix[n + i].c or any(bmix[n + i].a))
               for i in range(n)):
        raise ValueError("mixed right-hand side has no node with both parts nonzero")
    res = _freq.enclose(A, bw, Nt, 2 * n)
    An, bn = omega_names(n, Lt, sysn, a, b)
    zn = f"({bn} ++ (NetCheck.muB {n} {Lt} sysR 0 {mus[0]}))"
    ra, rb = 10000, -6180
    Kn, Bn = V.lrows(res.K), V.lrows(res.B2)
    e1 = _freq.pm_encl(A, bmix, Nt, 2 * n, res.K, res.B2)
    e2 = _freq.pm_encl(A, _freq.rot_rhs(bmix, n, ra, rb), Nt, 2 * n, res.K, res.B2)
    out.append(f"\n/-! rotB on a mixed right-hand side (ω slice [{a}, {b}]'s rows < n, μ slice "
               f"[0, {mus[0]}]'s rows ≥ n; (a, b) = ({ra}, {rb})) -/\n\n"
               f"example : NetCheck.pmEncl {2 * n} {Lt} {Kn} {Bn} {An} {zn} = {lopt_xu(e1)} := "
               "by native_decide\n"
               f"example : NetCheck.pmEncl {2 * n} {Lt} {Kn} {Bn} {An} (NetCheck.rotB {n} "
               f"{V.lint(ra)} {V.lint(rb)} {zn}) = {lopt_xu(e2)} := by native_decide\n")
    lr = _freq.check_pm_leaf(net, rg, leaf, ws, mus, claim=claim)
    lr1 = _freq.check_pm_leaf(net, rg_pmonly, leaf, ws, mus, claim=claim)
    out.append("\n/-! Leaf 0 whole -/\n\n"
               f"example : NetCheck.omegaPass2 {n} {Lt} {o} {V.lint(sigma)} pm sysM sysR capCc capCr "
               f"0 ws0 = true := by native_decide\n"
               f"example : NetCheck.muPass2 {n} {Lt} {o} {V.lint(sigma)} {V.lrat(t)} sysM sysR capCc "
               f"capCr 0 mus0 = true := by native_decide\n"
               f"example : NetCheck.pmLeafOk2 netlist gain pm box0 leaf0 ws0 mus0 = {lb(lr.ok)} := "
               "by native_decide\n"
               f"example : NetCheck.checkPMLeaf2 netlist box0 leaf0 spec gain pm gdata0 ws0 mus0 = "
               f"{lb(lr.ok)} := by native_decide\n"
               f"example : NetCheck.checkPMLeaf2 netlist box0 leaf0 spec gain pmOnly gdata0 ws0 "
               f"mus0 = {lb(lr1.ok)} := by native_decide\n")
    if not (lr.ok and lr1.ok):
        raise ValueError("leaf 0 fails in the reference")
    # whole certificates and tampers
    chk = lambda P, s: f"NetCheck.checkPMCert2 netlist ranges spec gain {P} {s}"
    out.append(f"\ndef cert : String := {V.lean_string(V.wrap_text(text))}\n\n"
               f"/-- Accepted (the reference accepts it). -/\n"
               f"example : {chk('pm', 'cert')} = true := by native_decide\n")
    rgh = dataclasses.replace(rg, gain=dataclasses.replace(rg.gain, min=(1, 2)))
    okh, whyh = V.py_pm_verdict(net, rgh, text, claim)
    if okh:
        raise ValueError("gain min 1/2 accepted by the reference")
    out.append(f"/-- gain min 1/2 (< 1). Reference: {whyh} -/\n"
               f"example : NetCheck.checkPMCert2 netlist ranges spec gainHalf pm cert = false := "
               "by native_decide\n")
    ok1, why1 = V.py_pm_verdict(net, rg_pmonly, text, claim)
    out.append(f"/-- PM only (f = none, no UGF test). Reference: {why1 or 'accepts it'} -/\n"
               f"example : {chk('pmOnly', 'cert')} = {lb(ok1)} := by native_decide\n")
    # spec tampers: t of 60° (verdicts fail); f raised to 30 MHz (UGF prefix / list check)
    t60 = _ranges.r(_ranges.pm_t(Fraction(60)))
    for nm, rg2, desc in (
            ("pm60", dataclasses.replace(rg, pm=dataclasses.replace(rg.pm, t=t60)), "t for 60°"),
            ("pmF30", dataclasses.replace(rg, ugf=dataclasses.replace(rg.ugf, f=(30 * 10**6, 1))),
             "f = 30 MHz")):
        okt, reason = V.py_pm_verdict(net, rg2, text, claim)
        if okt:
            raise ValueError(f"tamper {nm} accepted by the reference")
        out.append(f"\n/-- {desc}. Reference: {reason} -/\n" + lpm(nm, rg2) +
                   f"example : {chk(nm, 'cert')} = false := by native_decide\n")
    # text tampers
    toks = text.split()
    tampers = []
    iu = toks.index("U")
    k = int(toks[iu + 1])
    v = toks[:iu] + ["U", str(k - 1)] + toks[iu + 2:iu + 1 + k] + toks[iu + 2 + k:]
    tampers.append(("muDrop", "leaf 0: the last μ end dropped", " ".join(v)))
    v = list(toks)
    v[0] = "NC4"
    tampers.append(("magic4", "the NC4 magic", " ".join(v)))
    v = toks[:iu] + toks[iu + 2 + k:]
    tampers.append(("noMu", "leaf 0 without its μ list", " ".join(v)))
    iw = toks.index("W")
    v = list(toks)
    v[iw + 2] = str(int(v[iw + 2]) * 4)
    tampers.append(("wFirst", "leaf 0: the first ω end times 4", " ".join(v)))
    for nm, desc, tx in tampers:
        okt, reason = V.py_pm_verdict(net, rg, tx, claim)
        if okt:
            raise ValueError(f"tamper {nm} accepted by the reference")
        parses = _freq.parse_pm_text(tx) is not None
        out.append(f"\n/-- {desc}. Reference: {reason} -/\n"
                   f"def {nm} : String := {V.lean_string(V.wrap_text(tx))}\n\n"
                   f"example : (NetCheck.parsePMCert {nm}).isSome = {lb(parses)} := by native_decide\n"
                   f"example : {chk('pm', nm)} = false := by native_decide\n")
    out.append(f"\nend {q}\n")
    return "".join(out)


FREQPM_HEADER = """/-
Generated by `gen/net/vectors.py freqpm` (`gen/net/pm_vectors.py`) from the Python reference
(`gen/net/freq.py`, `gen/net/check.py`, `gen/net/gain.py`; the gain cover by `gen/net/search.py`,
the ω and μ lists by `gen/net/freq_search.py` `produce_pm`, run in this process). Do not edit;
regenerate with
  .venv/bin/python gen/net/vectors.py freqpm -o NetCheckTests/FreqPM.lean
Phase margin, stage S3 (docs/net-checker-spec.md §13.11) against `NetCheck/FreqPM.lean`:
structure (`pmStructureOk2`, t = 0 and gain min 1/2 rejected, min 1 accepted), the list checks and the UGF prefix boundary,
`muCapEntries`, `muMulF`, the per-position sums `mergeM`/`mergeRAt` and a μ centre at a
position with three contributions (sum first, then μ); per slice of one leaf (ω slices in and after the UGF prefix, μ slices,
one slice passing only by the rotated verdict, rotB on a right-hand side with both parts
nonzero at one node, the whole μ range as one slice, and two
failing slices: the whole band as one ω slice, one μ slice down to ω_1) Ac,
B2, `pmEncl`, `ugfOk`, `pmAxisOk`, `rotPair`, the rotated `pmEncl`, `pmRotOk`, `pmSliceOk`;
the leaf (`omegaPass2`, `muPass2`, `pmLeafOk2`, `checkPMLeaf2`); the whole `NC5` certificate of
miller2_unity with miller2_unity_pm_cox.toml over a 1 °C slice (gain, UGF and PM, S2
capacitances) accepted with f and without, and rejected for gain min 1/2, t of 60°, f = 30 MHz, a μ end
dropped, the NC4 magic, a missing μ list and a changed ω end, each with the reference's
verdict. Evaluated with `native_decide`.
-/
import NetCheck.FreqPM
"""


def freqpm_file(work) -> str:
    return FREQPM_HEADER + pm_section(work)
