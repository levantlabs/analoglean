#!/usr/bin/env python3
"""Independent audit of the VALUES in generated modules.

The axiom and statement audits pin what each theorem says about `netlist`, `ranges`, `spec`,
`gainSpec`, …; they do not pin what those definitions contain. A mis-generated literal would be
caught only by the generator's own round trip. This audit is independent of the generator:

* Lean evaluates the definitions (printers below, in the audit's Lean file; Lean is the only
  parser of the module text) and prints them in a canonical line format;
* this script reads the inputs the module header names with its OWN readers (`tomllib`, a small
  SPICE card reader written from docs/net-checker-spec.md §4.1, §4.2, §9.2, §12.2, §13.2,
  §13.11, §13.13, §14), imports nothing from gen/net, and computes the same lines;
* each definition's line must be equal.

`pmSpec.t` is decided in exact arithmetic (an enclosure of tan by Taylor series and a 50-digit
enclosure of π); with `[spec.xover]` its form t0 + (2^j − 1)·10⁻⁴ is checked, not the least j.
Not compared (derived by the checker's search, not inputs): the claim's windows and radii (pinned
by `prove --check`, which derives them from the certificate), `xSpec.us` (the degrees check's
halving chain, checked by `degOk` itself). A dead module's `cand` (named by its `dead` and
`two_states` statements, `Net.candPt cand p`) is compared with the point its docstring describes
(`def cand`'s "(NODE = VALUE, …)", VALUE a source name or `x V`): node order from the deck,
external-parameter indices from the ranges file, constants as the docstring prints them
(6 significant digits). Diodes (spec §17.1, a `dcx`
module): the five values per D card from the deck and `[diodes.<model>]`, ln at 1/D by a
70-digit decimal logarithm. Modules with spec §16 fields (`vtOff`, `resx`) are refused by the
shape audit and are not handled here.

Usage: check_cert_values.py [Module ...]   (default: every module under AnalogLeanCerts/);
prints one line per mismatch and exits 1, or `cert values OK: …`.
"""
import hashlib
import math
import pathlib
import re
import sys
import tomllib
from fractions import Fraction as Q

ROOT = pathlib.Path(__file__).resolve().parent.parent

# ------------------------------------------------------------------ Lean side

LEAN_PRINTERS = r'''
namespace AuditVal
open NetCheck
def q (x : Rat) : String := s!"{x.num}/{x.den}"
def node {n r : Nat} : Node n r → String
  | .gnd => "g" | .rail j => s!"r{j.val}" | .free i => s!"f{i.val}"
def src {nx : Nat} : SrcVal nx → String
  | .const c => s!"c{q c}" | .ext k => s!"e{k.val}"
def pol : Pol → String | .n => "n" | .p => "p"
def tag : ModelId → String | .level1t => "level1t" | .named s => s!"named:{s}"
def elem {n r nx : Nat} : Elem n r nx → String
  | .mos nm t p d g s b wl l =>
    s!"M {nm} {tag t} {pol p} {node d} {node g} {node s} {node b} {q wl} {q l}"
  | .res nm a b g => s!"R {nm} {node a} {node b} {q g}"
  | .isrc nm a b v => s!"I {nm} {node a} {node b} {src v}"
  | .cap nm a b c => s!"C {nm} {node a} {node b} {q c}"
def pex {nx : Nat} : PExpr nx → String
  | .const c => s!"c{q c}" | .ext k => s!"e{k.val}"
  | .add a b => s!"({pex a}+{pex b})" | .sub a b => s!"({pex a}-{pex b})"
  | .mul a b => s!"({pex a}*{pex b})"
def iv (I : Interval) : String := s!"[{q I.lo},{q I.hi}]"
def lst {α : Type} (f : α → String) (xs : List α) : String := "[" ++ ",".intercalate (xs.map f) ++ "]"
def netlist {n r nx : Nat} (N : Netlist n r nx) : String :=
  s!"nodes={lst id N.nodeNames} rails={lst (fun (x : Rail nx) => s!"{x.name}:{x.src}:{src x.val}") N.rails} " ++
  s!"techN={src N.techN.lambda0}:{q N.techN.kappa} techP={src N.techP.lambda0}:{q N.techP.kappa} " ++
  s!"T0={q N.T0} elems={lst elem N.elems} ovN={q N.ovN.cgso}:{q N.ovN.cgdo} " ++
  s!"ovP={q N.ovP.cgso}:{q N.ovP.cgdo} coxN={q N.coxN} coxP={q N.coxP} " ++
  s!"modelN={lst src N.modelN} modelP={lst src N.modelP} vtOff={lst pex N.vtOff} " ++
  s!"betaOff={lst pex N.betaOff} " ++
  s!"resx={N.resx.length} diodes={lst (fun (d : Dio n r nx) => s!"{d.name}:{node d.a}:{node d.b}:{lst src d.vals}") N.diodes}"
def proc (P : ProcRange) : String := s!"{iv P.mucox}:{iv P.vt0}:{iv P.eta}"
def ranges {nx : Nat} (R : Ranges nx) : String :=
  s!"nmos={proc R.nmos} pmos={proc R.pmos} T={iv R.T} ext={lst iv R.ext}"
def spec {n : Nat} (Sp : Spec n) : String :=
  s!"margin={q Sp.margin} dMin={q Sp.dMin} tbd={lst id Sp.triodeByDesign} " ++
  s!"windows={Sp.windows.length} rads={Sp.rads.length}"
def gainSpec {n : Nat} (G : GainSpec n) : String :=
  (match G.kind with
   | .loop d => s!"loop {d}"
   | .transfer s o => s!"transfer {s} {o.val}") ++ s!" inverting={G.inverting} min={q G.min}"
def solveSpec {n : Nat} (S : SolveSpec n) : String :=
  s!"free={S.free} ref={S.ref} node={S.node.val} lo={q S.lo} hi={q S.hi} offsetMax={q S.offsetMax}"
def ugfSpec (U : UgfSpec) : String := s!"f={q U.f}"
def pmSpec (P : PMSpec) : String :=
  s!"t={q P.t} f=" ++ (match P.f with | some f => q f | none => "none")
def xSpec (X : XSpec) : String := s!"fhi={q X.fhi} deg={q X.deg}"
def stabSpec (S : StabSpec) : String := s!"sigma={q S.sigma}"
def bwSpec {n nx : Nat} (W : BWSpec n nx) : String :=
  s!"src={W.src.val} out={W.out.val} f={q W.f} a={q W.a} b={q W.b}"
def box (B : List Interval) : String := lst iv B
def region (B : List Interval) : String := lst iv B
def windows (W : List (List Interval)) : String := lst (lst iv) W
def cand {nx : Nat} (c : List (SrcVal nx)) : String := lst src c
def skel (s : String) : String := s.map fun c => if c.isWhitespace then ' ' else c
def pboxes (P : List Box) : String := lst (lst (fun (x : Int × Int) => s!"{x.1}:{x.2}")) P
def fits (F : FitTable) : String :=
  lst (fun (e : String × List FitData) => e.1 ++ ":" ++ lst (fun w => lst q
    [w.g0, w.d0, w.b0, w.hg, w.hd, w.hb, w.c0, w.cg, w.cd, w.cb, w.cgg, w.cgd, w.cdd, w.cgb,
     w.cdb, w.cbb, w.epsI, w.epsGm, w.epsGds, w.epsGmb]) e.2) F
def cpoly (P : CPoly) : String :=
  lst (fun (m : List Nat × Rat) => lst toString m.1 ++ ":" ++ q m.2) P
def coord {nx : Nat} : Coord nx → String | .temp => "T" | .ext k => s!"e{k.val}"
def fitC {nx : Nat} (w : FitDataC nx) : String :=
  "coords=" ++ lst (fun (c : Coord nx × Rat × Rat) => coord c.1 ++ ":" ++ q c.2.1 ++ ":" ++ q c.2.2) w.coords ++
  " g0=" ++ cpoly w.g0 ++ " d0=" ++ cpoly w.d0 ++ " b0=" ++ cpoly w.b0 ++
  s!" h={q w.hg}:{q w.hd}:{q w.hb} terms=" ++
  lst (fun (t : (Nat × Nat × Nat) × CPoly) => s!"{t.1.1}.{t.1.2.1}.{t.1.2.2}=" ++ cpoly t.2) w.terms ++
  s!" eps={q w.epsI}:{q w.epsGm}:{q w.epsGds}:{q w.epsGmb}"
def fitsC {nx : Nat} (F : FitTableC nx) : String :=
  lst (fun (e : String × List (FitDataC nx)) => e.1 ++ ":" ++ lst fitC e.2) F
def wins {n r : Nat} (W : List (DiffWin n r)) : String :=
  lst (fun (w : DiffWin n r) => s!"{node w.a}:{node w.b}:{q w.lo}:{q w.hi}") W
end AuditVal
'''

def box_rail_problems(unknown, box, rails, rg, sources) -> list:
    """Search-box reach, for confinement and for [states]:
    `Net.Confined` and `Net.AllStates` say nothing outside the search box, so the box must reach
    past every voltage a dead state could take: ground and every rail over its range (ranged
    rails included), widened by BOX_DELTA on both sides."""
    rv = [Q(0)] + [x for _, nm, v in rails
                   for x in (rng(rg["sources"][nm]["value"]) if nm in sources else (v, v))]
    need = (min(rv) - BOX_DELTA, max(rv) + BOX_DELTA)
    ivs = lambda lo_hi: f"[{qs(lo_hi[0])},{qs(lo_hi[1])}]"           # noqa: E731
    return [f"box node {nd} {ivs(b)} does not contain {ivs(need)} (lowest rail or ground minus "
            f"{qs(BOX_DELTA)} V to highest rail plus {qs(BOX_DELTA)} V over the ranges)"
            for nd, b in zip(unknown, box) if not (b[0] <= need[0] and need[1] <= b[1])]

# a fitted module's header line naming its fit file (gen/net/prove.py `fit_header`)
FIT_HEADER = re.compile(r"^device family: fitted \(spec §18\); fit file (\S+) sha256 ([0-9a-f]{64});",
                        re.M)

# ------------------------------------------------------------------ fitted devices (spec §18)
# Audit rules for fitted modules (dc_fit, gain_fit): what the trusted statement (`Net.FitsAllF`,
# AnalogLean/Net/Dev/LocalFit.lean) cannot enforce. Numbers refer to the fit audit checklist.

FIT_MON = ("c0", "c_g", "c_d", "c_b", "c_gg", "c_gd", "c_dd", "c_gb", "c_db", "c_bb")
# the fitter's monomials over u = bias - centre (index 0 vgs, 1 vds, 2 vbs), in FIT_MON order
FIT_MONO = ((), (0,), (1,), (2,), (0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2))
FIT_FACTOR = Q(5, 4)
FIT_NONCHANNEL = ("ib_pA", "ig_pA", "ibd_pA", "ibs_pA", "igidl_pA", "igisl_pA", "igs_pA",
                  "igd_pA", "igb_pA", "isub_pA", "gbd_uS", "gbs_uS")
FIT_QUANTITY = "-i(Vd)"
FIT_DERIV = ("@m[gm]", "@m[gds]", "@m[gmbs]")
FIT_PROV = ("corner", "temp_c", "ngspice", "model_lib", "model_sha256", "band_factor", "deck",
            "deck_sha256")      # deck_sha256 and each card's model/pol/W/L: checked in expected()
FIT_DEV_PROV = ("fit_max", "holdout_max", "refine_max", "samples")
D12 = 10 ** 12


def _q(v):
    return Q(v) if not isinstance(v, Q) else v


def fit_rules(ft: dict, cards, rg: dict, text: str, fpath: str):
    """(problems, note) of a fitted module's fit file against its deck and ranges file (fit
    audit rules 2-8, 12-14). A problem starting with `STOP ` means the fit table cannot be
    computed. Every rule fails closed: a missing key is a problem."""
    out, note = [], []
    names = [nm for k, nm, _ in cards if k == "M"]
    # 5: card names unique (one device function per name)
    dup = sorted({x for x in names if names.count(x) > 1})
    if dup:
        out.append(f"MOS card names {dup} used more than once (rule 5)")
    # 2: the ranges file names the fit file, the same one as the header
    named = (rg.get("fit") or {}).get("file")
    if named != fpath:
        out.append(f"the ranges file's [fit] file is {named!r}, the module header names {fpath!r} "
                   "(rule 2)")
    devs = ft.get("device")
    if not isinstance(devs, dict):
        return out + ["STOP the fit file has no [device.<card>] tables"], None
    # 4: exactly one entry per card, none for another name (the file holds one window per name)
    extra, missing = sorted(set(devs) - set(names)), [nm for nm in names if nm not in devs]
    if extra:
        out.append(f"fit entries {extra} name no MOS card of the deck (rule 4)")
    if missing:
        return out + [f"STOP MOS cards {missing} have no fit entry (rule 4)"], None
    half0 = ft.get("half")
    for nm in names:
        F = devs[nm]
        try:
            vals = (list(F["centre"]) + list(F.get("half", half0)) +
                    [F[k] for k in FIT_MON] + list(F["eps"]))
        except (KeyError, TypeError) as e:
            out.append(f"STOP {nm}: fit entry without {e} (rules 3, 6)")
            continue
        vals = [_q(v) for v in vals]
        if len(vals) != 20 or any(not isinstance(v, Q) for v in vals):
            out.append(f"STOP {nm}: fit entry of the wrong shape (centre 3, half 3, 10 coefficients, "
                       "4 bands)")
            continue
        # 3: every value a multiple of 1e-12 (the checker's fixed point)
        off = [i for i, v in enumerate(vals) if (v * D12).denominator != 1]
        if off:
            out.append(f"{nm}: values at positions {off} are not multiples of 1e-12 (rule 3)")
        g0, d0, b0, hg, hd, hb = vals[:6]
        eps = vals[16:]
        # 6: bands and half-widths >= 0, hd > 0, no window reaching vds = 0
        if min(eps) < 0 or min(hg, hb) < 0:
            out.append(f"{nm}: a negative band or half-width (rule 6)")
        if not (hd > 0 and d0 - hd > 0):
            out.append(f"{nm}: vds window [{qs(d0 - hd)}, {qs(d0 + hd)}] needs hd > 0 and d0 - hd > 0 "
                       "(BSIM's source/drain mode switch at vds = 0; rule 6)")
        # 12: provenance per card; holdout max <= band for every quantity
        miss = [k for k in FIT_DEV_PROV if k not in F]
        if miss:
            out.append(f"{nm}: fit entry without provenance {miss} (rule 12)")
        else:
            hm = [_q(x) for x in F["holdout_max"]]
            if len(hm) != 4 or any(h > e for h, e in zip(hm, eps)):
                out.append(f"{nm}: holdout maximum {[qs(x) for x in hm]} exceeds a band "
                           f"{[qs(x) for x in eps]} (rule 12)")
        # 13: fitted quantity, derivative evidence, the non-channel table, |gbd| + |gbs| in bands
        if F.get("fitted_quantity") != FIT_QUANTITY:
            out.append(f"{nm}: fitted_quantity is {F.get('fitted_quantity')!r}, expected "
                       f"{FIT_QUANTITY!r} (rule 13)")
        if tuple(F.get("derivative_evidence") or ()) != FIT_DERIV:
            out.append(f"{nm}: derivative_evidence is {F.get('derivative_evidence')!r}, expected "
                       f"{list(FIT_DERIV)} (rule 13)")
        nc = F.get("nonchannel")
        if not isinstance(nc, dict) or sorted(nc) != sorted(FIT_NONCHANNEL):
            out.append(f"{nm}: no `nonchannel` table with exactly {list(FIT_NONCHANNEL)} "
                       "(rule 13; a card without it is refused)")
        elif "holdout_max" in F and len(F["holdout_max"]) == 4:
            gj = abs(_q(nc["gbd_uS"])) + abs(_q(nc["gbs_uS"]))
            hm = [_q(x) for x in F["holdout_max"]]
            if any(eps[k] < hm[k] + gj for k in (1, 2, 3)):
                out.append(f"{nm}: a derivative band below holdout maximum + |gbd| + |gbs| "
                           f"({qs(gj)} uS; rule 13)")
        # 14: PMOS sign test recorded and passing
        st = F.get("sign_test")
        if not isinstance(st, dict) or not {"diff_uA", "pass"} <= set(st):
            out.append(f"{nm}: no `sign_test = {{diff_uA = …, pass = true}}` record (rule 14)")
        elif st["pass"] is not True or abs(_q(st["diff_uA"])) > eps[0]:
            out.append(f"{nm}: sign test |{qs(_q(st['diff_uA']))}| uA against epsI {qs(eps[0])} "
                       "does not pass (rule 14)")
    # 12: file provenance
    miss = [k for k in FIT_PROV if k not in ft]
    if miss:
        out.append(f"fit file without provenance {miss} (rule 12)")
    else:
        if _q(ft["band_factor"]) < FIT_FACTOR:
            out.append(f"fit file band_factor {qs(_q(ft['band_factor']))} below {qs(FIT_FACTOR)} "
                       "(rule 12)")
    # 7: the ranges' temperature a single point, the fit's
    t = rg.get("temperature") or {}
    if "temp_c" not in ft or "lo_c" not in t or "hi_c" not in t or \
            not _q(t["lo_c"]) == _q(t["hi_c"]) == _q(ft["temp_c"]):
        out.append(f"temperature [{t.get('lo_c')}, {t.get('hi_c')}] °C is not the fit's single "
                   f"point {ft['temp_c']} °C (rule 7)")
    # 8: every process interval a point; the slots are unread
    slots = []
    for pol, P in sorted((rg.get("process") or {}).items()):
        for k in ("mucox", "vt0", "eta"):
            if k in P:
                lo, hi = rng(P[k])
                if lo != hi:
                    out.append(f"process.{pol}.{k} = [{qs(lo)}, {qs(hi)}] is ranged; a fitted ranges "
                               "file has points (rule 8)")
                slots.append(f"{pol}.{k} {float(lo):g}")
    # notes: provenance (12) beside the theorem, unread slots (8), unread spec fields and radii (9)
    sp = rg.get("spec") or {}
    rads = re.search(r"^  rads := \[([^\]\n]*)\]", text, re.M)
    note.append(f"fit file {fpath}: corner {ft.get('corner')}, {ft.get('temp_c')} °C, "
                f"{ft.get('ngspice')}, model library {ft.get('model_lib')} sha256 "
                f"{ft.get('model_sha256')}, band factor {ft.get('band_factor')}")
    g = lambda xs: "[" + ", ".join(f"{float(x):.4g}" for x in xs) + "]"        # noqa: E731
    note.append("holdout max [I µA, gm, gds, gmb µS] / bands per card (evidence, not proven): " +
                "; ".join(f"{nm} {g(devs[nm].get('holdout_max', []))} / {g(devs[nm].get('eps', []))}"
                          for nm in names))
    note.append("not read by the fitted semantics: process slots " + ", ".join(slots) +
                f"; spec margin {sp.get('margin')}, d_min {sp.get('d_min')}, "
                f"triode_by_design {sp.get('triode_by_design')}")
    if rads:
        note.append("isolation radii (V): " + ", ".join(
            f"{float(Q(int(a), int(b))):g}" for a, b in re.findall(r"\((-?\d+) / (\d+) : Rat\)", rads.group(1))))
    return out, "; ".join(note)


def _fit_lean(w, u):
    """Lean's FitData.poly and its three partials (as LocalFit.lean defines them: cgg·x·x, so
    ∂/∂x = cg + 2·cgg·x + cgd·y + cgb·z) at bias u."""
    g0, d0, b0 = w[0:3]
    c0, cg, cd, cb, cgg, cgd, cdd, cgb, cdb, cbb = w[6:16]
    x, y, z = u[0] - g0, u[1] - d0, u[2] - b0
    P = (c0 + cg * x + cd * y + cb * z + cgg * x * x + cgd * x * y + cdd * y * y +
         cgb * x * z + cdb * y * z + cbb * z * z)
    return (P, cg + 2 * cgg * x + cgd * y + cgb * z, cd + cgd * x + 2 * cdd * y + cdb * z,
            cb + cgb * x + cdb * y + 2 * cbb * z)


def _fit_file_eval(F, half0, u):
    """The fitter's evaluator: coefficients in FIT_MON order on FIT_MONO features of u - centre,
    and the features' derivatives (a monomial with k twice differentiates to 2·…)."""
    c = [_q(F[k]) for k in FIT_MON]
    du = [u[i] - _q(F["centre"][i]) for i in range(3)]
    def mono(m):
        r = Q(1)
        for i in m:
            r *= du[i]
        return r
    def dmono(m, k):
        if k not in m:
            return Q(0)
        rest = list(m)
        rest.remove(k)
        return m.count(k) * mono(rest)
    return (sum(ci * mono(m) for ci, m in zip(c, FIT_MONO)),) + tuple(
        sum(ci * dmono(m, k) for ci, m in zip(c, FIT_MONO)) for k in range(3))


def fit_eval_problems(line: str, ft: dict) -> list:
    """Rule 10: Lean's polynomial and partials, from the printed fit table, equal
    the fit file's own evaluator at each card's centre and two window corners (to 1e-9)."""
    out = []
    devs, half0 = ft.get("device") or {}, ft.get("half")
    for nm, wl in re.findall(r"([^\[\],:]+):\[(\[[^\]]*\](?:,\[[^\]]*\])*)\]", line):
        wins = re.findall(r"\[([^\]]*)\]", wl)
        if nm not in devs:
            continue
        for wtxt in wins:
            w = [Q(int(a), int(b)) for a, b in re.findall(r"(-?\d+)/(\d+)", wtxt)]
            if len(w) != 20:
                out.append(f"{nm}: a printed window with {len(w)} values, expected 20")
                continue
            c, h = w[0:3], w[3:6]
            for u in (c, [c[i] + h[i] for i in range(3)], [c[i] - h[i] for i in range(3)]):
                a, b = _fit_lean(w, u), _fit_file_eval(devs[nm], half0, u)
                if any(abs(x - y) > Q(1, 10 ** 9) for x, y in zip(a, b)):
                    out.append(f"{nm}: Lean's polynomial or a partial at {[qs(x) for x in u]} "
                               f"differs from the fit file's evaluator by more than 1e-9 "
                               "(convention; rule 10)")
                    break
    return out


# ------------------------------------------------------------------ mismatch (spec §16.3, §16.8)
# Audit duties of docs reviews 2026-12-12 (betaoff-review, diffwin-review): the window in words,
# the per-MOS Pelgrom table recomputed from the deck's sizes, every mismatch parameter a
# non-degenerate external range read by some device, shared ones flagged, |δβ| ≤ 50 %.

MM_KEYS = ("dvt0", "dbeta")
MM_STEP = Q(1, 10 ** 6)          # Pelgrom bounds rounded outward to 1 µV and 1e-6
MM_BETA_MAX = Q(1, 2)            # betaOffOk: every δβ interval inside [−1/2, 1/2]
MM_LIMITS = ("deterministic worst case over the box of mismatch parameters (every combination "
             "inside ±k·σ), not a σ or yield figure; only vt0 and gain-factor (µCox) "
             "mismatch per device are modelled (no η, λ, κ, W/L-geometry or capacitance "
             "mismatch, no correlation or gradient unless written as a shared parameter); "
             "Level1T square law")


# ---- parameter expressions as polynomials (exact; independent of gen/net/pexpr.py and of the
# emitter's tree shape: two expressions are the same offset iff their polynomials are equal)

def _padd(a, b, sign=1):
    out = dict(a)
    for k, c in b.items():
        out[k] = out.get(k, 0) + sign * c
    return {k: c for k, c in out.items() if c != 0}


def _pmul(a, b):
    out = {}
    for ka, ca in a.items():
        for kb, cb in b.items():
            k = tuple(sorted(ka + kb))
            out[k] = out.get(k, 0) + ca * cb
    return {k: c for k, c in out.items() if c != 0}


_PEX_TOK = re.compile(r"\(|\)|[+*-]|c-?\d+/\d+|e\d+")


def poly_of_pex(text: str) -> dict:
    """The polynomial {(ext indices, sorted): coefficient} of a printed `pex` (c<p>/<q>, e<k>,
    (a+b), (a-b), (a*b))."""
    toks = _PEX_TOK.findall(text)
    if "".join(toks) != text:
        raise ValueError(f"not a printed PExpr: {text[:60]}")
    pos = [0]

    def expr():
        t = toks[pos[0]]
        pos[0] += 1
        if t.startswith("c"):
            a, b = t[1:].split("/")
            return {(): Q(int(a), int(b))} if int(a) else {}
        if t.startswith("e"):
            return {(int(t[1:]),): Q(1)}
        if t != "(":
            raise ValueError(f"not a printed PExpr: {text[:60]}")
        a = expr()
        op = toks[pos[0]]
        pos[0] += 1
        b = expr()
        if toks[pos[0]] != ")":
            raise ValueError(f"not a printed PExpr: {text[:60]}")
        pos[0] += 1
        return _padd(a, b) if op == "+" else _padd(a, b, -1) if op == "-" else _pmul(a, b)
    out = expr()
    if pos[0] != len(toks):
        raise ValueError(f"not a printed PExpr: {text[:60]}")
    return out


def pex_list(text: str) -> list:
    """The polynomials of a printed `lst pex` list ([a,b,…]; entries contain no top-level comma)."""
    if not (text.startswith("[") and text.endswith("]")):
        raise ValueError(f"not a printed list: {text[:60]}")
    body, out, depth, cur = text[1:-1], [], 0, ""
    for ch in body:
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
            continue
        depth += (ch == "(") - (ch == ")")
        cur += ch
    if cur or body:
        out.append(cur)
    return [poly_of_pex(x) for x in out]


_EXPR_TOK = re.compile(r"\s*(?:(\d+\.?\d*(?:[eE][+-]?\d+)?|\.\d+(?:[eE][+-]?\d+)?)|"
                       r"([A-Za-z_][\w.]*)|(\S))")


def poly_of_expr(text: str, names: dict) -> dict:
    """The polynomial of a ranges-file expression (numbers, [params] names, + - * and
    parentheses, unary minus) with each name replaced by its external-parameter index."""
    toks = [(n_, nm, op) for n_, nm, op in _EXPR_TOK.findall(text)]
    pos = [0]
    peek = lambda: toks[pos[0]] if pos[0] < len(toks) else ("", "", "$")

    def atom():
        n_, nm, op = peek()
        pos[0] += 1
        if n_:
            return {(): Q(n_)} if Q(n_) else {}
        if nm:
            if nm not in names:
                raise ValueError(f"expression {text!r}: {nm} is not a [params] name")
            return {(names[nm],): Q(1)}
        if op == "-":
            return _padd({}, atom(), -1)
        if op == "(":
            e = expr()
            if peek()[2] != ")":
                raise ValueError(f"expression {text!r}: missing ')'")
            pos[0] += 1
            return e
        raise ValueError(f"expression {text!r}: unexpected {op!r}")

    def term():
        e = atom()
        while peek()[2] == "*":
            pos[0] += 1
            e = _pmul(e, atom())
        return e

    def expr():
        e = term()
        while peek()[2] in ("+", "-"):
            op = peek()[2]
            pos[0] += 1
            e = _padd(e, term(), 1 if op == "+" else -1)
        return e
    out = expr()
    if pos[0] != len(toks):
        raise ValueError(f"expression {text!r}: trailing text")
    return out


def pstr(p: dict, ext) -> str:
    """A polynomial in words, parameters by name (for notes)."""
    if not p:
        return "0"
    terms = []
    for k, c in sorted(p.items()):
        mono = "·".join(ext[i][0] for i in k)
        terms.append((qs(c) if not mono else mono if c == 1 else f"{qs(c)}·{mono}"))
    return " + ".join(terms)


SIZING_LIMITS = ("sizing (a [params] variable s read through betaOff, W = W_nom·(1 + s)): s in "
                 "[−1/2, 1/2] at most, so W spans at most 0.5–1.5× nominal; L fixed; "
                 "capacitances at nominal W; DC only (the statement says nothing about "
                 "frequency); a width only for a model with Slot0Gain")


def netlist_check(want: str, vt: list, beta: list, ext):
    """The netlist comparison: the printed line equal to `want` outside the vtOff and betaOff
    lists (marked `@`), and those lists entry by entry equal as polynomials (the emitter's
    expression tree is not pinned; its value is)."""
    pre, _, rest = want.partition("vtOff=@ betaOff=@ ")

    def check(got: str):
        m = re.match(re.escape(pre) + r"vtOff=(\[.*?\]) betaOff=(\[.*?\]) " + "(.*)$", got)
        if not m:
            i = next((k for k in range(min(len(got), len(pre))) if got[k] != pre[k]),
                     min(len(got), len(pre)))
            return f"at {i}: module …{got[max(0, i - 30):i + 50]}… inputs …{pre[max(0, i - 30):i + 50]}…"
        if m.group(3) != rest:
            return f"after the offsets: module {m.group(3)[:80]} inputs {rest[:80]}"
        for nm, txt, w in (("vtOff", m.group(1), vt), ("betaOff", m.group(2), beta)):
            try:
                g = pex_list(txt)
            except (ValueError, IndexError) as e:
                return f"{nm}: {e}"
            if g != w:
                return (f"{nm}: module {[pstr(x, ext) for x in g]}, inputs "
                        f"{[pstr(x, ext) for x in w]}")
        return ""
    check.line = pre + f"vtOff={pex_render(vt)} betaOff={pex_render(beta)} " + rest
    return check


def _pex1(p: dict) -> str:
    """One polynomial as a printed `pex` (a canonical tree: constant c<q>, a variable e<k>,
    otherwise the monomials summed left to right, each a left-nested product)."""
    if not p:
        return "c0/1"
    terms = []
    for k, c in sorted(p.items()):
        t = None
        for i in k:
            t = f"e{i}" if t is None else f"({t}*e{i})"
        if c != 1 or t is None:
            cq = f"c{c.numerator}/{c.denominator}"
            t = cq if t is None else f"({cq}*{t})"
        terms.append(t)
    out = terms[0]
    for t in terms[1:]:
        out = f"({out}+{t})"
    return out


def pex_render(ps: list) -> str:
    return "[" + ",".join(_pex1(p) for p in ps) + "]"


def _pow10_ceil(e: Q) -> int:
    """⌈10^e⌉ for a rational e, exactly (10^e is irrational unless e is an integer)."""
    n = max(1, math.ceil(10 ** float(e)))
    p, q = e.numerator, e.denominator
    # N ≥ 10^(p/q) ⇔ N^q ≥ 10^p (both sides positive; Fractions for a negative p)
    ge = lambda N: Q(N) ** q >= Q(10) ** p
    while not ge(n):
        n += 1
    while n > 1 and ge(n - 1):
        n -= 1
    return n


def _pow10_floor(e: Q) -> int:
    """⌊10^e⌋ for a rational e ≥ 0, exactly."""
    n = max(0, math.floor(10 ** float(e)))
    p, q = e.numerator, e.denominator
    le = lambda N: Q(N) ** q <= Q(10) ** p
    while not le(n):
        n -= 1
    while le(n + 1):
        n += 1
    return n


BW_KEYS = {"source", "out", "f_hz", "droop_db", "peak_db"}
BW_SENTENCE = ("the bounds are relative to the DC gain |H(0)| of the same transfer at the same "
               "operating point and parameter point (a·|H(0)| ≤ |H(jω)| up to f, |H(jω)| ≤ "
               "b·|H(0)| at every ω ≥ 0), not to a nominal or a specified gain; stability "
               "(StableAt2 σ) is part of the statement")


def bw_spec(bw, sp, sources, idx, unknown):
    """(bwSpec line or None, problems, note) of [spec.bw]: keys
    exactly source, out, f_hz, droop_db = x ≥ 0, peak_db = y ≥ 0; a = ⌈10^(−x/20)·10⁴⌉/10⁴,
    b = ⌊10^(y/20)·10⁴⌋/10⁴ (dB values read as written, decimal); [spec.stab] sigma_rad_s
    required with it."""
    out = []
    keys = set(bw)
    if keys != BW_KEYS:
        miss, extra = sorted(BW_KEYS - keys), sorted(keys - BW_KEYS)
        return None, [f"[spec.bw] keys: missing {miss}, extra {extra}"], ""
    if (sp.get("stab") or {}).get("sigma_rad_s") is None:
        out.append("[spec.bw] without [spec.stab] sigma_rad_s (the bandwidth statement includes "
                   "StableAt2 σ)")
    src, o = bw["source"], bw["out"]
    if src not in sources:
        out.append(f"[spec.bw] source = {src!r} is not a source of the deck")
    if o not in unknown:
        out.append(f"[spec.bw] out = {o!r} is not a free node of the deck")
    dec = lambda v: Q(str(v))
    f, x, y = dec(bw["f_hz"]), dec(bw["droop_db"]), dec(bw["peak_db"])
    if f <= 0:
        out.append(f"[spec.bw] f_hz = {bw['f_hz']} is not positive")
    if x < 0 or y < 0:
        out.append(f"[spec.bw] droop_db = {bw['droop_db']}, peak_db = {bw['peak_db']}: both must "
                   "be ≥ 0")
    if out:
        return None, out, ""
    a = Q(_pow10_ceil(4 - x / 20), 10 ** 4)
    b = Q(_pow10_floor(4 + y / 20), 10 ** 4)
    if a <= 0 or a > 1:
        out.append(f"a = {qs(a)} outside (0, 1]")
    if b < 1:
        out.append(f"b = {qs(b)} < 1")
    db = lambda r: 20 * math.log10(float(r))
    sig = Q(sp["stab"]["sigma_rad_s"]) if sp.get("stab") else None
    note = (f"bandwidth: transfer from source {src} to node {o}; f = {float(f):g} Hz; "
            f"a = {qs(a)} ({db(a):+.4f} dB, droop at most {float(x):g} dB as written); "
            f"b = {qs(b)} ({db(b):+.4f} dB, peaking at most {float(y):g} dB as written); "
            f"σ = {float(sig):g} rad/s; " + BW_SENTENCE)
    return f"src={idx[src]} out={unknown.index(o)} f={qs(f)} a={qs(a)} b={qs(b)}", out, note


MM_OFFSET_NOTE = ("for a unity follower V(OUT) − V(vcm) is the closed-loop output error (offset × "
                  "A/(1+A), finite gain and the systematic offset), not an input-referred offset "
                  "bound")


def mismatch_params(rg, ext) -> dict:
    """Append [params] and the [devices] ranges to `ext`; return {devs: {(MOS, key): ext index},
    params: {name: index}, line: (key, cards) -> the netlist's vtOff/betaOff line}."""
    params, devs, exprs = {}, {}, {}
    for nm, v in (rg.get("params") or {}).items():
        params[nm] = len(ext)
        ext.append((nm, rng(v)))
    for dev, t in (rg.get("devices") or {}).items():
        for k, v in t.items():
            if k not in MM_KEYS:
                raise ValueError(f"[devices.{dev}] {k}: not handled by this audit")
            if isinstance(v, list):
                devs[(dev, k)] = len(ext)
                ext.append((f"{dev}.{k}", rng(v)))
            elif isinstance(v, str) and v.strip() in params:
                devs[(dev, k)] = params[v.strip()]
            elif isinstance(v, str):
                # an expression over [params] names (gen/net/ranges.py), e.g. sizing combined
                # with mismatch `s + d1`: compared as a polynomial
                exprs[(dev, k)] = poly_of_expr(v, params)
            else:
                raise ValueError(f"[devices.{dev}] {k} = {v!r}: expected [lo, hi] or a string")
    sz = rg.get("sizing")
    sizing = set()
    if sz is not None:
        bad = sorted(set(sz) - {"params"})
        if bad or not isinstance(sz.get("params"), list):
            raise ValueError(f"[sizing]: expected only `params = [<[params] name>, …]` "
                             f"found keys {sorted(sz)}")
        for nm in sz["params"]:
            if nm not in params:
                raise ValueError(f"[sizing] params names {nm}, not a [params] variable")
            sizing.add(params[nm])

    def poly(dev, key):
        if (dev, key) in devs:
            return {(devs[(dev, key)],): Q(1)}
        return exprs.get((dev, key))

    def line(key, cards):
        # one entry per element (M, R, I, C in deck order), `.const 0` where no offset; the
        # emitter writes the field only when some MOS has one, so [] otherwise; polynomials
        es = [(kind, name) for kind, name, _ in cards if kind in "MRIC"]
        if not any(k == key for _, k in list(devs) + list(exprs)):
            return []
        return [(poly(name, key) or {}) if kind == "M" else {} for kind, name in es]
    return {"devs": devs, "exprs": exprs, "params": params, "line": line, "ext": ext,
            "poly": poly, "sizing": sizing}


def _ceil_sqrt_to(x2: Q, step: Q) -> Q:
    """The smallest multiple of `step` whose square is at least x2 (x2 ≥ 0, exact)."""
    k = math.isqrt(int(x2 / step / step))
    while (k * step) ** 2 < x2:
        k += 1
    while k > 0 and ((k - 1) * step) ** 2 >= x2:
        k -= 1
    return k * step


def _poly_range(p: dict, ext):
    """(lo, hi) of a multilinear polynomial over the box of its parameters (corners), or None
    when some parameter occurs squared."""
    vs = sorted({i for k in p for i in k})
    if any(len(set(k)) != len(k) for k in p):
        return None
    vals = []
    for bits in range(1 << len(vs)):
        pt = {v: ext[v][1][(bits >> j) & 1] for j, v in enumerate(vs)}
        vals.append(sum((c * math.prod(pt[i] for i in k) for k, c in p.items()), Q(0)))
    return (min(vals), max(vals)) if vals else (Q(0), Q(0))


def mismatch_table(mm, cards, models, rg):
    """(problems, notes): per MOS its offset parameters, ranges in mV / %, k·σ by Pelgrom from
    the deck's W·L and the [mismatch] record (σ_dev = A/√(2·W·L), A/√(W·L) the σ of a matched
    pair's difference), compared exactly with the ranges; parameter readers; sizing (a
    [sizing] params variable read through betaOff: W = W_nom·(1 + s)) with its width range,
    and with mismatch the ±k·σ bound at the widths of the sizing box."""
    out, notes = [], []
    devs, exprs, ext, sizing = mm["devs"], mm["exprs"], mm["ext"], mm["sizing"]
    rec = rg.get("mismatch")
    mos = {name: (t, models[t[4]]) for kind, name, t in cards if kind == "M"}
    for dev, k in list(devs) + list(exprs):
        if dev not in mos:
            out.append(f"[devices.{dev}] names no MOS card of the deck")
    readers = {}
    for (dev, k), i in devs.items():
        readers.setdefault(i, []).append(f"{dev}.{'vt0' if k == 'dvt0' else 'β'}")
    for (dev, k), p in exprs.items():
        for i in sorted({i for mono in p for i in mono}):
            readers.setdefault(i, []).append(f"{dev}.{'vt0' if k == 'dvt0' else 'β'}")
    for i, rd in sorted(readers.items()):
        nm, (lo, hi) = ext[i]
        if not lo < hi:
            out.append(f"mismatch parameter {nm} = [{qs(lo)}, {qs(hi)}] is degenerate")
        if len(rd) > 1 and i not in sizing and rec is not None:
            # with a [mismatch] record every (device, key) has its own offset: one parameter
            # shared by two readers makes their difference zero (two matched devices with no
            # pair offset) and the box would hold no mismatch between them (installed-text
            # review 2026-12-13, Important 1)
            out.append(f"mismatch parameter {nm} is read by {', '.join(rd)}: with a [mismatch] "
                       "record each device and key needs its own offset parameter")
        elif (len(rd) > 1 or i in mm["params"].values()) and i not in sizing:
            notes.append(f"parameter {nm} read by {', '.join(rd)}" +
                         (": matched, deliberately (one value for every reader)"
                          if len(rd) > 1 else ""))
    for (dev, k) in list(devs) + list(exprs):
        if k != "dbeta":
            continue
        r = _poly_range(mm["poly"](dev, k), ext)
        if r is None:
            out.append(f"{dev}.dbeta: an expression with a squared parameter (its range is not "
                       "computed by this audit)")
        elif not (-MM_BETA_MAX <= r[0] and r[1] <= MM_BETA_MAX):
            out.append(f"{dev}.dbeta over the box [{qs(r[0])}, {qs(r[1])}] outside ±50 % "
                       "(betaOffOk)")
    for nm, i in mm["params"].items():
        if i not in readers:
            out.append(f"[params] {nm} is read by no device (diffwin review 2)")
    # sizing: per device the sizing variable of its betaOff and the mismatch variables
    sized, mmvar = {}, {}
    for (dev, k) in list(devs) + list(exprs):
        p = mm["poly"](dev, k)
        vs = sorted({i for mono in p for i in mono})
        sv = [i for i in vs if i in sizing]
        if k == "dvt0" and sv:
            out.append(f"{dev}.dvt0 reads the sizing variable {ext[sv[0]][0]} (a width enters "
                       "through betaOff only)")
            continue
        if len(sv) > 1:
            out.append(f"{dev}.dbeta reads more than one sizing variable")
            continue
        mv = [i for i in vs if i not in sizing]
        if len(mv) > 1:
            out.append(f"{dev}.{k} reads more than one mismatch variable "
                       f"({', '.join(ext[i][0] for i in mv)})")
            continue
        if sv:
            s_, sl, sh = sv[0], *ext[sv[0]][1]
            form = None
            if not mv and p == {(s_,): Q(1)}:
                form = "width"
            elif mv:
                d_ = mv[0]
                add = {(s_,): Q(1), (d_,): Q(1)}
                mul = dict(add)
                mul[tuple(sorted((s_, d_)))] = Q(1)
                if p == add:
                    # one meaning only, (1 + s)(1 + δ) − 1, so that a module's δβ has one reading
                    out.append(f"{dev}.dbeta = {pstr(p, ext)}: the additive form s + δ is refused "
                               "with sizing; write s + δ + s·δ ((1 + s)(1 + δ) − 1, δ the "
                               "relative mismatch of the sized device)")
                    continue
                form = "multiplicative" if p == mul else None
            if form is None:
                out.append(f"{dev}.dbeta = {pstr(p, ext)}: not a sizing form this audit knows "
                           "(s; s + δ + s·δ)")
                continue
            if not (-MM_BETA_MAX <= sl and sh <= MM_BETA_MAX):
                out.append(f"sizing variable {ext[s_][0]} = [{qs(sl)}, {qs(sh)}] outside "
                           "[−1/2, 1/2] (width outside 0.5–1.5× nominal)")
            sized[dev] = (s_, form)
        if mv and (p == {(mv[0],): Q(1)} or sv):
            mmvar[(dev, k)] = mv[0]
        elif mv:
            out.append(f"{dev}.{k} = {pstr(p, ext)}: a mismatch expression this audit does not "
                       "compare with Pelgrom (only a variable, or with sizing s + δ, s + δ + s·δ)")
    for dev, (s_, form) in sized.items():
        t, pol = mos[dev]
        pk = kv(t[5:])
        w, l, mult = num(pk["w"]), num(pk["l"]), num(pk.get("m", "1"))
        sl, sh = ext[s_][1]
        notes.append(f"{dev} sized by {ext[s_][0]} ({form}): W = {float(w * mult):g}·(1 + "
                     f"{ext[s_][0]}) µm in [{float(w * mult * (1 + sl)):g}, "
                     f"{float(w * mult * (1 + sh)):g}] µm, L = {float(l):g} µm fixed")
    if sized:
        notes.append(SIZING_LIMITS)
    if mmvar and rec is None:
        out.append("[devices] mismatch ranges without a [mismatch] record (A_vt, A_β, k): "
                   "hand-entered offset ranges are refused (every per-device range must be "
                   "recomputed from the sizes or be a [sizing] variable)")
    if rec is not None:
        try:
            k_ = Q(rec["k"])
            avt = {p: Q(rec["avt_mv_um"][p]) for p in "np"}
            ab = {p: Q(rec["abeta_pct_um"][p]) for p in "np"}
        except (KeyError, TypeError) as e:
            return out + [f"[mismatch] record incomplete ({e})"], notes
        want = list(mos) if rec.get("devices") == "all" else list(rec.get("devices") or [])
        notes.append(f"Pelgrom (per device σ = A/√(2·W·L); A/√(W·L) is a matched pair's σ), "
                     f"k = {qs(k_)}, A_vt n {float(avt['n']):g} p {float(avt['p']):g} mV·µm, "
                     f"A_β n {float(ab['n']):g} p {float(ab['p']):g} %·µm")
        for dev in want:
            if dev not in mos:
                out.append(f"[mismatch] devices names {dev}, not a MOS card")
                continue
            t, pol = mos[dev]
            p = kv(t[5:])
            w, l, mult = num(p["w"]), num(p["l"]), num(p.get("m", "1"))
            wl = w * mult * l                      # µm², nominal
            row = [f"{dev} ({pol}, W·L = {float(wl):g} µm²)"]
            s_, form = sized.get(dev, (None, None))
            sl, sh = ext[s_][1] if s_ is not None else (Q(0), Q(0))
            for key, a, scale, unit in (("dvt0", avt[pol] / 1000, 1000, "mV"),
                                        ("dbeta", ab[pol] / 100, 100, "%")):
                # the bound over the sizing box: σ at the smallest W, for vt0 and for the
                # relative δβ of s + δ + s·δ (the only form with sizing)
                b2, where = (k_ * a) ** 2 / (2 * wl * (1 + sl)), "smallest W"
                bound = _ceil_sqrt_to(b2, MM_STEP)
                sig = math.sqrt(float(b2)) / float(k_) if k_ else float("nan")
                if (dev, key) not in mmvar:
                    out.append(f"{dev}: no {key} mismatch variable although [mismatch] lists it")
                    continue
                nm, (lo, hi) = ext[mmvar[(dev, key)]]
                if (lo, hi) != (-bound, bound):
                    out.append(f"{dev}.{key} = [{qs(lo)}, {qs(hi)}], Pelgrom gives ±{qs(bound)} "
                               f"(k·σ rounded outward to 1e-6" +
                               (f", σ at the {where} of the sizing box)" if s_ is not None
                                else ")"))
                row.append(f"{'vt0' if key == 'dvt0' else 'β'}: e{mmvar[(dev, key)]} {nm} "
                           f"[{float(lo) * scale:+.4g}, {float(hi) * scale:+.4g}] {unit} = "
                           f"±{float(hi) / sig:.3g}·σ (σ {sig * scale:.4g} {unit}" +
                           (f" at the {where})" if s_ is not None else ")"))
            notes.append("; ".join(row[:1]) + ": " + ", ".join(row[1:]))
        extra = sorted({d for d, _ in mmvar} - set(want))
        if extra:
            out.append(f"mismatch ranges on {extra}, not in the [mismatch] record's devices "
                       "(hand-entered offset ranges are refused)")
    return out, notes


def offset_window(o, node, unknown, rails, rg):
    """`wins` of [spec.offset] (−max ≤ V(a) − V(b) ≤ max) as Lean prints it, the problems of the
    window (diffwin review 3), and the window in words with each rail's source named."""
    out = []
    try:
        a, b, y = o["a"], o["b"], Q(o["max_v"])
    except KeyError as e:
        return "", [f"[spec.offset] without {e}"], ""
    known = set(unknown) | {nd for nd, _, _ in rails} | {"0"}
    for x in (a, b):
        if x not in known:
            return "", [f"[spec.offset] names {x}, not a node of the deck"], ""
    if a == b:
        out.append(f"[spec.offset] a = b = {a}")
    if a not in unknown and b not in unknown:
        out.append("[spec.offset]: neither end is a free node (the difference would not depend "
                   "on the solution)")
    if not y > 0:
        out.append(f"[spec.offset] max_v {qs(y)} is not positive")
    def words(x):
        for nd, nm, _ in rails:
            if nd == x:
                lo, hi = rng(rg["sources"][nm]["value"]) if nm in (rg.get("sources") or {}) \
                    else (None, None)
                r = f", {float(lo):g}–{float(hi):g} V" if lo is not None else ""
                return f"V({x}) (the rail of source {nm}{r})"
        return "0 V (ground)" if x == "0" else f"V({x})"
    line = f"[{node(a)}:{node(b)}:{qs(-y)}:{qs(y)}]"
    return line, out, (f"window: {words(a)} − {words(b)} within ±{float(y) * 1000:g} mV "
                       "(Net.MeetsDiff at the DC solution)")


# confinement: the search box must contain [lowest rail − δ, highest rail + δ] at every node
BOX_DELTA = Q(1, 20)

# definition name -> the printer that takes it (the module's definitions are typed by DECLS)
PRINTERS = ("netlist", "ranges", "spec", "gainSpec", "solveSpec", "ugfSpec", "pmSpec", "xSpec",
            "stabSpec", "bwSpec",
            "box", "windows", "region", "cand", "skel", "pboxes", "fits", "fitsC", "wins")
# a PVT-box module's `fits` is a `FitTableC` (its own printer and helpers); such a module is
# recognised by its generated `fit0` (check_cert_axioms.decl_names)
CHUNK_DEPS = {"ranges": ["proc"], "fitsC": ["cpoly", "coord", "fitC"]}


def printer(d: str, defs=()) -> str:
    """The printer of a definition name: a sliced module's `ranges_k`/`region_k` use the
    `ranges`/`region` printers, a PVT-box module's `fits` (its definitions include `fit0`)
    `fitsC`; None if the definition is not printed."""
    if d == "fits" and "fit0" in defs:
        return "fitsC"
    b = re.sub(r"_\d+$", "", d)
    return b if b in PRINTERS and b != "fitsC" and (b == d or b in ("ranges", "region")) \
        else None


def _chunks():
    """LEAN_PRINTERS split into its helpers (before `def netlist`) and one chunk per printer."""
    body = LEAN_PRINTERS[:LEAN_PRINTERS.index("end AuditVal")]
    i = body.index("def netlist ")
    parts = re.split(r"(?m)^(?=def )", body[i:])
    return body[:i], {re.match(r"def (\w+)", c).group(1): c for c in parts if c.strip()}


def lean_dump(mods) -> str:
    """Lean commands printing `AUDIT-VAL <Module>.<def> <line>` for each (module, defs). Only
    the printers of definitions present are emitted, so a single module's file (audit_one.py)
    needs no import beyond its own (`pmSpec`'s type lives in NetCheck.FreqPM, …)."""
    base, chunk = _chunks()
    used = [d for d in PRINTERS if any(printer(x, defs) == d for _, defs in mods for x in defs)]
    out = [base] + [chunk[x] for d in used for x in CHUNK_DEPS.get(d, []) + [d]]
    out.append("end AuditVal\n")
    for m, defs in mods:
        if "tree" in defs and "part_0" in defs:
            out.append(treecert_eval(m))
        for d in defs:
            if printer(d, defs):
                out.append(f'#eval IO.println ("AUDIT-VAL {m}.{d} " ++ '
                           f'AuditVal.{printer(d, defs)} {m}.{d})\n')
    return "".join(out)


_GEMPTY = "(NetCheck.GTree.leaf ⟨[], [], [], [], []⟩ ⟨[], [], []⟩)"


def _lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def shard_cert(m: str):
    """(text, problem) of a sharded PVT-box gain module's pinned certificate (the final file's
    `certificate: <Name>/cert.nc2 sha256 <hex>` line); text None when the pin does not hold."""
    p = ROOT / "AnalogLeanCerts" / f"{m}.lean"
    head = re.match(r"/-\n(.*?)\n-/\n", p.read_text(encoding="utf-8") if p.exists() else "",
                    re.S)
    pins = re.findall(r"^certificate: (\S+) sha256 ([0-9a-f]{64})$", head.group(1), re.M) \
        if head else []
    if len(pins) != 1:
        return None, f"{len(pins)} certificate pins in the final file's header, expected one"
    q = ROOT / "AnalogLeanCerts" / HP.decode(pins[0][0])
    if not q.is_file():
        return None, f"the pinned certificate {pins[0][0]} does not exist"
    b = q.read_bytes()
    if hashlib.sha256(b).hexdigest() != pins[0][1]:
        return None, f"{pins[0][0]}: sha256 differs from the pin"
    return b.decode("utf-8"), None


def treecert_eval(m: str) -> str:
    """Lean prints whether the module's `tree` equals the parse of its pinned certificate
    (`decide`, GTree has DecidableEq); `none` when the pin does not hold."""
    text, _ = shard_cert(m)
    if text is None:
        return f'#eval IO.println "AUDIT-VAL {m}.treecert none"\n'
    return (f'#eval IO.println ("AUDIT-VAL {m}.treecert " ++ toString (decide ({m}.tree = '
            f'((NetCheck.parseGCert {_lean_str(text)}).getD {_GEMPTY}))))\n')


def parse(text: str) -> dict:
    vals = {}
    for line in text.splitlines():
        if line.startswith("AUDIT-VAL "):
            _, n, v = line.split(" ", 2)
            vals[n] = v.strip()
    return vals


# ------------------------------------------------------------------ independent readers

def qs(x: Q) -> str:
    x = Q(x)
    return f"{x.numerator}/{x.denominator}"


def num(tok: str) -> Q:
    """A plain number of the deck or TOML, exactly (§4.1 grammar)."""
    if not re.fullmatch(r"[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?", tok):
        raise ValueError(f"not a number: {tok!r}")
    return Q(tok)


SUFFIX = {"f": Q(1, 10**15), "p": Q(1, 10**12), "n": Q(1, 10**9), "u": Q(1, 10**6),
          "m": Q(1, 10**3), "k": Q(10**3), "meg": Q(10**6), "g": Q(10**9), "t": Q(10**12)}


def value(tok: str) -> Q:
    """An R, V, I or C value with an optional SPICE suffix (§4.1)."""
    m = re.fullmatch(r"([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)([A-Za-z]*)", tok)
    if not m:
        raise ValueError(f"bad value {tok!r}")
    v, suf = Q(m.group(1)), m.group(2).lower()
    if not suf:
        return v
    if suf.startswith("mil"):
        raise ValueError(f"suffix mil in {tok!r}")
    if suf.startswith("meg"):
        return v * SUFFIX["meg"]
    if suf[0] in SUFFIX:
        return v * SUFFIX[suf[0]]
    raise ValueError(f"unknown suffix in {tok!r}")


def read_deck(path):
    """[(kind, name, tokens)] of the deck's cards, in file order (§4.1)."""
    lines, cards = [], []
    for raw in pathlib.Path(path).read_text(encoding="utf-8").splitlines():
        ln = raw.split(";", 1)[0].strip()
        if not ln or ln.startswith("*"):
            continue
        if ln.startswith("+") and lines:
            lines[-1] += " " + ln[1:]
            continue
        if ln.lower() == ".end":
            break
        lines.append(ln)
    for ln in lines:
        t = ln.split()
        cards.append((t[0][0].upper(), t[0], t[1:]))
    return cards


def kv(tokens):
    return {k.lower(): v for k, v in (t.split("=", 1) for t in tokens if "=" in t)}


# ------------------------------------------------------------------ expected values

K0 = Q(27315, 100)
Q_OVER_K = Q(16021766340, 1380649)     # q/k_B in K/V, exact from the 2019 SI definitions
D_FX = 10**12                          # the checker's fixed-point scale (§2)


def ln_d(x: Q, mode: str) -> Q:
    """ln x (x > 0) as a multiple of 1/D (§17.1): 'near' the nearest (half to even), 'down' one
    unit below the floor, 'up' one unit above the ceiling. 70-digit decimal logarithm."""
    import math
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 70
        y = (Decimal(x.numerator) / Decimal(x.denominator)).ln() * D_FX
    if mode == "near":
        return Q(int(y.to_integral_value()), D_FX)
    return Q(math.floor(y) - 1 if mode == "down" else math.ceil(y) + 1, D_FX)


def rng(v):
    """[lo, hi] of a TOML number or two-element list."""
    if isinstance(v, list):
        return Q(v[0]), Q(v[1])
    return Q(v), Q(v)


# π to 50 digits, as an enclosure [PI_LO, PI_HI]
PI_LO = Q("3.14159265358979323846264338327950288419716939937510")
PI_HI = PI_LO + Q(1, 10**50)
PM_STEP = Q(1, 10**4)


def tan_deg(deg: Q):
    """An exact enclosure (lo, hi) of tan(deg°) for 0 < deg < 90, width about 1e-45: sin and cos
    by their Taylor series at θ ∈ [deg·PI_LO/180, deg·PI_HI/180] (alternating, terms decreasing for
    θ < 2, so a partial sum and the next term bound each), then the quotient."""
    if not 0 < deg < 90:
        raise ValueError(f"min_deg {deg} outside (0, 90)")

    def sin_cos(x, terms=40):
        s, c, ts, tc = Q(0), Q(0), x, Q(1)
        for k in range(terms):
            s += ts if k % 2 == 0 else -ts
            c += tc if k % 2 == 0 else -tc
            ts = ts * x * x / ((2 * k + 2) * (2 * k + 3))
            tc = tc * x * x / ((2 * k + 1) * (2 * k + 2))
        return (s - ts, s + ts), (c - tc, c + tc)
    lo_x, hi_x = deg * PI_LO / 180, deg * PI_HI / 180
    (s_lo, _), (_, c_hi) = sin_cos(lo_x)      # sin increasing, cos decreasing on (0, π/2)
    (_, s_hi), (c_lo, _) = sin_cos(hi_x)
    if c_lo <= 0:
        raise ValueError(f"min_deg {deg}: cos not bounded away from 0")
    return s_lo / c_hi, s_hi / c_lo


def pm_t0(deg: Q) -> Q:
    """t0 = ceil(tan(deg°)·10⁴ + 10⁻³⁰)/10⁴ (spec §13.11), decided exactly; 45° (tan = 1, the only
    rational value in range) exactly."""
    if deg == 45:
        x_lo = x_hi = Q(10**4)
    else:
        lo, hi = tan_deg(deg)
        x_lo, x_hi = lo * 10**4, hi * 10**4
    eps = Q(1, 10**30)
    k_lo, k_hi = -((-(x_lo + eps)) // 1), -((-(x_hi + eps)) // 1)    # ceilings
    if k_lo != k_hi:
        raise ValueError(f"min_deg {deg}: tan(min_deg)·1e4 + 1e-30 too close to an integer to "
                         "decide its ceiling")
    return Q(k_lo) * PM_STEP


def pm_check(deg: Q, f: str, xover: bool):
    """Check of the module's pmSpec line: `f` as the inputs say, and t = t0 (no [spec.xover]) or,
    with [spec.xover], t = t0 + (2^j − 1)·10⁻⁴ for some j < 60 (degrees.xover_t raises t until
    the degrees check passes; that check is the checker's own, `degOk`). Returns a function of the
    printed line: '' or the reason."""
    t0 = pm_t0(deg)

    def check(line: str) -> str:
        m = re.fullmatch(r"t=(-?\d+)/(\d+) f=(\S+)", line)
        if not m:
            return f"unexpected pmSpec line {line!r}"
        t = Q(int(m.group(1)), int(m.group(2)))
        if m.group(3) != f:
            return f"pmSpec.f is {m.group(3)}, the inputs give {f}"
        if not xover:
            return "" if t == t0 else f"pmSpec.t is {qs(t)}, the inputs give {qs(t0)} (exact)"
        steps = (t - t0) / PM_STEP
        if steps.denominator == 1 and steps >= 0 and any(steps == 2 ** j - 1 for j in range(60)):
            return ""
        return f"pmSpec.t is {qs(t)}, not t0 + (2^j - 1)/10^4 with t0 = {qs(t0)} (exact)"
    check.line = f"t={qs(t0)} f={f}"         # a line the check accepts (j = 0)
    return check


CAND_DOC = re.compile(r"^/-- The dead point: one source value per free node \((.*)\)\. -/\n"
                      r"def cand\b", re.M)


def cand_check(words: str, unknown: list, idx: dict):
    """A check of Lean's printed `cand` line against the docstring's point `words`
    ("NODE = VALUE, …"): '' when they agree, else why."""
    pairs = [w.split(" = ", 1) for w in words.split(", ")]

    def check(g: str) -> str:
        toks = g.strip("[]").split(",") if g.strip("[]") else []
        if [nd for nd, _ in pairs] != unknown:
            return f"docstring nodes {[nd for nd, _ in pairs]} are not the deck's free nodes {unknown}"
        if len(toks) != len(pairs):
            return f"{len(toks)} values for {len(pairs)} nodes"
        for (nd, val), t in zip(pairs, toks):
            if t.startswith("e"):
                k = int(t[1:])
                if idx.get(val) != k:
                    return f"{nd}: module has external parameter {k}, docstring says {val}"
            elif t.startswith("c"):
                num, den = t[1:].split("/")
                if not val.endswith(" V") or f"{float(Q(int(num), int(den))):.6g}" != val[:-2]:
                    return f"{nd}: module has {num}/{den} V, docstring says {val}"
            else:
                return f"{nd}: unreadable value {t}"
        return ""
    return check


# ------------------------------------------------------------------ PVT-box fits (spec §18.8)
# A module of kind dc_fitpvt / gain_fitpvt: its header names the fit file (prove.py
# `pvt_header`); the table `fits` (a `FitTableC`) is compared with the fit file read here
# (tomllib, exact decimals), and the audit rules (spec §18.8) that need only the deck, the ranges
# file and the fit file are checked here (A5 against the readers the fit file records, A6, A7,
# the deck binding). The rules that need the foundry library (A1 hashes, A3 bands on the
# recorded evidence, A4 lists, A5 readers recomputed from montecarlo.spice) are run by
# `python -m gen.net.audit_pvt` in a subprocess with PDK_ROOT; without PDK_ROOT they are
# reported as not run, which fails the audit.
FITPVT_HEADER = re.compile(r"^device family: PVT-box fitted \(spec §18\.8\); fit file (\S+) "
                           r"sha256 ([0-9a-f]{64});", re.M)


def pvt_fit_file(text, rg):
    """(path as the header names it, parsed fit file) after the header's sha256 and the ranges
    file's [fit] file are checked against it."""
    fm = FITPVT_HEADER.search(text or "")
    if fm is None:
        raise ValueError("a PVT-box module without a `fit file <path> sha256 <hex>` header line")
    fpath = ROOT / fm.group(1)
    fbytes = fpath.read_bytes()
    if hashlib.sha256(fbytes).hexdigest() != fm.group(2):
        raise ValueError(f"fit file {fm.group(1)}: sha256 differs from the header's")
    named = (rg.get("fit") or {}).get("file")
    if named is None or ROOT / named != fpath:
        raise ValueError(f"the ranges file's [fit] file {named!r} is not the header's "
                         f"{fm.group(1)!r}")
    ft = tomllib.loads(fbytes.decode("utf-8"))
    if ft.get("kind") != "pvt-box":
        raise ValueError(f"fit file {fm.group(1)}: kind {ft.get('kind')!r}, not 'pvt-box'")
    return fm.group(1), ft


def _cpoly_line(P) -> str:
    return "[" + ",".join("[" + ",".join(str(int(e)) for e in ex) + "]:" + qs(Q(c))
                          for ex, c in P) + "]"


def pvt_table(pvt, cards, rg, ext, unknown, gain, net_path, rg_path):
    """(the `fitsC` line the module's `fits` must print, problems) from the fit file, the deck
    cards and the ranges file's external parameters `ext` (name, interval)."""
    fname, ft = pvt
    out = []
    names = [nm for nm, _ in ext]
    models = {k: v["pol"] for k, v in rg["models"].items()}
    coords = {k: c for k, c in ft["coords"].items() if isinstance(c, dict)}
    mos = [(name, t) for kind, name, t in cards if kind == "M"]
    # deck binding: the deck's sha256, the same card names, each card's model, polarity, W, L
    if ft.get("deck_sha256") != hashlib.sha256(pathlib.Path(net_path).read_bytes()).hexdigest():
        out.append(f"fit file {fname}: deck_sha256 is not the deck's sha256")
    dev = ft.get("device") or {}
    if sorted(dev) != sorted(nm for nm, _ in mos):
        out.append(f"fit file devices {sorted(dev)}, the deck's MOS cards "
                   f"{sorted(nm for nm, _ in mos)}")
    t = rg["temperature"]
    tlo, thi = Q(t["lo_c"]) + K0, Q(t["hi_c"]) + K0
    rows = []
    for name, t_ in mos:
        p_ = kv(t_[5:])
        if num(p_.get("m", "1")) != 1:
            out.append(f"A7: {name} has m = {p_['m']}; a fitted element must be m = 1 (copies "
                       "as separate elements)")
        F = dev.get(name)
        if F is None:
            continue
        pol = models[t_[4]]
        c_ = F.get("card", {})
        if (c_.get("model"), c_.get("pol"), Q(str(c_.get("w", -1))), Q(str(c_.get("l", -1)))) \
                != (t_[4], pol, num(p_["w"]), num(p_["l"])):
            out.append(f"fit file {fname}: card {name} records {c_}, the deck has "
                       f"{(t_[4], pol, p_['w'], p_['l'])}")
        cl = []
        for c in F["coords"]:
            if c == "T":
                cl.append(f"T:{qs((tlo + thi) / 2)}:{qs((thi - tlo) / 2)}")
                continue
            if c not in coords:
                out.append(f"{name}: coordinate {c} is not a process coordinate of the fit file")
                continue
            if pol not in coords[c]["read_by"]:
                out.append(f"A5: {name} ({pol}) reads coordinate {c}, which montecarlo.spice "
                           f"reads for {coords[c]['read_by']!r} only (recorded in the fit file)")
            e = coords[c]["external"]
            if e not in names:
                out.append(f"A6: coordinate {c}: external {e} is not ranged in the ranges file")
                continue
            lo, hi = ext[names.index(e)][1]
            cl.append(f"e{names.index(e)}:{qs((lo + hi) / 2)}:{qs((hi - lo) / 2)}")
        h = [Q(x) for x in F["half"]]
        if len(h) != 3 or any(x <= 0 for x in h):
            out.append(f"{name}: half-widths {F['half']} are not three positive numbers")
        terms = ",".join(f"{a}.{b}.{c}=" + _cpoly_line(P) for (a, b, c), P in F["terms"])
        eps = [Q(x) for x in F["eps"]]
        rows.append(f"{name}:[coords=[{','.join(cl)}] g0={_cpoly_line(F['g0'])} "
                    f"d0={_cpoly_line(F['d0'])} b0={_cpoly_line(F['b0'])} "
                    f"h={':'.join(qs(x) for x in h)} terms=[{terms}] "
                    f"eps={':'.join(qs(x) for x in eps)}]")
    # A5 against the recorded readers: a coordinate is an external of exactly the model lists
    # of the polarities that read it (one shared external when both do), a constant elsewhere
    proc, shared = rg["process"], rg["process"].get("shared") or {}
    for k, c in coords.items():
        for pol in ("n", "p"):
            ranged = k in shared or (k in proc[pol] and rng(proc[pol][k])[0] != rng(proc[pol][k])[1])
            if (pol in c["read_by"]) != ranged:
                out.append(f"A5: {k} is read by {c['read_by']!r} (fit file) but "
                           f"{'ranged' if ranged else 'constant'} in the {pol} model list")
        want = k if len(c["read_by"]) == 2 else f"{k}_{c['read_by']}"
        if c.get("external") != want:
            out.append(f"A5: {k}: external {c.get('external')!r}, expected {want!r}")
    # A7: parallel copies (same terminals and model) carry W/L and fit entries identical but
    # for the name; the loop-break device has no copy
    groups = {}
    for name, t_ in mos:
        groups.setdefault((tuple(t_[:5])), []).append(name)
    strip = lambda F: {k: v for k, v in F.items() if k not in ("evidence", "nonchannel", "vmax")}
    for g_ in groups.values():
        if len(g_) > 1 and all(x in dev for x in g_):
            if any(strip(dev[x]) != strip(dev[g_[0]]) for x in g_[1:]):
                out.append(f"A7: parallel copies {g_} have different fit entries")
            if len({(tuple(kv(t_[5:]).items())) for nm, t_ in mos if nm in g_}) != 1:
                out.append(f"A7: parallel copies {g_} have different W/L")
    if gain is not None and "break" in gain:
        b = gain["break"][:-2]
        twins = next((g_ for g_ in groups.values() if b in g_), [])
        if not twins:
            out.append(f"A7: the loop-break device {b} is not a MOS card of the deck")
        elif len(twins) > 1:
            out.append(f"A7: the loop-break device {b} has parallel copies {twins}; break a "
                       "device with m = 1")
    out += pvt_library_problems(net_path, rg_path)
    return "[" + ",".join(rows) + "]", out


def pvt_pdk_missing(text) -> list:
    """For a module whose header names a PVT-box fit file: what stops the library audit
    (`pvt_library_problems`) from running here, found in seconds from the header, the fit file
    and the files under PDK_ROOT. Empty for any other module, and when the library the fit file
    pins is there. Called before any Lean work: the audit would otherwise refuse only after
    Lean has elaborated the file."""
    import os
    fm = FITPVT_HEADER.search(text or "")
    if fm is None:
        return []
    how = ("the audit of this file reads the Sky130 library the fit file pins; install it and "
           "set PDK_ROOT to the directory holding sky130A/ (docs/usage.md, Sky130 PDK)")
    pdk = os.environ.get("PDK_ROOT")
    if not pdk:
        return [f"the environment variable PDK_ROOT is not set: {how}"]
    try:
        lib = tomllib.loads((ROOT / fm.group(1)).read_text(encoding="utf-8"))["library"]
    except (OSError, KeyError, ValueError) as e:
        return [f"fit file {fm.group(1)}: cannot read its [library] table ({e})"]
    out = []
    for rel, want in lib.items():
        p = pathlib.Path(pdk) / rel
        if not p.is_file():
            out.append(f"{rel} is missing under PDK_ROOT={pdk}")
        elif hashlib.sha256(p.read_bytes()).hexdigest() != want:
            out.append(f"{rel} under PDK_ROOT={pdk} is not the file the fit file pins (sha256 "
                       "differs)")
    return [f"{b}: {how}" for b in out]


def pvt_library_problems(net_path, rg_path) -> list:
    """Audit rules (spec §18.8) A1, A3, A4, A5 (readers recomputed from the hashed montecarlo.spice),
    A6-A8, A10, A12 by gen/net/audit_pvt.py in its own process (it reads the foundry library
    under PDK_ROOT); its FAIL lines, or one problem when it cannot run."""
    import os
    import subprocess
    pdk = os.environ.get("PDK_ROOT")
    if not pdk:
        return ["A1-A12 (gen/net/audit_pvt.py) not run: the environment variable PDK_ROOT is not "
                "set (set it to the directory holding sky130A/; the library hashes and the "
                "montecarlo.spice readers are not checked; not a pass)"]
    r = subprocess.run([sys.executable, "-m", "gen.net.audit_pvt", str(net_path), str(rg_path),
                        "--pdk", pdk], cwd=ROOT, capture_output=True, text=True, timeout=600)
    fails = [ln for ln in r.stdout.splitlines() if " FAIL: " in ln]
    if r.returncode != 0 or "audit: all rules pass" not in r.stdout:
        return fails or [f"gen/net/audit_pvt.py exit {r.returncode}: "
                         f"{(r.stdout + r.stderr).strip()[-300:]}"]
    return []


def expected(net_path, rg_path, text=None) -> dict:
    """def name -> canonical line (or a check of Lean's line), from the deck and the ranges file
    alone, and for a dead module's `cand` from the point its docstring in `text` describes."""
    rg = tomllib.loads(pathlib.Path(rg_path).read_text(encoding="utf-8"), parse_float=Q)
    cards = read_deck(net_path)
    models = {k: v["pol"] for k, v in rg["models"].items()}
    proc = rg["process"]
    sources = list((rg.get("sources") or {}).keys())
    # external parameters: sources, ranged lambda0 (n, p), ranged model parameters (§4.2)
    ext = [(nm, rng(rg["sources"][nm]["value"])) for nm in sources]
    lam = {}
    for pol in ("n", "p"):
        lo, hi = rng(proc[pol]["lambda0"])
        if lo != hi:
            lam[pol] = len(ext)
            ext.append((f"lambda0_{pol}", (lo, hi)))
    dmodel = rg.get("device_model", "level1t")
    mkeys = {"level1t": [], "level1lin": ["mu_slope"],
             "level1bd": ["bulk_m", "dibl_sigma"], "fit": []}.get(dmodel)   # record order (PARAMS)
    pvt = None
    if dmodel == "fitpvt":
        # spec §18.8: the model parameters are the fit file's process coordinates in file order
        pvt = pvt_fit_file(text, rg)
        mkeys = [k for k, c in pvt[1]["coords"].items() if isinstance(c, dict)]
    shared = (proc.get("shared") or {}) if dmodel == "fitpvt" else {}
    if mkeys is None:
        raise ValueError(f"device_model {dmodel}: model parameter keys not known to this audit")
    # every MOS card's model tag: the reference model's or the model's name
    mtag = "level1t" if dmodel == "level1t" else f"named:{dmodel}"
    mext = {}
    for pol in ("n", "p"):
        for k in mkeys:
            if k in shared:             # [process.shared]: one external, read by both lists
                if k in proc[pol]:
                    raise ValueError(f"process.{pol}.{k} is also in [process.shared]")
                lo, hi = rng(shared[k])
                if lo == hi:
                    raise ValueError(f"process.shared.{k} is not a proper range")
                names = [nm for nm, _ in ext]
                mext[(pol, k)] = names.index(k) if k in names else len(ext)
                if k not in names:
                    ext.append((k, (lo, hi)))
                continue
            lo, hi = rng(proc[pol][k])
            if lo != hi:
                mext[(pol, k)] = len(ext)
                ext.append((f"{k}_{pol}", (lo, hi)))
    if rg.get("elements"):
        raise ValueError("[elements] (spec §16) is not handled by this audit")
    # mismatch (spec §16.3, §16.8): [params] in file order, then per [devices.<MOS>] its
    # list-ranged keys in file order as fresh `<MOS>.<key>` parameters (gen/net/ranges.py
    # order); a key may instead name one [params] variable (a parameter shared deliberately)
    mm = mismatch_params(rg, ext)
    # diodes (spec §17.1): per [diodes.<model>] in file order, ln(is0 in µA) at 1/D: a constant
    # to the nearest, a range [lo, hi] as the external parameter lnis_<model> (last) over
    # [ln lo rounded down − 1/D, ln hi rounded up + 1/D]
    dmods = {}
    for m, d in (rg.get("diodes") or {}).items():
        ik = "is0_a" if "is0_a" in d else "is0_ua"
        lo, hi = (x * (10**6 if ik == "is0_a" else 1) for x in rng(d[ik]))
        if lo != hi:
            ext.append((f"lnis_{m}", (ln_d(lo, "down"), ln_d(hi, "up"))))
            lnis = f"e{len(ext) - 1}"
        else:
            lnis = f"c{qs(ln_d(lo, 'near'))}"
        dmods[m] = (lnis, Q(d["n"]), Q(d["xti"]), Q(d["eg"]))
    idx = {nm: i for i, (nm, _) in enumerate(ext)}
    srcval = lambda nm, v: (f"e{idx[nm]}" if nm in idx else f"c{qs(v)}")
    # fixed nodes, rails, unknown nodes (§4.1)
    fixed, rails = {"0"}, []
    for kind, name, t in cards:
        if kind == "V":
            fixed.add(t[0])
            rails.append((t[0], name, value(t[2])))
    unknown = []
    for kind, name, t in cards:
        terms = t[:3] if kind == "M" else (t[:2] if kind in "RICD" else [])
        for nd in terms:
            if nd not in fixed and nd not in unknown:
                unknown.append(nd)
    railidx = {nd: j for j, (nd, _, _) in enumerate(rails)}
    cm = CAND_DOC.search(text) if text else None
    cand_exp = cand_check(cm.group(1), unknown, idx) if cm else None

    def node(nd):
        if nd == "0":
            return "g"
        if nd in railidx:
            return f"r{railidx[nd]}"
        return f"f{unknown.index(nd)}"
    elems = []
    for kind, name, t in cards:
        if kind == "M":
            p = kv(t[5:])
            w, l, mult = num(p["w"]), num(p["l"]), num(p.get("m", "1"))
            elems.append(f"M {name} {mtag} {models[t[4]]} {node(t[0])} {node(t[1])} {node(t[2])} "
                         f"{node(t[3])} {qs(w * mult / l)} {qs(l)}")
        elif kind == "R":
            elems.append(f"R {name} {node(t[0])} {node(t[1])} {qs(Q(10**6) / value(t[2]))}")
        elif kind == "I":
            elems.append(f"I {name} {node(t[0])} {node(t[1])} "
                         f"{srcval(name, value(t[2]) * 10**6)}")
        elif kind == "C":
            elems.append(f"C {name} {node(t[0])} {node(t[1])} {qs(value(t[2]))}")
        elif kind not in "VD":
            raise ValueError(f"card {name}: kind {kind} not handled by this audit")
    t0 = Q(rg["temperature"]["ref_c"]) + K0
    dios = []
    for kind, name, t in cards:
        if kind == "D":                 # [lnIs, XTI/N, q/(N·k_B), c·EG/T0, ln(area)]
            lnis, n_, xti, eg = dmods[t[2]]
            c = Q_OVER_K / n_
            area = num(t[3]) if len(t) > 3 else Q(1)
            dios.append(f"{name}:{node(t[0])}:{node(t[1])}:"
                        f"[{lnis},c{qs(xti / n_)},c{qs(c)},c{qs(c * eg / t0)},"
                        f"c{qs(ln_d(area, 'near'))}]")
    lst = lambda xs: "[" + ",".join(xs) + "]"

    def lam0(pol):
        lo, _ = rng(proc[pol]["lambda0"])
        return f"e{lam[pol]}" if pol in lam else f"c{qs(lo)}"

    def mlist(pol):
        return lst([f"e{mext[(pol, k)]}" if (pol, k) in mext else f"c{qs(rng(proc[pol][k])[0])}"
                    for k in mkeys])
    t = rg["temperature"]
    ov = {pol: (Q(proc[pol].get("cgso", 0)), Q(proc[pol].get("cgdo", 0))) for pol in "np"}
    cox = {pol: Q(proc[pol].get("cox", 0)) for pol in "np"}
    out = {}
    netlist_text = (
        f"nodes={lst(unknown)} rails={lst(f'{nd}:{nm}:{srcval(nm, v)}' for nd, nm, v in rails)} "
        f"techN={lam0('n')}:{qs(Q(proc['n']['kappa']))} "
        f"techP={lam0('p')}:{qs(Q(proc['p']['kappa']))} "
        f"T0={qs(Q(t['ref_c']) + K0)} elems={lst(elems)} "
        f"ovN={qs(ov['n'][0])}:{qs(ov['n'][1])} ovP={qs(ov['p'][0])}:{qs(ov['p'][1])} "
        f"coxN={qs(cox['n'])} coxP={qs(cox['p'])} modelN={mlist('n')} modelP={mlist('p')} "
        "vtOff=@ betaOff=@ resx=0 "
        f"diodes={lst(dios)}")
    out["netlist"] = netlist_check(netlist_text, mm["line"]("dvt0", cards),
                                   mm["line"]("dbeta", cards), mm["ext"])
    ivs = lambda lo_hi: f"[{qs(lo_hi[0])},{qs(lo_hi[1])}]"
    pr = lambda pol: ":".join(ivs(rng(proc[pol][k])) for k in ("mucox", "vt0", "eta"))
    out["ranges"] = (f"nmos={pr('n')} pmos={pr('p')} "
                     f"T=[{qs(Q(t['lo_c']) + K0)},{qs(Q(t['hi_c']) + K0)}] "
                     f"ext={lst(ivs(r) for _, r in ext)}")
    sp = rg.get("spec") or {}
    n = len(unknown)
    out["spec"] = (f"margin={qs(Q(sp['margin']))} dMin={qs(Q(sp['d_min']))} "
                   f"tbd={lst(sp.get('triode_by_design', []))} windows={n} rads={n}")
    g = sp.get("gain")
    if g is not None:
        inv = "true" if g.get("inverting", False) else "false"
        if "break" in g:
            kind = f"loop {g['break'][:-2]}"
        else:
            kind = f"transfer {idx[g['from']]} {unknown.index(g['to'])}"
        out["gainSpec"] = f"{kind} inverting={inv} min={qs(Q(g['min']))}"
    if pvt is not None:
        out["fits"], out["_pvtproblems"] = pvt_table(pvt, cards, rg, ext, unknown, g, net_path,
                                                     rg_path)
    if dmodel == "fit":
        # spec §18: the fit table, one window per MOS card in deck order, from the fit file the
        # header names (its sha256 checked here); values exact from the file's decimals
        fm = FIT_HEADER.search(text or "")
        if fm is None:
            raise ValueError("a fitted module without a `fit file <path> sha256 <hex>` header")
        fpath = header_file(fm.group(1))
        fbytes = fpath.read_bytes()
        if hashlib.sha256(fbytes).hexdigest() != fm.group(2):
            raise ValueError(f"fit file {fm.group(1)}: sha256 differs from the header's")
        ft = tomllib.loads(fbytes.decode("utf-8"), parse_float=Q)
        # the fit file's binding to the deck: the deck's sha256, and per M card
        # the model name, polarity, W and L the fitter simulated
        if ft.get("deck_sha256") != hashlib.sha256(pathlib.Path(net_path).read_bytes()).hexdigest():
            raise ValueError(f"fit file {fm.group(1)}: deck_sha256 is not the deck's sha256")
        fp, fnote = fit_rules(ft, cards, rg, text or "", fm.group(1))
        out["_fitproblems"], out["_note"], out["_fitfile"] = fp, fnote, ft
        if any(p.startswith("STOP ") for p in fp):
            return out
        half0 = ft.get("half")
        rows = []
        for kind, name, t_ in cards:
            if kind != "M":
                continue
            F = ft["device"][name]
            p_ = kv(t_[5:])
            c_ = F.get("card", {})
            want_c = (t_[4], models[t_[4]], num(p_["w"]) * num(p_.get("m", "1")), num(p_["l"]))
            if (c_.get("model"), c_.get("pol"), Q(c_.get("w", -1)), Q(c_.get("l", -1))) != want_c:
                raise ValueError(f"fit file {fm.group(1)}: card {name} records {c_}, the deck "
                                 f"has {want_c}")
            vals = (list(F["centre"]) + list(F.get("half", half0))
                    + [F[k] for k in ("c0", "c_g", "c_d", "c_b", "c_gg", "c_gd", "c_dd", "c_gb",
                                      "c_db", "c_bb")] + list(F["eps"]))
            rows.append(f"{name}:[" + lst(qs(Q(v)) for v in vals) + "]")
        out["fits"] = lst(rows)
    s = rg.get("solve")
    if s is not None:
        lo, hi = rng(s["force"]["value"])
        out["solveSpec"] = (f"free={idx[s['free']]} ref={idx[s['ref']]} "
                            f"node={unknown.index(s['force']['node'])} lo={qs(lo)} hi={qs(hi)} "
                            f"offsetMax={qs(Q(s['offset_max']))}")
    if sp.get("stab") is not None:                  # spec §19: [spec.stab] sigma_rad_s, exact
        out["stabSpec"] = f"sigma={qs(Q(sp['stab']['sigma_rad_s']))}"
    o = sp.get("offset")
    notes_ = []
    if o is not None:
        out["wins"], wp, wnote = offset_window(o, node, unknown, rails, rg)
        out["_mmproblems"] = wp
        notes_.append(wnote)
    if mm["devs"] or mm["exprs"] or mm["sizing"]:
        mp, mnote = mismatch_table(mm, cards, models, rg)
        out["_mmproblems"] = out.get("_mmproblems", []) + mp
        mmread = {i for i in mm["devs"].values()} | {i for p_ in mm["exprs"].values()
                                                       for mono in p_ for i in mono}
        notes_ += mnote + ([MM_LIMITS] if mmread - mm["sizing"] else [])
        if o is not None and mmread - mm["sizing"]:
            notes_.append(MM_OFFSET_NOTE)
    if g is not None and "break" not in g:
        # the transfer source names a source of the deck (not λ0, a model parameter, [params]
        # or a mismatch variable); with offsets the module's `srcfree`
        # lemma and the printed offsets are checked in problems()
        if g["from"] not in sources:
            out["_mmproblems"] = out.get("_mmproblems", []) + [
                f"[spec.gain] from = {g['from']} is not a source of the deck"]
    bw = sp.get("bw")
    if bw is not None:
        bwv, bwp, bwn = bw_spec(bw, sp, sources, idx, unknown)
        if bwv:
            out["bwSpec"] = bwv
        out["_bwproblems"] = bwp
        notes_.append(bwn)
    if any(notes_):
        out["_note"] = "; ".join(x for x in notes_ if x)
    if sp.get("ugf") is not None:
        out["ugfSpec"] = f"f={qs(Q(sp['ugf']['min_hz']))}"
    if sp.get("pm") is not None:
        deg = Q(sp["pm"]["min_deg"])
        f = qs(Q(sp["ugf"]["min_hz"])) if sp.get("ugf") is not None else "none"
        out["pmSpec"] = pm_check(deg, f, sp.get("xover") is not None)
    if sp.get("xover") is not None:
        x = sp["xover"]
        out["xSpec"] = f"fhi={qs(Q(x['max_hz']))} deg={qs(Q(sp['pm']['min_deg']))}"
    st = rg.get("states")
    if st is not None:
        b = st["box"]
        box = [rng(b)] * n if isinstance(b, list) else [rng(b[nd]) for nd in unknown]
        out["box"] = lst(ivs(r) for r in box)
        out["windows"] = lst(lst(ivs(rng(w[nd])) for nd in unknown) for w in st["windows"])
        # `Net.AllStates` counts the states inside the box only: the same box rule as [confine]
        # (independent review of BetaMultStartupPdStates, 2026-12-12)
        out["_problems"] = box_rail_problems(unknown, box, rails, rg, sources)
    cf = rg.get("confine")
    if cf is not None:
        # `box` a scalar interval
        # or one per node, as [states]; `region` an interval per confined node; every other node
        # takes its box interval
        b = cf["box"]
        box = [rng(b)] * n if isinstance(b, list) else [rng(b[nd]) for nd in unknown]
        out["box"] = lst(ivs(r) for r in box)
        # a sliced module's regions are per slice (no `region` key here; the box check below,
        # over R, applies to it as to a plain one)
        creg = cf.get("region", {})
        bad = sorted(set(creg) - set(unknown))
        if bad:
            raise ValueError(f"[confine] region names {bad}, not free nodes of the deck")
        reg = [rng(creg[nd]) if nd in creg else r for nd, r in zip(unknown, box)]
        if "region" in cf:
            out["region"] = lst(ivs(r) for r in reg)
        out["_problems"] = box_rail_problems(unknown, box, rails, rg, sources)
        out["_confine"] = True
        out["_note"] = None if "region" not in cf else "region against box: " + "; ".join(
            f"{nd} {ivs(r)} in {ivs(b)}" + (" (narrowed)" if r != b else "")
            for nd, r, b in zip(unknown, reg, box))
        # sliced ([[confine.slices]]): per slice its ranges (the base ranges with the listed
        # parameters overridden: temperature_c in °C, "n.mucox"/"n.vt0"/"n.eta" and the p ones,
        # or a ranged source by name) and its region (as `region`, the rest from the box)
        for k, sl in enumerate(cf.get("slices") or []):
            if not isinstance(sl, dict) or "region" not in sl:
                raise ValueError(f"[[confine.slices]] {k}: no region")
            pov, tk, eov = {}, (Q(t["lo_c"]) + K0, Q(t["hi_c"]) + K0), {}
            for key, v in sl.items():
                if key == "region":
                    continue
                if key == "temperature_c":
                    tk = (Q(v[0]) + K0, Q(v[1]) + K0)
                elif re.fullmatch(r"[np]\.(mucox|vt0|eta)", key):
                    pov[tuple(key.split("."))] = rng(v)
                elif key in sources:
                    eov[key] = rng(v)
                else:
                    raise ValueError(f"[[confine.slices]] {k}: parameter {key!r} not handled by "
                                     "this audit")
            prk = lambda pol: ":".join(ivs(pov.get((pol, x), rng(proc[pol][x])))
                                       for x in ("mucox", "vt0", "eta"))
            out[f"ranges_{k}"] = (f"nmos={prk('n')} pmos={prk('p')} "
                                  f"T=[{qs(tk[0])},{qs(tk[1])}] "
                                  f"ext={lst(ivs(eov.get(nm, r)) for nm, r in ext)}")
            sreg = sl["region"]
            bad = sorted(set(sreg) - set(unknown))
            if bad:
                raise ValueError(f"[[confine.slices]] {k}: region names {bad}, not free nodes")
            out[f"region_{k}"] = lst(ivs(rng(sreg[nd]) if nd in sreg else r)
                                     for nd, r in zip(unknown, box))
    if cand_exp is not None:
        out["cand"] = cand_exp
    return out


# ------------------------------------------------------------------ driver

def _header_path():
    """gen/net/header_path.py, the generator's path rule, loaded by file (standard library only;
    no other gen/net code is imported)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("header_path",
                                                  ROOT / "gen" / "net" / "header_path.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


HP = _header_path()


def header_file(rec: str) -> pathlib.Path:
    """The file a header path names: decoded by the generator's rule (`%20` is a space, `%25` a
    percent sign, `%2D` a dash), relative to the repository root unless absolute."""
    return ROOT / HP.decode(rec)


HEADER_PIN = re.compile(r"^(netlist|ranges): (\S+) sha256 ([0-9a-f]{64})$", re.M)

# Modules the value audit does not audit, each with its reason. Every other module must pin its
# deck and its ranges file (and, for a fitted kind, its fit file) in the header, each existing
# and with the pinned sha256; a module that is neither audited nor listed here is a problem.
SPECIAL = {}

COUNTS = {"audited": [], "special": []}     # filled by problems(); printed by main()


def header_inputs(text: str):
    """(deck, ranges file) the header pins, decoded; None if either line is missing."""
    pins = {k: v for k, v, _ in HEADER_PIN.findall(_header_text(text))}
    if "netlist" not in pins or "ranges" not in pins:
        return None
    return header_file(pins["netlist"]), header_file(pins["ranges"])


def _header_text(text: str) -> str:
    m = re.match(r"/-\n(.*?)\n-/\n", text, re.S)
    return m.group(1) if m else ""


MODEL_LINE = re.compile(r"^device model: (\w+) \(", re.M)
FAMILY_LINE = re.compile(r"^device family: (PVT-box fitted|fitted) \(spec §18", re.M)
FAMILY_MODEL = {"fitted": "fit", "PVT-box fitted": "fitpvt"}


def model_line_problems(header: str, ranges: pathlib.Path) -> list:
    """Every module's header names its device model: exactly one `device model: <name> (…` line
    (or, for a fitted family, one `device family: …` line), and the name is the `device_model`
    of the pinned ranges file (`level1t` when the file sets none). Read here from the two
    texts, not through the generator."""
    named = MODEL_LINE.findall(header) + [FAMILY_MODEL[f] for f in FAMILY_LINE.findall(header)]
    if len(named) != 1 or len(re.findall(r"^device (?:model|family):", header, re.M)) != 1:
        return ["the header does not name the device model (exactly one `device model: <name> "
                "(…` or `device family: …` line is required)"]
    m = re.search(r'^device_model\s*=\s*"(\w+)"', ranges.read_text(encoding="utf-8"), re.M)
    want = m.group(1) if m else "level1t"
    if named[0] != want:
        return [f"the header names device model {named[0]}; the pinned ranges file selects {want}"]
    return []


def pin_problems(text: str) -> list:
    """The header's deck and ranges pins: both present, each file existing with the pinned
    sha256 (a module without them is an error, never a skip)."""
    out = []
    pins = {k: (v, h) for k, v, h in HEADER_PIN.findall(_header_text(text))}
    for k in ("netlist", "ranges"):
        if k not in pins:
            out.append(f"no `{k}: <path> sha256 <hex>` line in the header (values not audited)")
            continue
        p = header_file(pins[k][0])
        if not p.is_file():
            out.append(f"{k} {pins[k][0]} (read as {p}) does not exist")
        elif hashlib.sha256(p.read_bytes()).hexdigest() != pins[k][1]:
            out.append(f"{k} {pins[k][0]}: sha256 differs from the header's")
    if not out:
        out += model_line_problems(_header_text(text), header_file(pins["ranges"][0]))
    return out


def bw_value_problems(m: str, g) -> list:
    """The module's bwSpec as Lean prints it: f > 0, 0 < a ≤ 1, b ≥ 1 (at ω = 0
    |H| = |z₀|, so other values make the statement false; checked on the value, whatever the
    ranges file says)."""
    if g is None:
        return []                       # reported as "Lean printed no value"
    v = re.fullmatch(r"src=(\d+) out=(\d+) f=(-?\d+)/(\d+) a=(-?\d+)/(\d+) b=(-?\d+)/(\d+)", g)
    if not v:
        return [f"{m}.bwSpec: not of the printed form: {g[:80]}"]
    f, a, b = (Q(int(v.group(i)), int(v.group(i + 1))) for i in (3, 5, 7))
    out = []
    if f <= 0:
        out.append(f"{m}.bwSpec: f = {qs(f)} ≤ 0")
    if a <= 0 or a > 1:
        out.append(f"{m}.bwSpec: a = {qs(a)} outside (0, 1]")
    if b < 1:
        out.append(f"{m}.bwSpec: b = {qs(b)} < 1")
    return out


def srcfree_value_problems(m: str, net, gs) -> list:
    """Gain with offsets: the transfer source occurs in no vtOff/betaOff expression, recomputed
    from the offsets as Lean prints them (independently of the module's `srcfree` lemma)."""
    if net is None or gs is None:
        return []
    k = re.match(r"transfer (\d+) \d+ ", gs)
    vm = re.search(r" vtOff=(\[.*?\]) betaOff=(\[.*?\]) ", net)
    if not k or not vm:
        return [f"{m}.srcfree: no transfer source or no printed offsets to recompute it from"]
    src = int(k.group(1))
    hits = [f"{nm}[{j}]" for nm, txt in (("vtOff", vm.group(1)), ("betaOff", vm.group(2)))
            for j, p in enumerate(pex_list(txt)) if any(src in mono for mono in p)]
    return [f"{m}.srcfree: the gain's source e{src} occurs in {', '.join(hits)} (the gain would "
            "not be the frozen-offset one)"] if hits else []


def problems(modules, lean_out: str, texts: dict, defs: dict) -> list:
    """Mismatches between Lean's AUDIT-VAL lines and the independent expectations."""
    got = parse(lean_out)
    out = []
    COUNTS["audited"], COUNTS["special"] = [], []
    for m in modules:
        if m in SPECIAL:
            COUNTS["special"].append(m)
            continue
        pp = pin_problems(texts[m])
        if pp:
            out += [f"{m}: {p}" for p in pp]
            continue
        hi = header_inputs(texts[m])
        COUNTS["audited"].append(m)
        if "tree" in defs[m] and "part_0" in defs[m]:
            # a sharded PVT-box gain module: `tree` (what `joined` checks) is the parse of the
            # whole certificate the final file pins
            _, why = shard_cert(m)
            if why:
                out.append(f"{m}.treecert: {why}")
            elif got.get(f"{m}.treecert") != "true":
                out.append(f"{m}.treecert: `tree` is not the parse of the pinned certificate "
                           f"(Lean printed {got.get(f'{m}.treecert')!r})")
        try:
            exp = expected(*hi, texts[m])
        except (ValueError, KeyError, OSError) as e:
            out.append(f"{m}: values not audited: {e}")
            continue
        out += [f"{m}.box: {p}" for p in exp.get("_problems", [])]
        out += [f"{m}.fits: {p.removeprefix('STOP ')}" for p in exp.get("_fitproblems", [])]
        out += [f"{m}.pvt: {p}" for p in exp.get("_pvtproblems", [])]
        if "_fitfile" in exp and f"{m}.fits" in got:
            out += [f"{m}.fits: {p}" for p in fit_eval_problems(got[f"{m}.fits"], exp["_fitfile"])]
        out += [f"{m}.mismatch: {p}" for p in exp.get("_mmproblems", [])]
        out += [f"{m}.bw: {p}" for p in exp.get("_bwproblems", [])]
        if "bwSpec" in defs[m]:
            out += bw_value_problems(m, got.get(f"{m}.bwSpec"))
        if "gainSpec" in defs[m] and "srcfree" in texts[m]:
            out += srcfree_value_problems(m, got.get(f"{m}.netlist"), got.get(f"{m}.gainSpec"))
        if "pboxes" in defs[m]:
            out += pboxes_problems(m, got)
        if "slices" in defs[m]:
            if not exp.get("_confine"):         # set only from a [confine] section
                out.append(f"{m}.box: no [confine] box in the ranges file, so the box is not "
                           "compared and its coverage of the rails over R is not checked")
            out += sliced_problems(m, got, texts[m])
        if "cand" in defs[m] and "cand" not in exp:
            out.append(f"{m}.cand: no docstring point (\"/-- The dead point: one source value per "
                       "free node (…). -/\") before `def cand` to compare it with")
        for d in defs[m]:
            if not printer(d, defs[m]) or d not in exp:
                continue
            g = got.get(f"{m}.{d}")
            if g is None:
                out.append(f"{m}.{d}: Lean printed no value")
            elif callable(exp[d]):
                why = exp[d](g)
                if why:
                    out.append(f"{m}.{d}: the module's value differs from the inputs' ({why})")
            elif g != exp[d]:
                i = next((k for k in range(min(len(g), len(exp[d]))) if g[k] != exp[d][k]),
                         min(len(g), len(exp[d])))
                out.append(f"{m}.{d}: the module's value differs from the inputs' "
                           f"(at {i}: module …{g[max(0, i - 30):i + 50]}… inputs "
                           f"…{exp[d][max(0, i - 30):i + 50]}…)")
    return out


_IVQ = re.compile(r"\[(-?\d+)/(\d+),(-?\d+)/(\d+)\]")
NOTES = []          # (module, line): printed by main after the audit (sliced slice tables)


def _ranges_ivs(line: str):
    """(seven process/temperature intervals, ext intervals) of a printed `ranges` line."""
    head, _, ext = line.partition(" ext=")
    iv = lambda t: [(Q(int(a), int(b)), Q(int(c), int(d))) for a, b, c, d in _IVQ.findall(t)]
    return iv(head), iv(ext)


def _fmt(iv):
    return f"[{qs(iv[0])}, {qs(iv[1])}]"


def sliced_problems(m: str, got: dict, text: str) -> list:
    """Sliced confinement, on the values Lean
    printed (what the statement reads): every slice's ext list has nx entries, every slice
    meets R in a set of nonzero width (in each parameter the intersection is non-empty, and
    of positive width where R's interval has positive width), and no two slices whose ranges
    intersect have disjoint regions (at a shared point the theorem would say there is no DC
    solution in the box). A slice that is not inside R is reported in the notes, not as a
    problem. The per-slice table (every parameter, region, box, hull of the regions) goes to
    NOTES."""
    out = []
    NOTES[:] = [x for x in NOTES if x[0] != m]          # one table per module per audit
    k = 0
    while f"{m}.ranges_{k}" in got:
        k += 1
    mn = re.search(r"^def netlist\s*:\s*NetCheck\.Netlist\s+(\d+)\s+(\d+)\s+(\d+)", text, re.M)
    if k == 0 or f"{m}.ranges" not in got or f"{m}.box" not in got or mn is None:
        return [f"{m}: sliced confinement values not printed (ranges, ranges_k, box, netlist)"]
    nx = int(mn.group(3))
    R7, Rx = _ranges_ivs(got[f"{m}.ranges"])
    R = R7 + Rx
    box = [(Q(int(a), int(b)), Q(int(c), int(d))) for a, b, c, d in _IVQ.findall(got[f"{m}.box"])]
    names = ["n.mucox", "n.vt0", "n.eta", "p.mucox", "p.vt0", "p.eta", "T"] + \
            [f"ext{j}" for j in range(len(Rx))]
    sl, regs = [], []
    for i in range(k):
        s7, sx = _ranges_ivs(got[f"{m}.ranges_{i}"])
        reg = [(Q(int(a), int(b)), Q(int(c), int(d)))
               for a, b, c, d in _IVQ.findall(got.get(f"{m}.region_{i}", ""))]
        if len(reg) != len(box):
            out.append(f"{m}.region_{i}: {len(reg)} intervals printed, the box has {len(box)}")
        if len(sx) != nx:
            out.append(f"{m}.ranges_{i}: ext has {len(sx)} entries, the netlist nx = {nx} "
                       "(Params.In reads a missing entry as [0, 0])")
        S = s7 + sx
        for j, ((rl, rh), (sl_, sh)) in enumerate(zip(R, S)):
            lo, hi = max(rl, sl_), min(rh, sh)
            if lo > hi or (rl < rh and lo == hi):
                out.append(f"{m}.ranges_{i}: {names[j]} {_fmt((sl_, sh))} meets R's "
                           f"{_fmt((rl, rh))} in {'nothing' if lo > hi else 'a single point'}")
        outside = [names[j] for j, ((rl, rh), (sl_, sh)) in enumerate(zip(R, S))
                   if sl_ < rl or sh > rh]
        if outside:
            NOTES.append((m, f"slice {i} reaches outside R in {', '.join(outside)} "
                             "(sound, a stronger claim)"))
        sl.append(S)
        regs.append(reg)
    for a in range(k):
        for b in range(a + 1, k):
            meet = all(max(x[0], y[0]) <= min(x[1], y[1]) for x, y in zip(sl[a], sl[b]))
            disj = [j for j, (x, y) in enumerate(zip(regs[a], regs[b]))
                    if max(x[0], y[0]) > min(x[1], y[1])]
            if meet and disj:
                out.append(f"{m}: slices {a} and {b} share parameter points but their regions are "
                           f"disjoint at node(s) {disj}: the theorem would say no DC solution in the "
                           "box there")
    # the table
    at = lambda S, j: S[j] if j < len(S) else None                        # noqa: E731
    vary = [j for j in range(len(R)) if any(at(S, j) != R[j] for S in sl)]
    conf = sorted({j for reg in regs for j, (r, bx) in enumerate(zip(reg, box)) if r != bx})
    for i in range(k):
        NOTES.append((m, f"slice {i}: " + "; ".join(
            f"{names[j]} {_fmt(sl[i][j]) if at(sl[i], j) else 'missing'}"
            for j in range(len(R))) +
                     " | region " + "; ".join(f"node {j} {_fmt(regs[i][j]) if at(regs[i], j) else 'missing'}"
                                              for j in conf) +
                     " | box " + "; ".join(f"node {j} {_fmt(box[j])}" for j in conf)))
    if conf and all(len(r) == len(box) for r in regs):
        hull = [(min(r[j][0] for r in regs), max(r[j][1] for r in regs)) for j in conf]
        NOTES.append((m, "hull of the regions: " + "; ".join(
            f"node {j} {_fmt(h)}" for j, h in zip(conf, hull)) +
            f" (sliced parameters: {', '.join(names[j] for j in vary) or 'none'})"))
    return out


FX_D = 10 ** 12          # NetCheck fixed point (spec §2)


def _skel_boxes(toks, box, fuel=200):
    """The shard boxes of a skeleton token list (after `NSS`) from `box`, in prefix order, as
    NetCheck.skelBoxes (a split needs lo < cut < hi on its dimension; at most 200 splits on a
    path); (boxes, rest) or None."""
    if not toks:
        return None
    t, rest = toks[0], toks[1:]
    if t == "Z":
        return [box], rest
    if t != "S" or fuel == 0 or len(rest) < 2 or not re.fullmatch(r"\d+", rest[0]) \
            or not re.fullmatch(r"-?\d+", rest[1]):
        return None
    dim, cut = int(rest[0]), int(rest[1])
    if not (dim < len(box) and box[dim][0] < cut < box[dim][1]):
        return None
    lo = box[:dim] + [(box[dim][0], cut)] + box[dim + 1:]
    hi = box[:dim] + [(cut, box[dim][1])] + box[dim + 1:]
    a = _skel_boxes(rest[2:], lo, fuel - 1)
    if a is None:
        return None
    b = _skel_boxes(a[1], hi, fuel - 1)
    if b is None:
        return None
    return a[0] + b[0], b[1]


def pboxes_problems(m: str, got: dict) -> list:
    """A sharded states v3 module: `pboxes` must be the skeleton's shard boxes from the root box
    of the printed ranges (`rootBox`: each parameter's lo·10^12 rounded down, hi·10^12 up), in
    prefix order. `skchecked` proves the same in Lean; this recomputes it from the printed
    values with the audit's own arithmetic."""
    if f"{m}.skel" not in got or f"{m}.pboxes" not in got or f"{m}.ranges" not in got:
        return [f"{m}: skel, pboxes or ranges not printed (sharded states v3 values)"]
    toks = got[f"{m}.skel"].split()
    head, _, ext = got[f"{m}.ranges"].partition(" ext=")
    ivs = [(Q(int(a), int(b)), Q(int(c), int(d)))
           for a, b, c, d in re.findall(r"\[(-?\d+)/(\d+),(-?\d+)/(\d+)\]", head + ext)]
    root = [(math.floor(lo * FX_D), math.ceil(hi * FX_D)) for lo, hi in ivs]
    r = _skel_boxes(toks[1:], root) if toks[:1] == ["NSS"] else None
    if r is None or r[1]:
        return [f"{m}.skel: not a skeleton (`NSS` then S dim cut … / Z) whose splits are valid "
                "on the root box"]
    want = "[" + ",".join("[" + ",".join(f"{a}:{b}" for a, b in bx) + "]" for bx in r[0]) + "]"
    if got[f"{m}.pboxes"] != want:
        return [f"{m}.pboxes: not the skeleton's shard boxes from the root box "
                f"({len(r[0])} shards expected)"]
    return []


def notes(modules) -> list:
    """(module, line) for the modules whose expectations carry a note (a confinement module's
    region against its box, node by node, so that the narrowing is visible)."""
    out = []
    for m in modules:
        p = ROOT / "AnalogLeanCerts" / f"{m}.lean"
        hi = header_inputs(p.read_text(encoding="utf-8")) if p.exists() else None
        try:
            note = expected(*hi, p.read_text(encoding="utf-8")).get("_note") if hi else None
        except (ValueError, KeyError, OSError):
            note = None
        if note:
            out.append((m, note))
    return out


def audit(modules) -> list:
    """Run the Lean dump of `modules` and return the mismatches (empty: all equal)."""
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_cert_axioms as ca
    texts = {m: ca.module_text(m) for m in modules}
    defs = {m: sorted(ca.decl_names(texts[m])) for m in modules}
    out = ca.lean_src(ca.cert_imports() + lean_dump([(m, defs[m]) for m in modules]))
    if "AUDIT-VAL" not in out:
        return [f"the value audit's Lean dump printed nothing: {out.strip()[-400:]}"]
    return problems(modules, out, texts, defs)


OK_LINE = ("cert values OK: {} modules (netlist, ranges, spec, gain/solve/ugf/pm/xover specs, "
           "states box and windows, confinement box and region equal to the inputs, read independently; a dead module's "
           "cand equal to the point its docstring describes)")


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_cert_axioms as ca
    modules = argv or ca.modules_on_disk()
    ps = audit(modules)
    for p in ps:
        print(p)
    for m, note in notes(modules) + NOTES:
        print(f"{m}: {note}")
    print(counts_line(modules))
    if not ps:
        print(OK_LINE.format(len(modules)))
    return 1 if ps else 0


def counts_line(modules) -> str:
    """How many of the modules the last audit compared, and which it left out by SPECIAL."""
    sp = COUNTS["special"]
    return (f"cert values: {len(COUNTS['audited'])} of {len(modules)} modules audited, {len(sp)} "
            f"in the special list" + (f" ({', '.join(f'{m}: {SPECIAL[m]}' for m in sp)})"
                                      if sp else ""))


if __name__ == "__main__":
    sys.exit(main())
