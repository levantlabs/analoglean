"""Audit of a PVT-box fitted module's inputs (spec §18.8, audit rules A1, A3 (band rule on the recorded
evidence), A4 (lists), A5–A8, A10, A12). Untrusted tooling: it prints what the theorem's meaning
rests on and exits 1 on a failed rule. Rules that need simulation (A3/A4 measurements, A4b, A9)
are the evidence scripts' job; their recorded results are read from the fit file.

    python -m gen.net.audit_pvt DECK RANGES --pdk PDK_ROOT [--cert CERT.json ...] [--module FILE.lean ...]

PDK_ROOT is the directory holding `sky130A/` (the fit file's [library] paths are relative to it)."""
import argparse
import hashlib
import os
import pathlib
import re
import sys
import tomllib
from fractions import Fraction

from . import netlist, prove_fitpvt, ranges
from .devmodels import fitpvt as FP

BAND_FACTOR = Fraction(5, 4)


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def mc_readers(montecarlo, critical, models):
    """{variable: set of polarities} that montecarlo.spice reads for parameters of the given
    `{pol: card model}` devices (any bin), and the list of critical.spice variables."""
    crit = [m.group(1).lower() for m in re.finditer(r"\.param\s+(\w+)\s*=", open(critical).read())]
    mc = open(montecarlo).read().lower()
    out = {}
    for pol, model in models.items():
        for m in re.finditer(r"^\+?\s*sky130_fd_pr__" + re.escape(model) + r"__\w+?\s*=\s*'([^']*)'",
                             mc, re.M):
            for v in crit:
                if re.search(r"\b" + v + r"\b", m.group(1)):
                    out.setdefault(v, set()).add(pol)
    return out, crit


def band_rule(ev):
    """The frozen band rule (§7.4) on the recorded errors (% of vmax), per quantity."""
    q = lambda k: [Fraction(str(x)) for x in ev[k]]
    tr, vx, en, hg, hb, dr = (q(k) for k in ("train", "vertex", "ends", "held_gauss",
                                             "held_box_face", "dropped_term"))
    return [max(BAND_FACTOR * max(tr[i], vx[i], en[i]) + dr[i], BAND_FACTOR * max(hg[i], hb[i]))
            for i in range(4)]


def sigma_problems(t, critical):
    """Each coordinate's sigma against `.param <v> = ... AGAUSS(0, <sigma>, 1)` in critical.spice."""
    text = open(critical).read()
    out = []
    for k, c in t["coords"].items():
        if not isinstance(c, dict):
            continue
        m = re.search(r"^\.param\s+" + re.escape(k) + r"\s*=.*?AGAUSS\(\s*0\s*,\s*([\d.eE+-]+)\s*,",
                      text, re.M | re.I)
        if m is None:
            out.append(f"{k}: no AGAUSS line in critical.spice")
        elif Fraction(m.group(1)) != Fraction(str(c["sigma"])):
            out.append(f"{k}: sigma {c['sigma']} in the fit file, {m.group(1)} in critical.spice")
    return out


def box_problems(t, log):
    m = re.search(r"draws (\d+), kept (\d+)", open(log).read())
    box = t.get("box", {})
    kept = len([c for c in t["coords"].values() if isinstance(c, dict)])
    out = []
    if m is None:
        return [f"{log}: no 'draws N, kept M' line"]
    if (box.get("draws"), box.get("inside")) != (int(m.group(1)), int(m.group(2))):
        out.append(f"[box] {box.get('draws')}/{box.get('inside')} is not {log}'s "
                   f"{m.group(1)}/{m.group(2)}")
    if box.get("kept") != kept:
        out.append(f"[box] kept {box.get('kept')} is not the fit file's {kept} coordinates")
    return out


def corner_problems(t, direct, cornerlog):
    cr = t.get("corners", {})
    out = []
    want = {}
    for ln in open(direct).read().splitlines()[1:]:
        m = re.match(r"(.+?)\s+([\d.]+)\s+([+-][\d.]+)%\s+([\d.]+)\s+([+-][\d.]+)%$", ln.strip())
        if m:
            nm = m.group(1)
            key = nm.split()[0] if nm.endswith(" corner card") else nm
            want[key] = tuple(Fraction(m.group(i)) for i in range(2, 6))
    for r in cr.get("rows", []):
        got = tuple(Fraction(str(r[k])) for k in ("n_ua", "n_pct", "p_ua", "p_pct"))
        if want.get(r["card"]) != got:
            out.append(f"row {r['card']}: {got} is not {direct}'s {want.get(r['card'])}")
        if (r["kind"] == "corner") != (r["card"] in ("tt", "ss", "ff", "sf", "fs")):
            out.append(f"row {r['card']}: kind {r['kind']} does not match the card")
    miss = {}
    for ln in open(cornerlog).read().splitlines():
        m = re.match(r"(ss|ff|sf|fs) joint\s+k= ([\d.]+) .*\| max resid I/gm/gds/gmb: (.*)$", ln)
        if m:
            if Fraction(m.group(2)) > Fraction(str(cr.get("fit_sigma"))):
                out.append(f"{m.group(1)}: the fit reaches {m.group(2)} sigma, beyond the fit "
                           f"file's ±{cr.get('fit_sigma')}")
            miss[m.group(1)] = max(Fraction(v) for part in m.group(3).split()
                                   for v in part.split(":")[1].split("/"))
    mp = {k: Fraction(str(v)) for k, v in cr.get("miss_pct", {}).items()}
    if mp != miss:
        out.append(f"miss_pct {cr.get('miss_pct')} is not {cornerlog}'s joint-fit maxima "
                   f"{ {k: float(v) for k, v in miss.items()} }")
    thr = Fraction(str(cr.get("no_fit_within_pct", 0)))
    un = sorted(k for k, v in miss.items() if v > thr)
    if sorted(cr.get("no_fit_within", [])) != un:
        out.append(f"no_fit_within {cr.get('no_fit_within')} is not the corners missed by more "
                   f"than {float(thr)} %: {un}")
    return out


def evidence_dir(fit_path, given=None):
    """The directory of the A11 evidence logs: the one given, else by convention the directory
    beside the fit file, `<name>_fit.toml` -> `<name>_evidence/`, when it exists; else None
    (the audit then fails A11-evidence: no silent pass without the logs)."""
    if given:
        return given
    fit_path = str(fit_path)
    if fit_path.endswith("_fit.toml"):
        beside = fit_path[:-len("_fit.toml")] + "_evidence"
        if os.path.isdir(beside):
            return beside
    return None


_PIN = {"netlist": re.compile(r"^netlist: (\S+) sha256 ([0-9a-f]{64})$", re.M),
        "ranges": re.compile(r"^ranges: (\S+) sha256 ([0-9a-f]{64})$", re.M),
        "fit file": re.compile(r"\bfit file (\S+) sha256 ([0-9a-f]{64})"),
        "certificate": re.compile(r"^certificate: (\S+) sha256 ([0-9a-f]{64})$", re.M)}


def module_pin_problems(module, files):
    """A committed module's header pins against the files the audit reads: `files` maps
    netlist, ranges and fit file to paths; each pin must be present once and equal the file's
    sha256. A `certificate: <Name>/cert.nc2` pin (a sharded module) is checked against that
    file beside the module. Returns (problems, what was checked)."""
    with open(module, encoding="utf-8") as f:
        head = f.read(1 << 16)
    head = head[:head.find("-/") + 2] if head.startswith("/-") and "-/" in head else ""
    name = os.path.basename(module)
    bad, seen = [], []
    for key, path in files.items():
        pins = _PIN[key].findall(head)
        if len(pins) != 1:
            bad.append(f"{name}: {len(pins)} header pins of the {key}, expected one" if pins
                       else f"{name}: no `{key}: … sha256 …` pin in the header")
        elif pins[0][1] != sha(path):
            bad.append(f"{name}: the {key} pin ({pins[0][0]}) is not the sha256 of "
                       f"{os.path.relpath(path, FP.ROOT)} read now")
        else:
            seen.append(key)
    stem = os.path.splitext(name)[0]
    certs_root = pathlib.Path(os.path.dirname(os.path.dirname(os.path.abspath(module))))
    text = head_all(module)
    ca = _cert_axioms()
    kind = ca.kind_of(text)
    m = re.fullmatch(r"gain_fitpvts_(\d+)", kind)
    odd = [ln for ln in text.split("\n") if re.match(r"\s*import\b", ln)
           and not re.fullmatch(r"import [\w.]+", ln)]
    if odd:
        bad.append(f"{name}: import lines not in the generated form `import <Module>`: {odd!r}")
    if m:
        # a sharded PVT-box gain module, by its kind: the certificate audit's rules for its file
        # set, imports and the one canonical cert.nc2 pin (no second rule here)
        if os.path.basename(os.path.dirname(os.path.abspath(module))) != "AnalogLeanCerts":
            bad.append(f"{name}: a sharded module is audited in place (AnalogLeanCerts/{name})")
        else:
            probs = ca.sharded_file_problems(stem, certs_root)
            if not any("certificate" in x for x in probs):
                probs += [x for x in ca.pvt_cert_pin_problems(stem, text, certs_root)
                          if x not in probs]
            parts = len(list((certs_root / "AnalogLeanCerts" / stem).glob("Part*.lean")))
            if parts != int(m.group(1)):
                probs.append(f"the kind {kind} says {m.group(1)} parts, "
                             f"AnalogLeanCerts/{stem}/ holds {parts}")
            if probs:
                bad += [f"{name}: {x}" for x in probs]
            else:
                seen.append(f"{stem}/cert.nc2")
    elif kind == "dc_fitpvt":
        if re.search(r"^certificate:", head, re.M):
            bad.append(f"{name}: a `certificate:` header line in a module that is not sharded "
                       "(its certificate is in the file)")
        if os.path.isdir(os.path.join(os.path.dirname(os.path.abspath(module)), stem)):
            bad.append(f"{name}: a directory {stem}/ beside a module that is not sharded")
    else:
        bad.append(f"{name}: kind {kind!r} is not a PVT-box module (dc_fitpvt or gain_fitpvts_N)")
    return bad, f"{name}: {', '.join(seen)} pins match"


def head_all(module):
    """The module's text (a sharded module's final file is small; the header rule of
    check_cert_axioms reads the whole text)."""
    with open(module, encoding="utf-8") as f:
        return f.read()


def _cert_axioms():
    """scripts/check_cert_axioms.py, loaded once (its pvt_cert_pin_problems is the rule)."""
    import importlib.util
    global _CA
    if _CA is None:
        path = os.path.join(FP.ROOT, "scripts", "check_cert_axioms.py")
        spec = importlib.util.spec_from_file_location("check_cert_axioms_a12", path)
        _CA = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(_CA)
    return _CA


_CA = None


def a12_problems(deck, rgpath, fit_path, t, certs=(), modules=()):
    """Rule A12: the deck is the one the fit was made for; each search certificate (`--cert`,
    its .claim.json) was made for this deck and ranges file; each module (`--module`) pins this
    deck, ranges file and fit file (and its cert.nc2). Returns (problems, ok text). With
    neither, the rule says that no certificate was checked here: a committed module's
    certificate is checked by scripts/check_cert_axioms.py and check_cert_values.py."""
    bad = [] if t.get("deck_sha256") == sha(deck) else [
        f"deck sha256 {sha(deck)} is not the fit file's {t.get('deck_sha256')}"]
    import json
    for c in certs:
        cl = json.load(open(c + ".claim.json" if not c.endswith(".claim.json") else c))
        if cl.get("netlist_sha256") != sha(deck) or cl.get("ranges_sha256") != sha(rgpath):
            bad.append(f"{c}: made for another netlist or ranges file")
    done = []
    for m in modules:
        b, ok = module_pin_problems(m, {"netlist": deck, "ranges": rgpath, "fit file": fit_path})
        bad += b
        done.append(ok)
    if certs or modules:
        text = (f"deck matches; {len(certs)} search certificate(s) for this deck and ranges"
                + "".join(f"; {d}" for d in done))
    else:
        text = ("deck matches; no certificate or module given, so none is checked by this rule "
                "(a committed module's certificate: scripts/check_cert_axioms.py and "
                "check_cert_values.py; pass --module to check its pins here)")
    return bad, text


def audit(deck, rgpath, pdk, certs=(), out=print, evidence=None, modules=()):
    rg = ranges.load(rgpath)
    net = netlist.load(deck, models=rg.models)
    fit_path = os.path.join(FP.ROOT, rg.fit_file) \
        if not os.path.isabs(rg.fit_file) else rg.fit_file
    with open(fit_path, "rb") as f:
        t = tomllib.load(f)
    fails = []

    def rule(name, bad, ok_text):
        if bad:
            fails.append(name)
            for b in bad:
                out(f"{name} FAIL: {b}")
        else:
            out(f"{name} ok: {ok_text}")

    # A1: library files and their sha256
    bad = []
    for rel, want in t["library"].items():
        p = os.path.join(pdk, rel)
        got = sha(p) if os.path.exists(p) else "missing"
        if got != want:
            bad.append(f"{rel}: sha256 {got}, fit file {want}")
    rule("A1", bad, f"{len(t['library'])} library files match the fit file's sha256")
    out(f"  MC section: {t['mc']['section']}; {t['mc']['variables']} variables")
    # A12: the deck the fit was made for, and the certificates or modules for these inputs
    rule("A12", *a12_problems(deck, rgpath, fit_path, t, certs, modules))
    # A5: readers from the hashed montecarlo.spice
    lib = {os.path.basename(k): os.path.join(pdk, k) for k in t["library"]}
    models = {}
    for F in t["device"].values():
        models[F["card"]["pol"]] = F["card"]["model"]
    rd, crit = mc_readers(lib["montecarlo.spice"], lib["critical.spice"], models)
    bad = []
    for k, c in t["coords"].items():
        if not isinstance(c, dict):
            continue
        want = "".join(sorted(rd.get(k, set())))
        if "".join(sorted(c["read_by"])) != want:
            bad.append(f"{k}: fit file read_by {c['read_by']!r}, montecarlo.spice readers {want!r}")
    why = FP.a5_problems(rg)
    if why:
        bad.append(why)
    shared = [k for k, c in t["coords"].items() if isinstance(c, dict) and len(c["read_by"]) == 2]
    rule("A5", bad, f"model lists pinned to the montecarlo.spice readers; shared {shared}")
    # A4 lists
    acting = set(rd)
    kept = {k for k, c in t["coords"].items() if isinstance(c, dict)}
    out(f"A4: dropped {t['coords'].get('dropped', [])}; acting on no device of the deck: "
        f"{len([v for v in crit if v not in acting])} of {len(crit)} critical.spice variables")
    dropped, inert = set(t["coords"].get("dropped", [])), set(t["coords"].get("inert", []))
    has_area = bool(re.search(r"\b(ad|as|pd|ps)\s*=", open(deck).read(), re.I))
    bad = [f"dropped variable {v} is not read" for v in sorted(dropped) if v not in acting]
    bad += [f"variable {v} is read but is neither kept, dropped nor inert"
            for v in sorted(acting - kept - dropped - inert)]
    if inert and has_area:
        bad.append(f"inert {sorted(inert)} were measured inert without junction area; this deck "
                   "gives junction areas")
    out(f"A4: inert (read, no measured effect on this deck): {sorted(inert)}")
    rule("A4", bad, "every read variable is kept, dropped or inert")
    # A6, A7, A8 and the table conditions
    rule("A6-A8", prove_fitpvt.problems(net, rg), "coordinate ranges, names, copies, loop break, "
         "d0 - hd > 0")
    # A3: stored bands against the frozen rule on the recorded evidence
    bad = []
    for nm, F in t["device"].items():
        ev, vmax = F["evidence"], [Fraction(str(x)) for x in F["vmax"]]
        eps = [Fraction(x) for x in F["eps"]]
        need = band_rule(ev)
        jn = Fraction(str(ev["gbd_plus_gbs_uS"]))
        for i, nmq in enumerate(("I", "gm", "gds", "gmb")):
            req = need[i] / 100 * vmax[i] + (jn if i else 0)
            if eps[i] < req * (1 - Fraction(1, 1000)):        # evidence rounded to 4 digits
                bad.append(f"{nm} {nmq}: band {float(eps[i]):.6g} < rule {float(req):.6g}")
    rule("A3", bad, f"every stored band meets the frozen rule on the recorded errors "
         f"({len(t['device'])} cards)")
    # A11 figures (review I5): sigma against critical.spice; [box] and [corners] against the
    # evidence logs they were taken from
    rule("A11-sigma", sigma_problems(t, lib["critical.spice"]),
         "every coordinate's sigma is critical.spice's AGAUSS sigma")
    evidence = evidence_dir(fit_path, evidence)
    if evidence:
        out(f"A11: evidence logs read from {os.path.relpath(evidence, FP.ROOT)}")
        rule("A11-box", box_problems(t, os.path.join(evidence, "holdcountB.log")),
             "[box] is holdcountB.log's count")
        rule("A11-corners", corner_problems(t, os.path.join(evidence, "directB.log"),
                                            os.path.join(evidence, "cornerB_k3.log")),
             "[corners] rows are directB.log's, misses are cornerB_k3.log's joint fits")
    else:
        fails.append("A11-evidence")
        out("A11-evidence FAIL: no --evidence directory and none beside the fit file "
            "(<name>_fit.toml -> <name>_evidence/ with holdcountB.log, directB.log, cornerB_k3.log)")
    # A10: non-channel currents and junction area
    for nm, F in t["device"].items():
        nc = F.get("nonchannel", {})
        out(f"A10: {nm}: " + ", ".join(f"{k} {v:g}" for k, v in nc.items()))
    out("A10: deck junction areas: none given (ad = as = pd = ps = 0 by the pm3 defaults)"
        if not re.search(r"\b(ad|as|pd|ps)\s*=", open(deck).read(), re.I)
        else "A10: deck gives junction areas")
    return fails


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("deck")
    ap.add_argument("ranges")
    ap.add_argument("--pdk", required=True)
    ap.add_argument("--cert", action="append", default=[])
    ap.add_argument("--evidence", help="directory of the evidence logs (holdcountB.log, "
                    "directB.log, cornerB_k3.log)")
    ap.add_argument("--module", action="append", default=[],
                    help="a module proved from these inputs: rule A12 checks its header pins")
    a = ap.parse_args(argv)
    fails = audit(a.deck, a.ranges, a.pdk, a.cert, evidence=a.evidence, modules=a.module)
    print("audit:", "FAILED " + ", ".join(fails) if fails else "all rules pass")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
