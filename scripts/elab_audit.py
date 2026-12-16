"""Audit of the ELABORATED statements of generated modules (used by
check_cert_axioms.py for AnalogLeanCerts and by audit_one.py for one file anywhere).

The text checks of check_cert_axioms.py (shape, templates) read the module as text. Lean reads
it through its notations and name resolution, so a text check alone can be fooled (a shadowing
`def Net.MeetsSpec` inside the module's namespace, an operator redefined by a notation). This
audit compares what Lean stored with what the template means:

1. Dump (in the Lean process that already runs `#print axioms`, with the modules imported): for
   every result theorem and every declared definition of a module, its type printed with
   `pp.all` (no notation, full names), and every constant its type (and, for a definition, its
   value) uses, with the module that declares it.
2. Elaborate (a second Lean process that imports only the trusted libraries the modules import,
   never a module): each definition becomes an `axiom` of the dumped type, and each theorem's
   template instance (the module's own statement text, which the text check matched against the
   template, names qualified) is elaborated with `elabType` and printed with `pp.all`.
3. Compare: each theorem's stored type must print exactly as its template does, and every
   constant a theorem's type or a definition uses must come from outside AnalogLeanCerts or be
   one of the declared definitions of its own module (a deadpair module: also of its DC module),
   so no hidden helper can carry a value.

The declared definitions come from check_cert_axioms.decl_names (via elab_entry): for a PVT-box
module (dc_fitpvt, gain_fitpvt) the fixed ones plus its generated fit-table definitions `fitK`,
`fitK_g0|d0|b0|tJ` (the shape audit pins that set exactly), so a constant outside them fails
step 3 as for any module; the templates are STATEMENTS[kind] there.

Lines: `AUDIT-TYPE <name> <pp.all>`, `AUDIT-USES <name> <const> <module>`, `AUDIT-ELAB <name>
<pp.all>`, `AUDIT-ERR <name> <message>`.
"""
import re

TAG = "AUDIT-"
CHUNK = 200           # entries per `#eval` list literal


def _lean_name(n: str) -> str:
    return "`" + n


def dump_lean(entries) -> str:
    """Lean commands that dump types and used constants. `entries`: (constant name, True for a
    theorem / False for a definition)."""
    entries = list(entries)
    if len(entries) > CHUNK:      # a long list literal overflows Lean's code generator
        return "".join(dump_lean(entries[i:i + CHUNK]) for i in range(0, len(entries), CHUNK))
    items = ", ".join(f"({_lean_name(n)}, {'true' if thm else 'false'})" for n, thm in entries)
    return (
        "\nopen Lean Meta in\n"
        "#eval show MetaM Unit from do\n"
        f"  for (n, thm) in ([{items}] : List (Name × Bool)) do\n"
        "    match (← getEnv).find? n with\n"
        "    | none => IO.println s!\"AUDIT-ERR {n} missing\"\n"
        "    | some ci =>\n"
        "      let t ← withOptions (fun o => (o.set `pp.all true).set `format.width (1000000 : Nat))\n"
        "        (ppExpr ci.type)\n"
        "      IO.println s!\"AUDIT-TYPE {n} {(toString t).replace \"\\n\" \" \"}\"\n"
        "      let cs := ci.type.getUsedConstants ++\n"
        "        (if thm then #[] else (ci.value?.map (·.getUsedConstants)).getD #[])\n"
        "      let env ← getEnv\n"
        "      for c in cs do\n"
        "        let m := match env.getModuleIdxFor? c with\n"
        "          | some i => env.header.moduleNames[i.toNat]!\n"
        "          | none => `_local\n"
        "        IO.println s!\"AUDIT-USES {n} {c} {m}\"\n")


def elab_lean(imports, axioms, stmts) -> str:
    """The elaboration file: `imports` (trusted modules), `axioms` (name, pp.all type), `stmts`
    (theorem name, statement text with qualified names)."""
    out = ["".join(f"import {m}\n" for m in imports)]
    for n, ty in axioms:
        out.append(f"axiom {n} : {ty}\n")
    lit = lambda s: '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'
    stmts = list(stmts)
    for i in range(0, max(len(stmts), 1), CHUNK):
      items = ", ".join(f"({_lean_name(n)}, {lit(s)})" for n, s in stmts[i:i + CHUNK])
      out.append(
        "\nopen Lean Meta Elab Term in\n"
        "#eval show TermElabM Unit from do\n"
        f"  for (n, src) in ([{items}] : List (Name × String)) do\n"
        "    match Parser.runParserCategory (← getEnv) `term src with\n"
        "    | .error e => IO.println s!\"AUDIT-ERR {n} parse: {e}\"\n"
        "    | .ok stx =>\n"
        "      try\n"
        "        let e ← elabType stx\n"
        "        synthesizeSyntheticMVarsNoPostponing\n"
        "        let e ← instantiateMVars e\n"
        "        let t ← withOptions (fun o => (o.set `pp.all true).set `format.width (1000000 : Nat))\n"
        "          (ppExpr e)\n"
        "        IO.println s!\"AUDIT-ELAB {n} {(toString t).replace \"\\n\" \" \"}\"\n"
        "      catch ex => IO.println s!\"AUDIT-ERR {n} elab: {← ex.toMessageData.toString}\"\n")
    return "".join(out)


def parse(text: str):
    """(types, uses, elabs, errors) from Lean output."""
    types, uses, elabs, errs = {}, {}, {}, []
    for line in text.splitlines():
        line = line.strip()
        if line.startswith("AUDIT-TYPE "):
            _, n, t = line.split(" ", 2)
            types[n] = " ".join(t.split())
        elif line.startswith("AUDIT-USES "):
            _, n, c, m = line.split(" ", 3)
            uses.setdefault(n, []).append((c, m))
        elif line.startswith("AUDIT-ELAB "):
            _, n, t = line.split(" ", 2)
            elabs[n] = " ".join(t.split())
        elif line.startswith("AUDIT-ERR "):
            errs.append(line[len("AUDIT-ERR "):])
    return types, uses, elabs, errs


def qualify(stmt: str, module: str, names) -> str:
    """The statement text with every bare reference to a declared definition `d` (not after a
    `.`) written `module.d`."""
    for d in sorted(names, key=len, reverse=True):
        stmt = re.sub(rf"(?<![\w.']){re.escape(d)}(?![\w'])", f"{module}.{d}", stmt)
    return stmt


def allowed_const(c: str, mod: str, own: dict) -> bool:
    """A constant from outside AnalogLeanCerts, or a declared definition (or a name Lean derives
    from one, `d.…`) of a module in `own` (module -> declared definition names)."""
    if mod != "_local" and not mod.startswith("AnalogLeanCerts"):
        return True
    for m, decls in own.items():
        for d in decls:
            q = f"{m}.{d}"
            if c == q or c.startswith(q + "."):
                return True
    return False


def compare(types, uses, elabs, errs, theorems, defs, own) -> list:
    """Problems. `theorems`: result theorem names; `defs`: declared definition names (fully
    qualified); `own`: per audited constant, the module -> declared names map it may use."""
    out = [f"elaboration audit: {e}" for e in errs]
    for t in theorems:
        if t not in types:
            out.append(f"{t}: no stored type dumped")
        elif t not in elabs:
            out.append(f"{t}: the template instance did not elaborate")
        elif types[t] != elabs[t]:
            a, b = types[t], elabs[t]
            i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
            out.append(f"{t}: the stored statement differs from its template as elaborated "
                       f"(pp.all, first difference at {i}: stored …{a[max(0, i - 40):i + 60]}… "
                       f"template …{b[max(0, i - 40):i + 60]}…)")
    for n in list(theorems) + list(defs):
        for c, m in uses.get(n, []):
            if not allowed_const(c, m, own[n]):
                out.append(f"{n}: uses {c} ({m}), a constant of a generated module that is not "
                           "one of its declared definitions")
    return out


def entries(mods):
    """(constant, is a theorem) of everything the dump prints."""
    return [(f"{m}.{t}", True) for m, _, _, ts, _ in mods for t in ts] + \
           [(f"{m}.{d}", False) for m, _, ds, _, _ in mods for d in ds]


def audit(mods, run, out_a=None) -> list:
    """The whole audit. `mods`: (module, text, defs, theorems, extra) per module, `defs` and
    `theorems` its declared names, `extra` other modules whose definitions it may use (a
    deadpair module's DC module, listed in `mods` too, possibly with no theorems). `run(src)`
    runs Lean on a file and returns its output. `out_a`: the dump's output when the caller ran
    it already (audit_one.py: the module file with the dump appended); else the dump imports
    AnalogLeanCerts."""
    from importlib import import_module
    ca = import_module("check_cert_axioms")
    if out_a is None:
        out_a = run(ca.cert_imports() + dump_lean(entries(mods)))
    types, uses, _, errs = parse(out_a)
    if not types:
        return [f"elaboration audit: the dump printed nothing: {out_a.strip()[-300:]}"]
    imports = []
    for _, text, _, _, _ in mods:
        for i in re.findall(r"^import (\S+)\s*$", text, re.M):
            if not i.startswith("AnalogLeanCerts") and i not in imports:
                imports.append(i)
    defs_of = {m: ds for m, _, ds, _, _ in mods}
    axioms, seen = [], set()
    for m, _, ds, _, extra in mods:
        for mm in [m] + list(extra):
            for d in defs_of.get(mm, ()):
                n = f"{mm}.{d}"
                if n not in seen and n in types:
                    seen.add(n)
                    axioms.append((n, types[n]))
    stmts = []
    for m, text, ds, ts, _ in mods:
        st = ca.statements(text)
        for t in ts:
            if t in st:
                stmts.append((f"{m}.{t}", qualify(st[t], m, ds)))
    out_b = run(elab_lean(imports, axioms, stmts))
    _, _, elabs, errs_b = parse(out_b)
    if not elabs and stmts:
        errs_b.append(f"the elaboration file printed nothing: {out_b.strip()[-300:]}")
    own = {}
    for m, _, ds, ts, extra in mods:
        allowed = {m: list(ds) + list(ts)}
        for mm in extra:
            allowed[mm] = list(defs_of.get(mm, ()))
        for x in list(ds) + list(ts):
            own[f"{m}.{x}"] = allowed
    return compare(types, uses, elabs, errs + errs_b,
                   [f"{m}.{t}" for m, _, _, ts, _ in mods for t in ts],
                   [f"{m}.{d}" for m, _, ds, _, _ in mods for d in ds], own)
