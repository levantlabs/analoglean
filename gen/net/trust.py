"""What each theorem module rests on, read from the files (nothing here is typed per module):
the device model, the result theorems, the number of compiled evaluations (`native_decide`),
whether the statement carries a fit hypothesis, how the checker is evaluated in this tree
(lakefile.toml), and whether the module's kernel sign-off stamp is still current.

    python -m gen.net.trust list                  one line per committed module (./analog list)
    python -m gen.net.trust footer FILE [RANGES] [--native yes|no]
                                                  the lines under a verdict (./analog prove, check)
    python -m gen.net.trust stamps                one line per stamped module: current,
                                                  predates source changes (and which files), or
                                                  stamp of an earlier file
    python -m gen.net.trust readme [--write] [--allow-unverifiable]
                                                  compare (or rewrite) the "Kernel-only" cells of
                                                  the table of theorem files in docs/theorems.md
                                                  (the verb's name is from when that table was in
                                                  the README); prints how many were checked and
                                                  how many could not be;
                                                  exit 1 on a difference, and on an unverifiable
                                                  stamp unless --allow-unverifiable says that is
                                                  expected

A stamp's state is decided by content only, from the source manifest
(docs/kernel-signoffs-sources.tsv, written by `signoff --stamp`): per stamp, the sha256 of the
module, its part files, the Lean sources of its import closure, lean-toolchain and
lake-manifest.json, as signed off. "Of an earlier file" when the module file's sha256 is not the
stamp's `module_sha256` or a part file differs, appeared or went; "predates source changes" when
another recorded file differs (or the closure computed now gains or loses a file); "current"
when the files the module rests on now are the recorded ones with the recorded bytes; "unknown"
without manifest rows. The stamp's commit is provenance text: it is displayed, and git is asked
only whether it is an ancestor of HEAD, for the wording (`HISTORICAL` when it is not: after a
rebase, or in a public clone without the development history). It is never compared against.

Stdlib only (no numpy: the wrapper runs it before the setup is known to be complete)."""
import csv
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
STAMPS = pathlib.Path("docs") / "kernel-signoffs.tsv"
SOURCES = pathlib.Path("docs") / "kernel-signoffs-sources.tsv"
SOURCE_FIELDS = ("module", "date", "path", "sha256")
TOOLCHAIN_FILES = ("lean-toolchain", "lake-manifest.json")
# what a stamp is called when its commit is not in this repository's history and the source
# manifest decides its state (docs/trust.md, ./analog list, trust stamps)
HISTORICAL = ("historical sign-off: its commit is not in this checkout's history; "
              "checked by the source manifest")
CERTS = "AnalogLeanCerts"
# the page that holds the table "Every theorem file at a glance" (one row per module; the
# `readme` verb compares and rewrites its "Kernel-only" cells)
GLANCE_FILE = pathlib.Path("docs") / "theorems.md"
# evaluation and join lemmas, not result theorems; a sharded PVT-box gain module's final file
# (gen/net/prove.py write_pvt_shards) has split_j, conds and joined beside its result `gain`
HELPERS = re.compile(r"checked(_\d+)?$|^joined(_\d+)?$|^covered$|^split_\d+$|^conds$")
# What a model that is not fitted is, in the words of the `prove` footer (`footer_lines`) and of
# every generated module's `device model:` header line (`prove.model_header`): one wording.
PROJECT_MODEL = "the project's transistor model"
HAND_ENTERED = "hand-entered values, not fitted to a foundry model"
NOT_SILICON = "Not a statement about silicon."
MODEL_LINE = re.compile(r"^device model: (\w+) \(", re.M)
FAMILY_LINE = re.compile(r"^device family: (PVT-box fitted|fitted) \(spec §18", re.M)
FAMILY_MODEL = {"fitted": "fit", "PVT-box fitted": "fitpvt"}


def header_text(text: str) -> str:
    """The leading `/- … -/` block of a generated file ('' if it does not start with one)."""
    m = re.match(r"/-\n(.*?)\n-/\n", text, re.S)
    return m.group(1) if m else ""


def header_model(text: str):
    """The device model a generated file's HEADER names: the name of its one `device model:`
    line, or `fit`/`fitpvt` for its one `device family:` line; None when the header has no such
    line, more than one, or both."""
    h = header_text(text)
    a, b = MODEL_LINE.findall(h), FAMILY_LINE.findall(h)
    if len(a) + len(b) != 1 or len(re.findall(r"^device (?:model|family):", h, re.M)) != 1:
        return None
    return a[0] if a else FAMILY_MODEL[b[0]]


def header_model_problem(path, root=None) -> str:
    """'' when the header of the module at `path` names the device model of the ranges file it
    pins (required in every top-level generated module); else what is wrong."""
    root = ROOT if root is None else root
    got = header_model(pathlib.Path(path).read_text(encoding="utf-8"))
    want = device_model(path, root)
    if got is None:
        return ("the header does not name the device model (exactly one `device model: <name> "
                "(…` or `device family: …` line is required)")
    if got != want:
        return (f"the header names device model {got}, the pinned ranges file selects {want}")
    return ""


FITTED = {"fitpvt": "FitsAllFP", "fit": "FitsAllF"}      # device model -> hypothesis marker


def code(path) -> str:
    """A Lean file without its block comments."""
    return re.sub(r"/-.*?-/", "", pathlib.Path(path).read_text(encoding="utf-8"), flags=re.S)


def imports(path):
    return re.findall(r"^(?:public |private |meta )*import ([\w.]+)",
                      pathlib.Path(path).read_text(encoding="utf-8"), re.M)


def closure(path, root=ROOT):
    """The Lean sources under `root` that `path` imports, transitively (repository-relative
    paths, sorted). Imports of other packages (Mathlib, Lean) are not followed."""
    root = pathlib.Path(root)
    seen, todo = set(), [pathlib.Path(path)]
    while todo:
        for m in imports(todo.pop()):
            f = root / (m.replace(".", "/") + ".lean")
            if f.is_file() and f not in seen:
                seen.add(f)
                todo.append(f)
    return sorted(str(f.relative_to(root)) for f in seen)


def part_files(path):
    """A module's own part files (a sharded module's directory beside it)."""
    p = pathlib.Path(path)
    return sorted((p.parent / p.stem).glob("*.lean"))


def native_count(path) -> int:
    """Uses of `native_decide` in the module and its part files: one compiled evaluation, and
    one axiom of the module's own, each."""
    return sum(len(re.findall(r"\bnative_decide\b", code(f)))
               for f in [pathlib.Path(path)] + part_files(path))


def theorems(path):
    """The module's result theorems in file order (not the `…checked` evaluation lemmas)."""
    return [t for t in re.findall(r"^theorem (\w+)", code(path), re.M) if not HELPERS.search(t)]


def device_model(path, root=ROOT, ranges=None) -> str:
    """The device model of the ranges file the module's header pins (or of `ranges`)."""
    if ranges is None:
        m = re.search(r"^ranges: (\S+) sha256", pathlib.Path(path).read_text(encoding="utf-8"),
                      re.M)
        if not m:
            return "?"
        ranges = pathlib.Path(root) / m.group(1)
    try:
        text = pathlib.Path(ranges).read_text(encoding="utf-8")
    except OSError:
        return "?"
    m = re.search(r'^device_model\s*=\s*"(\w+)"', text, re.M)
    return m.group(1) if m else "level1t"


def hypothesis(path):
    """The fit hypothesis the statement carries, or None: the marker of FITTED found in the
    module's code."""
    text = code(path)
    for model, marker in FITTED.items():
        if marker in text:
            return model
    return None


def evaluation(root=ROOT) -> str:
    """"compiled" if lakefile.toml precompiles the NetCheck library (native_decide then runs the
    checker as native code), else "interpreted" (Lean's interpreter runs it). The setting is
    `precompileModules` in the NetCheck `[[lean_lib]]` block, else the package-level one."""
    text = (pathlib.Path(root) / "lakefile.toml").read_text(encoding="utf-8")
    text = re.sub(r"#.*", "", text)
    blocks = re.split(r"^\[\[", text, flags=re.M)

    def setting(block):
        m = re.search(r"^precompileModules\s*=\s*(true|false)\b", block, re.M)
        return m.group(1) if m else None
    val = setting(blocks[0])
    for block in blocks[1:]:
        if block.startswith("lean_lib]]") and re.search(r'^name\s*=\s*"NetCheck"\s*$', block,
                                                        re.M):
            val = setting(block) or val
    return "compiled" if val == "true" else "interpreted"


def evaluation_words(root=ROOT) -> str:
    if evaluation(root) == "compiled":
        return ("the checker runs as native code built from Lean's compiler output by the C "
                "toolchain (NetCheck is precompiled)")
    return "the checker's code is run by Lean's interpreter (NetCheck is not precompiled)"


# ------------------------------------------------------------------ kernel sign-off stamps

def stamp_rows(root=ROOT):
    p = pathlib.Path(root) / STAMPS
    if not p.is_file():
        return []
    with p.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def latest_stamps(root=ROOT):
    return {r["module"]: r for r in stamp_rows(root)}        # later lines replace earlier ones


def _git(root, *args):
    try:
        r = subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True,
                           timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return r.stdout if r.returncode == 0 else None


def _sha(path):
    import hashlib
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def signed_files(path, root=ROOT):
    """The files a sign-off of the module at `path` rests on, repository-relative and sorted:
    the module, its part files, the Lean sources of its import closure (from the module and its
    parts) and the toolchain pins that exist."""
    root = pathlib.Path(root)
    path = pathlib.Path(path)
    files = {str(path.relative_to(root))}
    for f in part_files(path):
        files.add(str(f.relative_to(root)))
        files.update(closure(f, root))
    files.update(closure(path, root))
    files.update(t for t in TOOLCHAIN_FILES if (root / t).is_file())
    return sorted(files)


def source_manifest_rows(module, date, root=ROOT):
    """The manifest rows of a stamp of `module` dated `date`: the files `signed_files` names,
    hashed now (signoff --stamp calls it right after the sign-off passed)."""
    root = pathlib.Path(root)
    return [dict(module=module, date=date, path=p, sha256=_sha(root / p))
            for p in signed_files(root / CERTS / f"{module}.lean", root)]


def append_source_rows(path, rows):
    """Append manifest rows (fields `SOURCE_FIELDS`), writing the header to a new file."""
    path = pathlib.Path(path)
    header = "\t".join(SOURCE_FIELDS)
    old = path.read_text(encoding="utf-8") if path.exists() else ""
    if old and old.splitlines()[0] != header:
        raise ValueError(f"{path}: the first line is not the manifest header ({header})")
    with open(path, "a", encoding="utf-8") as f:
        if not old:
            f.write(header + "\n")
        for r in rows:
            vals = [str(r[k]) for k in SOURCE_FIELDS]
            if any("\t" in v or "\n" in v for v in vals):
                raise ValueError(f"manifest field with a tab or newline: {vals!r}")
            f.write("\t".join(vals) + "\n")


def source_rows(root=ROOT):
    """{(module, stamp date): [rows]} of the source manifest."""
    p = pathlib.Path(root) / SOURCES
    out = {}
    if p.is_file():
        with p.open(encoding="utf-8", newline="") as f:
            for r in csv.DictReader(f, delimiter="\t"):
                out.setdefault((r["module"], r["date"]), []).append(r)
    return out


def manifest_status(module, row, root=ROOT):
    """(state, files) of a stamp from the source manifest alone: "current" when the files the
    module rests on now (`signed_files`) are exactly the recorded ones with the recorded bytes;
    "earlier file" when the module or a part file differs; "predates source changes" (files: the
    others that differ, appeared or went); "unknown" without manifest rows."""
    root = pathlib.Path(root)
    rec = {r["path"]: r["sha256"] for r in source_rows(root).get((module, row["date"]), [])}
    path = root / CERTS / f"{module}.lean"
    if not rec or not path.is_file():
        return "unknown", []
    now = signed_files(path, root)
    changed = sorted(p for p in set(now) | set(rec)
                     if p not in rec or p not in now or _sha(root / p) != rec[p])
    own = {str(path.relative_to(root))} | {str(f.relative_to(root)) for f in part_files(path)}
    if any(p in own for p in changed):
        return "earlier file", sorted(p for p in changed if p in own)
    return ("predates source changes" if changed else "current"), changed


def stamp_basis(module, root=ROOT, row=None):
    """The wording of a stamp's commit, never its state: "ancestor" (the commit is an ancestor
    of HEAD), "historical" (it is absent, or present but not an ancestor, e.g. after a rebase)
    or "none" (no stamp)."""
    row = row or latest_stamps(root).get(module)
    if row is None:
        return "none"
    c = row["commit"].split("+")[0]
    if _git(root, "merge-base", "--is-ancestor", c, "HEAD") is not None:
        return "ancestor"
    return "historical"


def stamp_status(module, root=ROOT, row=None):
    """(state, files): "current", "earlier file" (files: the module file or its part files,
    which differ from what was signed off), "predates source changes" (files: the other
    recorded files that differ, appeared or went), "unknown" (no source-manifest rows for the
    stamp) or "none" (no stamp). Content only (`manifest_status`); git is not consulted."""
    row = row or latest_stamps(root).get(module)
    if row is None:
        return "none", []
    path = pathlib.Path(root) / CERTS / f"{module}.lean"
    if not path.is_file():
        return "unknown", []
    if _sha(path) != row.get("module_sha256"):
        return "earlier file", [str(path.relative_to(root))]
    return manifest_status(module, row, root)


def kernel_cell(module, root=ROOT):
    """The "Kernel-only" cell of a stamped module in the glance table (`GLANCE_FILE`), or None when it cannot be told."""
    row = latest_stamps(root).get(module)
    state, _ = stamp_status(module, root, row)
    if state == "current":
        return f"yes (stamped {row['date'][:10]})"
    if state == "predates source changes":
        return f"yes at {row['commit'][:7]}, sources changed since"
    if state == "earlier file":
        return f"no: stamp is of an earlier file (signed off at {row['commit'][:7]})"
    return None


CELL = re.compile(r"yes \(stamped \d{4}-\d\d-\d\d\)|yes at [0-9a-f]{7}, sources changed since"
                  r"|no: stamp is of an earlier file \(signed off at [0-9a-f]{7}\)")


GLANCE_HEAD = "| File | Circuit, model |"


def glance_rows(text):
    """The "Every theorem file at a glance" table of `GLANCE_FILE`, parsed once for every reader
    (the row check, the counts, the cell comparison and the documentation tests): [(module, {column:
    cell}, line)] in table order, from the header line starting `GLANCE_HEAD` to the first
    non-table line; [] without that header. Cells are split on `|` not preceded by `\\`."""
    lines = text.split("\n")
    i = next((k for k, ln in enumerate(lines) if ln.startswith(GLANCE_HEAD)), None)
    if i is None:
        return []
    head = [c.strip() for c in lines[i].split("|")[1:-1]]
    out = []
    for ln in lines[i + 2:]:
        if not ln.startswith("|"):
            break
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", ln)[1:-1]]
        out.append((cells[0].strip("`"), dict(zip(head, cells)), ln))
    return out


SUMMARY_HEAD = 'In the "Kernel-only" column '


def glance_summary(text) -> str:
    """The generated one-line count under the heading of the glance table (`GLANCE_FILE`), from
    the table's own "Kernel-only" cells: how many say yes, how many no, and how many of the yes
    rows were proved against earlier sources. It reads correctly for any stamp state."""
    cells = [c.get("Kernel-only", "") for _, c, _ in glance_rows(text)]
    yes = [c for c in cells if c.startswith("yes")]
    no = [c for c in cells if c.startswith("no")]
    old = [c for c in yes if c.endswith("sources changed since")]
    out = f"{SUMMARY_HEAD}{len(yes)} rows say yes and {len(no)} say no."
    if old:
        out += (f" Of the {len(yes)} yes rows, {len(old)} read `sources changed since`: "
                + ("it was" if len(old) == 1 else "they were")
                + " proved against earlier versions of the Lean sources "
                + ("it imports" if len(old) == 1 else "they import")
                + " ([what each cell means](trust.md#kernel-only-proofs)).")
    return out


def _readme_rows(text, module):
    return [ln for m, _, ln in glance_rows(text) if m == module]


def readme_row_problems(root=ROOT):
    """The glance table (`GLANCE_FILE`) against the stamps: exactly one row per stamped module, and no row
    whose "Kernel-only" cell claims a stamp (a `CELL` form) for a module without one. Problems
    name the module."""
    text = (pathlib.Path(root) / GLANCE_FILE).read_text(encoding="utf-8")
    stamped = latest_stamps(root)
    rows = glance_rows(text)
    out = [] if rows else [f"{GLANCE_FILE} has no table starting " + GLANCE_HEAD]
    for module in stamped:
        n = len(_readme_rows(text, module))
        if n != 1:
            out.append(f"{module}: " + ("no table row" if n == 0 else f"{n} table rows")
                       + " (a stamped module has exactly one)")
    for module, _, line in rows:
        if module not in stamped and CELL.search(line):
            out.append(f"{module}: the table row says '{CELL.search(line).group(0)}' "
                       "but docs/kernel-signoffs.tsv has no stamp of it")
    return out


def readme_counts(root=ROOT):
    """(checked, unverifiable): how many stamped modules' table cells were compared (a state
    that can be told and exactly one table row), and the modules whose stamp state cannot be
    told (no history, no manifest rows)."""
    text = (pathlib.Path(root) / GLANCE_FILE).read_text(encoding="utf-8")
    checked, unverifiable = 0, []
    for module in latest_stamps(root):
        if stamp_status(module, root)[0] == "unknown":
            unverifiable.append(module)
        elif len(_readme_rows(text, module)) == 1:
            checked += 1
    return checked, unverifiable


def readme_cells(root=ROOT, write=False):
    """[(module, cell in the table, generated cell)] for the stamped modules whose row in
    `GLANCE_FILE` differs from the generated cell. With write: that file is rewritten."""
    p = pathlib.Path(root) / GLANCE_FILE
    text = p.read_text(encoding="utf-8")
    diffs = []
    for module in latest_stamps(root):
        want = kernel_cell(module, root)
        lines = _readme_rows(text, module)
        if want is None or not lines:
            continue
        cells = CELL.findall(lines[0])
        if cells != [want]:
            diffs.append((module, cells[0] if cells else "(no stamped cell)", want))
            if write and len(cells) == 1:
                text = text.replace(lines[0], lines[0].replace(cells[0], want))
    # the count line follows the cells as generated (a page without the line has none to compare)
    new = text
    for module in latest_stamps(root):
        want, lines = kernel_cell(module, root), _readme_rows(new, module)
        if want is not None and lines and len(CELL.findall(lines[0])) == 1:
            new = new.replace(lines[0], CELL.sub(lambda _m: want, lines[0]))
    want = glance_summary(new)
    for ln in text.split("\n"):
        if ln.startswith(SUMMARY_HEAD) and ln != want:
            diffs.append(("(count line)", ln, want))
            if write:
                text = text.replace(ln, want)
    if write and diffs:
        p.write_text(text, encoding="utf-8")
    return diffs


# ------------------------------------------------------------------ lines for the wrapper

def kernel_words(module, root=ROOT) -> str:
    row = latest_stamps(root).get(module)
    state, _ = stamp_status(module, root, row)
    if state == "none":
        return "no kernel-only sign-off stamp"
    at = f"kernel-only sign-off at {row['commit'][:7]} ({row['date'][:10]})"
    words = at + {"current": ", sources unchanged since",
                  "predates source changes": ", sources changed since",
                  "earlier file": " of an earlier file (this file is not signed off)",
                  "unknown": " (the source manifest has no rows for it: not checked)"}[state]
    if stamp_basis(module, root, row) == "historical":
        words += f" ({HISTORICAL})"
    return words


def audit_command(path) -> str:
    """The supported audit of a module: the one-file audit, except for a sharded module (final
    file plus part files), which scripts/audit_one.py refuses."""
    path = pathlib.Path(path)
    if part_files(path):
        return ("lake build AnalogLeanCertsSharded && python scripts/check_cert_axioms.py "
                "(./analog check does not take a sharded module)")
    return f"./analog check {path.stem if path.parent.name == CERTS else path}"


def list_lines(root=ROOT):
    out = []
    for f in sorted((pathlib.Path(root) / CERTS).glob("*.lean")):
        n = native_count(f)
        hyp = hypothesis(f)
        out.append(f"{f.stem:28s} {' '.join(theorems(f)) or '(no result theorem)':22s} "
                   f"model {device_model(f, root)}"
                   + (" (NOT NAMED IN THE FILE'S HEADER)" if header_model_problem(f, root) else "")
                   + (", under the fit hypothesis" if hyp else "")
                   + f"; compiled checks: {n}"
                   + (f" ({evaluation(root)})" if n else " (none in this file)")
                   + f"; {kernel_words(f.stem, root)}; audit: {audit_command(f)}")
    return out


def footer_lines(path, ranges=None, native=None, root=ROOT):
    """The lines under a verdict: what was audited, what the proof rests on, what it is about."""
    path = pathlib.Path(path)
    n = native_count(path)
    native = (n > 0) if native is None else native
    model = device_model(path, root, ranges)
    thms = theorems(path)
    out = [f"Result: theorem{'s' if len(thms) != 1 else ''} {', '.join(thms)}; device model "
           f"{model}."]
    if native:
        out += ["Audited: generated-file shape, statement template, and axioms: the three standard "
                "ones plus",
                f"this file's own native_decide axioms, {n} (one per compiled check of a "
                "certificate or of a part of it).",
                "Trust: the Lean kernel AND Lean's compiler, interpreter and runtime, which "
                "evaluate the",
                f"certificate checks under native_decide; here {evaluation_words(root)}.",
                "This run is not a kernel-only proof (./analog signoff <Name> is, for a committed "
                "module of a kind it supports)."]
    else:
        out += ["Audited: generated-file shape, statement template, and axioms (the three "
                "standard ones only: no compiled evaluation)."]
    out += [f"Audit command: {audit_command(path)}"]
    hyp = hypothesis(path)
    if hyp:
        out += ["Hypothesis: the theorem holds for device laws within the fit bands (the fit "
                "hypothesis in the statement).",
                "That the simulator's model meets the bands is sampled evidence, not proven."]
    if ranges is not None:
        rname = pathlib.Path(ranges).name
        if hyp or model in FITTED:
            out += [f"About: every device law within the bands of the fit named in the header of "
                    f"{path.name}",
                    f"(polynomials fitted to a simulator model), with the ranges of {rname}.",
                    "Not a statement about the simulator model or silicon."]
        else:
            out += [f"About: {PROJECT_MODEL} ({model}) with the ranges of {rname}",
                    f"({HAND_ENTERED}). {NOT_SILICON}"]
    return out


def plain_lines(path, ranges=None, root=ROOT):
    """Three lines for a first proof (`./analog example`): what was proven, in the words the
    generator put above the result theorem; for which device model; where the theorem file
    is. Nothing here says more than the module and footer_lines do."""
    path = pathlib.Path(path)
    thms = theorems(path)
    last = thms[-1] if thms else ""
    m = re.search(r"/--((?:(?!-/).)*)-/\s*theorem " + re.escape(last) + r"\b",
                  path.read_text(encoding="utf-8"), re.S) if last else None
    doc = " ".join(m.group(1).split()) if m else ""
    what = re.split(r"(?<=\.) (?=[A-Z])", doc)[0] if doc else f"theorem {last}"
    model = device_model(path, root, ranges)
    if hypothesis(path) or model in FITTED:
        about = ("polynomials fitted to a simulator model, with error bands as a hypothesis of "
                 "the theorem; not a statement about the simulator model or silicon")
    else:
        about = ("the project's transistor model, with hand-entered values, not fitted to a "
                 "foundry model; not a statement about silicon")
    return [f"What was proven: {what}",
            f"Device model: {model} ({about}).",
            f"Theorem file: {path} (theorem{'s' if len(thms) != 1 else ''} {', '.join(thms)})"]


def main(argv=None, root=ROOT) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["plain"] and len(argv) in (2, 3):
        print("\n".join(plain_lines(*argv[1:])))
        return 0
    if argv[:1] == ["list"] and len(argv) == 1:
        print("\n".join(list_lines()))
        return 0
    if argv[:1] == ["footer"] and len(argv) >= 2:
        rest, native = argv[1:], None
        if "--native" in rest:
            k = rest.index("--native")
            native = rest[k + 1] == "yes"
            rest = rest[:k] + rest[k + 2:]
        print("\n".join(footer_lines(rest[0], rest[1] if len(rest) > 1 else None, native)))
        return 0
    if argv == ["stamps"]:
        for module, row in latest_stamps(root).items():
            state, files = stamp_status(module, root, row)
            basis = f" ({HISTORICAL})" if stamp_basis(module, root, row) == "historical" else ""
            print(f"{module:28s} {row['commit'][:7]} {row['date'][:10]}  {state}{basis}"
                  + (": " + ", ".join(files) if files else ""))
        return 0
    flags = set(argv[1:])
    if argv[:1] == ["readme"] and flags <= {"--write", "--allow-unverifiable"} \
            and len(flags) == len(argv) - 1:
        write = "--write" in flags
        diffs = readme_cells(root, write=write)
        for module, have, want in diffs:
            print(f"{GLANCE_FILE} " + ("count line" if module == "(count line)"
                                       else f"Kernel-only cell of {module}")
                  + f": is '{have}', generated '{want}'")
        if diffs and not write:
            print("python -m gen.net.trust readme --write rewrites the cells and the count line")
        rows = readme_row_problems(root)
        for r in rows:
            print(f"{GLANCE_FILE} table: {r}")
        checked, unverifiable = readme_counts(root)
        print(f"{GLANCE_FILE} Kernel-only cells: {checked} checked, {len(unverifiable)} unverifiable"
              + (f" (no history with the stamp's commit and no source-manifest rows: "
                 f"{', '.join(unverifiable)})" if unverifiable else ""))
        bad = (diffs and not write) or rows or \
            (unverifiable and "--allow-unverifiable" not in flags)
        return 1 if bad else 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
