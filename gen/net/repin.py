"""Re-pin a generated module after a comment-only change to an input it names.

    python -m gen.net.repin [--write] [--jobs N] [--header-lines | --docstrings]
                            AnalogLeanCerts/<Name>.lean ...

A module's header pins the sha256 of every input it was made from (deck, ranges file,
models.toml, a DC module), so an edit to a comment in a deck makes the module stale, and the
generators' own regeneration (`prove --regenerate`, `--lean-check`) refuses a changed input. A
full regeneration searches the certificate again (hours for the sharded and confinement
modules). This tool regenerates the module from its EMBEDDED certificate and the CURRENT inputs
through the generator's own regeneration path, and writes nothing unless the result is the same
module with new pins:

1. The inputs are re-read by the generator's normal readers: for a `prove` module
   `prove.load_inputs_full` (the project's reader, ranges loader, structural, spec-sign and
   mismatch checks), with the second reader silk REQUIRED (`--second-reader require`; a deck
   with D cards is never shown to silk, as in `prove`); for a states, sharded states,
   confinement or dead module the reader its own CLI uses (these generators do not run silk).
2. The embedded certificate is checked by the Lean checker executable against those inputs:
   `prove.regenerate` (the claim derived through the executable's leaves, then the module's
   EVAL), or the kind's `lean_check` (the EVAL of the module, per part for a sharded module).
   A dead module has no certificate: it is rebuilt by `dead.build`. The Python integer checker
   is DEPRECATED and is not called.
3. The whole module (every file of a sharded one) is regenerated from them.
4. Each regenerated file's BODY (everything after the leading `/- … -/` header) must be
   byte-identical to the committed body, so no definition (netlist, ranges, spec, windows,
   certificate, docstring) changed. In the header only these lines may differ:
   `netlist:`, `ranges:`, `models:`, `dc module:` pins; and each pin that differs must equal
   the sha256 of the file it names, as read from disk now. No pin is written from a hash alone.
5. Only then (with `--write`) is the generator's normal currency check (`prove --check`, `cli
   states --lean-check`, `cli states3 --lean-check`, `cli confine --lean-check`, `cli dead
   --check`) run on a temporary copy of the regenerated files; only if it reports current are
   the committed files replaced (each atomically). A run killed before that leaves them
   untouched; one killed while replacing the files of a sharded module leaves checked new files
   beside old ones, which a rerun completes.
6. Modules that pin this one through `dc module:` (a dead-state pair) are named: re-pin them
   after it.

With `--header-lines` the regenerated header may in addition carry the lines a generator change
added to every module (the `device model:` line and its continuation lines, a `diode model:`
line, ` bw=true` on the options line), each only where the committed header has none; the body
must still be byte-identical.

With `--docstrings` (which includes `--header-lines`) the body may also differ INSIDE comments
(docstrings and `--` lines; `code_only` of the two bodies is identical), for a wording change
in a generator template; the `body-sha256:` line then changes to the sha256 of the new body, and
every changed comment line is printed for the reader.

Anything else (a changed value, a docstring that quotes a pin such as a fitted module's fit
file, a missing silk) is REFUSED: that module needs a full regeneration. This tool is a
convenience for the generator, not part of what is trusted: Lean rebuilds the module and the
audits run as for any other change.
"""
import argparse
import hashlib
import os
import pathlib
import re
import sys
import tempfile

from . import prove

SECOND_READER = "require"   # silk for every deck without D cards (tests may lower it to "off")
PIN_LINE = re.compile(r"^(netlist|ranges|models|dc module): (\S+) sha256 ([0-9a-f]{64})$")


def split_header(text):
    """(header, body): the leading `/- … -/` block (with its closing line) and the rest; header
    '' when the file does not start with one."""
    if not text.startswith("/-\n"):
        return "", text
    k = text.find("\n-/\n")
    if k < 0:
        return "", text
    return text[:k + 4], text[k + 4:]


def pin_only_problem(old, new, sha_of=None):
    """'' when `new` is `old` with only input pins changed: identical body, the same header lines
    except `netlist:`/`ranges:`/`models:`/`dc module:` pins (same label and path), and every
    changed pin equal to `sha_of(path)` (default: the sha256 of the file the header path names,
    read now). Else what is wrong."""
    sha_of = sha_of or (lambda p: prove.sha(prove.resolve(p)))
    if old == new:
        return ""
    ho, bo = split_header(old)
    hn, bn = split_header(new)
    if not ho or not hn:
        return "no leading header block"
    if bo != bn:
        a, b = bo.splitlines(), bn.splitlines()
        for i, (x, y) in enumerate(zip(a, b)):
            if x != y:
                return f"the body differs at body line {i + 1}: {x[:70]!r} -> {y[:70]!r}"
        return "the body differs in length"
    a, b = ho.splitlines(), hn.splitlines()
    if len(a) != len(b):
        return "the header has a different number of lines"
    for x, y in zip(a, b):
        if x == y:
            continue
        mx, my = PIN_LINE.match(x), PIN_LINE.match(y)
        if not (mx and my and mx.group(1) == my.group(1) and mx.group(2) == my.group(2)):
            return f"header line {x[:70]!r} -> {y[:70]!r} is not an input pin"
        try:
            now = sha_of(my.group(2))
        except OSError as e:
            return f"{my.group(1)} {my.group(2)}: {e}"
        if my.group(3) != now:
            return (f"the regenerated {my.group(1)} pin {my.group(3)[:12]} is not the sha256 of "
                    f"{my.group(2)} as read now ({now[:12]})")
    return ""


def _without_added_lines(old_lines, new_lines):
    """`new_lines` without the header lines a generator change of 2026-12 added to every module,
    each dropped only where the old header has nothing of the kind: the `device model:` line
    with its indented continuation lines (old header: no `device model:`/`device family:`
    line), the `diode model:` line (old header: none), and ` bw=true` at the end of the
    `options:` line (old line: the same without it)."""
    had_model = any(x.startswith(("device model:", "device family:")) for x in old_lines)
    had_diode = any(x.startswith("diode model:") for x in old_lines)
    old_opts = [x for x in old_lines if x.startswith("options: ")]
    out, skip = [], False
    for y in new_lines:
        if skip and y.startswith("  "):
            continue
        skip = False
        if y.startswith("device model: ") and not had_model:
            skip = True
            continue
        if y.startswith("diode model: ") and not had_diode:
            continue
        if (y.startswith("options: ") and y.endswith(" bw=true")
                and old_opts == [y[:-len(" bw=true")]]):
            y = y[:-len(" bw=true")]
        out.append(y)
    return out


def header_lines_problem(old, new, sha_of=None):
    """As `pin_only_problem`, and the new header may also carry the added lines of
    `_without_added_lines` (the body still byte-identical, every other header line the same,
    every changed pin the sha256 of its file as read now)."""
    ho, bo = split_header(old)
    hn, bn = split_header(new)
    if not ho or not hn:
        return "no leading header block"
    kept = _without_added_lines(ho.splitlines(), hn.splitlines())
    return pin_only_problem(old, "\n".join(kept) + "\n" + bn, sha_of)


def code_only(text):
    """`text` without its comments: every `/- … -/` block (docstrings included) and every
    `--` line comment removed, string literals kept whole. What is left is everything Lean
    elaborates: imports, definitions, statements, proofs, data."""
    out, i, n = [], 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif two == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif two == "/-":
            depth, i = 1, i + 2
            while i < n and depth:
                if text[i:i + 2] == "/-":
                    depth, i = depth + 1, i + 2
                elif text[i:i + 2] == "-/":
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def comment_diff(old, new):
    """The changed lines between two texts as `-old` / `+new` lines (no context)."""
    import difflib
    return [ln for ln in difflib.unified_diff(old.splitlines(), new.splitlines(), lineterm="",
                                              n=0)
            if ln[:1] in "+-" and ln[:3] not in ("+++", "---")]


def docstring_problem(old, new, sha_of=None):
    """As `header_lines_problem`, and the BODY may differ inside comments (docstrings, `--`
    lines) only: `code_only` of the two bodies is identical, so no statement, definition, proof
    or literal changed. The header's `body-sha256:` line may then change, and must be the
    sha256 of the new body."""
    ho, bo = split_header(old)
    hn, bn = split_header(new)
    if not ho or not hn:
        return "no leading header block"
    if bo == bn:
        return header_lines_problem(old, new, sha_of)
    if code_only(bo) != code_only(bn):
        a, b = code_only(bo).splitlines(), code_only(bn).splitlines()
        k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        return ("the body differs outside comments (statement, definition, proof or data), at "
                f"code line {k + 1}: {(a[k] if k < len(a) else '')[:70]!r} -> "
                f"{(b[k] if k < len(b) else '')[:70]!r}")
    want = "body-sha256: " + hashlib.sha256(bn.encode()).hexdigest()
    lo, ln = ho.splitlines(), hn.splitlines()
    if [x for x in ln if x.startswith("body-sha256: ")] != [want]:
        return "the new header's body-sha256 is not the sha256 of the new body"
    if len([x for x in lo if x.startswith("body-sha256: ")]) != 1:
        return "the old header has no single body-sha256 line"
    old2 = "\n".join(want if x.startswith("body-sha256: ") else x for x in lo) + "\n" + bn
    return header_lines_problem(old2, new, sha_of)


def _prove_regenerated(p, text):
    m = re.match(r"/-\nGenerated by `python -m gen\.net\.cli prove`[^\n]*\n"
                 r"netlist: (\S+) sha256 ([0-9a-f]{64})\nranges: (\S+) sha256 ([0-9a-f]{64})\n"
                 r"models: (\S+) sha256 ([0-9a-f]{64})\n(options: [^\n]*\n)(?:[^\n]*\n)*?"
                 r"body-sha256: ([0-9a-f]{64})\n-/\n", text)
    if not m:
        return ["no prove header"], {}
    if hashlib.sha256(text[m.end():].encode()).hexdigest() != m.group(8):
        return ["the file body was edited (body-sha256 differs)"], {}
    from .devmodels import fit as _fit
    why = _fit.use_header(text, prove.ROOT)       # a fitted module: its fit file, pin checked
    if why:
        return [why], {}
    from . import netlist
    try:
        has_d = bool(netlist.load(str(prove.resolve(m.group(1)))).diodes)
    except Exception as e:                       # reported again by the normal reader below
        has_d = False
        print(f"repin: {e}")
    saved, prove.SECOND_READER = prove.SECOND_READER, ("auto" if has_d else SECOND_READER)
    try:
        exp = prove.regenerate(str(p), m, text)
    except Exception as e:                       # e.g. silk required but missing
        return [f"regeneration failed: {e}"], {}
    finally:
        prove.SECOND_READER = saved
    if isinstance(exp, list):
        return exp, {}
    return [], {p: exp}


def regenerated(path, jobs=1):
    """(problems, {path: new text}) for the module at `path`: regenerated from its embedded
    certificate and the current inputs by the generator's own path, input pins not compared."""
    p = pathlib.Path(path)
    text = p.read_text(encoding="utf-8")
    first = text.split("\n", 2)[1] if text.startswith("/-\n") else ""
    out = []
    if first.startswith("Generated by `python -m gen.net.cli prove`"):
        return _prove_regenerated(p, text)
    if first.startswith("Generated by `python -m gen.net.cli states3 --lean`"):
        from . import states3_cli
        probs = states3_cli.lean_check(p, jobs=jobs, regen_out=out)
        if probs:
            return probs, {}
        return [], {p.parent / k: v for k, v in out[0].items()}
    if first.startswith("Generated by `python -m gen.net.cli states"):
        from . import states_cli as mod
    elif first.startswith("Generated by `python -m gen.net.cli confine"):
        from . import confine_cli as mod
    elif first.startswith("Generated by `python -m gen.net.cli dead"):
        from . import dead as mod
    else:
        return [f"unknown generator: {first[:60]!r}"], {}
    probs = mod.lean_check(str(p), regen_out=out)
    if probs:
        return probs, {}
    return [], {p: out[0]}


def current_problems(path, jobs=1):
    """The generator's normal currency check of the module at `path` (empty: current)."""
    p = pathlib.Path(path)
    first = p.read_text(encoding="utf-8").split("\n", 2)[1]
    if first.startswith("Generated by `python -m gen.net.cli prove`"):
        return [] if prove.check_file(str(p)) == 0 else ["prove --check: not current"]
    if first.startswith("Generated by `python -m gen.net.cli states3 --lean`"):
        from . import states3_cli
        return states3_cli.lean_check(p, jobs=jobs)
    if first.startswith("Generated by `python -m gen.net.cli states"):
        from . import states_cli as mod
    elif first.startswith("Generated by `python -m gen.net.cli confine"):
        from . import confine_cli as mod
    else:
        from . import dead as mod
    return mod.lean_check(str(p))


def repin(path, write=False, jobs=1, log=print, header_lines=False, docstrings=False):
    """0: re-pinned (or nothing to do, or would re-pin without `write`); 1: refused or failed.
    With `header_lines` the regenerated header may also carry the added lines of
    `header_lines_problem` (device model, diode model, bw=true)."""
    problem = (docstring_problem if docstrings else
               header_lines_problem if header_lines else pin_only_problem)
    probs, files = regenerated(path, jobs)
    if not probs:
        if path and pathlib.Path(path) not in files:
            probs.append("the regeneration does not include the module itself")
        for q, new in files.items():
            if not q.exists():
                probs.append(f"{q}: the regeneration has a file that is not committed")
                continue
            why = problem(q.read_text(encoding="utf-8"), new)
            if why:
                probs.append(f"{q}: {why}")
    if probs:
        for pr in probs:
            log(f"{path}: REFUSED (regenerate in full): {pr}")
        return 1
    old = {q: q.read_text(encoding="utf-8") for q in files}
    changed = [q for q in files if old[q] != files[q]]
    if not changed:
        log(f"{path}: current (nothing to re-pin)")
        return 0
    for dep in dependents(path):
        log(f"{path}: note: {dep} pins this module through `dc module:`; re-pin it after this "
            "one (its pin goes stale when this module's file changes)")
    if docstrings:          # every changed comment line is shown: read them against the list
        for q in changed:
            bo, bn = split_header(old[q])[1], split_header(files[q])[1]
            for ln in comment_diff(bo, bn):
                log(f"{q.name}: comment {ln}")
    if not write:
        log(f"{path}: would re-pin {len(changed)} file(s) ("
            + ("input pins, added header lines and the comment lines shown; every line outside "
               "comments identical)" if docstrings else
               "input pins and added header lines only; body identical)" if header_lines else
               "input pins only; body identical)"))
        return 0
    after = copy_problems(path, files, jobs)
    if after:
        for pr in after:
            log(f"{path}: FAILED the currency check on a temporary copy; nothing written: {pr}")
        return 1
    for q in changed:                    # each file replaced atomically, all already checked
        tmp = q.with_name(q.name + ".repin-new")
        tmp.write_text(files[q], encoding="utf-8")
        os.replace(tmp, q)
    log(f"{path}: re-pinned {len(changed)} file(s); the generator's currency check reported "
        "them current (on a temporary copy, before writing)")
    return 0


def copy_problems(path, files, jobs=1):
    """The generator's currency check run on a temporary copy of the regenerated module (every
    file of `files`, laid out as under AnalogLeanCerts/), so a killed check leaves the committed
    files untouched. Inputs are named by repository paths in the headers, so the copy's location
    does not matter."""
    p = pathlib.Path(path)
    with tempfile.TemporaryDirectory(prefix="repin-") as d:
        top = pathlib.Path(d) / "AnalogLeanCerts"
        for q, text in files.items():
            dst = top / pathlib.Path(q).resolve().relative_to(p.resolve().parent)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(text, encoding="utf-8")
        return current_problems(top / p.name, jobs)


DC_PIN = re.compile(r"^dc module: (\S+) sha256 [0-9a-f]{64}$", re.M)


def dependents(path, certs=None):
    """The modules whose header pins the module at `path` through a `dc module:` line."""
    p = pathlib.Path(path).resolve()
    certs = pathlib.Path(certs) if certs else prove.ROOT / "AnalogLeanCerts"
    out = []
    for f in sorted(certs.glob("*.lean")):
        with open(f, encoding="utf-8") as fh:
            head = fh.read(4096)
        for m in DC_PIN.finditer(head.split("\n-/\n", 1)[0]):
            try:
                if prove.resolve(m.group(1)).resolve() == p:
                    out.append(str(f.relative_to(certs.parent)) if certs.parent in f.parents
                               else str(f))
            except OSError:
                pass
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m gen.net.repin",
                                 description=__doc__.split("\n\n")[0])
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--write", action="store_true", help="write the re-pinned files")
    ap.add_argument("--jobs", type=int, default=1,
                    help="processes for a sharded states module's shard checks")
    ap.add_argument("--header-lines", action="store_true",
                    help="also accept the header lines added to every module in 2026-12 where "
                         "the committed header has none (device model, diode model, bw=true)")
    ap.add_argument("--docstrings", action="store_true",
                    help="as --header-lines, and the body may differ inside comments only "
                         "(docstrings, `--` lines): after a wording change in a generator "
                         "template; every changed comment line is printed")
    a = ap.parse_args(argv)
    return max(repin(m, a.write, a.jobs, header_lines=a.header_lines or a.docstrings,
                     docstrings=a.docstrings) for m in a.modules)


if __name__ == "__main__":
    sys.exit(main())
