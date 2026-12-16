"""The words acceptance.sh forbids in AnalogLeanCerts (step `certs_no_banned_words`, a whole-word
grep that also reads comments and docstrings) cannot reach a generated module.

1. Every string a generator can write: all string literals of gen/net (the per-kind module
   emitters and the helpers they call: prove, stab_emit, states_emit, states3_emit, confine_emit,
   dead, lean_emit, vectors, ...; not the *_vectors.py files, which write NetCheckTests), with the
   constant parts of f-strings, except Python docstrings, text inside a `raise`, an error
   constructor or a fail/print/log call, a literal that is one bare word (word lists, JSON keys),
   and the reviewed exceptions in NOT_EMITTED.
2. Every committed module in AnalogLeanCerts (the same check as acceptance, at test time).
The pattern is read from scripts/acceptance.sh, never copied.
"""
import ast
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[3]

# (file, literal): strings with a banned word that never reach a module
NOT_EMITTED = {
    ("gen/net/cert.py", ": part cycle (already open on this path)"): "cover-check failure text",
    ("gen/net/cert.py", ".open"): "JSON path in a cover-file error message",
    ("gen/net/netlist.py", " (capacitors are open circuits at DC)"): "NetlistError text (`why`)",
    ("gen/net/states_v3.py", "row-local"): "states v3 tag name (Python mirror only)",
    ("gen/net/states_v3.py", "fexcl-row-local"): "states v3 failure kind",
    ("gen/net/states_v3.py", "row not 0 at a row-local device's drain or source"):
        "states v3 failure text",
    ("gen/net/leanexe.py", "set_option maxRecDepth 100000\n\n"):
        "module_gate's EVAL payload: sent to the executable on stdin, never written to a module; "
        "a raised recursion depth there can only make the gate accept a module whose build then "
        "rejects it (fail-closed), never the reverse",
}
SKIP_CALLS = {"fail", "print", "log", "add_argument", "error", "warn", "append_fail"}


def banned_regex():
    src = (ROOT / "scripts" / "acceptance.sh").read_text(encoding="utf-8")
    # the raw `grep -rnwE` or, since the acceptance restructure, `word_grep` (comments and strings
    # masked); this test keeps the raw reading, the stricter of the two
    m = re.search(r'certs_no_banned_words\(\) \{.*?(?:grep -rnwE|word_grep) "([^"]+)"', src, re.S)
    assert m, "certs_no_banned_words's grep pattern not found in scripts/acceptance.sh"
    # grep -w: the match is neither preceded nor followed by a word character
    return re.compile(r"(?<![A-Za-z0-9_])(?:" + m.group(1) + r")(?![A-Za-z0-9_])")


def _call_name(f):
    return f.id if isinstance(f, ast.Name) else (f.attr if isinstance(f, ast.Attribute) else "")


def emitted_literals(path):
    """(line, text) of the string literals of a Python file that may reach generated text."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    parent = {c: p for p in ast.walk(tree) for c in ast.iter_child_nodes(p)}
    docs = {n.body[0].value for n in ast.walk(tree)
            if isinstance(n, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
            and n.body and isinstance(n.body[0], ast.Expr)
            and isinstance(n.body[0].value, ast.Constant)}
    for n in ast.walk(tree):
        if not (isinstance(n, ast.Constant) and isinstance(n.value, str)) or n in docs:
            continue
        if re.fullmatch(r"[#\w]+", n.value):
            continue
        p, skip = parent.get(n), False
        while p is not None and not skip:
            skip = isinstance(p, ast.Raise) or (
                isinstance(p, ast.Call) and (_call_name(p.func) in SKIP_CALLS
                                             or _call_name(p.func).endswith("Error")))
            p = parent.get(p)
        if not skip:
            yield n.lineno, n.value


def generator_files():
    return sorted(p for p in (ROOT / "gen" / "net").rglob("*.py")
                  if "vectors" not in p.name or p.name == "vectors.py")


def test_regex_is_read_and_works():
    rx = banned_regex()
    assert rx.search("local asymptotic stability") and rx.search("on an open set")
    assert not rx.search("locally openly scoped_x") and not rx.search("deopen")


def test_no_banned_word_in_generator_text():
    rx = banned_regex()
    files = generator_files()
    assert any(p.name == "stab_emit.py" for p in files) and any(p.name == "prove.py" for p in files)
    hits = []
    for p in files:
        rel = str(p.relative_to(ROOT))
        for line, text in emitted_literals(p):
            if (rel, text) in NOT_EMITTED:
                continue
            for m in rx.finditer(text):
                hits.append(f"{rel}:{line}: {m.group(0)!r} in {text[:100]!r}")
    assert not hits, "\n".join(hits)


def test_not_emitted_entries_still_exist():
    """Every reviewed exception still names a literal in its file (no stale allowances)."""
    for (rel, text) in NOT_EMITTED:
        assert text in {t for _, t in emitted_literals(ROOT / rel)}, (rel, text)


def test_no_banned_word_in_committed_modules():
    rx = banned_regex()
    files = sorted((ROOT / "AnalogLeanCerts").rglob("*.lean")) + [ROOT / "AnalogLeanCerts.lean"]
    hits = []
    for p in files:
        for i, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            if rx.search(line):
                hits.append(f"{p.relative_to(ROOT)}:{i}: {line[:120]}")
    assert not hits, "\n".join(hits[:20])
