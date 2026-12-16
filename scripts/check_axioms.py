"""Check `#print axioms` output (stdin) against the allowed axioms.

    lake env lean AnalogLeanTests/Axioms.lean | python scripts/check_axioms.py --names A,B,...
    lake env lean AnalogLeanTests/Axioms.lean | python scripts/check_axioms.py --expect 10

    ... | python scripts/check_axioms.py --names A,B,... --pinned scripts/axiom_names.txt

Exits 0 if the output holds exactly the results named by `--names` (comma or space separated)
and/or exactly `--expect` results, the names equal the pinned list of `--pinned` (one name per
line, `#` comments; a second, independent place for the audited names, so that deleting a
`#print axioms` line from AnalogLeanTests/Axioms.lean fails unless the pinned list is edited too), and none depends on an axiom other than propext,
Classical.choice, Quot.sound; otherwise prints why and exits 1. Results may be wrapped over
several lines.
"""
import argparse
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NONE = re.compile(r"'([^']+)' does not depend on any axioms")


def check(text: str, expect: int | None = None, names: list | None = None) -> list:
    """Problems found in `text`; empty when it passes."""
    problems = []
    flat = " ".join(text.split())
    results = {}
    for name, axioms in DEPENDS.findall(flat):
        results[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in NONE.findall(flat):
        results[name] = set()
    if expect is not None and len(results) != expect:
        problems.append(f"expected {expect} results, found {len(results)}")
    if names is not None:
        missing = sorted(set(names) - set(results))
        unexpected = sorted(set(results) - set(names))
        if missing:
            problems.append(f"missing: {', '.join(missing)}")
        if unexpected:
            problems.append(f"unexpected: {', '.join(unexpected)}")
    for name, axioms in results.items():
        bad = sorted(axioms - ALLOWED)
        if bad:
            problems.append(f"{name} depends on {', '.join(bad)}")
    if re.search(r"\berror\b", text):
        problems.append("the output contains an error")
    return problems


def read_pinned(path) -> list:
    """The names of a pinned list: one per line, blank lines and `#` comments ignored."""
    out = []
    for line in open(path, encoding="utf-8"):
        line = line.split("#", 1)[0].strip()
        if line:
            out.append(line)
    return out


def pinned_problems(names: list, pinned: list) -> list:
    """`names` (from Axioms.lean) against the pinned list, both ways, and duplicates."""
    out = []
    for what, xs in (("AnalogLeanTests/Axioms.lean", names), ("the pinned list", pinned)):
        dup = sorted({x for x in xs if xs.count(x) > 1})
        if dup:
            out.append(f"named twice in {what}: {', '.join(dup)}")
    only_a = sorted(set(names) - set(pinned))
    only_p = sorted(set(pinned) - set(names))
    if only_a:
        out.append(f"audited but not pinned: {', '.join(only_a)}")
    if only_p:
        out.append(f"pinned but not audited (a `#print axioms` line removed?): {', '.join(only_p)}")
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--expect", type=int, help="number of #print axioms results")
    ap.add_argument("--names", help="the expected result names, comma or space separated")
    ap.add_argument("--pinned", help="file with the pinned list of names; requires --names")
    args = ap.parse_args(argv)
    if args.pinned and args.names is None:
        ap.error("--pinned needs --names")
    if args.expect is None and args.names is None:
        ap.error("give --names, --expect or both")
    names = args.names.replace(",", " ").split() if args.names is not None else None
    problems = check(sys.stdin.read(), args.expect, names)
    if args.pinned:
        problems += pinned_problems(names, read_pinned(args.pinned))
    for p in problems:
        print(p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
