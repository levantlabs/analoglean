#!/usr/bin/env python3
"""Comment-only check of edited input files: for every file under specs/net/ that differs
between a git revision and the working tree, the parsed content must be equal.

    python scripts/inputs_parse_equal.py <git revision>

A deck (`.sp`) is parsed by the project's reader (gen/net/netlist.py `parse`) and the two
`Netlist` objects compared (all fields but `sha256`, as below); a ranges file (`.toml`) is compared as TOML data (`tomllib`) and,
when the ranges loader takes it (a base file of `gen.net.pelgrom`/`gen.net.sizing` is not loaded
directly), as the two `Ranges` objects of gen/net/ranges.py `parse`, all fields but `sha256`
(the hash of the file text, which a comment edit changes by design). Any other changed file, a file only on one side, or an unequal
parse is a failure (exit 1). Prints one line per file.
"""
import dataclasses
import pathlib
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from gen.net import netlist, ranges  # noqa: E402


def git(*args) -> str:
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True, capture_output=True,
                          text=True).stdout


def same(a, b) -> bool:
    """Equal parsed objects: dataclass equality, and the same `repr` (a field excluded from
    comparison would still show)."""
    if dataclasses.is_dataclass(a):
        return a == b and repr(a) == repr(b)
    return vars(a) == vars(b) and repr(vars(a)) == repr(vars(b))


def compare(rel: str, old: str, new: str, models) -> str:
    """'' if `old` and `new` parse to the same object, else what differs."""
    if rel.endswith(".sp"):
        a, b = (dataclasses.replace(netlist.parse(t, rel, models=models), sha256="")
                for t in (old, new))
        return "" if same(a, b) else "the parsed netlists differ"
    if rel.endswith(".toml"):
        if tomllib.loads(old) != tomllib.loads(new):
            return "the TOML data differ"
        try:
            a = ranges.parse(old, rel)
        except Exception as e:              # not a ranges file the loader takes (a base file)
            try:
                ranges.parse(new, rel)
            except Exception as e2:
                return "" if str(e) == str(e2) else f"the loader's refusals differ: {e} / {e2}"
            return "only the old text is refused by the ranges loader"
        b = ranges.parse(new, rel)
        a, b = (dataclasses.replace(x, sha256="") for x in (a, b))
        return "" if same(a, b) else "the parsed ranges differ"
    return "not a deck or a ranges file"


def main(argv) -> int:
    if len(argv) != 1:
        print(__doc__)
        return 2
    rev = argv[0]
    lines = git("diff", "--name-status", "--no-renames", rev, "--", "specs/net").splitlines()
    models = None                          # the reader's default device models
    bad = 0
    for line in lines:
        status, rel = line.split("\t", 1)
        if status != "M":
            why = f"status {status} (only modified files are comment edits)"
        else:
            why = compare(rel, git("show", f"{rev}:{rel}"),
                          (ROOT / rel).read_text(encoding="utf-8"), models)
        print(f"{'DIFFERENT' if why else 'equal    '} {rel}" + (f": {why}" if why else ""))
        bad += bool(why)
    print(f"{len(lines)} files changed since {rev}; {len(lines) - bad} parse equal, {bad} not")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
