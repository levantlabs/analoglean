"""Word grep over Lean sources with comments and string literals masked: a banned
word inside a docstring or a certificate string is not a command, and the
raw `grep -w` of acceptance flagged or had to tolerate such text. Uses the same masking as the
certificate audit (`check_cert_axioms._mask`).

  python scripts/word_grep.py WORDS PATH...      exit 0: no hit; 1: hits (printed); 2: error

WORDS is a `|`-separated list; a word matches as a whole word (not after `.` or a letter, so
`Nat.extern` or `myaxiom` do not count) and `#eval`-style words match with their `#`. PATH is a
.lean file or a directory searched for .lean files.
"""
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_cert_axioms as ca          # noqa: E402


def hits(words, paths):
    pat = re.compile(r"(?<![\w.'])(?:" + "|".join(re.escape(w) for w in words) + r")(?![\w'])")
    out = []
    files = []
    for p in map(pathlib.Path, paths):
        if p.is_dir():
            files += sorted(p.rglob("*.lean"))
        elif p.is_file():
            files.append(p)
        else:
            raise FileNotFoundError(p)
    for f in files:
        text = f.read_text(encoding="utf-8")
        masked = ca._mask(text)
        for m in pat.finditer(masked):
            ln = masked.count("\n", 0, m.start()) + 1
            out.append(f"{f}:{ln}: {text.splitlines()[ln - 1].strip()[:100]}")
    return out


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    try:
        found = hits([w for w in argv[0].split("|") if w], argv[1:])
    except (OSError, UnicodeDecodeError) as e:
        print(f"word_grep: {e}")
        return 2
    for h in found:
        print(h)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
