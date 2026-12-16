#!/usr/bin/env python3
"""Comment-only check of regenerated Lean files against a git revision.

    python scripts/comment_only_diff.py <git revision> FILE.lean [FILE.lean ...]

For each file (path relative to the repository root) the text at the revision and the text in
the working tree must agree in everything outside comments: with every `/- … -/` block
(docstrings included) and every `--` line comment removed (gen/net/repin.py `code_only`; string
literals kept whole) the two are byte-identical. In the leading header block only the
`body-sha256:` line may differ, and it must be the sha256 of the new body. Prints `identical`,
or `comments only` followed by every changed line (`-` old, `+` new) for the reader to compare
with the expected wording change; any other difference is a failure (exit 1).
"""
import hashlib
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from gen.net import repin  # noqa: E402


def problem(old: str, new: str) -> str:
    ho, bo = repin.split_header(old)
    hn, bn = repin.split_header(new)
    if repin.code_only(bo) != repin.code_only(bn):
        return "differs outside comments"
    want = "body-sha256: " + hashlib.sha256(bn.encode()).hexdigest()
    a, b = ho.splitlines(), hn.splitlines()
    if len(a) != len(b):
        return "the header has a different number of lines"
    for x, y in zip(a, b):
        if x != y and not (x.startswith("body-sha256: ") and y == want):
            return f"header line differs: {x[:60]!r} -> {y[:60]!r}"
    if hn and want not in b:
        return "the header's body-sha256 is not the sha256 of the body"
    return ""


def main(argv) -> int:
    if len(argv) < 2:
        print(__doc__)
        return 2
    rev, bad = argv[0], 0
    for rel in argv[1:]:
        old = subprocess.run(["git", "-C", str(ROOT), "show", f"{rev}:{rel}"], check=True,
                             capture_output=True).stdout.decode("utf-8")
        new = (ROOT / rel).read_bytes().decode("utf-8")
        if old == new:
            print(f"{rel}: identical")
            continue
        why = problem(old, new)
        if why:
            print(f"{rel}: FAILED: {why}")
            bad = 1
            continue
        print(f"{rel}: comments only")
        for ln in repin.comment_diff(repin.split_header(old)[1], repin.split_header(new)[1]):
            print(f"    {ln}")
    return bad


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
