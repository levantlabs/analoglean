"""Kernel sign-off stamps are current.

`docs/kernel-signoffs.tsv` gets one line per `cli signoff --stamp` run. The "Kernel-only: yes
(stamped …)" cells of the table of theorem files (docs/theorems.md, "Every theorem file at a
glance") rest on it, so for every module named there the LATEST line
(the last in file order) must carry the sha256 of the module as committed. A regenerated module
with an old stamp would otherwise still read as signed off: the stamp vouches for other bytes.
"""
import csv
import hashlib
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[2]
TSV = ROOT / "docs" / "kernel-signoffs.tsv"
GLANCE = ROOT / "docs" / "theorems.md"       # the table (gen/net/trust.py GLANCE_FILE)


def _latest():
    with TSV.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    latest = {}
    for r in rows:
        latest[r["module"]] = r              # later lines replace earlier ones
    return rows, latest


def test_stamp_file_has_the_expected_columns():
    rows, _ = _latest()
    assert rows, "docs/kernel-signoffs.tsv has no stamp line"
    for r in rows:
        assert len(r["module_sha256"]) == 64, r
        assert None not in r and "" not in (r["module"], r["date"], r["commit"]), r


def test_latest_stamp_of_every_module_matches_the_committed_module():
    """Or the table says the stamp is of an earlier file (gen/net/trust.py kernel_cell)."""
    import re
    readme = GLANCE.read_text(encoding="utf-8")
    _, latest = _latest()
    stale = []
    for m, r in sorted(latest.items()):
        path = ROOT / "AnalogLeanCerts" / f"{m}.lean"
        if not path.is_file():
            stale.append(f"{m}: stamped ({r['date']}) but AnalogLeanCerts/{m}.lean does not exist")
            continue
        h = hashlib.sha256(path.read_bytes()).hexdigest()
        if h != r["module_sha256"] and not re.search(
                rf"^\| `{m}` \|.*\| no: stamp is of an earlier file \(signed off at "
                rf"{r['commit'][:7]}\) \|", readme, re.M):
            stale.append(f"{m}: latest stamp {r['date']} at {r['commit']} is for sha256 "
                         f"{r['module_sha256'][:12]}…, the committed module is {h[:12]}… "
                         "(re-run `cli signoff --stamp`, or mark the table cell not current)")
    assert not stale, "\n".join(stale)


def test_every_table_row_marked_stamped_has_a_stamp():
    """A table row whose Kernel-only cell is a stamped one ("yes (stamped <date>)" or "yes at
    <commit>, sources changed since": gen/net/trust.py) names a module with a stamp line."""
    import re
    _, latest = _latest()
    readme = GLANCE.read_text(encoding="utf-8")
    from gen.net import trust
    marked = {m for m, row in re.findall(r"^\| `(\w+)` \|(.*)$", readme, re.M)
              if trust.CELL.search(row)}
    assert marked, "no table row is marked stamped (the pattern no longer matches the table)"
    assert sorted(marked - set(latest)) == []
