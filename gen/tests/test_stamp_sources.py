"""The source manifest of the kernel sign-off stamps (docs/kernel-signoffs-sources.tsv):
per stamp, the sha256 of the module, its part files, the Lean sources of
its import closure, lean-toolchain and lake-manifest.json as signed off. A clone without the
development history verifies a stamp's currency from it; `trust readme` counts the cells it
checked and those it could not, and fails on the latter unless told they are expected."""
import hashlib
import shutil
import subprocess

import pytest

from conftest import ROOT, all_docs, doc
from net import trust


def _git(root, *args):
    subprocess.run(["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@example.org",
                    *args], check=True, capture_output=True)


def _sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


@pytest.fixture
def repo(tmp_path):
    """M imports NetCheck.A, which imports NetCheck.B; C is not imported. One stamp of M at the
    first commit, with its manifest rows; the glance table (trust.GLANCE_FILE) has M's row."""
    for rel, text in (("AnalogLeanCerts/M.lean", "import NetCheck.A\nimport Mathlib\n"),
                      ("NetCheck/A.lean", "import NetCheck.B\n"), ("NetCheck/B.lean", "-- b\n"),
                      ("NetCheck/C.lean", "-- c\n"), ("lean-toolchain", "v\n"),
                      (str(trust.GLANCE_FILE), "| File | Circuit, model | x |\n|---|---|---|\n"
                                    "| `M` | c | full | s | inside | yes (stamped 2026-01-02) | yes | yes |\n")):
        (tmp_path / rel).parent.mkdir(exist_ok=True)
        (tmp_path / rel).write_text(text)
    _git(tmp_path, "init", "-q")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "one")
    sha = subprocess.run(["git", "-C", str(tmp_path), "rev-parse", "HEAD"], capture_output=True,
                         text=True).stdout.strip()[:12]
    (tmp_path / "docs").mkdir(exist_ok=True)
    (tmp_path / "docs" / "kernel-signoffs.tsv").write_text(
        "module\ttheorems\tkind\toptions\tdate\tcommit\tmodule_sha256\n"
        f"M\tdc\tdc\t-\t2026-01-02T00:00:00Z\t{sha}\t"
        f"{_sha(tmp_path / 'AnalogLeanCerts' / 'M.lean')}\n")
    rows = trust.source_manifest_rows("M", "2026-01-02T00:00:00Z", tmp_path)
    trust.append_source_rows(tmp_path / trust.SOURCES, rows)
    return tmp_path, sha


def _no_history(root):
    shutil.rmtree(root / ".git")


def test_manifest_lists_module_closure_and_toolchain(repo):
    root, _ = repo
    got = {r["path"]: r["sha256"] for r in trust.source_rows(root)[("M", "2026-01-02T00:00:00Z")]}
    assert sorted(got) == ["AnalogLeanCerts/M.lean", "NetCheck/A.lean", "NetCheck/B.lean",
                           "lean-toolchain"]
    assert all(got[p] == _sha(root / p) for p in got)


def test_without_history_the_manifest_decides(repo):
    root, sha = repo
    _no_history(root)
    assert trust.stamp_status("M", root) == ("current", [])
    assert trust.stamp_basis("M", root) == "historical"
    assert trust.kernel_cell("M", root) == "yes (stamped 2026-01-02)"
    (root / "NetCheck" / "C.lean").write_text("-- c changed\n")      # not imported
    assert trust.stamp_status("M", root) == ("current", [])
    (root / "NetCheck" / "B.lean").write_text("-- b changed\n")      # imported through A
    assert trust.stamp_status("M", root) == ("predates source changes", ["NetCheck/B.lean"])
    (root / "NetCheck" / "B.lean").write_text("-- b\n")
    (root / "lean-toolchain").write_text("w\n")
    assert trust.stamp_status("M", root) == ("predates source changes", ["lean-toolchain"])


def test_without_history_a_new_import_is_a_change(repo):
    root, _ = repo
    _no_history(root)
    (root / "NetCheck" / "B.lean").write_text("import NetCheck.C\n")
    state, files = trust.stamp_status("M", root)
    assert state == "predates source changes" and "NetCheck/C.lean" in files


def test_without_history_or_manifest_the_cell_is_unverifiable_and_readme_fails(repo, capsys):
    root, _ = repo
    _no_history(root)
    (root / trust.SOURCES).unlink()
    assert trust.stamp_status("M", root) == ("unknown", [])
    assert trust.readme_counts(root) == (0, ["M"])
    assert trust.main(["readme"], root=root) == 1
    out = capsys.readouterr().out
    assert "0 checked, 1 unverifiable" in out and "M" in out
    assert trust.main(["readme", "--allow-unverifiable"], root=root) == 0


def test_readme_prints_counts_and_passes_when_all_are_checked(repo, capsys):
    root, _ = repo
    _no_history(root)
    assert trust.main(["readme"], root=root) == 0
    assert "1 checked, 0 unverifiable" in capsys.readouterr().out


def test_every_latest_stamp_has_manifest_rows_matching_its_record():
    """Each latest stamp's manifest holds its module with the stamp's module_sha256, and, where
    this tree has the stamp's commit, every recorded file's bytes at that commit."""
    rows = trust.source_rows(ROOT)
    for m, r in trust.latest_stamps(ROOT).items():
        got = {x["path"]: x["sha256"] for x in rows.get((m, r["date"]), [])}
        assert got, f"{m}: no manifest rows for the stamp of {r['date']}"
        assert got[f"AnalogLeanCerts/{m}.lean"] == r["module_sha256"], m
        assert "lean-toolchain" in got and "lake-manifest.json" in got, m
        if trust._git(ROOT, "cat-file", "-e", r["commit"] + "^{commit}") is None:
            continue
        for p, h in got.items():
            blob = subprocess.run(["git", "-C", str(ROOT), "show", f"{r['commit']}:{p}"],
                                  capture_output=True).stdout
            assert hashlib.sha256(blob).hexdigest() == h, (m, p)


def test_a_stamp_whose_commit_is_not_an_ancestor_is_judged_by_content_only(repo):
    """After a rebase the stamp's commit still exists but is not an ancestor of HEAD; it is
    provenance text only: never compared against. Matching manifest: current (and called
    historical); a changed imported source: not current."""
    root, sha = repo
    _git(root, "checkout", "-q", "--orphan", "other")       # HEAD no longer descends from sha
    _git(root, "commit", "-q", "-m", "rebased")
    assert trust._git(root, "cat-file", "-e", sha + "^{commit}") is not None
    assert trust.stamp_basis("M", root) == "historical"
    assert trust.stamp_status("M", root) == ("current", [])
    assert trust.HISTORICAL in trust.kernel_words("M", root)
    (root / "NetCheck" / "B.lean").write_text("-- b changed\n")
    _git(root, "commit", "-q", "-am", "b")
    assert trust.stamp_status("M", root) == ("predates source changes", ["NetCheck/B.lean"])
    (root / "AnalogLeanCerts" / "M.lean").write_text("import NetCheck.A\n-- other\n")
    assert trust.stamp_status("M", root)[0] == "earlier file"


def test_history_is_never_consulted_for_the_state(repo, monkeypatch):
    """A stamp at an ancestor commit: the same content rule; git is asked only whether the
    commit is an ancestor (for the wording)."""
    root, sha = repo
    calls = []
    real = trust._git
    monkeypatch.setattr(trust, "_git", lambda r, *a: calls.append(a[0]) or real(r, *a))
    assert trust.stamp_status("M", root) == ("current", [])
    assert calls == []
    assert trust.stamp_basis("M", root) == "ancestor"



def test_signoff_stamp_writes_the_manifest_rows_with_the_line(repo):
    """`signoff --stamp` records both: the manifest rows of the stamp, then its line."""
    from net import signoff
    root, sha = repo
    (root / trust.SOURCES).unlink()
    rec = dict(module="M", theorems="dc", kind="dc", options="-", date="2026-02-03T00:00:00Z",
               commit=sha, module_sha256=_sha(root / "AnalogLeanCerts" / "M.lean"), lean_s=1.0,
               wall_s=1.0, peak_gb=1.0, axioms="[propext, Classical.choice, Quot.sound]")
    (root / trust.STAMPS).unlink()
    signoff.write_stamp(root, rec)
    assert trust.latest_stamps(root)["M"]["date"] == "2026-02-03T00:00:00Z"
    assert len(trust.source_rows(root)[("M", "2026-02-03T00:00:00Z")]) == 4
    _no_history(root)
    assert trust.stamp_status("M", root) == ("current", [])
    bad = dict(rec, module_sha256="0" * 64)
    with pytest.raises(signoff.SignoffError):
        signoff.write_stamp(root, bad)


HEAD = "| File | Circuit, model | Ranges | Statement | Simulated worst | Kernel-only | ngspice | Anchors reviewed |\n|---|---|---|---|---|---|---|---|\n"
ROW = "| `M` | c | full | s | inside | yes (stamped 2026-01-02) | yes | yes |\n"


@pytest.mark.parametrize("readme,why", [
    (HEAD + "\nx\n", "no table row"),
    (HEAD + ROW + ROW, "2 table rows"),
    (HEAD + ROW + "| `N` | c | full | s | inside | yes (stamped 2026-01-02) | yes | yes |\n",
     "N: the table row says"),
])
def test_readme_needs_exactly_one_row_per_stamp_and_no_unstamped_yes(repo, capsys, readme, why):
    """The recheck removed PtatDiode's row and `readme` still said 18 checked, exit 0: a
    stamped module without its row, a duplicated row and a row claiming a stamp the stamps
    file does not have are errors naming the module; only compared rows count as checked."""
    root, _ = repo
    _no_history(root)
    (root / trust.GLANCE_FILE).write_text(readme)
    probs = trust.readme_row_problems(root)
    assert any(why in p for p in probs), probs
    assert trust.main(["readme"], root=root) == 1
    out = capsys.readouterr().out
    assert why in out
    if readme == HEAD + "\nx\n":
        assert "0 checked" in out


def test_row_rules_hold_on_the_committed_table():
    assert trust.readme_row_problems(ROOT) == []


def test_historical_wording_is_one_phrase_everywhere(repo, capsys):
    """A stamp decided by the manifest (its commit is not in this history) is called the same in
    `./analog list` (kernel_words), `trust stamps` and the documentation (docs/trust.md):
    trust.HISTORICAL. No page says the superseded sentence."""
    root, sha = repo
    _no_history(root)
    assert trust.HISTORICAL in trust.kernel_words("M", root)
    trust.main(["stamps"], root=root)
    assert trust.HISTORICAL in capsys.readouterr().out
    assert trust.HISTORICAL in " ".join(doc("docs/trust.md").split())
    for rel, text in all_docs().items():
        assert "Each stamped module file is byte-identical today" not in " ".join(text.split()), rel
