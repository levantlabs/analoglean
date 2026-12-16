"""The documentation's trust statement against the files it describes: which theorem files have
a kernel-only sign-off, which rest on `native_decide` alone, and how many compiled evaluations
each carries. The figures of the README ("What is not claimed"), docs/trust.md and
docs/theorems.md are compared with the per-theorem table (docs/theorems.md, "Every theorem
file at a glance"), the committed modules and docs/kernel-signoffs.tsv, so no summary can drift
from them."""
import csv
import hashlib
import pathlib
import re
import subprocess

import pytest

from conftest import all_docs, section
from gen.net import trust

ROOT = pathlib.Path(__file__).resolve().parents[2]
README = (ROOT / "README.md").read_text()
THEOREMS = (ROOT / trust.GLANCE_FILE).read_text()      # holds the table of theorem files
TRUST = (ROOT / "docs" / "trust.md").read_text()
USAGE = (ROOT / "docs" / "usage.md").read_text()
PAGES = all_docs()
CERTS = ROOT / "AnalogLeanCerts"


# the README's statement of limits, and the summary of docs/trust.md
LIMITS = section(README, "## What is not claimed")
SUMMARY = section(TRUST, "## Summary")


code = trust.code


def native_count(name):
    return trust.native_count(CERTS / f"{name}.lean")


def table():
    """{module: text of its "Kernel-only" cell} from "Every theorem file at a glance"
    (trust.glance_rows, the one reader of that table)."""
    return {m: cells["Kernel-only"] for m, cells, _ in trust.glance_rows(THEOREMS)}


def stamps():
    with open(ROOT / "docs" / "kernel-signoffs.tsv") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def test_table_lists_every_module():
    assert set(table()) == {p.stem for p in CERTS.glob("*.lean")}


def test_summary_counts_equal_the_table():
    t = table()
    yes = [m for m, c in t.items() if c.startswith("yes")]
    no = [m for m, c in t.items() if c.startswith("no")]
    dead = [m for m in t if m not in yes and m not in no]
    assert all(m.endswith("Dead") for m in dead)
    # the counts of yes and no change whenever a kernel-only proof is re-run or goes stale, so
    # they are stated once, in the generated line above the table; the README's limits and the
    # trust page's summary say that only some files have such a proof and point there
    for intro in (LIMITS, SUMMARY):
        intro = " ".join(intro.split())
        assert f"Some of the {len(t)} theorem files have also been proved" in intro
        assert "ost have not" in intro and "every-theorem-file-at-a-glance" in intro
    glance = section(THEOREMS, "## Every theorem file at a glance")
    assert f"{len(yes)} rows say yes and {len(no)} say" in " ".join(glance.split())
    assert 0 < len(yes) < len(no)
    proven = section(TRUST, "## What PROVEN means")
    assert "Only some of the shipped files have such a proof" in " ".join(proven.split())
    # and wherever any page counts the theorem files or the kernel-only ones, the count is
    # the table's
    seen = 0
    for rel, text in PAGES.items():
        text = " ".join(text.split())
        for n in re.findall(r"\b(\d+) (?:shipped )?theorem files\b", text):
            assert int(n) == len(t), (rel, n)
            seen += 1
        for k, n in re.findall(r"\b(\d+) of the (\d+)\b(?= (?:shipped )?(?:theorem )?files)", text):
            assert (int(k), int(n)) == (len(yes), len(t)) or int(n) != len(t), (rel, k, n)
        for n, k in re.findall(r"Of the (\d+) theorem files, (\d+) have also been proved", text):
            assert (int(n), int(k)) == (len(t), len(yes)), rel
    assert seen >= 3
    # the count line under the table's heading is the generated one, and no other page gives
    # the split of the kernel-only files by stamp state (it changes whenever a proof is re-run)
    assert trust.glance_summary(THEOREMS) in glance.split("\n")
    for rel, text in PAGES.items():
        if rel != str(trust.GLANCE_FILE):
            assert "were proved against earlier versions" not in " ".join(text.split()), rel


def test_stamp_table_of_the_trust_page_is_the_stamps_file():
    """docs/trust.md, "The stamped files": one row per stamped module, with the date, Lean
    seconds and peak memory of its latest stamp."""
    part = section(TRUST, "### The stamped files")
    rows = re.findall(r"^\| `(\w+)` \| (.*) \| (\S+) \| (\S+) \| (\S+) \|$", part, re.M)
    latest = trust.latest_stamps()
    assert sorted(r[0] for r in rows) == sorted(latest)
    for m, thms, date, lean_s, peak in rows:
        r = latest[m]
        assert thms.replace("`", "").split(", ") == r["theorems"].split(","), m
        assert (date, lean_s, peak) == (r["date"][:10], r["lean_s"], r["peak_gb"]), m
    assert "exactly the three standard axioms" in " ".join(part.split())
    assert all(r["axioms"] == "[propext, Classical.choice, Quot.sound]" for r in latest.values())


def test_readme_headline_table_names_theorem_files_and_their_kernel_state():
    """Each row of the README's "What is proven" table is a theorem file with the device model
    the row says, and the README's examples of files without a kernel-only proof have none."""
    part = section(README, "## What is proven")
    rows = re.findall(r"^\| `(\w+)` \|.*\| ([^|]+) \|$", part, re.M)
    assert len(rows) == 10
    t = table()
    for m, model in rows:
        dm = trust.device_model(CERTS / f"{m}.lean")
        assert {"square law": "level1t", "fitted, PVT box": "fitpvt",
                "fitted, one corner": "fit"}[model.strip()] == dm, m
    assert f"of the {len(t)} theorem files" in " ".join(part.split())
    for m in t:
        if m.startswith("Fc") or trust.device_model(CERTS / f"{m}.lean") == "fitpvt":
            assert t[m].startswith("no"), m       # "the two PVT-box files and every folded-cascode file"


def test_readme_counts_the_device_models_as_the_files_do():
    models = [trust.device_model(p) for p in CERTS.glob("*.lean")]
    demo = sum(m in ("level1lin", "level1bd") for m in models)
    fitted = sum(m in trust.FITTED for m in models)
    assert models.count("level1t") + demo + fitted == len(models)
    text = " ".join(LIMITS.split())
    assert (f"Of the {len(models)} files, {models.count('level1t')} use the square-law model "
            f"`level1t`, {demo} use two demonstration variants") in text
    assert f"and {fitted} use fitted devices" in text


def test_every_stamped_yes_has_a_stamp_of_the_file_as_it_is():
    by = {}
    for r in stamps():
        by.setdefault(r["module"], set()).add(r["module_sha256"])
    for m, cell in table().items():
        if cell.startswith("no: stamp is of an earlier file"):
            sha = hashlib.sha256((CERTS / f"{m}.lean").read_bytes()).hexdigest()
            assert m in by and sha not in by[m], f"{m}: the cell says the stamp is of an earlier file"
        elif trust.CELL.fullmatch(cell):
            sha = hashlib.sha256((CERTS / f"{m}.lean").read_bytes()).hexdigest()
            assert sha in by.get(m, ()), f"{m}: no stamp of the module as committed"
            assert all(r["axioms"] == "[propext, Classical.choice, Quot.sound]"
                       for r in stamps() if r["module"] == m)
        elif not cell.startswith("yes"):
            assert m not in by, f"{m} is stamped but its row does not say yes"


def test_native_decide_counts_named_in_the_intro():
    many = {m: native_count(m) for m in table() if native_count(m) > 1}
    for intro in (LIMITS, SUMMARY):
        for m, n in many.items():
            assert re.search(rf"{n} for\s+`{m}`", intro), (m, n)
    assert len(many) == 3
    for m, cell in table().items():
        n = native_count(m)
        if m.endswith("Dead"):
            assert n == 0
        else:
            assert n >= 1, m              # every result module rests on a compiled evaluation


def test_trust_statement_names_what_is_trusted():
    for text in (LIMITS, SUMMARY, section(TRUST, "## What PROVEN means")):
        text = " ".join(text.split())
        assert "compiler, interpreter and runtime" in text and "in addition to the kernel" in text
    for rel, text in PAGES.items():
        assert "one `native_decide` per file" not in " ".join(text.split()), rel
    for intro in (LIMITS, SUMMARY):
        assert "finite number of simulator samples" in " ".join(intro.split())


def test_fitted_modules_are_named_as_resting_on_a_hypothesis():
    fitted = [p.stem for p in CERTS.glob("*.lean") if trust.hypothesis(p)]
    assert all(trust.device_model(CERTS / f"{m}.lean") in trust.FITTED for m in fitted)
    assert not [p.stem for p in CERTS.glob("*.lean")
                if trust.device_model(p) in trust.FITTED and not trust.hypothesis(p)]
    assert fitted
    for intro in (LIMITS, SUMMARY):
        for m in fitted:
            assert f"`{m}`" in intro


# ---------------------------------------------------------------- stamps against the sources

def _git(root, *a):
    subprocess.run(["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@example.org",
                    "-c", "commit.gpgsign=false", *a], check=True, capture_output=True)


@pytest.fixture
def repo(tmp_path):
    """A small tree: module M imports NetCheck.A, which imports NetCheck.B; NetCheck.C is not
    imported. One stamp of M at the first commit."""
    for rel, text in (("AnalogLeanCerts/M.lean", "import NetCheck.A\nimport Mathlib\n"),
                      ("NetCheck/A.lean", "import NetCheck.B\n"), ("NetCheck/B.lean", "-- b\n"),
                      ("NetCheck/C.lean", "-- c\n"), ("README.md", "x\n")):
        (tmp_path / rel).parent.mkdir(exist_ok=True)
        (tmp_path / rel).write_text(text)
    _git(tmp_path, "init", "-q")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "one")
    sha = subprocess.run(["git", "-C", str(tmp_path), "rev-parse", "HEAD"], capture_output=True,
                         text=True).stdout.strip()[:12]
    (tmp_path / "docs").mkdir()
    (tmp_path / "docs" / "kernel-signoffs.tsv").write_text(
        "module\ttheorems\tkind\toptions\tdate\tcommit\tmodule_sha256\n"
        f"M\tdc\tdc\t-\t2026-01-02T00:00:00Z\t{sha}\t"
        f"{hashlib.sha256((tmp_path / 'AnalogLeanCerts' / 'M.lean').read_bytes()).hexdigest()}\n")
    trust.append_source_rows(tmp_path / trust.SOURCES,
                             trust.source_manifest_rows("M", "2026-01-02T00:00:00Z", tmp_path))
    (tmp_path / trust.GLANCE_FILE).write_text("x\n")       # no table of theorem files yet
    return tmp_path, sha


def test_stamp_is_current_until_a_source_in_the_import_closure_changes(repo):
    root, sha = repo
    assert trust.closure(root / "AnalogLeanCerts" / "M.lean", root) == ["NetCheck/A.lean",
                                                                        "NetCheck/B.lean"]
    assert trust.stamp_status("M", root) == ("current", [])
    assert trust.kernel_cell("M", root) == "yes (stamped 2026-01-02)"
    (root / "NetCheck" / "C.lean").write_text("-- c changed\n")      # not imported by M
    (root / "README.md").write_text("y\n")
    _git(root, "commit", "-q", "-am", "two")
    assert trust.stamp_status("M", root) == ("current", [])
    (root / "NetCheck" / "B.lean").write_text("-- b changed\n")      # imported through A
    _git(root, "commit", "-q", "-am", "three")
    assert trust.stamp_status("M", root) == ("predates source changes", ["NetCheck/B.lean"])
    assert trust.kernel_cell("M", root) == f"yes at {sha[:7]}, sources changed since"
    assert trust.stamp_status("Other", root) == ("none", [])


def test_stamp_state_is_unknown_without_manifest_rows(repo, tmp_path):
    """The state is content only (the source manifest); history is never consulted, so a stamp
    without manifest rows is unknown whatever the git history holds."""
    root, sha = repo
    (root / trust.SOURCES).unlink()
    assert trust.stamp_status("M", root) == ("unknown", [])
    assert trust.kernel_cell("M", root) is None
    assert trust.readme_cells(root) == []


def test_readme_cells_are_compared_and_rewritten(repo):
    root, sha = repo
    row = ("| File | Circuit, model | R | S | W | Kernel-only | N | A |\n|---|---|---|---|---|---|---|---|\n"
           "| `M` | c | full | s | inside | {} | yes | yes |\n")
    (root / trust.GLANCE_FILE).write_text(row.format("yes (stamped 2026-01-02)"))
    assert trust.readme_cells(root) == []
    (root / "NetCheck" / "A.lean").write_text("import NetCheck.B\n-- changed\n")
    _git(root, "commit", "-q", "-am", "two")
    want = f"yes at {sha[:7]}, sources changed since"
    assert trust.readme_cells(root) == [("M", "yes (stamped 2026-01-02)", want)]
    assert trust.readme_cells(root, write=True) and trust.readme_cells(root) == []
    assert (root / trust.GLANCE_FILE).read_text() == row.format(want)


def test_count_line_follows_the_cells(repo):
    """The count line is generated from the cells: it is rewritten with them, and it names the
    rows proved against earlier sources only while there are any."""
    root, sha = repo
    page = ('In the "Kernel-only" column 9 rows say yes and 9 say no.\n\n'
            "| File | Circuit, model | R | S | W | Kernel-only | N | A |\n|---|---|---|---|---|---|---|---|\n"
            "| `M` | c | full | s | inside | yes (stamped 2026-01-02) | yes | yes |\n"
            "| `Q` | c | full | s | inside | no | yes | yes |\n")
    (root / trust.GLANCE_FILE).write_text(page)
    now = 'In the "Kernel-only" column 1 rows say yes and 1 say no.'
    assert trust.readme_cells(root) == [("(count line)", page.split("\n")[0], now)]
    assert trust.readme_cells(root, write=True) and trust.readme_cells(root) == []
    assert (root / trust.GLANCE_FILE).read_text().split("\n")[0] == now
    (root / "NetCheck" / "A.lean").write_text("import NetCheck.B\n-- changed\n")
    _git(root, "commit", "-q", "-am", "two")
    assert trust.readme_cells(root, write=True) and trust.readme_cells(root) == []
    line = (root / trust.GLANCE_FILE).read_text().split("\n")[0]
    assert line.startswith(now + " Of the 1 yes rows, 1 read `sources changed since`: it was proved")


def test_kernel_only_cells_of_the_readme_are_the_generated_ones():
    """Each stamped module's cell says whether its stamp predates a change of a Lean source it
    imports (`python -m gen.net.trust readme --write` regenerates the cells)."""
    states = {m: trust.stamp_status(m)[0] for m in trust.latest_stamps()}
    if "unknown" in states.values():
        pytest.skip("no git history with the stamps' commits (an exported tree): the cells "
                    "cannot be regenerated here")
    assert trust.readme_cells() == []
    t = table()
    for m, st in states.items():
        assert t[m].startswith("yes at ") == (st == "predates source changes"), (m, t[m], st)


# ---------------------------------------------------------------- the lines under a verdict

def test_evaluation_is_read_from_the_lakefile(tmp_path):
    lake = (ROOT / "lakefile.toml").read_text()
    assert trust.evaluation() in ("compiled", "interpreted")
    (tmp_path / "lakefile.toml").write_text(
        '[[lean_lib]]\nname = "AnalogLean"\nprecompileModules = true\n\n'
        '[[lean_lib]]\nname = "NetCheck"\n\n[[lean_lib]]\nname = "NetCheckTests"\n')
    assert trust.evaluation(tmp_path) == "interpreted"
    assert "interpreter" in trust.evaluation_words(tmp_path)
    (tmp_path / "lakefile.toml").write_text(
        '[[lean_lib]]\nname = "NetCheck"\nprecompileModules = true\n')
    assert trust.evaluation(tmp_path) == "compiled"
    assert "native code" in trust.evaluation_words(tmp_path)
    (tmp_path / "lakefile.toml").write_text(
        'name = "AnalogLean"\nprecompileModules = true\n\n[[lean_lib]]\nname = "NetCheck"\n')
    assert trust.evaluation(tmp_path) == "compiled"           # the package-level setting
    (tmp_path / "lakefile.toml").write_text(
        'precompileModules = true\n\n[[lean_lib]]\nname = "NetCheck"\n'
        '# precompileModules = true\nprecompileModules = false\n')
    assert trust.evaluation(tmp_path) == "interpreted"
    here = "precompileModules = true" in lake.split('name = "NetCheck"\n', 1)[1].split("[[")[0]
    assert (trust.evaluation() == "compiled") == here


def test_footer_counts_the_modules_own_compiled_checks():
    for p in sorted(CERTS.glob("*.lean")):
        n = trust.native_count(p)
        text = " ".join(trust.footer_lines(p))
        if n:
            assert f"native_decide axioms, {n} (" in text, p.stem
            assert "compiler, interpreter and runtime" in text
            assert trust.evaluation_words() in text
            assert "not a kernel-only proof" in text
        else:
            assert "no compiled evaluation" in text and "native_decide axioms" not in text
    t8 = CERTS / "BetaMultStartupPdConfineT8.lean"
    assert trust.native_count(t8) == len(re.findall(r"^theorem cchecked_\d+", trust.code(t8),
                                                    re.M)) > 1
    sharded = CERTS / "BetaMultStartupPdStates.lean"
    assert trust.part_files(sharded) and trust.native_count(sharded) > len(
        trust.part_files(sharded))


def test_footer_says_what_the_theorem_is_about():
    """Fitted inputs are not called hand-entered; the model named is the ranges file's."""
    for p in sorted(CERTS.glob("*.lean")):
        m = re.search(r"^ranges: (\S+) sha256", p.read_text(), re.M)
        if not m:
            continue
        text = " ".join(trust.footer_lines(p, ROOT / m.group(1)))
        model = trust.device_model(p)
        assert f"device model {model}." in text
        if model in trust.FITTED:
            assert "Hypothesis:" in text and "fitted to a simulator model" in text
            assert "hand-entered" not in text
        else:
            assert "hand-entered values" in text and "Hypothesis:" not in text
    fit = CERTS / "Ota5UnityFitGainTt27.lean"
    assert trust.device_model(fit) == "fit" and trust.hypothesis(fit) == "fit"


def test_analog_list_labels_every_module():
    """`./analog list`: every committed module with its result theorems (none blank: the stab,
    bw and confine modules used to show no label), model and compiled-check count."""
    r = subprocess.run(["bash", str(ROOT / "analog"), "list"], capture_output=True, text=True,
                       timeout=120)
    assert r.returncode == 0, r.stderr
    rows = {ln.split()[0]: ln for ln in r.stdout.splitlines()}
    assert set(rows) == {p.stem for p in CERTS.glob("*.lean")}
    for m, ln in rows.items():
        thms = trust.theorems(CERTS / f"{m}.lean")
        assert thms and ln.split()[1:1 + len(thms)] == thms, ln
        assert f"model {trust.device_model(CERTS / (m + '.lean'))}" in ln
    labels = {m: trust.theorems(CERTS / f"{m}.lean") for m in rows}
    for kind in ("stab", "bw", "confine"):
        assert any(kind in t for t in labels.values()), kind
    assert "(no result theorem)" not in r.stdout
    # evaluation method and the audit that supports the module
    for m, ln in rows.items():
        f = CERTS / f"{m}.lean"
        n = trust.native_count(f)
        assert (f"compiled checks: {n} ({trust.evaluation()})" if n
                else "compiled checks: 0 (none in this file)") in ln, ln
        assert f"audit: {trust.audit_command(f)}" in ln
    sharded = [m for m in rows if (CERTS / m).is_dir()]
    assert "BetaMultStartupPdStates" in sharded
    for m in rows:
        cmd = trust.audit_command(CERTS / f"{m}.lean")
        if m in sharded:
            assert "check_cert_axioms.py" in cmd and "AnalogLeanCertsSharded" in cmd
            assert "does not take a sharded module" in cmd
        else:
            assert cmd == f"./analog check {m}"
    t8 = CERTS / "BetaMultStartupPdConfineT8.lean"
    k = len(re.findall(r"^theorem cchecked_\d+", trust.code(t8), re.M))
    assert f"compiled checks: {k} (" in rows[t8.stem] and k > 1


def test_the_audit_named_for_a_module_takes_that_module(tmp_path):
    """`./analog check <Name>` is named only for modules whose kind the one-file audit accepts
    (its text stage; no Lean here), and the sharded module, which it refuses, is not."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("audit_one", ROOT / "scripts" / "audit_one.py")
    ao = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ao)
    for f in sorted(CERTS.glob("*.lean")):
        d = tmp_path / f.stem
        d.mkdir()
        problems = ao.prepare(f, d)
        if trust.audit_command(f).startswith("./analog check"):
            assert problems == [], (f.stem, problems[:2])
        else:
            assert problems and "sharded" in problems[0]


def test_footer_names_the_audit_command():
    for f in sorted(CERTS.glob("*.lean")):
        assert f"Audit command: {trust.audit_command(f)}" in trust.footer_lines(f)
    user = pathlib.Path("/somewhere/user_proofs/Mine.lean")
    assert trust.audit_command(user) == f"./analog check {user}"


def test_readme_transcript_footer_is_the_generated_one():
    """The lines under PROVEN in the tutorial's stored run are what the wrapper prints for that
    module (the transcript's run wrote it with `-o <out>/QuickStart.lean`: the committed Ota5Unity
    under another namespace), the audit command naming the file the run wrote."""
    lines = trust.footer_lines(CERTS / "Ota5Unity.lean", ROOT / "specs/net/ota5_unity.toml",
                               native=True)
    lines = [("Audit command: ./analog check <out>/QuickStart.lean"
              if ln.startswith("Audit command: ") else ln) for ln in lines]
    assert any(ln.startswith("Audit command: ") for ln in lines)
    assert "\n".join(lines[1:]) + "\n```" in PAGES["docs/tutorial.md"]


def test_readme_keeps_proven_dc_solutions_apart_from_simulated_behaviour():
    """A Lean states theorem counts DC solutions of the stated model. No documentation page
    turns that into a statement about stability ("stable states") or silicon, and where
    docs/theorems.md reports a simulation of the beta multiplier it says that it is one."""
    for rel, page in PAGES.items():
        assert not re.search(r"(three|two|one|3|2|1) stable (DC )?states?", " ".join(page.split()),
                             re.I), rel
    text = " ".join(THEOREMS.split())
    para = text[text.index("*Proven in Lean and seen in simulation, kept apart"):]
    para = para[:para.index("not a count for silicon") + 30]
    assert "count DC solutions of that model" in para
    assert "Simulation only, not proven" in para
    assert "do not say which solutions are stable" in para


def test_sharded_pvt_gain_module_lists_gain_and_counts_every_part(tmp_path):
    """A sharded PVT-box gain module (prove --shard K): the result theorem is `gain` only (not
    the splits, `conds` or `joined`), and its compiled checks are every native_decide of the
    final file and its parts (pchecked_i, split_j, conds)."""
    d = tmp_path / "PvtSh"
    d.mkdir()
    (d / "Base.lean").write_text("namespace PvtSh\nend PvtSh\n")
    for i in range(2):
        (d / f"Part{i}.lean").write_text(
            f"namespace PvtSh\ntheorem pchecked_{i} : x = true := by native_decide\nend PvtSh\n")
    f = tmp_path / "PvtSh.lean"
    f.write_text("namespace PvtSh\ntheorem split_0 : x = true := by native_decide\n"
                 "theorem conds : x = true := by native_decide\n"
                 "theorem joined : y = true := by exact z\ntheorem gain : P := q\nend PvtSh\n")
    assert trust.theorems(f) == ["gain"]
    assert trust.native_count(f) == 4


def test_a_changed_module_file_or_part_makes_the_stamp_one_of_an_earlier_file(repo):
    """A header-only change of the module (a repin) leaves its imports alone; the stamp is then
    of other bytes, and the cell must not say yes."""
    root, sha = repo
    m = root / "AnalogLeanCerts" / "M.lean"
    m.write_text(m.read_text() + "-- header changed\n")
    _git(root, "commit", "-q", "-am", "repin")
    assert trust.stamp_status("M", root) == ("earlier file", ["AnalogLeanCerts/M.lean"])
    cell = trust.kernel_cell("M", root)
    assert cell == f"no: stamp is of an earlier file (signed off at {sha[:7]})"
    assert trust.CELL.fullmatch(cell) and cell.startswith("no: ")
    row = ("| File | Circuit, model | R | S | W | Kernel-only | N | A |\n|---|---|---|---|---|---|---|---|\n"
           "| `M` | c | full | s | inside | {} | yes | yes |\n")
    (root / trust.GLANCE_FILE).write_text(row.format("yes (stamped 2026-01-02)"))
    assert trust.readme_cells(root, write=True) and trust.readme_cells(root) == []
    assert (root / trust.GLANCE_FILE).read_text() == row.format(cell)
    assert "of an earlier file" in trust.kernel_words("M", root)


def test_a_changed_part_file_makes_the_stamp_one_of_an_earlier_file(repo):
    root, sha = repo
    d = root / "AnalogLeanCerts" / "M"
    d.mkdir()
    (d / "Part0.lean").write_text("-- part\n")
    _git(root, "add", "-A")
    _git(root, "commit", "-q", "-m", "part")
    assert trust.stamp_status("M", root) == ("earlier file", ["AnalogLeanCerts/M/Part0.lean"])


def test_every_module_header_names_its_device_model():
    """Every top-level generated module says in its header which device model the theorem is
    about, and it is the model of the ranges file the header pins."""
    bad = {f.name: why for f in sorted(CERTS.glob("*.lean"))
           if (why := trust.header_model_problem(f))}
    assert bad == {}


def test_header_model_is_read_from_the_header_only(tmp_path):
    (tmp_path / "specs").mkdir()
    (tmp_path / "specs" / "r.toml").write_text('device_model = "level1lin"\n')
    (tmp_path / "specs" / "d.toml").write_text("[temperature]\n")
    f = tmp_path / "X.lean"
    head = "/-\nGenerated by x\nranges: specs/{} sha256 " + "0" * 64 + "\n{}-/\n{}"
    line = "device model: level1lin (`Net.Dev.Level1Lin.model`);\n  more\n"
    for rg, lines, body, want in [
            ("r.toml", line, "", ""),
            ("r.toml", "", "-- " + line, "does not name the device model"),
            ("r.toml", line + line, "", "does not name the device model"),
            ("d.toml", line, "", "names device model level1lin, the pinned ranges file selects "
                                 "level1t"),
            ("d.toml", "device model: level1t (words;\n  more). End.\n", "", ""),
            ("d.toml", "device family: fitted (spec §18); fit file x;\n", "",
             "names device model fit,"),
            ("d.toml", "device family: fitted (spec §18); x\n" + line, "",
             "does not name the device model")]:
        f.write_text(head.format(rg, lines, body))
        why = trust.header_model_problem(f, tmp_path)
        assert (why == "") if want == "" else (want in why), (rg, lines, why)
