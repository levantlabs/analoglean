"""The documentation's command transcripts are copies of stored real runs (docs/transcripts/),
byte for byte: a transcript edited in a page alone, or a stored run replaced without the page,
fails here. Each stored file starts with the `$ command` line. The first proof and the failing
run are in the tutorial; doctor's output is on the usage page. A stored transcript without a
page in `HOME` fails, so a new one gets a place."""
import pytest

from conftest import ROOT, all_docs

STORED = sorted((ROOT / "docs" / "transcripts").glob("*.txt"))
# stored file -> the one page that shows it
HOME = {"doctor.txt": "docs/usage.md", "quickstart.txt": "docs/tutorial.md",
        "failure_margin.txt": "docs/tutorial.md",
        # the from-nothing run of 2026-12-15 on a clean machine: setup, then the first proof
        "setup.txt": "docs/usage.md", "example.txt": "docs/usage.md"}


def test_the_three_transcripts_are_stored():
    assert {p.name for p in STORED} >= {"doctor.txt", "quickstart.txt", "failure_margin.txt",
                                        "setup.txt", "example.txt"}


def test_every_stored_transcript_has_a_page():
    assert {p.name for p in STORED} == set(HOME)


@pytest.mark.parametrize("path", STORED, ids=lambda p: p.name)
def test_documented_block_is_the_stored_run(path):
    text = path.read_text(encoding="utf-8")
    assert text.startswith("$ ./analog ") and text.endswith("\n")
    docs = all_docs()
    home = HOME[path.name]
    assert "```\n" + text + "```\n" in docs[home], f"{home}'s block differs from {path.name}"
    command = text.splitlines()[0] + "\n"
    shown = {rel: page.count(command) for rel, page in docs.items() if page.count(command)}
    assert shown == {home: 1}, "the command is shown once, on its page"
