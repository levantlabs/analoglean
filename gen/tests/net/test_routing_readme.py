"""The sentence of docs/usage.md on which gate judges the search's sub-boxes is generated from the
route table (gen/net/routing.py: TABLE), so it cannot drift from the code; and the table's split
itself is pinned here independently of that sentence."""
from conftest import ROOT
from net import routing


def test_usage_page_routing_sentence_is_the_tables():
    text = " ".join((ROOT / "docs" / "usage.md").read_text().split())
    assert routing.gate_summary() in text, routing.gate_summary()


def test_only_the_demonstration_models_use_the_python_gate():
    py = {(m, k) for (m, k), r in routing.TABLE.items() if r.search == routing.PY}
    assert {m for m, _ in py} == {"level1lin", "level1bd"}
    for kind in ("dc", "gain", "forced", "ugf", "pm", "xover", "stab", "bw", "dcx", "dcxw",
                 "gainx"):
        assert routing.TABLE[("level1t", kind)].search == "lean", kind
    assert routing.TABLE[("fit", "gain")].search == "lean"
    assert routing.TABLE[("fitpvt", "dc")].search == "lean"
    assert routing.TABLE[("fitpvt", "gain")].search == "lean"
