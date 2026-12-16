"""Lean conformance vectors: regeneration is deterministic and equals the checked-in file; the
certificate text format round-trips through the reference decoder."""
import json
import pathlib
import types

import pytest

from net import affine, cert, vectors
from net.check import Leaf

ROOT = pathlib.Path(__file__).resolve().parents[3]
ARITH = ROOT / "NetCheckTests" / "Arith.lean"


def test_arith_vectors_are_reproduced_byte_for_byte(tmp_path):
    out = tmp_path / "Arith.lean"
    vectors.main(["arith", "-o", str(out)])
    assert out.read_bytes() == ARITH.read_bytes()
    assert vectors.arith_file() == vectors.arith_file()


def test_arith_vectors_have_enough_cases():
    text = ARITH.read_text(encoding="utf-8")
    assert text.count("\nexample : ") >= 200
    for op in ["rnd", "ceilDiv", "floorDiv", "fromRatioDn", "fromRatioUp", "mulDn", "mulUp",
               "divDn", "divUp", "isqrt", "isqrtUp", "Form.const", "Form.add", "Form.sub", "Form.neg",
               "Form.addConst", "Form.lo", "Form.hi", "Form.scale", "Form.mul", "Form.sqr",
               "Form.lift", "QForm.add", "QForm.sub", "QForm.neg", "QForm.addConst",
               "QForm.scale", "QForm.mul", "QForm.lift", "QForm.bounds", "QForm.ofForm",
               "parseCert"]:
        assert f"NetCheck.{op} " in text, op
    assert ".plain" in text and ".tight" in text


def _leaf(n, m, regions):
    return Leaf(box=None, c0=list(range(-n, 0)), S=[[i * 10 + j for j in range(m + 1)]
                                                    for i in range(n)],
                C=[[i - j for j in range(n)] for i in range(n)], w=[5] * n, regions=regions)


def test_text_format_encodes_a_valid_leaf():
    assert vectors.encode({"leaf": _leaf(1, 2, {"M1": "triode"})}, ["a", "T"], 1, ["M1"]) == \
        "NC1 1 2 1 L -1 0 1 2 0 5 1"


def test_text_format_round_trip():
    params = ["a", "b", "T"]
    mos = ["M1", "M2"]
    tree = {"split": {"param": "b", "at": -7},
            "lo": {"leaf": _leaf(2, 3, {"M2": "sat", "M1": "cutoff"})},
            "hi": {"split": {"param": "T", "at": 10**15},
                   "lo": {"leaf": _leaf(2, 3, {"M1": "triode", "M2": "triode"})},
                   "hi": {"leaf": _leaf(2, 3, {"M1": "sat", "M2": "cutoff"})}}}
    s = vectors.encode(tree, params, 2, mos)
    assert s.startswith("NC1 2 3 2 S 1 -7 L ")
    t = vectors.parse_lean_text(s)
    assert t[0] == "split" and t[1] == 1 and t[2] == -7
    lo = t[3]
    assert lo == ("leaf", [-2, -1], [[0, 1, 2, 3], [10, 11, 12, 13]], [[0, -1], [1, 0]],
                  [5, 5], [0, 2])
    assert t[4][4][5] == [2, 0]
    assert vectors.parse_lean_text(s + " ") == t
    assert vectors.parse_lean_text(s + " 1") is None
    assert vectors.parse_lean_text(s[:-2]) is None


@pytest.mark.parametrize("bad", [
    {"open": [(0, 1)]},
    {"split": {"param": "zz", "at": 0}, "lo": {"leaf": _leaf(1, 2, {"M1": "sat"})},
     "hi": {"leaf": _leaf(1, 2, {"M1": "sat"})}},
    {"leaf": _leaf(1, 2, {})},
    {"leaf": _leaf(1, 2, {"M1": "linear"})},
    {"leaf": _leaf(2, 2, {"M1": "sat"})},
    {"leaf": _leaf(1, 1, {"M1": "sat"})},
    {"part": "x.json"},
])
def test_text_format_rejects_unencodable_trees(bad):
    with pytest.raises(vectors.TextError):
        vectors.encode(bad, ["a", "T"], 1, ["M1"])


def test_vectors_use_python_values():
    # spot check: a case in the file is the Python value, not a constant written by hand
    A = affine.AF(-7, [3, 0, -2], 5)
    want = vectors.lform(affine.sqr(A, "tight"))
    assert f"NetCheck.Form.sqr {vectors.lform(A)} .tight = {want}" in ARITH.read_text(
        encoding="utf-8")


def test_text_format_limits():
    deep = {"leaf": _leaf(1, 2, {"M1": "sat"})}
    for _ in range(vectors.MAX_SPLITS):
        deep = {"split": {"param": "a", "at": 0}, "lo": deep,
                "hi": {"leaf": _leaf(1, 2, {"M1": "sat"})}}
    s = vectors.encode(deep, ["a", "T"], 1, ["M1"])
    assert vectors.parse_lean_text(s) is not None
    with pytest.raises(vectors.TextError):
        vectors.encode({"split": {"param": "a", "at": 0}, "lo": deep, "hi": deep},
                       ["a", "T"], 1, ["M1"])
    assert vectors.parse_lean_text("NC1 0 0 0 " + "S 0 1 " * 201 + "L " * 202) is None
    big = _leaf(1, 2, {"M1": "sat"})
    big.c0 = [10**40]
    with pytest.raises(vectors.TextError):
        vectors.encode({"leaf": big}, ["a", "T"], 1, ["M1"])
    big.c0 = [-(10**40 - 1)]
    assert vectors.parse_lean_text(vectors.encode({"leaf": big}, ["a", "T"], 1, ["M1"]))


def test_text_format_reads_parts(tmp_path):
    leaf_js = {"leaf": {"c0": ["-1"], "S": [["0", "1", "2"]], "C": [["0"]], "w": ["5"],
                        "regions": {"M1": "sat"}}}
    (tmp_path / "sub").mkdir()
    (tmp_path / "sub" / "p1.json").write_text(json.dumps(
        {"split": {"param": "T", "at": "3"}, "lo": leaf_js, "hi": {"part": "p2.json"}}))
    (tmp_path / "p2.json").write_text(json.dumps(leaf_js))
    tree = {"part": "sub/p1.json"}
    s = vectors.encode(tree, ["a", "T"], 1, ["M1"], base=str(tmp_path))
    assert s == "NC1 1 2 1 S 1 3 L -1 0 1 2 0 5 2 L -1 0 1 2 0 5 2"
    (tmp_path / "loop.json").write_text(json.dumps({"part": "loop.json"}))
    with pytest.raises(vectors.TextError, match="cycle"):
        vectors.encode({"part": "loop.json"}, ["a", "T"], 1, ["M1"], base=str(tmp_path))
    with pytest.raises(vectors.TextError):
        vectors.encode({"part": "missing.json"}, ["a", "T"], 1, ["M1"], base=str(tmp_path))


def _chain(k):
    """k splits of parameter a on one path: split j at j + 1, lo a leaf, hi the rest."""
    t = {"leaf": _leaf(1, 2, {"M1": "sat"})}
    for j in reversed(range(k)):
        t = {"split": {"param": "a", "at": j + 1}, "lo": {"leaf": _leaf(1, 2, {"M1": "sat"})},
             "hi": t}
    return t


@pytest.mark.parametrize("k", [vectors.MAX_SPLITS - 1, vectors.MAX_SPLITS, vectors.MAX_SPLITS + 1])
def test_split_limit_agrees_with_the_python_cover(k):
    # the reference: cert.iter_leaves fails the cover iff a path has more than MAX_TREE_DEPTH
    # splits; the writer and the decoder (and so NetCheck.parseCert, by the vectors) agree
    rg = types.SimpleNamespace(param_names=["a", "T"])
    items = list(cert.iter_leaves(rg, _chain(k), [(0, 10**6), (1, 2)]))
    python_ok = all(box is not None for _, box, _ in items)
    assert python_ok == (k <= vectors.MAX_SPLITS)
    if python_ok:
        assert vectors.parse_lean_text(vectors.encode(_chain(k), ["a", "T"], 1, ["M1"]))
    else:
        with pytest.raises(vectors.TextError):
            vectors.encode(_chain(k), ["a", "T"], 1, ["M1"])
    text = "NC1 0 0 0" + " S 0 1" * k + " L" * (k + 1)
    assert (vectors.parse_lean_text(text) is not None) == python_ok
