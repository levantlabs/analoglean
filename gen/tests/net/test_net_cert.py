"""Certificate reading and the cover check against tampered certificates (spec §8).

The header's q and eta are constants of the check; every number is a decimal string or a
JSON integer checked with type(x) is int; JSON floats, NaN and Infinity are rejected."""
import json
import os
import subprocess
import sys

import pytest

from net import cert, check, cli
from net_certs import fc_slice, load_circuit, ota5_full  # noqa: F401 (fixtures)

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))


def raw(c):
    with open(c["path"]) as f:
        return f.read()


def put(c, tmp_path, text, name="t.json"):
    """Write a modified copy next to the original (so part paths still resolve)."""
    p = os.path.join(os.path.dirname(c["path"]), name)
    with open(p, "w") as f:
        f.write(text)
    return p


def check_file(c, path, **kw):
    tree, st, base = cert.read(path, c["net"], c["rg"], **kw)
    return cert.check_cover(c["net"], c["rg"], tree, st, base=base)


@pytest.mark.deprecated_pyref
def test_valid_certificate_passes(ota5_full):
    res = check_file(ota5_full, ota5_full["path"])
    assert res.ok and res.leaves == ota5_full["leaves"]


@pytest.mark.deprecated_pyref
def test_parallel_equals_sequential_ota5(ota5_full):
    c = ota5_full
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])
    seq = cert.check_cover(c["net"], c["rg"], tree, st, base=base)
    par, _ = cert.check_cover_parallel(c["net"], c["rg"], tree, st, jobs=3, base=base)
    for f in ("ok", "leaves", "ops", "windows", "isolation", "headroom", "overdrive"):
        assert getattr(seq, f) == getattr(par, f), f
    assert sorted(seq.failures) == sorted(par.failures)


@pytest.mark.deprecated_pyref
def test_parallel_equals_sequential_fc_slice(fc_slice):
    c = fc_slice
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])
    seq = cert.check_cover(c["net"], c["rg"], tree, st, base=base)
    par, _ = cert.check_cover_parallel(c["net"], c["rg"], tree, st, jobs=2, base=base)
    for f in ("ok", "leaves", "ops", "windows", "isolation", "headroom", "overdrive"):
        assert getattr(seq, f) == getattr(par, f), f


def _scaled_w_doc(c, k):
    """A certificate that must not pass: every w divided by k (parts inlined)."""
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])

    def inline(t):
        if "part" in t:
            return inline(cert.tree_from_json(cert.load_file(os.path.join(base, t["part"]))))
        if "leaf" in t:
            lf = t["leaf"]
            lf.w = [max(1, v // k) for v in lf.w]
            return t
        if "split" in t:
            return {"split": t["split"], "lo": inline(t["lo"]), "hi": inline(t["hi"])}
        return t

    doc = json.loads(raw(c))
    doc["tree"] = cert.tree_to_json(inline(tree))
    return doc


@pytest.mark.deprecated_pyref
def test_reviewer_counterexample_eta_infinity_is_rejected(ota5_full, tmp_path):
    c = ota5_full
    doc = _scaled_w_doc(c, 1000)
    text = json.dumps(doc).replace('"eta": [1, 10]', '"eta": [1, Infinity]')
    assert "Infinity" in text
    p = put(c, tmp_path, text, "mut_inf.json")
    with pytest.raises(cert.CertError, match="Infinity"):
        cert.read(p, c["net"], c["rg"])
    # through the command line: rejected, non-zero exit
    rc = cli.main(["check", str(c["net"].path), str(c["rg"].path), "-c", p])
    assert rc == 2
    # with the correct eta the same tree (w / 1000) fails the self-map check
    p2 = put(c, tmp_path, json.dumps(doc), "mut_w.json")
    res = check_file(c, p2)
    assert not res.ok and any("self-map" in r or "contraction" in r for _, r in res.failures)


@pytest.mark.parametrize("old,new,msg", [
    ('"eta": [1, 10]', '"eta": [1.0, 10]', "not an integer"),
    ('"eta": [1, 10]', '"eta": [0.1, 1.0]', "not an integer"),
    ('"eta": [1, 10]', '"eta": [1, NaN]', "NaN"),
    ('"eta": [1, 10]', '"eta": ["1", "10"]', "constant of the check"),
    ('"eta": [1, 10]', '"eta": [1, 20]', "constant of the check"),
    ('"eta": [1, 10]', '"eta": [true, 10]', "constant of the check"),
    ('"q": [9, 10]', '"q": [99, 100]', "constant of the check"),
    ('"q": [9, 10]', '"q": [9, 10, 1]', "constant of the check"),
    ('"aux": true', '"aux": "false"', "aux must be true or false"),
    ('"quad": true', '"quad": 1', "quad must be true or false"),
    ('"rule": "tight"', '"rule": "loose"', "rule must be one of"),
    ('"D": "1000000000000"', '"D": "1000000"', "D must be"),
    ('"D": "1000000000000"', '"D": 1000000000000', "decimal integer string"),
])
def test_header_tampering_is_rejected(ota5_full, tmp_path, old, new, msg):
    text = raw(ota5_full)
    assert old in text
    p = put(ota5_full, tmp_path, text.replace(old, new, 1))
    with pytest.raises(cert.CertError, match=msg):
        cert.read(p, ota5_full["net"], ota5_full["rg"])


def test_non_normative_variant_needs_the_flag(ota5_full, tmp_path):
    text = raw(ota5_full).replace('"quad": true', '"quad": false', 1)
    p = put(ota5_full, tmp_path, text)
    with pytest.raises(cert.CertError, match="not the normative"):
        cert.read(p, ota5_full["net"], ota5_full["rg"])
    tree, st, base = cert.read(p, ota5_full["net"], ota5_full["rg"], allow_non_normative=True)
    assert st == check.Settings(quad=False)


def test_hash_mismatch(ota5_full, tmp_path):
    doc = json.loads(raw(ota5_full))
    doc["netlist_sha256"] = "0" * 64
    p = put(ota5_full, tmp_path, json.dumps(doc))
    with pytest.raises(cert.CertError, match="netlist_sha256 differs"):
        cert.read(p, ota5_full["net"], ota5_full["rg"])


def test_root_box_mismatch(ota5_full):
    net, rg = load_circuit("ota5_unity", (25, 29))
    with pytest.raises(cert.CertError, match="root box differs"):
        cert.read(ota5_full["path"], net, rg)
    # through the command line with --t-slice: rejected
    rc = cli.main(["check", str(net.path), str(ota5_full["rg"].path), "--t-slice", "25", "29",
                   "-c", str(ota5_full["path"])])
    assert rc == 2


@pytest.mark.parametrize("change", ["unknown_key", "duplicate_key", "abs_part", "dotdot_part"])
def test_structure_tampering(ota5_full, tmp_path, change):
    text = raw(ota5_full)
    doc = json.loads(text)
    if change == "unknown_key":
        doc["trust_me"] = True
        text = json.dumps(doc)
    elif change == "duplicate_key":
        text = text.replace('"rule": "tight"', '"rule": "tight", "rule": "plain"', 1)
    else:
        def first_part(t):
            if "part" in t:
                return t
            for k in ("lo", "hi"):
                if k in t:
                    r = first_part(t[k])
                    if r:
                        return r
        node = first_part(doc["tree"])
        assert node is not None, "the ota5 certificate stores its subtrees in part files"
        node["part"] = ("/etc/" if change == "abs_part" else "../") + node["part"]
        text = json.dumps(doc)
    p = put(ota5_full, tmp_path, text)
    with pytest.raises(cert.CertError):
        cert.read(p, ota5_full["net"], ota5_full["rg"])


def _a_part_file(c):
    base = os.path.dirname(c["path"])
    for dirpath, _, files in os.walk(base):
        for f in sorted(files):
            fp = os.path.join(dirpath, f)
            if fp.endswith(".json") and ".parts" in fp:
                if '"leaf"' in open(fp).read():
                    return fp
    raise AssertionError("no part file with a leaf")


@pytest.mark.deprecated_pyref
@pytest.mark.parametrize("bad", ['"12a"', '1.5', 'Infinity', '"0012"', '" 12"'])
def test_corrupted_number_in_part_file_fails_the_cover(ota5_full, bad):
    c = ota5_full
    fp = _a_part_file(c)
    good = open(fp).read()
    i = good.index('"c0": ["') + len('"c0": [')
    j = good.index('"', i + 1) + 1
    try:
        with open(fp, "w") as f:
            f.write(good[:i] + bad + good[j:])
        res = check_file(c, c["path"])
        assert not res.ok
        assert any("part" in r for _, r in res.failures), res.failures[:2]
        par, _ = cert.check_cover_parallel(c["net"], c["rg"], *_tree_st(c), jobs=2,
                                           base=os.path.dirname(c["path"]))
        assert not par.ok
    finally:
        with open(fp, "w") as f:
            f.write(good)
    assert check_file(c, c["path"]).ok


def _tree_st(c):
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])
    return tree, st


@pytest.mark.deprecated_pyref
def test_open_subtree_fails_the_cover(ota5_full, tmp_path):
    doc = json.loads(raw(ota5_full))
    t = doc["tree"]
    while "split" in t:
        t = t["lo"]
    t.clear()
    t["open"] = [["0", "1"]]
    p = put(ota5_full, tmp_path, json.dumps(doc))
    res = check_file(ota5_full, p)
    assert not res.ok and any("not covered" in r for _, r in res.failures)


def test_cli_check_imports_no_search_or_numpy(ota5_full):
    code = ("import sys; sys.path.insert(0, %r); import gen.net.cli as c; "
            "rc = c.main(['check', %r, %r, '-c', %r]); "
            "bad = [m for m in sys.modules if m in ('numpy', 'gen.net.search', 'gen.net.numeric')]; "
            "print('RC', rc, 'BAD', bad)") % (ROOT, str(ota5_full["net"].path),
                                               str(ota5_full["rg"].path), str(ota5_full["path"]))
    out = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, cwd=ROOT,
                         timeout=300)
    assert "RC 0 BAD []" in out.stdout, out.stdout[-500:] + out.stderr[-500:]


def test_cli_reports_ranges_error(tmp_path, capsys):
    bad = tmp_path / "r.toml"
    bad.write_text("[temperature]\nlo_c = 'x'\n")
    with pytest.raises(SystemExit) as e:
        cli.main(["check", os.path.join(ROOT, "specs/net/ota5_unity.sp"), str(bad), "-c", "x"])
    assert "ranges error" in str(e.value.code)


# ------------------------------------------------------------------ limits (spec §8)

def _mirror_part_cert(c, tmp_path, part_text, name="loop.json"):
    """A copy of the certificate whose tree's low half is the part `name` (in the
    certificate's directory) with the given content."""
    d = os.path.dirname(c["path"])
    with open(os.path.join(d, name), "w") as f:
        f.write(part_text)
    doc = json.loads(raw(c))
    doc["tree"] = {"part": name}
    return put(c, tmp_path, json.dumps(doc), "with_" + name)


def _cover_fails_with(c, path, text):
    tree, st, base = cert.read(path, c["net"], c["rg"])
    seq = cert.check_cover(c["net"], c["rg"], tree, st, base=base)
    par, _ = cert.check_cover_parallel(c["net"], c["rg"], tree, st, jobs=2, base=base)
    for res in (seq, par):
        assert not res.ok
        assert any(text in r for _, r in res.failures), res.failures[:3]


@pytest.mark.deprecated_pyref
def test_self_referencing_part_is_a_cover_failure(ota5_full, tmp_path):
    p = _mirror_part_cert(ota5_full, tmp_path, json.dumps({"part": "loop.json"}))
    _cover_fails_with(ota5_full, p, "part cycle")


@pytest.mark.deprecated_pyref
def test_two_part_cycle_is_a_cover_failure(ota5_full, tmp_path):
    d = os.path.dirname(ota5_full["path"])
    with open(os.path.join(d, "b.json"), "w") as f:
        json.dump({"part": "a.json"}, f)
    p = _mirror_part_cert(ota5_full, tmp_path, json.dumps({"part": "b.json"}), "a.json")
    _cover_fails_with(ota5_full, p, "part cycle")


@pytest.mark.deprecated_pyref
def test_part_nesting_limit(ota5_full, tmp_path):
    d = os.path.dirname(ota5_full["path"])
    k = cert.MAX_PART_DEPTH + 1
    for i in range(1, k):
        with open(os.path.join(d, f"chain{i}.json"), "w") as f:
            json.dump({"part": f"chain{i + 1}.json"}, f)
    with open(os.path.join(d, f"chain{k}.json"), "w") as f:
        json.dump({"open": []}, f)
    p = _mirror_part_cert(ota5_full, tmp_path, json.dumps({"part": "chain1.json"}), "chain0.json")
    _cover_fails_with(ota5_full, p, f"parts nested deeper than {cert.MAX_PART_DEPTH}")


@pytest.mark.deprecated_pyref
def test_deeply_nested_json_is_rejected(ota5_full, tmp_path):
    deep = "[" * 100000 + "]" * 100000
    # in the certificate itself: rejected as a whole
    text = raw(ota5_full).replace('"format": ', '"x": ' + deep + ', "format": ', 1)
    assert deep in text
    p = put(ota5_full, tmp_path, text)
    with pytest.raises(cert.CertError, match="nesting deeper"):
        cert.read(p, ota5_full["net"], ota5_full["rg"])
    assert cli.main(["check", str(ota5_full["net"].path), str(ota5_full["rg"].path),
                     "-c", p]) == 2
    # in a part file: a failure of the cover at that node
    p = _mirror_part_cert(ota5_full, tmp_path, deep, "deep.json")
    _cover_fails_with(ota5_full, p, "nesting deeper")


@pytest.mark.deprecated_pyref
def test_tree_depth_limit(ota5_full, tmp_path):
    """A chain of MAX_TREE_DEPTH + 1 valid splits (each halving the widest parameter) fails at
    the limit."""
    c = ota5_full
    box = [list(b) for b in check.root_box(c["net"], c["rg"])]
    names = c["rg"].param_names
    chain = []
    for _ in range(cert.MAX_TREE_DEPTH + 1):
        j = max(range(len(box)), key=lambda q: box[q][1] - box[q][0])
        at = (box[j][0] + box[j][1]) // 2
        assert box[j][0] < at < box[j][1]
        chain.append((names[j], at))
        box[j][1] = at
    node = {"open": []}
    for name, at in reversed(chain):
        node = {"split": {"param": name, "at": str(at)}, "lo": node, "hi": {"open": []}}
    doc = json.loads(raw(c))
    doc["tree"] = node
    p = put(c, tmp_path, json.dumps(doc))
    _cover_fails_with(c, p, f"more than {cert.MAX_TREE_DEPTH} splits")


@pytest.mark.deprecated_pyref
@pytest.mark.parametrize("where", ["string", "json_int", "part"])
def test_too_many_digits_is_rejected(ota5_full, tmp_path, where):
    big = "9" * 5000             # beyond CPython's default int digit limit (4300)
    if where == "string":
        p = put(ota5_full, tmp_path, raw(ota5_full).replace('"D": "1000000000000"',
                                                            f'"D": "{big}"', 1))
        with pytest.raises(cert.CertError, match="digits"):
            cert.read(p, ota5_full["net"], ota5_full["rg"])
    elif where == "json_int":
        p = put(ota5_full, tmp_path, raw(ota5_full).replace('"q": [9, 10]',
                                                            f'"q": [9, {big}]', 1))
        with pytest.raises(cert.CertError, match="digits"):
            cert.read(p, ota5_full["net"], ota5_full["rg"])
    else:
        p = _mirror_part_cert(ota5_full, tmp_path,
                              json.dumps({"split": {"param": "vdd", "at": big},
                                          "lo": {"open": []}, "hi": {"open": []}}), "big.json")
        _cover_fails_with(ota5_full, p, "digits")
    # exactly MAX_DIGITS is fine for the parser (the value is then checked as usual)
    assert cert.dec("1" * cert.MAX_DIGITS, "x") == int("1" * cert.MAX_DIGITS)
    with pytest.raises(cert.CertError):
        cert.dec("1" * (cert.MAX_DIGITS + 1), "x")


@pytest.mark.parametrize("bad", ["nan", "inf", "Infinity", "1e3", "25,5", ""])
def test_t_slice_takes_plain_decimals(ota5_full, bad, capsys):
    with pytest.raises(SystemExit) as e:
        cli.main(["check", str(ota5_full["net"].path), str(ota5_full["rg"].path),
                  "--t-slice", bad, "29", "-c", str(ota5_full["path"])])
    assert e.value.code == 2
    assert "plain decimals" in capsys.readouterr().err


def test_t_slice_is_exact(ota5_full):
    net, rg = load_circuit("ota5_unity", (25, 29))
    args = cli.argparse.Namespace(ranges=str(ota5_full["rg"].path),
                                  netlist=str(ota5_full["net"].path),
                                  t_slice=[cli.celsius("25.1"), cli.celsius("28.9")])
    _, rg2 = cli.load(args)
    assert ranges_frac(rg2.t_lo) == cli.ranges.Fraction("298.25")
    assert ranges_frac(rg2.t_hi) == cli.ranges.Fraction("302.05")


def ranges_frac(t):
    return cli.ranges.Fraction(t[0], t[1])


# ---- the same structural damage through the shipped path: `cli check`'s cover on the real
# Lean checker executable (leanexe.cover_for_claim); the deprecated tests above assert the Python
# checker's verdict on it

def _structural_damage(c, tmp_path, what):
    if what == "open subtree":
        doc = json.loads(raw(c))
        t = doc["tree"]
        while "split" in t:
            t = t["lo"]
        t.clear()
        t["open"] = [["0", "1"]]
        return put(c, tmp_path, json.dumps(doc), "exe_open.json"), "not covered"
    if what == "self part":
        return _mirror_part_cert(c, tmp_path, json.dumps({"part": "eloop.json"}),
                                 "eloop.json"), "part cycle"
    if what == "two-part cycle":
        d = os.path.dirname(c["path"])
        with open(os.path.join(d, "eb.json"), "w") as f:
            json.dump({"part": "ea.json"}, f)
        return _mirror_part_cert(c, tmp_path, json.dumps({"part": "eb.json"}), "ea.json"), \
            "part cycle"
    if what == "part nesting":
        d = os.path.dirname(c["path"])
        k = cert.MAX_PART_DEPTH + 1
        for i in range(1, k):
            with open(os.path.join(d, f"echain{i}.json"), "w") as f:
                json.dump({"part": f"echain{i + 1}.json"}, f)
        with open(os.path.join(d, f"echain{k}.json"), "w") as f:
            json.dump({"open": []}, f)
        return _mirror_part_cert(c, tmp_path, json.dumps({"part": "echain1.json"}),
                                 "echain0.json"), f"parts nested deeper than {cert.MAX_PART_DEPTH}"
    if what == "deep json part":
        return _mirror_part_cert(c, tmp_path, "[" * 100000 + "]" * 100000, "edeep.json"), \
            "nesting deeper"
    assert what == "tree depth"
    box = [list(b) for b in check.root_box(c["net"], c["rg"])]
    names = c["rg"].param_names
    chain = []
    for _ in range(cert.MAX_TREE_DEPTH + 1):
        j = max(range(len(box)), key=lambda q: box[q][1] - box[q][0])
        at = (box[j][0] + box[j][1]) // 2
        chain.append((names[j], at))
        box[j][1] = at
    node = {"open": []}
    for name, at in reversed(chain):
        node = {"split": {"param": name, "at": str(at)}, "lo": node, "hi": {"open": []}}
    doc = json.loads(raw(c))
    doc["tree"] = node
    return put(c, tmp_path, json.dumps(doc), "exe_depth.json"), \
        f"more than {cert.MAX_TREE_DEPTH} splits"


@pytest.mark.needs_exe
@pytest.mark.parametrize("what", ["open subtree", "self part", "two-part cycle", "part nesting",
                                  "deep json part", "tree depth"])
def test_structural_damage_fails_the_shipped_cover(ota5_full, tmp_path, monkeypatch, what):
    monkeypatch.setenv("NETCHECK_EXE", os.environ.get("NETCHECK_EXE_REAL", ""))
    from net import leanexe
    p, text = _structural_damage(ota5_full, tmp_path, what)
    tree, st, base = cert.read(p, ota5_full["net"], ota5_full["rg"])
    res = leanexe.cover_for_claim(ota5_full["net"], ota5_full["rg"], tree, base)
    assert not res.ok
    assert any(text in r for _, r in res.failures), res.failures[:3]
    assert cli.main(["check", str(ota5_full["net"].path), str(ota5_full["rg"].path),
                     "-c", p]) != 0
