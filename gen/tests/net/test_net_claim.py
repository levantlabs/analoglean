"""Claimed node windows and isolation radii (spec §4.4, §6.8, §8.2) and the netlist structure
checks the Lean semantics relies on (spec §4.3 item 7)."""
import dataclasses
import json
import os

import pytest

from net import cert, check, cli
from net.fixed import D
from net_certs import fc_slice, leaves_of, ota5_full  # noqa: F401 (fixtures)


def make_claim(c):
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])
    res = cert.check_cover(c["net"], c["rg"], tree, st, base=base)
    assert res.ok
    doc = cert.claim_from_cover(c["net"], c["rg"], res)
    path = str(c["path"]) + ".claim.json"
    cert.write_claim(path, doc)
    return doc, path


def check_with(c, doc, name="t.claim.json"):
    p = os.path.join(os.path.dirname(c["path"]), name)
    cert.write_claim(p, doc)
    claim = cert.read_claim(p, c["net"], c["rg"])
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])
    return cert.check_cover(c["net"], c["rg"], tree, st, base=base, claim=claim)


def bump(s, steps, k):
    """Decimal string s plus steps·10^-k, as a decimal string with k places."""
    num, den = cert.decimal(s, "x")
    v = num * (10**k // den) + steps
    return cert._dec_str(v, k)


@pytest.mark.deprecated_pyref
@pytest.mark.parametrize("which", ["ota5_full", "fc_slice"])
def test_generated_claim_passes(which, request):
    c = request.getfixturevalue(which)
    doc, path = make_claim(c)
    res = check_with(c, doc)
    assert res.ok, res.failures[:2]
    # windows are on the 0.1 mV grid, radii on the 1 µV grid
    for nd in c["net"].nodes:
        assert all(len(v.split(".")[1]) == 4 for v in doc["windows"][nd])
        assert len(doc["isolation"][nd].split(".")[1]) == 6
    # through the command line
    rc = cli.main(["check", str(c["net"].path), str(c["rg"].path)]
                  + (["--t-slice", "25", "29"] if which == "fc_slice" else [])
                  + ["-c", str(c["path"]), "--claim", path])
    assert rc == 0


@pytest.mark.deprecated_pyref
@pytest.mark.parametrize("side", ["lo", "hi"])
def test_window_one_step_too_tight_fails_naming_the_node(ota5_full, side):
    c = ota5_full
    doc, _ = make_claim(c)
    nd = c["net"].nodes[1]
    lo, hi = doc["windows"][nd]
    doc["windows"][nd] = [bump(lo, 1, 4), hi] if side == "lo" else [lo, bump(hi, -1, 4)]
    res = check_with(c, doc)
    assert not res.ok
    assert any(r.startswith(f"{nd}: window") for _, r in res.failures), res.failures[:2]


@pytest.mark.deprecated_pyref
def test_radius_one_microvolt_too_large_fails(ota5_full):
    c = ota5_full
    doc, _ = make_claim(c)
    nd = "VBN"
    doc["isolation"][nd] = bump(doc["isolation"][nd], 1, 6)
    res = check_with(c, doc)
    assert not res.ok
    assert any(r.startswith(f"{nd}: isolation radius") for _, r in res.failures)


@pytest.mark.deprecated_pyref
def test_zero_radius_fails_the_spec_signs(ota5_full):
    """A radius of 0 is a well-formed claim (the reader takes it) but the cover check refuses
    it before any leaf (spec §7, spec signs: the isolation clause would be vacuous)."""
    doc, _ = make_claim(ota5_full)
    doc["isolation"] = {nd: "0" for nd in doc["isolation"]}
    res = check_with(ota5_full, doc)
    assert not res.ok and res.failures[0][1].startswith("spec-signs")


@pytest.mark.parametrize("change,msg", [
    (lambda d: d["isolation"].update(VBN="-0.000001"), "must be >= 0"),
    (lambda d: d["windows"].update(A=["1.3", "1.2"]), "lo > hi"),
    (lambda d: d["windows"].pop("A"), "exactly the unknown nodes"),
    (lambda d: d["isolation"].update(P=1), "exact decimal string"),
    (lambda d: d["isolation"].update(P="1e-6"), "exact decimal string"),
    (lambda d: d.update(netlist_sha256="0" * 64), "another netlist"),
    (lambda d: d.update(format="x"), "format"),
])
@pytest.mark.deprecated_pyref
def test_malformed_claim_is_rejected(ota5_full, change, msg):
    doc, _ = make_claim(ota5_full)
    change(doc)
    with pytest.raises(cert.CertError, match=msg):
        check_with(ota5_full, doc)


@pytest.mark.deprecated_pyref
def test_claim_structure_in_check_leaf(ota5_full):
    """check_leaf itself rejects a malformed claim (structure), not only the reader."""
    c = ota5_full
    lf = leaves_of(c)[0]
    good = check.Claim(windows={nd: ((-10, 1), (10, 1)) for nd in c["net"].nodes},
                       isolation={nd: (0, 1) for nd in c["net"].nodes})
    assert check.check_leaf(c["net"], c["rg"], lf, claim=good).ok
    bad = dataclasses.replace(good, isolation={**good.isolation, "P": (-1, 10**6)})
    res = check.check_leaf(c["net"], c["rg"], lf, claim=bad)
    assert not res.ok and res.failed == "structure" and ">= 0" in res.reason


def test_cli_without_claim_does_not_claim_windows(ota5_full, capsys):
    c = ota5_full
    rc = cli.main(["check", str(c["net"].path), str(c["rg"].path), "-c", str(c["path"])])
    out = capsys.readouterr().out
    assert rc == 0
    assert "NOT verified" in out and "PROVED" not in out


@pytest.mark.deprecated_pyref
def test_cli_claim_command_writes_the_same_claim(ota5_full, tmp_path):
    c = ota5_full
    doc, _ = make_claim(c)
    out = tmp_path / "c.claim.json"
    assert cli.main(["claim", str(c["net"].path), str(c["rg"].path), "-c", str(c["path"]),
                     "-o", str(out)]) == 0
    assert json.loads(out.read_text()) == doc


# ------------------------------------------------------------------ structure (spec §4.3 item 7)

@pytest.mark.deprecated_pyref
def test_duplicate_mos_name_is_rejected(ota5_full):
    c = ota5_full
    lf = leaves_of(c)[0]
    m = c["net"].mos[0]
    net2 = dataclasses.replace(c["net"], elements=c["net"].elements + [m])
    res = check.check_leaf(net2, c["rg"], lf)
    assert not res.ok and res.failed == "structure" and "distinct" in res.reason


@pytest.mark.deprecated_pyref
@pytest.mark.parametrize("field,value", [("l", (0, 1)), ("wl", (0, 1)), ("l", (-1, 2))])
def test_nonpositive_geometry_is_rejected(ota5_full, field, value):
    c = ota5_full
    lf = leaves_of(c)[0]
    els = [dataclasses.replace(e, **{field: value}) if e.name == "M1" else e
           for e in c["net"].elements]
    net2 = dataclasses.replace(c["net"], elements=els)
    res = check.check_leaf(net2, c["rg"], lf)
    assert not res.ok and res.failed == "structure" and "M1" in res.reason


@pytest.mark.deprecated_pyref
def test_nonpositive_leaf_temperature_is_rejected(ota5_full):
    c = ota5_full
    lf = leaves_of(c)[0]
    j = c["rg"].param_names.index("T")
    box = list(lf.box)
    box[j] = (0, box[j][1])
    res = check.check_leaf(c["net"], c["rg"], dataclasses.replace(lf, box=box))
    assert not res.ok and res.failed == "structure"


@pytest.mark.deprecated_pyref
def test_bulk_on_a_free_node_is_rejected(ota5_full):
    c = ota5_full
    lf = leaves_of(c)[0]
    els = [dataclasses.replace(e, terminals=e.terminals[:3] + ("P",)) if e.name == "M2" else e
           for e in c["net"].elements]
    net2 = dataclasses.replace(c["net"], elements=els)
    res = check.check_leaf(net2, c["rg"], lf)
    assert not res.ok and res.failed == "structure" and "M2" in res.reason and "bulk" in res.reason


def test_region_guards_hook_matches_check_leaf(ota5_full):
    """region_guards lists every guard in check order; on a passing leaf all lower bounds
    are > 0, and check_leaf's ops are unchanged by the refactor (same as the search's)."""
    c = ota5_full
    net, rg = c["net"], c["rg"]
    lf = leaves_of(c)[0]
    _, N, pr, th = check.leaf_symbols(net, rg, lf.box)
    ar = check.IntAr(N, "tight", 3 * len(net.mos))
    P, TH, X = check.make_inputs(ar, net, rg, lf.box, lf.c0, lf.S, lf.w, pr, th)
    _, _, dev = check.circuit_forms(ar, net, rg, X, P, TH, lf.regions, "J")
    g = list(check.region_guards(ar, net, dev, lf.regions))
    want = {"sat": 2, "triode": 3, "cutoff": 2}
    assert len(g) == sum(want[lf.regions[e.name]] for e in net.mos)
    assert [x[0] for x in g] == [e.name for e in net.mos for _ in range(want[lf.regions[e.name]])]
    assert all(ar.lo(f) > 0 for *_, f in g)


# ------------------------------------------------------------------ leaf_stages hook

@pytest.mark.deprecated_pyref
def test_leaf_stages_equal_check_leaf_on_passing_leaves(ota5_full):
    c = ota5_full
    for lf in leaves_of(c)[:5]:
        res = check.check_leaf(c["net"], c["rg"], lf)
        sg = check.leaf_stages(c["net"], c["rg"], lf)
        assert res.ok and sg["verdict"] == ""
        assert (sg["B2"], sg["rho2"], sg["windows"], sg["overdrive"], sg["headroom"],
                sg["isolation"]) == (res.B2, res.rho2, res.windows, res.overdrive,
                                     res.headroom, res.isolation)
        assert all(lo > 0 for *_, lo in sg["guards"])


@pytest.mark.deprecated_pyref
def test_leaf_stages_on_failing_leaves_list_every_guard(ota5_full):
    c = ota5_full
    lf = leaves_of(c)[0]
    bad = dataclasses.replace(lf, regions={**lf.regions, "M1": "cutoff", "M4": "triode"})
    sg = check.leaf_stages(c["net"], c["rg"], bad)
    res = check.check_leaf(c["net"], c["rg"], bad)
    assert sg["verdict"] == res.failed == "region"
    want = {"sat": 2, "triode": 3, "cutoff": 2}
    assert len(sg["guards"]) == sum(want[bad.regions[e.name]] for e in c["net"].mos)
    first_bad = next(g for g in sg["guards"] if g[3] <= 0)
    assert res.detail["device"] == first_bad[0] and res.detail["lo"] == first_bad[3]
    assert len(sg["B2"]) == len(c["net"].nodes) and len(sg["rho2"]) == len(c["net"].nodes)
    # structure failures return only the reason
    assert set(check.leaf_stages(c["net"], c["rg"], dataclasses.replace(lf, w=[0] * 4))) == \
        {"structure"}


@pytest.mark.deprecated_pyref
def test_leaf_stages_with_resistor_constant_sources_and_cutoff(tmp_path):
    """A netlist with a resistor, a constant-valued current source and a cutoff device."""
    from net import netlist, ranges, search
    from test_net_check import CUTOFF, RANGES
    (tmp_path / "c.sp").write_text(CUTOFF)
    (tmp_path / "c.toml").write_text(RANGES.replace("triode_by_design = []",
                                                    'triode_by_design = ["M3"]'))
    rg = ranges.load(tmp_path / "c.toml")
    net = netlist.load(tmp_path / "c.sp", models=rg.models)
    assert {e.kind for e in net.elements} >= {"R", "I", "V"}
    lf, info = search.make_leaf(net, rg, check.root_box(net, rg))
    assert lf is not None and lf.regions["M3"] == "cutoff"
    res = check.check_leaf(net, rg, lf)
    sg = check.leaf_stages(net, rg, lf)
    assert res.ok and sg["verdict"] == ""
    assert (sg["B2"], sg["rho2"], sg["windows"]) == (res.B2, res.rho2, res.windows)
    assert [g[2] for g in sg["guards"] if g[0] == "M3"] == ["-d > 0", "vds > 0"]


@pytest.mark.deprecated_pyref
def test_region_tag_for_a_non_mos_name_is_rejected(ota5_full):
    c = ota5_full
    lf = leaves_of(c)[0]
    bad = dataclasses.replace(lf, regions={**lf.regions, "M99": "sat"})
    res = check.check_leaf(c["net"], c["rg"], bad)
    assert not res.ok and res.failed == "structure" and "M99" in res.reason
    assert check.leaf_stages(c["net"], c["rg"], bad) == {"structure": res.reason}
