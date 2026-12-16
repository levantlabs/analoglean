"""Certificates of the two frozen circuits, built once per test session by the search with the
normative settings (quadratic residual, tight products, aux symbols): ota5_unity over its full range and
fc_unity over 25–29 °C (the fc full range takes ~30 CPU-s and is measured by the CLI)."""
import dataclasses
import pathlib

import pytest

from net import cert, check, netlist, ranges, search

SPECS = pathlib.Path(__file__).resolve().parents[3] / "specs" / "net"


def load_circuit(name, t_slice=None):
    rg = ranges.load(SPECS / f"{name}.toml")
    if t_slice:
        lo, hi = (ranges.Fraction(v) + ranges.KELVIN for v in t_slice)
        rg = dataclasses.replace(rg, t_lo=(lo.numerator, lo.denominator),
                                 t_hi=(hi.numerator, hi.denominator))
    net = netlist.load(SPECS / f"{name}.sp", models=rg.models)
    return net, rg


def _build(tmp, name, t_slice=None):
    net, rg = load_circuit(name, t_slice)
    path = tmp / f"{name}.json"
    tree, st, info = search.build(net, rg, jobs=1, log=lambda s: None,
                                  ckpt_dir=str(path) + ".parts")
    assert st.open_boxes == 0 and st.int_rejected == 0
    search.write_cert(path, net, rg, tree, check.Settings())
    return dict(net=net, rg=rg, path=path, leaves=st.leaves)


@pytest.fixture(scope="session")
def ota5_full(tmp_path_factory):
    return _build(tmp_path_factory.mktemp("ota5"), "ota5_unity")


@pytest.fixture(scope="session")
def fc_slice(tmp_path_factory):
    return _build(tmp_path_factory.mktemp("fc"), "fc_unity", (25, 29))


def leaves_of(c):
    """[(box, Leaf)] of a certificate, part files included (read with cert.py)."""
    tree, st, base = cert.read(c["path"], c["net"], c["rg"])
    out = []
    for path, box, leaf in cert.iter_leaves(c["rg"], tree, check.root_box(c["net"], c["rg"]), "",
                                            base):
        assert box is not None, leaf
        out.append(check.Leaf(box=box, c0=leaf.c0, S=leaf.S, C=leaf.C, w=leaf.w,
                              regions=leaf.regions))
    return out
