"""bw_xcheck: float and ngspice cross-checks of the bandwidth statement (spec §20)."""
from fractions import Fraction as F

import numpy as np
import pytest

from gen.net import bw_xcheck as bx, prove, spicecheck

DECK, RG = "specs/net/ota5_unity_cl.sp", "specs/net/ota5_unity_bw_cox.toml"
needs_ngspice = pytest.mark.skipif(spicecheck.ngspice_path() is None, reason="no ngspice")
W = dict(src=1, out=2, f=F(10 ** 7), a=F(177, 250), b=F(561, 500))
SPEC = ("def bwSpec : NetCheck.BWSpec 4 3 where\n  src := 1\n  out := 2\n"
        "  f := (10000000 / 1 : Rat)\n  a := (177 / 250 : Rat)\n  b := (561 / 500 : Rat)\n\n")


def test_read_and_compare_spec():
    net, rg = prove.load_inputs(DECK, RG)
    assert bx.read_bw_spec(SPEC) == W
    assert bx.spec_problems(W, net, rg) == ""
    assert "differs" in bx.spec_problems(dict(W, b=F(13, 10)), net, rg)
    assert bx.read_bw_spec("def spec : x\n") is None


def test_judge():
    w = np.array([0.0, 1e6, 6.2e7, 1e9])
    H = np.array([1.0, 0.99, 0.8, 1.2])
    assert bx.judge(H, w, W, "t")[0] == ["t: |H| = 1.200000·|z0| > b = 1.122000 at 1.59155e+08 Hz"]
    H = np.array([1.0, 0.99, 0.6, 0.1])
    bad = bx.judge(H, w, W, "t")[0]
    assert len(bad) == 1 and "< a" in bad[0]          # 0.1 is past 2π·f: not in the band


def test_float_passes_and_catches_a_wider_band():
    net, rg = prove.load_inputs(DECK, RG)
    out = []
    assert bx.check(net, rg, W, n=20, corners=2, log=out.append) == []
    bad = bx.check(net, rg, dict(W, f=F(10 ** 9)), n=20, corners=2, log=out.append)
    assert bad and all("< a" in b for b in bad)


@needs_ngspice
def test_spice_agrees():
    net, rg = prove.load_inputs(DECK, RG)
    out = []
    assert bx.spice_check(net, rg, open(DECK).read(), W, spicecheck.ngspice_path(),
                          log=out.append) == []
    assert "65 points" in out[-1]
