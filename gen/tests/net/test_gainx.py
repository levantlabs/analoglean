"""Gain with offsets (spec §16.9): reference gate, emitter and vectors."""
import pytest
import dataclasses
from types import SimpleNamespace

from gen.net import check, netlist, prove, ranges, vectors


def load(name):
    rg = ranges.load(f"specs/net/{name}.toml")
    net = netlist.load("specs/net/ota5_unity.sp", models=rg.models)
    netlist.validate_ranges(net, rg)
    return net, rg


def test_gate_takes_offsets_refuses_branches():
    net, rg = load("ota5_unity_tf_gx")
    assert check.gain_x_vals(net, rg) == ""
    assert "ranged resistors" in check.gain_x_vals(net, dataclasses.replace(rg, elem_g={"R1": ("const", 1)}))
    g = dataclasses.replace(rg.gain, src="M1.dvt0")       # a source read by an offset
    assert "gainOffOk" in check.gain_x_vals(net, dataclasses.replace(rg, gain=g))


@pytest.mark.deprecated_pyref
def test_gainx_vectors_and_module(tmp_path):
    text = vectors.gainx_file(str(tmp_path))
    assert text.count("checkGLeafX") == 4 and "netlistSrcOff.offUses 1 = true" in text



def test_gainx_module_text(tmp_path):
    out = tmp_path / "Ota5UnityTfGx.lean"
    assert prove.main(["specs/net/ota5_unity.sp", "specs/net/ota5_unity_tf_gx.toml",
                       "-o", str(out)]) == 0
    t = out.read_text()
    assert ("theorem gchecked : NetCheck.Dev.checkGCertX NetCheck.Dev.level1t netlist ranges "
            "spec gainSpec gcert = true := by") in t
    assert "theorem srcfree : netlist.offUses 1 = false :=\n  by decide\n" in t
    assert ("Net.MeetsGainX Net.level1tModel Net.Dev.Shockley.model netlist gainSpec p v :=\n"
            "  NetSound.checkGCertX_soundM_nonvacuous NetSound.level1tContract netlist ranges spec "
            "gainSpec gcert gchecked") in t
