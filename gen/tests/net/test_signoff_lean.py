"""Kernel sign-off negative tests that run Lean (slow; need a current build of NetCheck,
AnalogLean.Net.Sound and AnalogLeanCerts.Ota5Unity). A wrong leaf, a changed definition or a
tampered resume state must never print PASSED."""
import os
import re
import subprocess
import sys

import pytest

from net import signoff

from net import lakeguard

pytestmark = [pytest.mark.slow,
              pytest.mark.skipif(lakeguard.skip_reason(signoff.ROOT) is not None,
                                 reason=str(lakeguard.skip_reason(signoff.ROOT)))]

ROOT = signoff.ROOT
MODULE = ROOT / "AnalogLeanCerts" / "Ota5Unity.lean"


def _signoff(*args, timeout=900):
    env = dict(os.environ, PYTHONPATH=str(ROOT / "gen"))
    r = subprocess.run([sys.executable, "-m", "net.cli", "signoff", *map(str, args)], cwd=ROOT,
                       env=env, capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout + r.stderr


def _copy(tmp_path, edit):
    """A tampered copy outside the library (signed off with --outside-library: its definitions
    and certificate against the library module's statement; never a sign-off)."""
    p = tmp_path / "Ota5Unity.lean"        # same stem: the namespace and the tie target
    p.write_text(edit(MODULE.read_text()))
    return p


def _tamper_first_region(src):
    """Change the first leaf's first region tag in the certificate text."""
    m = re.search(r'def cert : String := "([^"]*)"', src, re.S)
    toks = re.split(r"(\s+)", m.group(1))
    idx = [i for i, t in enumerate(toks) if t and not t.isspace()]
    n, mm = int(toks[idx[1]]), int(toks[idx[2]])
    L = next(k for k, i in enumerate(idx) if toks[i] == "L")
    r = idx[L + 1 + n + n * (mm + 1) + n * n + n]
    toks[r] = "1" if toks[r] != "1" else "0"
    return src[:m.start(1)] + "".join(toks) + src[m.end(1):]


@pytest.mark.parametrize("staged", [False, True])
def test_tampered_leaf_fails(tmp_path, staged):
    p = _copy(tmp_path, _tamper_first_region)
    rc, out = _signoff(p, "--outside-library", "--slice", 1, *(["--staged"] if staged else []))
    assert rc == 1, out
    assert "FAILED" in out and "PASSED" not in out


def test_edited_definition_fails_at_final(tmp_path):
    w = '.mos "M1" .level1t .n (.free 0) (.rail 1) (.free 1) .gnd (8 / 1 : Rat)'
    p = _copy(tmp_path, lambda s: s.replace(w, w.replace("(8 / 1 : Rat)",
                                                         "(80000001 / 10000000 : Rat)"), 1))
    assert p.read_text() != MODULE.read_text()
    rc, out = _signoff(p, "--outside-library")
    assert rc == 1, out
    assert "FAILED at Signoff.Final" in out and "PASSED" not in out


def test_tampered_resume_state_never_passes(tmp_path):
    work = tmp_path / "w"
    rc, out = _signoff(MODULE, "--work", work, "--budget", 1, "--keep")
    assert rc == 3 and "PAUSED" in out and "--keep" in out, out
    steps = [l.split("\t")[0] for l in (work / "timings.tsv").read_text().splitlines()]
    mods = ["Signoff.Base", "Signoff.Shard0", "Signoff.Shard1", "Signoff.Shard2",
            "Signoff.Join", "Signoff.Final"]
    # planted records for every step, Final's included: the hashes cannot match
    (work / "timings.tsv").write_text("".join(f"{m}\t1.0\t1\t{'0' * 64}\t{'0' * 64}\n"
                                              for m in mods))
    rc, out = _signoff(MODULE, "--work", work, "--resume", "--budget", 1)
    assert rc == 1 and "PASSED" not in out and "differs from the recorded hash" in out, out
    # a changed stamp (another Lean, another NetCheck) refuses to resume
    st = (work / "stamp.txt").read_text().replace("\nlean ", "\nlean X", 1)
    (work / "stamp.txt").write_text(st)
    rc, out = _signoff(MODULE, "--work", work, "--resume", "--budget", 1)
    assert rc == 1 and "PASSED" not in out and "state differs" in out, out
    assert steps == []


# ---- states modules (spec §14.14, v2): a tampered parameter leaf is rejected by the kernel, and
# `count` is tied to `Signoff.states` (a `count` resting on the module's own `states` would carry
# its native_decide axiom, and the axioms check must refuse it)

STATES = ROOT / "AnalogLeanCerts" / "CmosLatchStates.lean"


def _tamper_first_state(src):
    """Move the first leaf's first state centre c0[0] by 0.05 V (re-encoded NS2 text)."""
    from net import states_v2
    m = re.search(r'def scert : String := "([^"]*)"', src, re.S)
    net, rg, tree = signoff.states_tree(STATES, m.group(1), "states2")
    t = tree
    while "split" in t:
        t = t["lo"]
    t["leaf"]["states"][0]["c0"][0] += 50_000_000_000
    return src[:m.start(1)] + states_v2.to_text(tree, net, rg).strip() + src[m.end(1):]


def test_states_tampered_leaf_fails(tmp_path):
    p = tmp_path / "CmosLatchStates.lean"
    p.write_text(_tamper_first_state(STATES.read_text()))
    rc, out = _signoff(p, "--outside-library", "--slice", 1)
    assert rc == 1, out
    assert "FAILED at Signoff.Shard0" in out and "PASSED" not in out
    # the untampered leaf passes the same slice (exit 4: a timing sample, not a sign-off)
    rc, out = _signoff(STATES, "--slice", 1)
    assert rc == signoff.SLICE_EXIT and "NOT A SIGN-OFF" in out, out


def test_states_count_must_rest_on_signoff_states(tmp_path, monkeypatch, capsys):
    """A Final whose `count` uses `CmosLatchStates.states` (native_decide) must fail the axioms
    check; the generated Final uses `Signoff.states` (whole run: about 75 s, 6.7 GB)."""
    real = signoff.states_final_file
    monkeypatch.setattr(signoff, "states_final_file", lambda name, kind: real(name, kind).replace(
        "Net.AllStates.ncard states hp", f"Net.AllStates.ncard {name}.states hp"))
    monkeypatch.setenv("PATH", f"{os.path.expanduser('~/.elan/bin')}:{os.environ['PATH']}")
    rc = signoff.main([str(STATES), "--shard-leaves", "64", "--work", str(tmp_path / "w")])
    out = capsys.readouterr().out
    assert rc == 1 and "PASSED" not in out, out
    assert "count:" in out and "native_decide" in out, out
