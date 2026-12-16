"""No command writes over a file it reads (gen/net/outguard.py): one refusal per writer, each
checked to leave every input byte for byte and to create no file. The guards run before any
search, so these tests are fast; a missing guard shows as a changed input or a long run."""
import hashlib
import os
import pathlib
import shutil
import subprocess
import sys

import pytest

from gen.net import cli, confine_cli, dead, outguard, pelgrom, prove, signoff, sizing
from gen.net import states3_cli, states_cli, states_search

ROOT = pathlib.Path(__file__).resolve().parents[3]
NET = ROOT / "specs" / "net"
SNAPS = {}


@pytest.fixture
def box(tmp_path, monkeypatch):
    """A directory with copies of a deck and a ranges file, and a check that nothing in it
    changed or appeared."""
    monkeypatch.delenv("FIT_TOML", raising=False)
    d = tmp_path / "in"
    d.mkdir()
    shutil.copy(NET / "ota5_unity.sp", d / "d.sp")
    shutil.copy(NET / "ota5_unity.toml", d / "r.toml")
    (d / "cert.json").write_text('{"not": "read"}\n')
    (d / "other.txt").write_text("another input\n")

    def snap():
        return {str(p.relative_to(tmp_path)): (os.readlink(p) if p.is_symlink() else
                                               hashlib.sha256(p.read_bytes()).hexdigest())
                for p in sorted(tmp_path.rglob("*")) if p.is_file() or p.is_symlink()}
    SNAPS[d] = snap
    return d


def refused(box, run, before=None):
    """Run a command expected to refuse: non-zero exit, message, nothing changed or created."""
    before = before or SNAPS[box]()
    rc = run()
    assert rc not in (0, None), rc
    assert SNAPS[box]() == before
    return rc


def call(main, argv):
    def run():
        try:
            return main([str(x) for x in argv])
        except SystemExit as e:
            return e.code if e.code is not None else 0
    return run


def link(box, name, target):
    p = box / name
    p.symlink_to(target)
    return p


# ---------------------------------------------------------------- the guard itself

def test_same_file_by_path_symlink_hardlink_and_relative(box, monkeypatch):
    d = box / "d.sp"
    assert outguard.same_file(d, d)
    assert outguard.same_file(link(box, "l.sp", d), d)
    os.link(d, box / "h.sp")
    assert outguard.same_file(box / "h.sp", d)
    monkeypatch.chdir(box)
    assert outguard.same_file("./x/../d.sp", d)
    assert not outguard.same_file(box / "new.lean", d)
    assert not outguard.same_file(box / "r.toml", d)


def test_problem_names_output_and_input(box):
    why = outguard.problem("cmd", [("the module (-o)", link(box, "M.lean", box / "d.sp"))],
                           [("the netlist", box / "d.sp")])
    assert "refusing to write the module (-o)" in why and "the netlist" in why
    assert "nothing was written" in why and "d.sp" in why
    assert outguard.problem("cmd", [("a", box / "x"), ("b", box / "x")], []) != ""
    assert outguard.problem("cmd", [("a", box / "x"), ("b", None)], [("i", box / "d.sp")]) == ""


# ---------------------------------------------------------------- cli search, claim

@pytest.mark.parametrize("out,log", [("r.toml", None), ("d.sp", None), ("LINK", None),
                                     ("c.json", "d.sp"), ("c.json", "r.toml")])
def test_search_refuses(box, out, log, capsys):
    if out == "LINK":
        out = link(box, "c.json", box / "r.toml")
    argv = ["search", box / "d.sp", box / "r.toml", "-o", box / out, "--time-cap", "5"]
    if log:
        argv += ["--log", box / log]
    rc = refused(box, call(cli.main, argv))
    assert "refusing to write" in str(rc)


def test_search_refuses_a_derived_output(box):
    """-o X also writes X.claim.json: refused when that is the ranges file."""
    r = box / "c.json.claim.json"
    shutil.copy(box / "r.toml", r)
    rc = refused(box, call(cli.main, ["search", box / "d.sp", r, "-o", box / "c.json"]))
    assert "the claim" in str(rc)


@pytest.mark.parametrize("out", ["d.sp", "r.toml", "cert.json"])
def test_claim_refuses(box, out):
    rc = refused(box, call(cli.main, ["claim", box / "d.sp", box / "r.toml", "-c",
                                      box / "cert.json", "-o", box / out]))
    assert "refusing to write the claim" in str(rc)


# ---------------------------------------------------------------- prove

def prove_refused(box, argv, capsys, word="refusing to write"):
    refused(box, call(prove.main, argv))
    out = capsys.readouterr().out
    assert word in out and out.startswith("prove: refusing")


@pytest.mark.parametrize("target", ["d.sp", "r.toml", "cert.json"])
def test_prove_refuses_output_that_is_an_input(box, target, capsys):
    out = link(box, "Ota.lean", box / target)
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o", out, "--cert", box / "cert.json",
                        "--no-falsify"], capsys)


def test_prove_refuses_relative_and_hardlinked_output(box, capsys, monkeypatch):
    os.link(box / "r.toml", box / "Hard.lean")
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o", box / "Hard.lean"], capsys)
    monkeypatch.chdir(box)
    shutil.copy("d.sp", "Deck.lean")
    prove_refused(box, ["Deck.lean", "r.toml", "-o", "./sub/../Deck.lean"], capsys)


def test_prove_refuses_the_fit_file_and_the_model_table(box, capsys, monkeypatch):
    fit = box / "other.txt"
    monkeypatch.setenv("FIT_TOML", str(fit))
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o", link(box, "F.lean", fit)], capsys)
    monkeypatch.delenv("FIT_TOML")
    with open(box / "r.toml", "a") as f:
        f.write('\n[fit]\nfile = "specs/net/ota5_unity_fit_tt27.toml"\n')
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o",
                        link(box, "G.lean", NET / "ota5_unity_fit_tt27.toml")], capsys)
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o",
                        link(box, "H.lean", NET / "models.toml")], capsys)


def test_prove_refuses_the_supplied_certificates_claim(box, capsys):
    """With --cert, <cert>.claim.json beside it is read when present."""
    claim = box / "cert.json.claim.json"
    claim.write_text("{}\n")
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o", link(box, "Cl.lean", claim),
                        "--cert", box / "cert.json"], capsys)


def test_prove_refuses_stab_cover_and_work_files(box, capsys):
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o", link(box, "S.lean", box / "other.txt"),
                        "--stab-cover", box / "other.txt"], capsys)
    w = box / "w"
    w.mkdir()
    shutil.copy(box / "r.toml", w / "claim.json")
    prove_refused(box, [box / "d.sp", w / "claim.json", "-o", box / "W.lean", "--work", w], capsys)


@pytest.mark.parametrize("target", ["d.sp", "r.toml"])
def test_tighten_refuses(box, target, capsys):
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o", box / "T.lean", "--tighten",
                        "--write-ranges", box / target], capsys)
    prove_refused(box, [box / "d.sp", box / "r.toml", "-o", link(box, "T.lean", box / target),
                        "--tighten"], capsys)


def test_tighten_refuses_the_default_copy_over_an_input(box, capsys):
    """The default copy <stem>.tight.toml beside the ranges file, when that is the deck."""
    shutil.copy(box / "d.sp", box / "r.tight.toml")
    prove_refused(box, [box / "r.tight.toml", box / "r.toml", "-o", box / "T.lean", "--tighten"],
                  capsys)


def test_regenerate_refuses_a_module_that_is_its_own_input(box, capsys):
    m = box / "Self.lean"
    h = "0" * 64
    m.write_text("/-\nGenerated by `python -m gen.net.cli prove` (gen/net/prove.py 2). Do not "
                 f"edit; regenerate.\nnetlist: {m} sha256 {h}\nranges: {box / 'r.toml'} sha256 {h}\n"
                 f"models: specs/net/models.toml sha256 {h}\noptions: x\nbody-sha256: {h}\n-/\n")
    prove_refused(box, ["--regenerate", m], capsys)


# ---------------------------------------------------------------- states, confine, dead

@pytest.mark.parametrize("opt,target", [("-o", "d.sp"), ("-o", "r.toml"), ("--json", "d.sp"),
                                        ("--lean", "r.toml")])
def test_states_refuses(box, opt, target, capsys):
    argv = [box / "d.sp", box / "r.toml"]
    if opt == "-o":
        argv += ["-o", box / target]
    elif opt == "--json":
        argv += ["-o", box / "s.cert", "--json", box / target]
    else:
        argv += ["-o", box / "s.cert", "--lean", link(box, "St.lean", box / target)]
    assert refused(box, call(states_cli.main, argv)) == 2
    assert "refusing to write" in capsys.readouterr().err


@pytest.mark.parametrize("opt,target", [("-o", "d.sp"), ("-o", "r.toml"), ("--lean", "d.sp")])
def test_confine_refuses(box, opt, target, capsys):
    argv = [box / "d.sp", box / "r.toml"]
    argv += ["-o", box / target] if opt == "-o" else \
        ["-o", box / "c.cert", "--lean", link(box, "Cf.lean", box / target)]
    assert refused(box, call(confine_cli.main, argv)) == 2
    assert "refusing to write" in capsys.readouterr().err


def test_states3_refuses(box, capsys):
    certs = box / "cert.json"
    argv = [box / "d.sp", box / "r.toml", "--certs", certs]
    assert refused(box, call(states3_cli.main, argv + ["--lean", link(box, "S3.lean", certs)])) == 2
    assert "refusing to write the module" in capsys.readouterr().err
    (box / "P3").mkdir()                       # the part files go to <Name>/ beside the module
    shutil.copy(box / "r.toml", box / "P3" / "Base.lean")
    argv = [box / "d.sp", box / "P3" / "Base.lean", "--certs", certs, "--lean", box / "P3.lean"]
    assert refused(box, call(states3_cli.main, argv)) == 2
    assert "part files" in capsys.readouterr().err


@pytest.mark.parametrize("target", ["d.sp", "r.toml", "DC"])
def test_dead_refuses(box, target, capsys):
    dc = box / "Dc.lean"
    dc.write_text(f"/-\nnetlist: {box / 'd.sp'} sha256 {'0' * 64}\n-/\n")
    out = dc if target == "DC" else link(box, "Dd.lean", box / target)
    argv = [box / "d.sp", box / "r.toml", "--lean", out, "--with-dc", dc]
    assert refused(box, call(dead.main, argv)) == 2
    assert "refusing to write the module" in capsys.readouterr().err


def test_dead_refuses_the_dc_modules_header_inputs(box, capsys):
    """--with-dc reads the deck its header names: the dead module must not be that file."""
    dc = box / "Dc.lean"
    hdeck = box / "other.txt"
    dc.write_text(f"/-\nnetlist: {hdeck} sha256 {'0' * 64}\n-/\n")
    argv = [box / "d.sp", box / "r.toml", "--lean", link(box, "Dh.lean", hdeck), "--with-dc", dc]
    assert refused(box, call(dead.main, argv)) == 2
    assert "header names" in capsys.readouterr().err


# ---------------------------------------------------------------- sizing, pelgrom, searches

@pytest.mark.parametrize("out,state", [("r.toml", "st.json"), ("d.sp", "st.json"),
                                       ("other.txt", "st.json"), ("o.toml", "r.toml"),
                                       ("o.toml", "other.txt"), ("o.toml", "o.toml")])
def test_sizing_refuses(box, out, state, capsys):
    argv = [box / "d.sp", box / "r.toml", box / "other.txt", "-o", box / out, "--state",
            box / state]
    assert refused(box, call(sizing.main, argv)) == 2
    assert "refusing to write" in capsys.readouterr().out


@pytest.mark.parametrize("target", ["d.sp", "r.toml"])
def test_pelgrom_refuses(box, target, capsys):
    assert refused(box, call(pelgrom.main, [box / "d.sp", box / "r.toml", "-o",
                                            box / target])) == 2
    assert "refusing to write" in capsys.readouterr().out


@pytest.mark.parametrize("out,text", [("d.sp", None), ("r.toml", None), ("s.json", "d.sp")])
def test_states_search_refuses(box, out, text, capsys):
    argv = [box / "d.sp", box / "r.toml", "-o", box / out] + (["--text", box / text] if text else [])
    assert refused(box, call(states_search.main, argv)) == 2
    assert "refusing to write" in capsys.readouterr().err


def test_signoff_refuses_a_scratch_directory_holding_the_module(box, capsys):
    (box / "Signoff").mkdir()
    m = box / "Signoff" / "Base.lean"
    shutil.copy(ROOT / "AnalogLeanCerts" / "Ota5Unity.lean", m)
    assert refused(box, call(signoff.main, [m, "--work", box, "--outside-library"])) == 1
    assert "refusing to use" in capsys.readouterr().err


def test_instance_refuses_its_config(box):
    cfg = box / "Cfg.lean"
    shutil.copy(ROOT / "specs" / "folded_cascode.toml", cfg)
    before = SNAPS[box]()
    r = subprocess.run([sys.executable, str(ROOT / "gen" / "instance.py"), str(cfg), "-o",
                        str(box / "x" / ".." / "Cfg.lean")], capture_output=True, text=True,
                       cwd=ROOT / "gen")
    assert r.returncode == 1 and "refusing to write" in r.stderr
    assert SNAPS[box]() == before


# ---------------------------------------------------------------- a control: ordinary outputs pass

def test_guards_accept_ordinary_outputs(box):
    import argparse
    a = argparse.Namespace(check=None, regenerate=None, netlist=str(box / "d.sp"),
                           ranges=str(box / "r.toml"), cert=None, stab_cover=None,
                           out=str(box / "Ota.lean"), tighten=True, write_ranges=None, work=None)
    assert outguard.prove_problem(a) == ""
    a.work, a.cert = str(box), str(box / "cert.json")      # reuse of a work directory's cert
    assert outguard.prove_problem(a) == ""
    assert outguard.problem("search", outguard.search_outputs(str(box / "c.json"), None),
                            [("the netlist", box / "d.sp"), ("the ranges file", box / "r.toml")]
                            + outguard.ranges_inputs(box / "r.toml")) == ""
