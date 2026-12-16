"""Requested versus concluded requirements.

1. The reviewer's cases: a valid [states] or [confine] section given to `prove` (which proves
   neither) is an error naming the section and the command that proves it, never exit 0, and
   `prove --check` fails the same way on a module written from such a file.
2. An independent comparison for every committed module: the properties its ranges file asks
   for (read here with tomllib, not with gen/net/ranges.py) against the predicates its
   theorems state (read from the Lean text, not from the generator's bookkeeping in
   gen/net/requirements.py)."""
import pathlib
import re
import shutil
import tomllib

import pytest

from gen.net import prove, ranges, netlist, requirements

ROOT = pathlib.Path(__file__).resolve().parents[3]
SPECS = ROOT / "specs" / "net"

STATES = """
[states]
box = [-0.1, 1.9]
windows = [
  { A = [0.700, 0.701], P = [0.200, 0.201], OUT = [0.900, 0.902], VBN = [0.650, 0.651] },
]
"""
CONFINE = """
[confine]
box = [-0.1, 1.9]
region = { OUT = [0.900, 0.902] }
"""


def _copy(tmp_path, block):
    shutil.copy(SPECS / "ota5_unity.sp", tmp_path / "ota5_unity.sp")
    rg = tmp_path / "r.toml"
    rg.write_text((SPECS / "ota5_unity.toml").read_text() + block)
    return tmp_path / "ota5_unity.sp", rg


@pytest.mark.parametrize("block,section,command", [(STATES, "[states]", "states_cli"),
                                                   (CONFINE, "[confine]", "confine_cli")])
def test_prove_refuses_sections_it_does_not_prove(tmp_path, capsys, block, section, command):
    deck, rg = _copy(tmp_path, block)
    out = tmp_path / "M.lean"
    rc = prove.main([str(deck), str(rg), "-o", str(out), "--jobs", "1", "--no-falsify"])
    msg = capsys.readouterr()
    assert rc != 0 and not out.exists()
    text = msg.out + msg.err
    assert section in text and command in text, text


def test_prove_check_fails_the_same_way(tmp_path, capsys, monkeypatch):
    """A module written from a [states] file (the bookkeeping switched off, as before the fix)
    fails `prove --check`."""
    deck, rg = _copy(tmp_path, STATES)
    out = tmp_path / "M.lean"
    real = requirements.check_prove
    monkeypatch.setattr(requirements, "check_prove", lambda net, rg: [])
    assert prove.main([str(deck), str(rg), "-o", str(out), "--jobs", "1",
                       "--no-falsify"]) == 0
    monkeypatch.setattr(requirements, "check_prove", real)
    capsys.readouterr()
    assert prove.main(["--check", str(out)]) == 1
    text = capsys.readouterr().out
    assert "[states]" in text and "states_cli" in text, text


def test_requirement_lines_name_section_and_command():
    rg = ranges.parse((SPECS / "ota5_unity.toml").read_text() + CONFINE)
    net = netlist.load(SPECS / "ota5_unity.sp", models=rg.models)
    lines = requirements.check_prove(net, rg)
    assert len(lines) == 1 and "[confine]" in lines[0] and "confine_cli" in lines[0]
    assert requirements.check_confine(net, rg) == []


# ------------------------------------------------------------------ independent comparison

PRED = {                 # predicate of a theorem statement -> the property it concludes
    "dc": r"Net\.IsDCSolution\w*",
    "gain": r"Net\.MeetsGain\w*",
    "ugf": r"Net\.MeetsUGF\w*",
    "pm": r"Net\.MeetsPM\w*",
    "xover": r"Net\.MeetsXover\w*",
    "stab": r"Net\.StableAt\w*",
    "bw": r"Net\.MeetsBW\w*",
    "offset": r"Net\.MeetsDiff\w*",
    "solve": r"Net\.MeetsForced\w*",
    "states": r"Net\.(?:All)?StatesM?\b",
    "confine": r"Net\.Confined\w*",
    "x": r"Net\.(?:IsDCSolutionX|MeetsSpecX|MeetsGainX)\b",
}
X_TABLES = ("mismatch", "devices", "params", "elements", "diodes", "sizing")


def asked_for(toml_path, deck_path) -> set:
    d = tomllib.loads(pathlib.Path(toml_path).read_text())
    sp = d.get("spec", {})
    out = set()
    if "states" not in d and "confine" not in d:
        out.add("dc")
    for k in ("gain", "ugf", "pm", "xover", "stab", "bw", "offset"):
        if k in sp:
            out.add(k)
    for k in ("solve", "states", "confine"):
        if k in d:
            out.add(k)
    deck = pathlib.Path(deck_path).read_text().lower().splitlines()
    if any(k in d for k in X_TABLES) or any(ln.startswith("d") for ln in deck):
        out.add("x")
    return out


def statements(text) -> str:
    """The statements of every theorem (between `theorem name` and `:=`)."""
    return "\n".join(m.group(1) for m in
                     re.finditer(r"^theorem \S+\s*:?(.*?):=", text, re.M | re.S))


# what a predicate includes by its trusted definition: Net.MeetsForced / MeetsForcedM
# (AnalogLean/Net/Forced.lean, Net/Dev/ForcedSem.lean) state IsDCSolution, MeetsSpec and
# MeetsGain at every forced point
IMPLIES = {"solve": {"dc", "gain"}}


def concluded(text) -> set:
    st = statements(text)
    got = {k for k, rx in PRED.items() if re.search(rx, st)}
    for k in list(got):
        got |= IMPLIES.get(k, set())
    return got


def _modules():
    for f in sorted((ROOT / "AnalogLeanCerts").glob("*.lean")):
        t = f.read_text()
        m1 = re.search(r"^netlist: (\S+) sha256", t, re.M)
        m2 = re.search(r"^ranges: (\S+) sha256", t, re.M)
        if m1 and m2:
            yield f, t, ROOT / m1.group(1), ROOT / m2.group(1)


@pytest.mark.parametrize("module", [m[0].name for m in _modules()])
def test_every_committed_module_concludes_what_its_ranges_ask(module):
    f, text, deck, rgp = next(m for m in _modules() if m[0].name == module)
    got = concluded(text)
    sub = f.with_suffix("")
    if sub.is_dir():           # a sharded module: its parts too, one file at a time (the parts of
        for p in sorted(sub.glob("*.lean")):         # a states module are ~113 MiB together)
            got |= concluded(p.read_text())
    want = asked_for(rgp, deck)
    assert want <= got, f"{module}: asks for {sorted(want - got)} not concluded ({sorted(got)})"


def _deck_for(toml):
    """The deck a committed ranges file is used with: a module's header pin, else the longest
    deck name that prefixes the ranges file's name."""
    for f, t, deck, rgp in _modules():
        if rgp == toml:
            return deck
    decks = sorted(SPECS.glob("*.sp"), key=lambda p: -len(p.stem))
    return next((d for d in decks if toml.stem.startswith(d.stem)), None)


def test_every_committed_ranges_file_passes_its_commands_bookkeeping():
    """Every committed ranges file asks only for what the command meant for it concludes
    ([states] -> states_cli, [confine] -> confine_cli, else prove)."""
    n = 0
    for f in sorted(SPECS.glob("*.toml")):
        if "spec" not in tomllib.loads(f.read_text()):
            continue
        deck = _deck_for(f)
        assert deck is not None, f.name
        rg = ranges.load(f)
        net = netlist.load(deck, models=rg.models)
        if rg.states is not None:
            bad = requirements.check_states(net, rg)
        elif rg.confine is not None:
            bad = requirements.check_confine(net, rg)
        else:
            bad = requirements.check_prove(net, rg)
        assert bad == [], (f.name, bad)
        n += 1
    assert n > 50


def test_commands_come_from_the_routing_table():
    """Every requirement's command is the routing table's, and the two agree on the sections."""
    from gen.net import requirements as R, routing
    assert {v.strip("[]") for v in R.SECTION.values()} == set(routing.SECTION_COMMAND)
    for k, sec in R.SECTION.items():
        assert R.command_of(k) == R.INVOCATION[routing.section_command(sec.strip("[]"))]
    assert R.command_of("x") == R.PROVE
    assert R.command_of("states") == R.STATES and R.command_of("confine") == R.CONFINE
