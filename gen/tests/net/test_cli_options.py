"""An option that belongs to another subcommand is a usage error (exit 2, nothing run), never
silently ignored: `cli check … --time-cap 5` used to parse and drop the option, the same class
of defect as a silently dropped [spec] key. One negative test per subcommand, and each
subcommand still takes its own options."""
import pathlib

import pytest

from gen.net import cli

ROOT = pathlib.Path(__file__).resolve().parents[3]
SP = str(ROOT / "specs" / "net" / "ota5_unity.sp")
TOML = str(ROOT / "specs" / "net" / "ota5_unity.toml")

# subcommand -> an option of another subcommand (with a value where it takes one)
FOREIGN = {
    "sample": ["--time-cap", "5"],            # search
    "search": ["--claim", "x.json"],          # check
    "check": ["--time-cap", "5"],             # search
    "claim": ["--seed", "3"],                 # sample
    "spicecheck": ["--jobs", "2"],            # search, check, claim
}
# the subcommands with their own parser module
FOREIGN_OWN = {
    "prove": ["--lean-check", "X.lean"],      # states, confine
    "states": ["--tighten"],                  # prove
    "confine": ["--kernel-sample", "3"],      # prove
    "dead": ["--time-cap", "5"],              # search
    "states3": ["--tighten"],                 # prove
    "signoff": ["--time-cap", "5"],           # search
}


def test_every_subcommand_has_a_negative_test():
    assert set(FOREIGN) == set(cli.COMMANDS)
    assert set(FOREIGN_OWN) == set(cli.OWN_PARSER)


def _usage_error(argv, capsys):
    try:
        rc = cli.main(argv)
    except SystemExit as e:
        rc = e.code
    o = capsys.readouterr()
    return rc, o.out + o.err


@pytest.mark.parametrize("cmd", sorted(FOREIGN))
def test_option_of_another_subcommand_is_an_error(cmd, capsys, tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    rc, said = _usage_error([cmd, SP, TOML] + FOREIGN[cmd], capsys)
    assert rc == 2, said
    assert "unrecognized arguments: " + FOREIGN[cmd][0] in said, said
    assert not list(tmp_path.iterdir())


@pytest.mark.parametrize("cmd", sorted(FOREIGN_OWN))
def test_option_of_another_subcommand_is_an_error_own_parsers(cmd, capsys, tmp_path,
                                                             monkeypatch):
    monkeypatch.chdir(tmp_path)
    rc, said = _usage_error([cmd, SP, TOML] + FOREIGN_OWN[cmd], capsys)
    assert rc == 2, said
    assert FOREIGN_OWN[cmd][0] in said and ("unrecognized" in said or "usage" in said), said
    assert not list(tmp_path.iterdir())


def test_each_subcommand_takes_its_own_options():
    p = cli.parser()
    a = p.parse_args(["sample", SP, TOML, "-n", "7", "--seed", "2", "--lean", "F.lean",
                      "--t-slice", "25", "29"])
    assert (a.cmd, a.n, a.seed, a.lean) == ("sample", 7, 2, "F.lean") and len(a.t_slice) == 2
    a = p.parse_args(["search", SP, TOML, "-o", "c.json", "--jobs", "2", "--time-cap", "5",
                      "--log", "l", "--max-depth", "9", "--t-cuts", "27", "--rule", "tight",
                      "--no-aux", "--no-quad", "--target-extra-mv", "2", "--no-theta-column"])
    assert (a.out, a.jobs, a.time_cap, a.max_depth, a.aux, a.quad) == ("c.json", 2, 5.0, 9,
                                                                       False, False)
    a = p.parse_args(["check", SP, TOML, "-c", "c.json", "--claim", "k.json", "--jobs", "3",
                      "--allow-non-normative"])
    assert (a.cert, a.claim, a.jobs, a.allow_non_normative) == ("c.json", "k.json", 3, True)
    a = p.parse_args(["claim", SP, TOML, "-c", "c.json", "-o", "k.json", "--jobs", "3"])
    assert (a.cert, a.out, a.jobs) == ("c.json", "k.json", 3)
    a = p.parse_args(["spicecheck", SP, TOML, "--lean", "F.lean"])
    assert a.lean == "F.lean"


def test_unknown_subcommand(capsys):
    rc, said = _usage_error(["serch", SP, TOML], capsys)
    assert rc == 2 and "invalid choice" in said
