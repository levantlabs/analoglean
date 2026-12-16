"""What `./analog prove` needs from the Python side, checked the way it is used.

    python -m gen.net.doctor            (run from the repository root; `./analog doctor` does)

One line per item on stdout: `ok    …`, `note  …` or `MISSING …` followed by the command that
fixes it. Exit 1 when anything is missing. This module imports the standard library only, so
it also runs in a virtual environment without the packages.

Checked: the Python version; the packages of requirements.txt that `prove` imports; the gate
mode (ANALOG_GATE); and the Lean checker executable (NETCHECK_EXE, default
.lake/build/bin/netcheck): present, executable, not older than the NetCheck oleans it loads
(leanexe.exe_path), and answering: the shipped example of the README's quick start is sent to
it as `prove` sends it (leanexe.LeanChecker), which also needs `lean` on PATH.
"""
import importlib
import os
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
PACKAGES = ("numpy", "scipy", "sympy")
EXAMPLE = ("specs/net/ota5_unity.sp", "specs/net/ota5_unity.toml")
EXE = pathlib.Path(".lake") / "build" / "bin" / "netcheck"
PIP = ".venv/bin/pip install -r requirements.txt"
BUILD = "lake build netcheck"


def default_exe(root=ROOT) -> str:
    return os.environ.get("NETCHECK_EXE") or str(pathlib.Path(root) / EXE)


def python_lines() -> list:
    v = sys.version_info
    if v < (3, 11):
        return [("MISSING", f"Python {v.major}.{v.minor}: 3.11 or newer is needed (tomllib); "
                            "tested with 3.12: python3.12 -m venv .venv && " + PIP)]
    out = [("ok", f"python: {v.major}.{v.minor}.{v.micro}")]
    bad = []
    for name in PACKAGES:
        try:
            importlib.import_module(name)
        except Exception as e:                                   # noqa: BLE001
            bad.append(f"{name} ({type(e).__name__})")
    if bad:
        out.append(("MISSING", f"Python packages {', '.join(bad)}: {PIP}"))
    else:
        out.append(("ok", f"Python packages ({', '.join(PACKAGES)})"))
    return out


def gate_lines(root=ROOT) -> list:
    """The gate mode and, in the documented mode, the Lean checker executable."""
    g = os.environ.get("ANALOG_GATE", "lean")
    if g == "python-reference":
        return [("MISSING", "ANALOG_GATE=python-reference is refused (exit 7): the Python "
                            "integer checker is DEPRECATED and decides nothing; the Lean "
                            "checker executable is the only gate: unset ANALOG_GATE")]
    if g != "lean":
        return [("MISSING", f"ANALOG_GATE={g!r} is not a gate (the Lean gate is the only "
                            "one): unset ANALOG_GATE")]
    if os.environ.get("NETCHECK_EXE_UNCHECKED"):
        return [("MISSING", "NETCHECK_EXE_UNCHECKED is set: the Lean checker executable would "
                            "be used without asking lake whether it is current (a test "
                            "setting): unset NETCHECK_EXE_UNCHECKED")]
    exe = default_exe(root)
    fix = (f"{BUILD}   # in {root}; `lean` must be on PATH (elan: ~/.elan/bin); or set "
           "NETCHECK_EXE to a current build")
    try:
        from . import leanexe, netlist, ranges
        leanexe.exe_path(exe)
        rg = ranges.load(pathlib.Path(root) / EXAMPLE[1])
        net = netlist.load(str(pathlib.Path(root) / EXAMPLE[0]), models=rg.models)
        with leanexe.LeanChecker(net, rg, exe=exe):
            pass
    except Exception as e:                                       # noqa: BLE001
        why = " ".join(str(e).split()) or type(e).__name__
        return [("MISSING", f"Lean checker executable {exe}: {why}: {fix}")]
    return [("ok", f"Lean checker executable: {exe} (answers for {EXAMPLE[1]})")]


def lines(root=ROOT) -> list:
    out = python_lines()
    if any(lv == "MISSING" for lv, _ in out):
        return out + [("note", "Lean checker executable not checked (it is started from "
                               "Python; fix the lines above first)")]
    return out + gate_lines(root)


def main(argv=None) -> int:
    res = lines()
    for lv, text in res:
        print(f"{lv:<5s} {text}" if lv != "MISSING" else f"MISSING {text}")
    return 1 if any(lv == "MISSING" for lv, _ in res) else 0


if __name__ == "__main__":
    sys.exit(main())
