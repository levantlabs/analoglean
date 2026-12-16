#!/usr/bin/env python3
"""Fail when a tool-dependent test was skipped although its tool is present.

Reads pytest's short summary from stdin (`pytest -rs`: one `SKIPPED [k] file:line: reason` line
per skip group), prints every skip line, and exits 1 if a skip names a tool that this machine
has: ngspice (`spicecheck.ngspice_path()`), silk's interpreter (`silk_import.available()`),
lake with Mathlib (`lakeguard.skip_reason(ROOT) is None`), or the Sky130 PDK under PDK_ROOT
with the library the committed fit file records (`fitspice.pdk_problem()` empty). A skip for
another reason (a fixture condition such as "no vdd parameter") is listed and allowed.

usage: pytest gen/tests -q -rs | scripts/check_skips.py [--assume ngspice,silk,lake,pdk]
(`--assume` overrides detection: the tools named are taken as present, the others as absent;
for tests of this script.)
"""
import argparse
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
# tool -> words in a skip reason that name it (the tests' skip reasons, gen/tests/)
TOOL_WORDS = {"ngspice": ("ngspice",), "silk": ("silk",), "lake": ("lake", "mathlib"),
              "pdk": ("sky130", "pdk_root", "pdk")}
SKIP = re.compile(r"^SKIPPED \[\d+\] (.*)$")


def present_tools() -> set:
    sys.path.insert(0, str(ROOT / "gen"))
    from net import fitspice, lakeguard, silk_import, spicecheck
    out = set()
    if spicecheck.ngspice_path() is not None:
        out.add("ngspice")
    if silk_import.available():
        out.add("silk")
    if lakeguard.skip_reason(ROOT) is None:
        out.add("lake")
    if not fitspice.pdk_problem():
        out.add("pdk")
    return out


def problems(text: str, tools: set) -> tuple:
    """(skip lines, lines whose tool is present)."""
    skips = [m.group(1) for m in map(SKIP.match, text.splitlines()) if m]
    bad = []
    for s in skips:
        low = s.lower()
        hit = [t for t in sorted(tools) if any(w in low for w in TOOL_WORDS[t])]
        if hit:
            bad.append(f"{s}  [{', '.join(hit)} is present]")
    return skips, bad


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--assume", help="comma-separated tools taken as present (no detection)")
    a = ap.parse_args(argv)
    tools = (set(t for t in a.assume.split(",") if t) if a.assume is not None
             else present_tools())
    unknown = tools - set(TOOL_WORDS)
    if unknown:
        print(f"check_skips: unknown tool(s) {sorted(unknown)}", file=sys.stderr)
        return 2
    skips, bad = problems(sys.stdin.read(), tools)
    print(f"tools present: {', '.join(sorted(tools)) or 'none'}")
    print(f"skipped tests ({len(skips)} group(s)):")
    for s in skips:
        print(f"  {s}")
    for b in bad:
        print(f"FAILED skipped although its tool is present: {b}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
