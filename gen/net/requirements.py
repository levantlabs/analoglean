"""Requested versus concluded requirements: every command that writes a module first computes
the requirements its ranges file asks for and the ones the modules it writes will conclude; a
requested requirement no written theorem concludes is an error naming the section and the
command that proves it. A valid [states] or [confine] section given to `prove` would otherwise
be silently left out of the theorem (exit 0, `prove --check` passing).

Requirements, and the sections that request them:
  dc       [spec] (margin, d_min, windows): every file without [states] or [confine]
  gain     [spec.gain]          ugf    [spec.ugf]        pm     [spec.pm]
  xover    [spec.xover]         stab   [spec.stab]       bw     [spec.bw]
  offset   [spec.offset]        solve  [solve]           states [states]
  confine  [confine]
  x        [mismatch], [devices], [params], [elements], [diodes], [sizing]: the semantics
           with device offsets, ranged resistors, variables and diodes (IsDCSolutionX); the
           plain semantics would ignore them

Which command proves a section is read from the routing table (routing.section_command); the
x requirement is proved by the command that proves [spec]."""
from __future__ import annotations

PROVE = "python -m gen.net.cli prove <deck> <ranges> -o <Module>.lean"
STATES = "python -m gen.net.states_cli <deck> <ranges> -o CERT --lean <Module>.lean"
CONFINE = "python -m gen.net.confine_cli <deck> <ranges> -o CERT --lean <Module>.lean"

INVOCATION = {"prove": PROVE, "states": STATES, "confine": CONFINE}

SECTION = {"dc": "[spec]", "gain": "[spec.gain]", "ugf": "[spec.ugf]", "pm": "[spec.pm]",
           "xover": "[spec.xover]", "stab": "[spec.stab]", "bw": "[spec.bw]",
           "offset": "[spec.offset]", "solve": "[solve]", "states": "[states]",
           "confine": "[confine]"}


def command_of(k: str) -> str:
    """The invocation of the command that proves requirement k, from the routing table."""
    from . import routing
    sec = "spec" if k == "x" else SECTION[k].strip("[]")
    return INVOCATION[routing.section_command(sec)]


def x_sections(rg, net=None) -> list:
    out = []
    for attr, sec in (("mismatch", "[mismatch]"), ("dev_off", "[devices]"),
                      ("vars", "[params]"), ("elem_g", "[elements]"), ("diodes", "[diodes]"),
                      ("sizing", "[sizing]")):
        if getattr(rg, attr, None):
            out.append(sec)
    if net is not None and net.diodes and "[diodes]" not in out:
        out.append("diodes in the deck")
    return out


def requested(rg, net=None) -> set:
    req = set()
    if rg.states is None and rg.confine is None:
        req.add("dc")
    for k in ("gain", "ugf", "pm", "xover", "stab", "bw", "offset", "solve", "states",
              "confine"):
        if getattr(rg, k, None) is not None:
            req.add(k)
    if x_sections(rg, net):
        req.add("x")
    return req


def prove_concludes(net, rg) -> set:
    """What `prove` writes for these inputs (its dispatch in prove.run): one module whose final
    theorem states the DC solution with the spec and, by kind, the rest."""
    from . import prove, routing
    kind = routing.base_kind(rg)          # the one dispatch order (routing.py)
    out = set(routing.CONCLUDES[kind])
    if kind == "gain" and prove.gain_x(rg):
        out.add("x")
    if kind == "dc":
        if getattr(rg, "offset", None) is not None:
            out.add("offset")
        if prove.x_path(net, rg):
            out.add("x")
    return out


def missing(req: set, got: set, rg, net=None, command="prove") -> list:
    """One line per requested requirement the command's theorems do not conclude."""
    out = []
    for k in sorted(req - got):
        sec = SECTION.get(k) or ", ".join(x_sections(rg, net))
        if k == "x":
            what = (f"{sec} (device offsets, ranged values or diodes): the module {command} "
                    "writes for these inputs states the plain semantics, which ignores them")
        else:
            what = f"{sec}: no theorem {command} writes for these inputs concludes it"
        by = command_of(k)
        here = by == {"prove": PROVE, "states_cli": STATES,
                      "confine_cli": CONFINE}.get(command)
        out.append(f"requested but not proven: {what}; " +
                   ("no command proves this combination of sections yet" if here
                    else f"it is proved by `{by}`"))
    return out


def check_prove(net, rg) -> list:
    return missing(requested(rg, net), prove_concludes(net, rg), rg, net, "prove")


def check_states(net, rg) -> list:
    return missing(requested(rg, net), {"states"}, rg, net, "states_cli")


def check_confine(net, rg) -> list:
    return missing(requested(rg, net), {"confine"}, rg, net, "confine_cli")
