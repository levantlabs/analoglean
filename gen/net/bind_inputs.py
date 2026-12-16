"""Binding of a deck and a ranges file supplied with `prove --check FILE` to FILE.

`prove --check FILE` alone checks FILE against the inputs its own header names. A caller that
also names a deck and a ranges file (`prove DECK RANGES --check FILE`; the `analog` wrapper
does) is asking a second question: is FILE the theorem for THESE inputs? Without this module
that question was not asked, and FILE was reported "current" whatever DECK and RANGES were.

The rule, per supplied file:
  * it must exist;
  * its sha256 must equal the pin in FILE's header (`netlist: <path> sha256 <hex>`,
    `ranges: <path> sha256 <hex>`). The pin is what ties the theorem to its inputs, so a file
    with other content is refused, with both hashes and both paths in the line;
  * its path need not be the header's. When it is another file with the pinned content (a
    copy, a moved checkout), it is accepted with a note: the theorem is about that content.
    The ordinary check that follows still reads and hashes the file at the header's path.

This module opens only the supplied files. The header pins come from prove.check_file, which
reads the module once and decodes its header paths; the supplied paths arrive absolute
(prove.user_path).

Standard library only."""
import hashlib
import os
import pathlib

LABEL = {"netlist": "netlist", "ranges": "ranges file"}


def _same_file(a, b) -> bool:
    try:
        return os.path.samefile(a, b)
    except OSError:
        return os.path.realpath(a) == os.path.realpath(b)


def problems(pins, netlist, ranges):
    """(problems, notes) of binding the supplied netlist and ranges file to a module whose
    header pins are `pins`: {"netlist": (path as the header names it, that file, sha256),
    "ranges": (…)}. Any problem means the module must not be reported as the theorem of
    these inputs."""
    probs, notes = [], []
    for key, given in (("netlist", netlist), ("ranges", ranges)):
        what = LABEL[key]
        hname, hfile, want = pins[key]
        try:
            got = hashlib.sha256(pathlib.Path(given).read_bytes()).hexdigest()
        except OSError as e:
            why = "does not exist" if not os.path.exists(given) else f"cannot be read ({e})"
            probs.append(f"the supplied {what} {given} {why} (the module's header names "
                         f"{hname}, sha256 {want})")
            continue
        if got != want:
            probs.append(f"the supplied {what} {given} (sha256 {got}) is not the {what} this "
                         f"module was generated from: its header names {hname}, sha256 {want}. "
                         "The module says nothing about the supplied file")
        elif not _same_file(given, hfile):
            notes.append(f"the supplied {what} {given} is a copy (same sha256 {want}) of the "
                         f"file the module's header names, {hname}; the check reads the "
                         "header's file")
    return probs, notes
