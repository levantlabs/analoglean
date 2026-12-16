"""No command writes over a file it reads.

Every command that writes a file calls `problem(...)` with its output paths and its input
paths right after reading its arguments, before any search and before the first write, and
stops when it returns a message. Two paths are the same file when they resolve to the same
path (relative paths, `..`, symbolic links) or name the same existing file (hard links). An
output that is another output of the same command is refused too.

Inputs are the files named on the command line and the files those name: the model table
(specs/net/models.toml), the fit file of a fitted ranges file (`[fit] file`, FIT_TOML), and the
deck, ranges and model files a generated module's header names (`header_inputs`).
"""
import os
import pathlib
import re
import urllib.parse

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
MODELS = ROOT / "specs" / "net" / "models.toml"


def same_file(a, b) -> bool:
    ra, rb = os.path.realpath(a), os.path.realpath(b)
    if ra == rb:
        return True
    try:
        return os.path.samefile(a, b)
    except OSError:
        return False


def inside(path, directory) -> bool:
    rp, rd = os.path.realpath(path), os.path.realpath(directory)
    return rp == rd or rp.startswith(rd + os.sep)


def _pairs(items):
    return [(label, os.fspath(p)) for label, p in items if p]


def problem(cmd, outputs, inputs) -> str:
    """'' when no output of `cmd` is one of its inputs or another output; else the message to
    stop with (prefixed "<cmd>: " unless cmd is empty). `outputs` and `inputs`: (label, path) pairs; a None or empty path is skipped."""
    outs, ins = _pairs(outputs), _pairs(inputs)
    pre = f"{cmd}: " if cmd else ""
    for i, (ol, op) in enumerate(outs):
        for il, ip in ins:
            if same_file(op, ip):
                how = "" if os.path.abspath(op) == os.path.abspath(ip) else \
                    f" (the same file as {ip})"
                return (f"{pre}refusing to write {ol} {op}: it is this run's input, {il}"
                        f"{how}; nothing was written. Choose another output path.")
        for ol2, op2 in outs[:i]:
            if same_file(op, op2):
                return (f"{pre}refusing to write {ol} {op}: it is also this run's {ol2} "
                        f"({op2}); nothing was written. Choose different output paths.")
    return ""


def ranges_inputs(ranges_path) -> list:
    """The files a ranges file brings in: the model table, and the fit file of a fitted ranges
    file (`[fit] file`, from the repository root; FIT_TOML when set). A ranges file that does
    not parse brings none (the command reports that itself)."""
    out = [("the model table", MODELS)]
    env = os.environ.get("FIT_TOML")
    if env:
        out.append(("the fit file (FIT_TOML)", env))
    try:
        import tomllib
        with open(ranges_path, "rb") as f:
            fit = tomllib.load(f).get("fit")
        if isinstance(fit, dict) and isinstance(fit.get("file"), str):
            out.append(("the fit file ([fit] file of the ranges file)", ROOT / fit["file"]))
    except (OSError, ValueError):
        pass
    return out


HEADER_PATH = re.compile(r"^(netlist|ranges|models|fit): (\S+) sha256 [0-9a-f]{64}", re.M)


def header_inputs(module_path) -> list:
    """The files a generated module's header names (netlist, ranges, models, fit), resolved
    as the generator resolves them (from the repository root, percent-decoded)."""
    try:
        with open(module_path, encoding="utf-8") as f:
            head = f.read(8192)
    except (OSError, UnicodeDecodeError):
        return []
    end = head.find("-/")
    out = []
    for m in HEADER_PATH.finditer(head[:end] if end >= 0 else head):
        q = pathlib.Path(urllib.parse.unquote(m.group(2)))
        out.append((f"the {m.group(1)} file its header names", q if q.is_absolute() else ROOT / q))
    return out


def prove_problem(a) -> str:
    """`prove`'s outputs against its inputs (also `--tighten`, `--regenerate`, `--work`)."""
    if a.check:
        return ""
    if a.regenerate:
        return problem("", [("the module (--regenerate)", a.regenerate)],
                       header_inputs(a.regenerate))
    ins = [("the netlist", a.netlist), ("the ranges file", a.ranges),
           ("the certificate (--cert)", a.cert),
           ("the certificate's claim (<cert>.claim.json)", a.cert + ".claim.json" if a.cert else None),
           ("the stability cover (--stab-cover)", getattr(a, "stab_cover", None))]
    ins += ranges_inputs(a.ranges)
    outs = [("the module (-o)", a.out)]
    if a.tighten:
        src = pathlib.Path(a.ranges)
        outs.append(("the tightened ranges file (--write-ranges)", a.write_ranges) if
                    a.write_ranges else
                    ("the tightened ranges file", src.with_name(src.stem + ".tight.toml")))
    if a.work:                       # with --cert no search runs and no cert.json is written
        if not a.cert:
            outs.append(("the search certificate (--work)", os.path.join(a.work, "cert.json")))
        outs.append(("the claim (--work)", os.path.join(a.work, "claim.json")))
    return problem("", outs, ins)             # prove.fail prefixes "prove: "


def search_outputs(out, log=None) -> list:
    """Everything `cli search -o OUT [--log LOG]` writes."""
    if not out:
        return [("the log (--log)", log)]
    return [("the certificate (-o)", out), ("the claim", out + ".claim.json"),
            ("the pending claim", out + ".claim.json.pending"),
            ("the checkpoint directory", os.path.abspath(out) + ".parts"),
            ("the log (--log)", log)]
