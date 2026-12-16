"""Client of the Lean checker executable: NetCheck compiled to a program, the gate of the
search and of `prove` for the routes that name it. The Python integer check (check.py) is not a
gate on this path; the float twin stays as an untrusted pre-filter that decides which leaves
are worth sending.

Three different things:
  build command   `lake build netcheck` (in the repository root; again after any change under
                  NetCheck/ or NetCheckExe/: a binary that is not what the current sources build
                  is refused)
  executable      the file that build writes, `.lake/build/bin/netcheck`. This client starts the
                  path in the environment variable NETCHECK_EXE (or the `exe` argument) and
                  nothing else; it does not look in `.lake` for it. Before the first use in a
                  process it runs `lake build netcheck --no-build` in the binary's package
                  (exe_current): lake compares the content hashes in its trace files, and any
                  answer but "current" refuses the binary.
                  The `analog` wrapper sets NETCHECK_EXE to this tree's build. The program needs
                  `lean` on PATH when it runs (it loads the project's compiled files).
  who needs it    under ANALOG_GATE=lean (the default): the search and the cover of `prove` for
                  the (device model, kind) rows of routing.py whose gate is "lean" (LEAF, CERT),
                  and every command that writes a theorem module, once, just before the write
                  (EVAL, `gate_before_write`: prove, states, states3, confine, dead). It is
                  the only gate (ANALOG_GATE=python-reference is refused, exit 7).
There is no fallback: a step that names the executable raises LeanExeError without it.

Protocol (one resident process, requests answered in order, one reply line each):

    request := OP ARGS... NBYTES "\\n" PAYLOAD[NBYTES]
    reply   := "ok" [WINDOWS] | "fail" [STAGE] | "err" MESSAGE   (one line, "\\n"-terminated)

    CIRCUIT <name> NBYTES   payload: Lean source (UTF-8) inside `namespace <name>` defining
                            `netlist : NetCheck.Netlist n r nx`, `ranges : NetCheck.Ranges nx`,
                            `spec : NetCheck.Spec n` and, with a gain spec, `gainSpec`; the
                            same text `prove` writes into the theorem module (vectors.lean_inputs,
                            lean_spec, lean_gain). Sets the circuit of later requests.
    LEAF [P]dc|[P]gain NBYTES  (P: the device model's prefix, model_gate; "" for the reference)
                            payload: "B" then 2·m integers (lo hi of each parameter, fixed point
                            at D), then a one-leaf certificate text (NC1 for dc, NC2 for gain).
                            The exe runs NetCheck.checkLeaf / checkGLeaf (or the device model's
                            variant) on that box. WINDOWS of an ok: 2·n integers, the node
                            windows lo hi over the tube in node order (fixed point at D), the
                            values the claim is made of. STAGE of a fail: the first false
                            conjunct, one of structure region contraction self-map spec claim
                            gain.
    CERT nc1|nc2 NBYTES     payload: a whole certificate text. The exe runs checkCert /
                            checkGCert (or the device model's variant) over the circuit's ranges
                            and spec.
    QUIT 0                  no reply; the process exits.

During the search the claim is not known yet, so the circuit's spec is the search spec
(`search_claim`): every window the whole real line clipped to ±10^6 V and every radius 0.
checkLeaf does not run specSignsOk, so radius 0 is accepted there; `prove` then sends CERT
with the real claim."""
from __future__ import annotations

import os
import select
import subprocess
import time
from fractions import Fraction

from . import check, vectors


class LeanExeError(RuntimeError):
    pass


STAGES = ("structure", "region", "contraction", "self-map", "spec", "offset", "claim", "gain")
WIDE = Fraction(10 ** 6)


def exe_path(exe=None) -> str:
    p = exe or os.environ.get("NETCHECK_EXE")
    if not p:
        raise LeanExeError("no Lean checker executable: set NETCHECK_EXE to the program that "
                           "`lake build netcheck` writes (.lake/build/bin/netcheck); "
                           "the Python integer check is not a gate")
    if not os.access(p, os.X_OK):
        raise LeanExeError(f"NETCHECK_EXE={p!r} is not an executable file")
    why = exe_current(p)
    if why:
        raise LeanExeError(f"NETCHECK_EXE={p!r}: {why}")
    return p


_CURRENT = {}          # realpath of a binary found current -> "" (once per process)


def _packages_absent(root) -> str:
    """The refusal when `lake` at `root` would fetch packages from the network (lakeguard's
    rule): a package of lake-manifest.json without its directory under .lake/packages, or no
    manifest while the lakefile requires packages. "" when lake may run there."""
    import json
    from . import lakeguard
    man = os.path.join(root, "lake-manifest.json")
    if os.path.exists(man):
        try:
            names = [q["name"] for q in json.load(open(man))["packages"]]
        except (OSError, ValueError, KeyError, TypeError):
            return f"{lakeguard.MESSAGE} (unreadable {man})"
        missing = [n for n in names
                   if not os.path.isdir(os.path.join(root, ".lake", "packages", n))]
    else:
        lf = [os.path.join(root, f) for f in ("lakefile.lean", "lakefile.toml")]
        req = any("require" in open(f).read() for f in lf if os.path.exists(f))
        missing = ["(packages the lakefile requires; no lake-manifest.json)"] if req else []
    if missing:
        return (f"{lakeguard.MESSAGE} (missing under {root}/.lake/packages: "
                f"{', '.join(missing)}); whether the binary is current cannot be asked")
    return ""


def exe_current(exe) -> str:
    """"" when the binary is current with the sources it is built from, else the reason. The
    rule is lake's own, by content: `lake build <exe> --no-build` in the package the binary
    belongs to (<root>/.lake/build/bin/<exe>, a lakefile in <root>) exits 0 when every input
    hash in lake's trace files matches (sources, oleans, objects, the link), 3 when a build is
    needed. No mtime is compared: a checkout or rebase that rewrites a file's mtime with the
    same content is current; a one-byte source change is not. A binary outside a lake package
    is refused unless NETCHECK_EXE_UNCHECKED=1 (the tests' stub checker; acceptance and
    `./analog doctor` refuse to run with it set). lake is never started where it would fetch
    packages (a tree without .lake/packages): that is a refusal too."""
    real = os.path.realpath(exe)
    if real in _CURRENT:
        return _CURRENT[real]
    if os.environ.get("NETCHECK_EXE_UNCHECKED") == "1":
        return ""
    bindir = os.path.dirname(real)
    root = os.path.normpath(os.path.join(bindir, os.pardir, os.pardir, os.pardir))
    parts = bindir.split(os.sep)
    if (parts[-3:] != [".lake", "build", "bin"]
            or not any(os.path.exists(os.path.join(root, f))
                       for f in ("lakefile.lean", "lakefile.toml"))):
        return ("not inside a lake package's .lake/build/bin: whether it is current with its "
                "sources cannot be checked (build it with `lake build netcheck` and point "
                "NETCHECK_EXE at .lake/build/bin/netcheck)")
    why = _packages_absent(root)
    if why:
        return why
    import shutil
    lake = (os.environ.get("LAKE") or shutil.which("lake")
            or os.path.expanduser(os.path.join("~", ".elan", "bin", "lake")))
    try:
        r = subprocess.run([lake, "build", os.path.basename(real), "--no-build"], cwd=root,
                           capture_output=True, text=True, timeout=600)
    except (OSError, subprocess.TimeoutExpired) as e:
        return f"cannot ask lake whether it is current ({lake} build --no-build in {root}): {e}"
    if r.returncode == 0:
        _CURRENT[real] = ""
        return ""
    tail = " ".join((r.stdout + r.stderr).split())[-300:]
    if r.returncode == 3:
        return (f"out of date with its sources (lake: {tail}): rebuild it with "
                f"`lake build {os.path.basename(real)}` in {root}")
    return f"lake could not tell whether it is current (exit {r.returncode}: {tail})"


def search_claim(net, rg=None) -> check.Claim:
    """The spec of the search: windows [−10^6, 10^6] V, radii 0 (no claim yet); radii keyed
    by the unknowns (with [solve] the free source replaces the forced node)."""
    lo, hi = (-WIDE.numerator, WIDE.denominator), (WIDE.numerator, WIDE.denominator)
    names = check.unknown_names(net, rg) if rg is not None else list(net.nodes)
    return check.Claim(windows={nd: (lo, hi) for nd in net.nodes},
                       isolation={nd: (0, 1) for nd in names})


def model_gate(rg):
    """The device model's hooks for the executable: its `LEAN_GATE` dict, or {} for the
    reference model. Keys: "prefix" (kind prefix, e.g. "pvt-" so LEAF pvt-dc / CERT pvt-nc2
    reach the model's checker, such as the PVT-box checkLeaf/checkGCertC) and "source" (a
    function (net, rg) -> extra Lean definitions of the circuit, such as `fits`)."""
    from . import devmodels
    dm = devmodels.get(getattr(rg, "device_model", devmodels.DEFAULT))
    return getattr(dm, "LEAN_GATE", {}) or {}


def circuit_source(net, rg, claim) -> str:
    """The Lean source of the circuit's inputs, exactly as the theorem module writes them.
    With [solve] (forced, spec §12): the spec's radii in node order (forced.claim_by_node),
    `gainSpec` and `solveSpec` as `prove` writes them. With [spec.offset]: the difference
    windows `wins`, as the DC module with them writes it."""
    if rg.solve is not None:
        from . import forced, prove
        return "\n\n".join([vectors.lean_inputs(net, rg),
                             vectors.lean_spec("spec", net, rg,
                                               forced.claim_by_node(net, rg, claim)),
                             prove.lean_gain_spec(net, rg).strip("\n"),
                             prove.lean_solve_spec(net, rg).strip("\n")]) + "\n"
    parts = [vectors.lean_inputs(net, rg, diodes=bool(net.diodes)),
             vectors.lean_spec("spec", net, rg, claim)]
    if getattr(rg, "offset", None) is not None:     # LEAF xwdc / CERT xwnc1: `wins` (§16.8)
        parts.append(vectors.lean_wins("wins", net, rg).strip("\n"))
    if rg.gain is not None:
        parts.append(vectors.lean_gain("gainSpec", net, rg))
    parts += [x.strip("\n") for x in freq_specs(net, rg)]
    extra = model_gate(rg).get("source")
    if extra is not None:
        parts.append(extra(net, rg).strip("\n"))
    return "\n\n".join(parts) + "\n"


def freq_specs(net, rg) -> list:
    """The specs the stability, bandwidth, UGF, PM and crossover modules define after `spec`
    and `gainSpec`, as they write them: stabSpec (and bwSpec) for [spec.stab]; ugfSpec, pmSpec,
    xSpec for [spec.ugf], [spec.pm], [spec.xover]."""
    if getattr(rg, "stab", None) is not None:
        from . import stab_emit
        return [stab_emit.lean_stab_spec(rg)] + (
            [stab_emit.lean_bw_spec(net, rg)] if getattr(rg, "bw", None) is not None else [])
    out = []
    if rg.ugf is None and rg.pm is None and getattr(rg, "xover", None) is None:
        return out                      # prove pulls in the search (numpy): `cli check` needs none
    from . import prove
    if rg.ugf is not None:
        out.append(prove.lean_ugf_spec(rg))
    if rg.pm is not None:
        out.append(prove.lean_pm_spec(rg))
    if getattr(rg, "xover", None) is not None:
        out.append(prove.lean_x_spec(rg))
    return out


def _row(net, rg):
    from . import routing
    return routing.table_route(net, rg), (rg.device_model, routing.kind_of(net, rg))


def leaf_kind(net, rg, has_gain: bool) -> str:
    """The LEAF kind of this circuit's leaves: the one routing.py's table names for (device
    model, kind). A circuit the table does not send to the executable has none (LeanExeError):
    this client builds no request for it, whoever calls."""
    r, key = _row(net, rg)
    if r.leaf is None:
        raise LeanExeError(f"no LEAF kind for device model {key[0]!r}, kind {key[1]!r}: "
                           "routing.py sends it to the Python reference, not the executable")
    if (r.leaf.endswith("gain") or r.leaf == "forced") != bool(has_gain):   # NC3: gain leaves
        raise LeanExeError(f"device model {key[0]!r}, kind {key[1]!r}: the route's LEAF kind is "
                           f"{r.leaf!r} but the leaf {'has' if has_gain else 'has no'} gain data")
    return r.leaf


def cert_kind(net, rg) -> str:
    """The CERT kind of this circuit's certificate, from routing.py's table (as leaf_kind)."""
    r, key = _row(net, rg)
    if r.cert is None:
        raise LeanExeError(f"no CERT kind for device model {key[0]!r}, kind {key[1]!r}: "
                           "routing.py sends it to the Python reference, not the executable")
    return r.cert


def leaf_payload(net, rg, box, leaf) -> tuple:
    """(kind, payload) of one leaf: its box and a one-leaf certificate text."""
    kind = leaf_kind(net, rg, leaf.gain is not None)
    toks = ["B"]
    for lo, hi in box:
        toks += [str(int(lo)), str(int(hi))]
    if kind == "forced":
        text = vectors.to_lean_forced_text({"leaf": leaf}, net, rg)
    elif kind.endswith("gain"):
        text = vectors.to_lean_gain_text({"leaf": leaf}, net, rg)
    else:
        text = vectors.to_lean_text({"leaf": leaf}, net, rg)
    return kind, " ".join(toks) + "\n" + text


# Request deadlines (seconds): a base by operation plus a rate per MB of payload, so that a
# whole certificate gets time in proportion to its size (the process-box gain CERT took 81 min);
# always finite. NETCHECK_DEADLINE=<s> replaces the formula by a fixed deadline for every
# request; NETCHECK_DEADLINE_PER_MB=<s> replaces the per-MB rate.
DEADLINE_BASE = {"CIRCUIT": 900, "LEAF": 900, "CERT": 7200, "EVAL": 7200}
DEADLINE_PER_MB = 3600


def _env_seconds(name):
    v = os.environ.get(name)
    if v is None or v == "":
        return None
    try:
        x = float(v)
    except ValueError:
        raise LeanExeError(f"{name}={v!r}: a number of seconds") from None
    if not (0 < x < float("inf")):
        raise LeanExeError(f"{name}={v!r}: must be positive and finite (no request waits "
                           "forever)")
    return x


def deadline(op: str, nbytes: int, fixed=None) -> float:
    """Seconds a request may take before the checker is killed: `fixed` (a LeanChecker's
    timeout) or NETCHECK_DEADLINE if set, else DEADLINE_BASE[op] + rate × payload MB."""
    for x in (fixed, _env_seconds("NETCHECK_DEADLINE")):
        if x is not None:
            if not (0 < x < float("inf")):
                raise LeanExeError(f"deadline {x!r}: must be positive and finite")
            return float(x)
    rate = _env_seconds("NETCHECK_DEADLINE_PER_MB") or DEADLINE_PER_MB
    return DEADLINE_BASE.get(op, max(DEADLINE_BASE.values())) + rate * nbytes / 1e6


class LeanChecker:
    """One resident checker process for one circuit. Use as a context manager or call close().
    Every request has a deadline (`deadline`; `timeout` fixes it in seconds): past it the
    process is killed and the request reported by number, operation and size."""

    def __init__(self, net, rg, claim=None, exe=None, name="Circuit", timeout=None):
        self.net, self.rg = net, rg
        cert_kind(net, rg)              # refuses a circuit routing.py does not send here
        self.exe = exe_path(exe)
        self.timeout = timeout
        self.calls = 0
        self.sent = 0                   # request number (1-based) of the last request sent
        self._start()
        self.load(circuit_source(net, rg, claim if claim is not None else search_claim(net, rg)),
                  name)

    @classmethod
    def from_source(cls, src: str, name="Circuit", exe=None, timeout=None):
        """A checker on a circuit source the caller wrote (the dead-state candidates: netlist,
        ranges and `cand`); no routing row, the caller names the CERT kind."""
        self = cls.__new__(cls)
        self.net = self.rg = None
        self.exe = exe_path(exe)
        self.timeout = timeout
        self.calls = self.sent = 0
        self._start()
        self.load(src, name)
        return self

    def _start(self):
        self.proc = subprocess.Popen([self.exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE)

    def load(self, src: str, name="Circuit"):
        """CIRCUIT: the circuit the following requests are about (replaces the current one)."""
        r = self._ask(f"CIRCUIT {name}", src)
        if r[0] != "ok":
            self.close()
            raise LeanExeError(f"the Lean checker rejected the circuit: {' '.join(r)}")

    def _ask(self, head: str, payload: str) -> list:
        data = payload.encode()
        self.sent += 1
        op = head.split()[0]
        limit = deadline(op, len(data), self.timeout)
        try:
            self.proc.stdin.write(f"{head} {len(data)}\n".encode() + data)
            self.proc.stdin.flush()
            line = self._readline(time.monotonic() + limit)
        except (BrokenPipeError, OSError) as e:
            raise LeanExeError(f"the Lean checker died: {e}; {self._stderr()}") from e
        if line is None:
            self.proc.kill()
            self.proc.wait()
            raise LeanExeError(f"request #{self.sent} ({head}, {len(data)} bytes): no reply "
                               f"within its deadline of {limit:.0f} s; the checker process was "
                               "killed (NETCHECK_DEADLINE / NETCHECK_DEADLINE_PER_MB set it)")
        if not line:
            try:                        # let it exit, so that its exit code and stderr are known
                self.proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
            raise LeanExeError(f"the Lean checker closed its output (exit "
                               f"{self.proc.poll()}); {self._stderr()}")
        r = line.decode().split()
        if not r or r[0] not in ("ok", "fail", "err"):
            raise LeanExeError(f"unreadable reply from the Lean checker: {line[:200]!r}")
        if r[0] == "err":
            raise LeanExeError("the Lean checker reported an error: " + " ".join(r[1:]))
        self.calls += 1
        return r

    def _readline(self, until: float):
        """One reply line from the checker, or None when `until` (monotonic) passes first; b""
        when it closes its output."""
        fd = self.proc.stdout.fileno()
        buf = bytearray()
        while True:
            left = until - time.monotonic()
            if left <= 0:
                return None
            r, _, _ = select.select([fd], [], [], min(left, 60.0))
            if not r:
                continue
            chunk = os.read(fd, 65536)
            if not chunk:
                return bytes(buf)
            buf += chunk
            if b"\n" in buf:
                return bytes(buf[:buf.index(b"\n") + 1])

    def _stderr(self) -> str:
        try:
            if self.proc.poll() is not None:
                return self.proc.stderr.read().decode(errors="replace")[-500:]
        except OSError:
            pass
        return ""

    def check_leaf(self, box, leaf) -> tuple:
        """(ok, stage, windows) of the Lean leaf check on `box`: stage None when ok, else one
        of STAGES ("unknown" when the exe names none); windows {node: (lo, hi)} from the exe's
        ok reply, None when it sends none."""
        kind, payload = leaf_payload(self.net, self.rg, box, leaf)
        r = self._ask(f"LEAF {kind}", payload)
        if r[0] == "ok":
            n = len(self.net.nodes)
            if len(r) == 1:
                return True, None, None
            if len(r) != 1 + 2 * n:
                raise LeanExeError(f"ok reply with {len(r) - 1} window values, expected {2 * n}")
            v = [int(x) for x in r[1:]]
            return True, None, {nd: (v[2 * i], v[2 * i + 1]) for i, nd in enumerate(self.net.nodes)}
        stage = r[1] if len(r) > 1 else "unknown"
        return False, stage if stage in STAGES else "unknown", None

    def check_leaf_text(self, kind: str, box, text: str) -> tuple:
        """(ok, stage) of LEAF `kind` on `box` with a one-leaf certificate `text` the caller
        wrote (the kinds whose leaf carries more than the DC/gain data: stab's Y, the states
        and confinement leaves). No windows: these kinds send none."""
        toks = ["B"]
        for lo, hi in box:
            toks += [str(int(lo)), str(int(hi))]
        r = self._ask(f"LEAF {kind}", " ".join(toks) + "\n" + text)
        if r[0] == "ok":
            return True, None
        stage = r[1] if len(r) > 1 else "unknown"
        return False, stage

    def check_cert(self, text: str, kind: str = "nc1") -> bool:
        """The Lean verdict on a whole certificate text over the circuit's ranges and spec."""
        return self._ask(f"CERT {kind}", text)[0] == "ok"

    def close(self):
        if self.proc.poll() is None:
            try:
                self.proc.stdin.write(b"QUIT 0\n")
                self.proc.stdin.flush()
                self.proc.stdin.close()
                self.proc.wait(timeout=5)
            except (OSError, subprocess.TimeoutExpired):
                self.proc.kill()
                self.proc.wait()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


def leaf_result(net, ok, stage, windows, leaf, rg=None) -> "check.LeafResult":
    """A LeafResult carrying only what the Lean gate decides (ok, failed stage) and the values
    the claim is made of: the exe's node windows and the isolation radii η·w_i (leaf data)."""
    en, ed = check.ETA
    # keyed by the unknowns: with [solve], index o is the free source (spec §12.6)
    names = check.unknown_names(net, rg) if rg is not None else list(net.nodes)
    iso = {nd: leaf.w[i] * en // ed for i, nd in enumerate(names)}
    return check.LeafResult(ok=ok, reason="" if ok else f"Lean checker: {stage}",
                            failed="" if ok else stage, windows=windows or {}, isolation=iso)


def lean_cover(gate: LeanChecker, net, rg, tree, base=None, progress=None):
    """Every leaf of a cover tree through the Lean gate (boxes from the tree's splits): a
    CoverResult whose ok is the conjunction of the Lean verdicts and whose windows and
    isolation are the exe's. Not a certificate check by itself: `prove` and the search send
    the whole certificate with its claim (check_cert) for the verdict that counts."""
    from . import cert
    cr = check.CoverResult(ok=True)
    k = 0                       # progress(k): called after every leaf with the number so far
    for path, box, leaf in cert.iter_leaves(rg, tree, check.root_box(net, rg), "", base):
        k += 1
        if progress is not None:
            progress(k - 1)
        if box is None:
            cr.ok = False
            cr.failures.append((path, leaf))
            continue
        lf = check.Leaf(box=box, c0=leaf.c0, S=leaf.S, C=leaf.C, w=leaf.w, regions=leaf.regions,
                        gain=leaf.gain)
        ok, stage, win = gate.check_leaf(box, lf)
        if not ok:
            cr.ok = False
            cr.leaves += 1
            cr.failures.append((path, f"Lean checker: {stage}"))
            continue
        if win is None:
            cr.ok = False
            cr.failures.append((path, "Lean checker sent no windows (needed for the claim)"))
        check.merge_leaf_result(cr, leaf_result(net, True, None, win, lf, rg))
    if progress is not None:
        progress(k)
    return cr


def cover_for_claim(net, rg, tree, base=None, progress=None):
    """The cover result a claim is built from: every leaf through the executable (lean_cover);
    a checker failure is a failed cover, never a fallback."""
    try:
        with LeanChecker(net, rg) as g:
            return lean_cover(g, net, rg, tree, base, progress)
    except LeanExeError as e:
        res = check.CoverResult(ok=False)
        res.failures.append(("", f"Lean checker: {e}"))
        return res


def cert_text(tree, net, rg, base=None) -> tuple:
    """(kind, text) of a whole certificate for CERT."""
    kind = cert_kind(net, rg)
    if kind.endswith("nc3"):
        return kind, vectors.to_lean_forced_text(tree, net, rg, base)
    if kind.endswith("nc2"):
        return kind, vectors.to_lean_gain_text(tree, net, rg, base)
    return kind, vectors.to_lean_text(tree, net, rg, base)


# ------------------------------------------------------------------ EVAL: a whole module's verdict

import re as _re

_CHECKED = _re.compile(r"^theorem (\w*checked\w*) : (.+?) = true :=", _re.M | _re.S)


class ModuleGateError(ValueError):
    pass


def _blocks(text):
    """Top-level blocks of a Lean module body (split at blank lines), doc comments attached."""
    return [b for b in _re.split(r"\n\s*\n", text) if b.strip()]


def module_defs(text: str) -> tuple:
    """(namespace, NetCheck import lines, cert-module imports, the definitions) of a generated
    module: every top-level `def` block (with its doc comment) inside its namespace; theorems,
    the header comment and non-NetCheck imports are dropped."""
    m = _re.search(r"^namespace (\S+)\s*$", text, _re.M)
    if not m:
        raise ModuleGateError("no namespace line")
    ns = m.group(1)
    imports = _re.findall(r"^import (\S+)\s*$", text[:m.start()], _re.M)
    nc = [i for i in imports if i == "NetCheck" or i.startswith("NetCheck.")]
    certs = [i for i in imports if i.startswith("AnalogLeanCerts.")]
    body = text[m.end():]
    end = _re.search(rf"^end {_re.escape(ns)}\s*$", body, _re.M)
    body = body[:end.start()] if end else body
    defs = []
    for b in _blocks(body):
        core = _re.sub(r"\A\s*/--.*?-/\s*", "", b, flags=_re.S).lstrip()
        if _re.match(r"def ", core):       # generated modules have no other top-level command
            defs.append(b.strip("\n"))
    return ns, nc, certs, "\n\n".join(defs)


def module_gate(text: str, resolve=None, imported_checks=True) -> tuple:
    """(name, payload) of EVAL for a generated module: the NetCheck imports, the definitions of
    any cert module it imports (each in its own namespace; `resolve(module) -> text`), its own
    definitions, and `def gateVerdict : Bool :=` the conjunction of the left-hand sides of its
    `…checked… : E = true` theorems, the expressions its native_decide / decide evaluate."""
    ns, nc, certs, defs = module_defs(text)
    checks = [e.strip() for _, e in _CHECKED.findall(text)]
    if not checks:
        raise ModuleGateError(f"{ns}: no `…checked : … = true` theorem")
    pre, subs = [], []
    imports = list(nc)
    seen = set()

    def include(c):                     # imported cert modules, dependencies first, once each
        if c in seen:
            return
        seen.add(c)
        if resolve is None:
            raise ModuleGateError(f"{ns} imports {c}: no resolver for cert modules")
        t2 = resolve(c)
        ns2, nc2, certs2, defs2 = module_defs(t2)
        for c2 in certs2:
            include(c2)
        imports.extend(i for i in nc2 if i not in imports)
        chk2 = [e.strip() for _, e in _CHECKED.findall(t2)]
        v2 = ""
        same = ns2 == ns                # a shard part: the main module's own namespace
        if chk2 and imported_checks:    # an imported module's own checks (shards: the parts)
            k = len(subs)               # shards share their namespace: one name per module
            v2 = (f"\n\ndef gateVerdict_{k} : Bool :=\n  "
                  + " &&\n  ".join(f"({e})" for e in chk2))
            subs.append(f"gateVerdict_{k}" if same else f"{ns2}.gateVerdict_{k}")
        # the executable elaborates the payload inside `namespace ns`: another module's
        # definitions go in `namespace ns2` there (ns.ns2.x, which `ns2.x` names from ns); a
        # part's are ns's own and stay unwrapped (a nested ns.ns.x would hide them)
        pre.append(f"{defs2}{v2}" if same else f"namespace {ns2}\n\n{defs2}{v2}\n\nend {ns2}")
    for c in certs:
        include(c)
    verdict = "def gateVerdict : Bool :=\n  " + " &&\n  ".join(
        [f"({e})" for e in checks] + subs)
    # a --kernel module's tree literal nests one constructor per node, past the default
    # elaboration depth (512); the limit changes no value, only how deep the elaborator may go
    payload = ("\n".join(f"import {i}" for i in imports) + "\n\n"
               + "set_option maxRecDepth 100000\n\n"
               + "\n\n".join(pre + [defs, verdict]) + "\n")
    return ns, payload


class ModuleVerdict:
    """The verdict on a certificate text the Python checker used to re-check (states, confine):
    the Lean checker's EVAL of the module that states it (`gate_before_write`, nothing written);
    the fields a caller prints: ok, failed, reason, path, leaves, xnodes (counted on the parsed
    tree, not checked)."""

    def __init__(self, why, tree=None):
        self.ok = not why
        self.failed, self.reason, self.path = ("" if not why else "Lean checker"), why, ""
        self.leaves, self.xnodes = _param_leaves(tree), _xcount(tree)


def _param_leaves(t):
    if not isinstance(t, dict):
        return 0
    if "split" in t and isinstance(t["split"], dict) and "param" in t["split"]:
        return _param_leaves(t["lo"]) + _param_leaves(t["hi"])
    return 1


def _xcount(t):
    if isinstance(t, dict):
        own = 1 if ("inside" in t or "excl" in t or (isinstance(t.get("split"), dict)
                                                      and "node" in t["split"])) else 0
        return own + sum(_xcount(v) for v in t.values())
    if isinstance(t, (list, tuple)):
        return sum(_xcount(v) for v in t)
    return 0


def module_verdict(mod: str, tree=None) -> ModuleVerdict:
    return ModuleVerdict(gate_before_write(mod, log=lambda *_: None), tree)


def resolve_cert_module(root):
    def r(mod):
        p = os.path.join(root, *mod.split(".")) + ".lean"
        with open(p, encoding="utf-8") as f:
            return f.read()
    return r


def eval_module(text: str, resolve=None, exe=None, imported_checks=True) -> bool:
    """The Lean checker's verdict on a whole generated module (EVAL): its checked theorems'
    expressions evaluated by compiled code, before the module is written. With
    imported_checks=False the imported cert modules' own checks are left out (their
    definitions stay): the caller evaluates each of those modules by itself."""
    name, payload = module_gate(text, resolve, imported_checks)
    data = payload.encode()
    p = subprocess.Popen([exe_path(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE)
    limit = deadline("EVAL", len(data))
    try:
        out, err = p.communicate(f"EVAL {name} {len(data)}\n".encode() + data + b"QUIT 0\n",
                                 timeout=limit)
    except subprocess.TimeoutExpired:
        p.kill()
        p.wait()
        raise LeanExeError(f"EVAL {name} ({len(data)} bytes): no reply within its deadline of "
                           f"{limit:.0f} s; the checker process was killed (NETCHECK_DEADLINE / "
                           "NETCHECK_DEADLINE_PER_MB set it)") from None
    except OSError as e:
        raise LeanExeError(f"the Lean checker died: {e}") from e
    line = out.decode().split("\n", 1)[0].split()
    if not line:
        raise LeanExeError(f"no reply to EVAL (exit {p.returncode}): "
                           f"{err.decode(errors='replace')[-500:]}")
    if line[0] == "err":
        raise LeanExeError("the Lean checker reported an error: " + " ".join(line[1:]))
    if line[0] not in ("ok", "fail"):
        raise LeanExeError(f"unreadable reply to EVAL: {line[:5]}")
    return line[0] == "ok"


REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def gate_before_write(text: str, pending=None, log=print, jobs=1) -> str:
    """The Lean gate on a generated module before it is written: "" when the Lean checker's
    EVAL of the module's checked expressions is ok (or the gate is the Python reference, which
    says so), else the reason. `pending`: {module name: text} of cert modules written in the
    same run (a sharded module's parts), resolved before the repository's files.

    Every imported cert module that states checks of its own (a sharded module's Base and
    parts, a dead module's DC module) gets its own EVAL, `jobs` at a time, and the module's
    EVAL then leaves their checks out: one process evaluating all 497 shards of
    BetaMultStartupPdStates ran past 40 min, one part takes under a minute."""
    base = resolve_cert_module(REPO)

    def resolve(mod):
        if pending and mod in pending:
            return pending[mod]
        return base(mod)
    try:
        subs, seen = [], set()

        def walk(t):
            for c in module_defs(t)[2]:
                if c not in seen:
                    seen.add(c)
                    t2 = resolve(c)
                    walk(t2)
                    if _CHECKED.search(t2):
                        subs.append((c, t2))
        walk(text)
        bad = []
        if subs:
            from concurrent.futures import ThreadPoolExecutor
            with ThreadPoolExecutor(max(1, min(jobs, len(subs)))) as pool:
                oks = list(pool.map(lambda ct: eval_module(ct[1], resolve, imported_checks=False),
                                    subs))
            bad = [c for (c, _), ok in zip(subs, oks) if not ok]
        ok = not bad and eval_module(text, resolve, imported_checks=False)
    except (LeanExeError, ModuleGateError, OSError) as e:
        return f"Lean checker: {e}"
    if not ok:
        return ("Lean checker: the module's checked expressions evaluate to false (EVAL"
                + (f" of {', '.join(bad[:5])}" if bad else "") + ")")
    log("  gate: Lean checker EVAL of the module's checked expressions: ok"
        + (f" ({len(subs)} imported cert modules evaluated each by itself)" if subs else ""))
    return ""
