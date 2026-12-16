"""Lean modules for a sharded states v3 certificate (spec §14.15, §14.15.8):
`cli states3 … --lean AnalogLeanCerts/<Name>.lean`.

A certificate too large for one `native_decide` is split at the top of its parameter tree: the
**skeleton** (`NSS` text: splits only, `Z` for a shard) and one `NS3` text per **shard**, checked
on its own parameter box. The emitter writes

* `AnalogLeanCerts/<Name>/Base.lean`: `netlist`, `ranges`, `box`, `windows` (the statement
  values), `skel : String`, `pboxes : List NetCheck.Box` (the shards' boxes in the skeleton's
  prefix order) and `skchecked` (`native_decide` of `NetCheck.checkSSkel3`);
* `AnalogLeanCerts/<Name>/Part<j>.lean` (j = 0, 1, …): consecutive shards, each `scert_k :
  String` and `schecked_k` (`native_decide` of `NetCheck.checkSShardAt3 … pboxes k scert_k`);
  a part holds shards up to `max_bytes` of certificate text (one shard per part if larger), so
  each part is one Lean process of bounded size;
* `AnalogLeanCerts/<Name>.lean` (final): the shard lists `ss_k` (`scert_k :: ss_(k+1)`), the
  joins `joined_k` (`NetCheck.JoinStates3.cons schecked_k joined_(k+1)`, no evaluation), and the
  theorems `states : Net.AllStates …` (by `NetSound.States.checkSShards3_sound`, from
  `JoinStates3.shards skchecked lenchecked joined_0`) and `count`.

Every theorem has no binders. The soundness theorems and join lemmas are the constants below.
"""
import hashlib

from . import prove, states_emit, vectors

GENERATOR = "gen/net/states3_emit.py 1"
CMD = "states3 --lean"
MAX_SPLITS = 200                       # NetCheck.Parse.maxSplits
MAX_BYTES = 2_000_000                  # certificate text per part (the 1.9 MB confine module:
                                       # 48 s, 6.7 GB in one Lean process)

IMPORTS_BASE = ("NetCheck", "NetCheck.Dev.States3Shard")
IMPORTS_FINAL = ("AnalogLean.Net.Sound", "AnalogLean.Net.States", "AnalogLean.Net.Sound.States",
                 "AnalogLean.Net.Dev.States3ShardSound")
# NetCheck/Dev/States3Shard.lean (core only)
SKEL_CHECK = "NetCheck.checkSSkel3"
SHARD_CHECK = "NetCheck.checkSShardAt3"
FROM = ("NetCheck.Dev.shardsFrom3 NetCheck.Dev.level1tS NetCheck.Dev.level1t true")
JOIN_NIL = "NetCheck.JoinStates3.nil"
JOIN_CONS = "NetCheck.JoinStates3.cons"
JOIN_ALL = "NetCheck.JoinStates3.shards"
# AnalogLean/Net/Dev/States3ShardSound.lean:
# checkSShards3 N R B W skel pbs ss = true → Net.AllStates N R (boxF n B) (winF n W)
SOUND = "NetSound.States.checkSShards3_sound"


class SkelError(ValueError):
    pass


# ---------------------------------------------------------------- skeleton (mirrors Lean)

def parse_skel(text):
    """The skeleton tree of an `NSS` text: ('Z',) or ('S', dim, cut, lo, hi); SkelError if the
    text is not exactly a skeleton (as `NetCheck.parseSSkel3`)."""
    toks = text.split()
    if not toks or toks[0] != "NSS":
        raise SkelError("skeleton text must start with NSS")
    pos = [1]

    def go(k):
        if pos[0] >= len(toks):
            raise SkelError("skeleton text ends early")
        t = toks[pos[0]]
        pos[0] += 1
        if t == "Z":
            return ("Z",)
        if t == "S":
            if k == 0:
                raise SkelError(f"more than {MAX_SPLITS} splits on a path")
            try:
                dim, cut = int(toks[pos[0]]), int(toks[pos[0] + 1])
            except (IndexError, ValueError):
                raise SkelError("bad split") from None
            if dim < 0 or toks[pos[0]].startswith(("+", "-")):
                raise SkelError("bad split dimension")
            pos[0] += 2
            lo = go(k - 1)
            hi = go(k - 1)
            return ("S", dim, cut, lo, hi)
        raise SkelError(f"unexpected token {t!r} in the skeleton")

    t = go(MAX_SPLITS)
    if pos[0] != len(toks):
        raise SkelError("trailing tokens after the skeleton")
    return t


def skel_boxes(tree, box, k=MAX_SPLITS):
    """The shards' boxes in prefix order (`NetCheck.skelBoxes`), or None."""
    if tree[0] == "Z":
        return [list(box)]
    if k == 0:
        return None
    _, dim, cut, lo, hi = tree
    if not (dim < len(box) and box[dim][0] < cut < box[dim][1]):
        return None
    bl, bh = list(box), list(box)
    bl[dim] = (box[dim][0], cut)
    bh[dim] = (cut, box[dim][1])
    a, b = skel_boxes(lo, bl, k - 1), skel_boxes(hi, bh, k - 1)
    return None if a is None or b is None else a + b


def groups(texts, max_bytes=MAX_BYTES):
    """Consecutive shard indices per part, each at most `max_bytes` of text (a larger shard alone)."""
    out, cur, size = [], [], 0
    for k, t in enumerate(texts):
        if cur and size + len(t) > max_bytes:
            out.append(cur)
            cur, size = [], 0
        cur.append(k)
        size += len(t)
    if cur:
        out.append(cur)
    return out


# ---------------------------------------------------------------- Lean text

def _box_lit(b):
    return "[" + ", ".join(f"({lo}, {hi})" for lo, hi in b) + "]"


def pboxes_lit(pbs):
    return "[" + ",\n   ".join(_box_lit(b) for b in pbs) + "]"


def _head(role, deck_path, rg_path, body, rg):
    return ("/-\n"
            f"Generated by `python -m gen.net.cli {CMD}` ({GENERATOR}). Do not edit; regenerate.\n"
            f"netlist: {prove.relpath(deck_path)} sha256 {prove.sha(deck_path)}\n"
            f"ranges: {prove.relpath(rg_path)} sha256 {prove.sha(rg_path)}\n"
            f"{role}\n"
            + prove.model_header(rg) +
            "spec: docs/net-checker-spec.md §14.15 (states v3), §14.15.8 (sharded check); "
            f"soundness: {SOUND} (AnalogLean/Net/Dev/States3ShardSound.lean)\n"
            "evaluation: `native_decide` per file with the checker interpreted (NetCheck is not "
            "precompiled)\n"
            f"body-sha256: {hashlib.sha256(body.encode()).hexdigest()}\n"
            "-/\n")


def base_body(name, net, rg, B, W, skel, pbs):
    return "\n".join([
        "\n".join(f"import {m}" for m in IMPORTS_BASE) + "\n",
        f"namespace {name}\n",
        vectors.lean_inputs(net, rg),
        "/-- The search box (one interval per free node, volts). -/\n"
        f"def box : List NetCheck.Interval := {states_emit._intervals(B)}\n",
        "/-- The windows, one box per DC state. -/\n"
        "def windows : List (List NetCheck.Interval) :=\n  ["
        + ",\n   ".join(states_emit._intervals(w) for w in W) + "]\n",
        "/-- The skeleton (text format `NSS`, docs/net-checker-spec.md §14.15.8): the parameter "
        "splits above the shards. -/\n"
        f"def skel : String := {vectors.lean_string(vectors.wrap_text(skel.strip()))}\n",
        "/-- The shards' parameter boxes in the skeleton's depth-first order (fixed point, scale "
        "10^12). -/\n"
        f"def pboxes : List NetCheck.Box :=\n  {pboxes_lit(pbs)}\n",
        "/-- The skeleton check passes: the §14.3 items, the splits from the root box, and the "
        "shard boxes are `pboxes` (`native_decide`). -/\n"
        f"theorem skchecked : {SKEL_CHECK} netlist ranges box windows skel pboxes = true := by\n"
        "  native_decide\n",
        f"end {name}\n"])


def part_body(name, ks, texts):
    out = [f"import AnalogLeanCerts.{name}.Base\n", f"namespace {name}\n"]
    for k in ks:
        out += [f"/-- Shard {k}'s certificate (text format `NS3`, docs/net-checker-spec.md §14.15.7), "
                f"checked on `pboxes[{k}]`. -/\n"
                f"def scert_{k} : String := {vectors.lean_string(vectors.wrap_text(texts[k].strip()))}\n",
                f"/-- Shard {k} passes on its box (`native_decide`). -/\n"
                f"theorem schecked_{k} : {SHARD_CHECK} netlist box windows pboxes {k} scert_{k} = true "
                ":= by\n  native_decide\n"]
    out.append(f"end {name}\n")
    return "\n".join(out)


def final_body(name, net, rg, B, W, nparts, K):
    n, nx = len(net.nodes), len(rg.sources)
    out = ["\n".join([f"import AnalogLeanCerts.{name}.Part{j}" for j in range(nparts)]
                     + [f"import {m}" for m in IMPORTS_FINAL]) + "\n",
           f"namespace {name}\n",
           f"/-- The shards from {K} on: none. -/\ndef ss_{K} : List String := []\n"]
    for k in reversed(range(K)):
        out.append(f"def ss_{k} : List String := scert_{k} :: ss_{k + 1}\n")
    out.append(f"theorem joined_{K} : {FROM} netlist box windows pboxes {K} ss_{K} = true :=\n"
               f"  {JOIN_NIL}\n")
    for k in reversed(range(K)):
        out.append(f"theorem joined_{k} : {FROM} netlist box windows pboxes {k} ss_{k} = true :=\n"
                   f"  {JOIN_CONS} schecked_{k} joined_{k + 1}\n")
    # The shard count equals the box count. Checked by kernel evaluation (`decide +kernel`): `rfl`
    # runs into the elaborator's recursion limit from a few hundred shards on.
    out += ["/-- As many shards as parameter boxes. -/\n"
            "theorem lenchecked : (ss_0.length == pboxes.length) = true := by decide +kernel\n",
            f"/-- {states_emit.states_doc(net, rg, B, W)} -/\n"
            f"theorem states :\n    Net.AllStates netlist ranges ({states_emit.BOX_F} {n} box) "
            f"({states_emit.WIN_F} {n} windows) :=\n"
            f"  {SOUND} netlist ranges box windows skel pboxes ss_0\n"
            f"    ({JOIN_ALL} skchecked lenchecked joined_0)\n",
            f"/-- At every parameter point in the ranges the DC solutions with node voltages in the "
            f"search box\nare finitely many, exactly {len(W)}. -/\n"
            f"theorem count :\n    ∀ p : Net.Params {nx}, p.In ranges →\n"
            f"      {{v : Fin {n} → ℝ | Net.InBox ({states_emit.BOX_F} {n} box) v ∧ "
            "Net.IsDCSolution netlist p v}.Finite ∧\n"
            f"      {{v : Fin {n} → ℝ | Net.InBox ({states_emit.BOX_F} {n} box) v ∧ "
            f"Net.IsDCSolution netlist p v}}.ncard = {len(W)} := by\n"
            "  intro p hp\n"
            f"  have h := {states_emit.NCARD} states hp\n"
            f"  rw [{states_emit.WIN_F_LENGTH}] at h\n"
            "  exact h\n",
            f"end {name}\n"]
    return "\n".join(out)


def files(name, deck_path, rg_path, net, rg, B, W, skel, pbs, texts, max_bytes=MAX_BYTES):
    """{path relative to AnalogLeanCerts/: text} for the module `name` (Base, parts, final)."""
    gs = groups(texts, max_bytes)
    out = {}
    b = base_body(name, net, rg, B, W, skel, pbs)
    out[f"{name}/Base.lean"] = _head(f"role: base of {name} ({len(texts)} shards in {len(gs)} "
                                     f"parts, max-bytes {max_bytes})", deck_path, rg_path, b, rg) + b
    for j, ks in enumerate(gs):
        b = part_body(name, ks, texts)
        out[f"{name}/Part{j}.lean"] = _head(f"role: part {j} of {name} (shards {ks[0]}–{ks[-1]})",
                                            deck_path, rg_path, b, rg) + b
    b = final_body(name, net, rg, B, W, len(gs), len(texts))
    out[f"{name}.lean"] = _head(f"role: final of {name} ({len(texts)} shards in {len(gs)} parts)",
                                deck_path, rg_path, b, rg) + b
    return out


def audit(text):
    return states_emit.audit(text)
