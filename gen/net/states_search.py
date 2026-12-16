"""All DC states (spec §14): certificate producer (untrusted). The DC records are accepted by
the Lean checker executable (`DCGate`); the leaf-choosing helpers of `states.py`
(`region_check`, `inside_ok`, `excl_ok`, `node_tree`) choose the node tree and decide no result.
The verdict on the certificate is the executable's EVAL of the module stating it; the Python
integer checker (`states.check_states`) is DEPRECATED and is not called.

Per parameter box:
1. one DC record per window: search.make_leaf from the window's centre; the record must pass the
   §6 check and its centre c0 must lie in its window;
2. if the centre's motion over the box (|S|·rad, the θ column included) exceeds `motion`, split
   the parameter that contributes most (a heuristic: the certain cores [cmax − w, cmin + w] need
   cmax − cmin < 2w);
3. per state the largest uniform half-width from WIDE (at least the record's tube) that passes
   §14.8;
4. the node tree over B: `inside k` / `excl i` by the integer tests, else a cut at a face of a
   certain core, else the midpoint of the widest side relative to B; a box narrower than
   `hmin`·B fails the parameter box, which is then split.
Usage: python -m gen.net.states_search <deck.sp> <ranges.toml> -o cert.json [--text out.txt]
       [--motion 0.04] [--time 480]"""
import argparse
import sys
import time

import pathlib

import numpy as np

from . import check, devmodels, netlist, ranges, search, states
from .fixed import D

# Tried in order, first passing used. The entries below 1 mV were appended (2026-12-10) for
# near-point boxes whose Jacobian is close to singular (beta multiplier: the self-map passes only
# below 1 mV); appending keeps every earlier choice, so committed certificates reproduce.
WIDE = [0.3, 0.2, 0.15, 0.1, 0.07, 0.05, 0.03, 0.02, 0.01, 0.005, 0.002, 0.001,
        5e-4, 2e-4, 1e-4, 5e-5]


def load(sp, toml, dead=False):
    """Deck and ranges of a states or dead-state run; refuses a device model without the check
    (states: the reference model only; dead state: a model with a dead-state rule and record,
    `DEAD_RULE`/`DEAD_RECORD` of gen/net/devmodels/)."""
    rg = ranges.load(toml)
    dm = devmodels.get(rg.device_model)
    if not dead:
        if dm.NAME != devmodels.DEFAULT and getattr(dm, "STATES_V2", None) is None:
            devmodels.require_default(rg, "the all-states checks (spec §14)")
    elif dm.NAME != devmodels.DEFAULT and (getattr(dm, "DEAD_RULE", None) is None
                                          or getattr(dm, "DEAD_RECORD", None) is None):
        raise ranges.RangesError("device_model", f"the dead-state check has no record for "
                                 f"device_model = {dm.NAME!r}")
    net = netlist.load(sp, models=rg.models)
    netlist.validate_ranges(net, rg)
    why = netlist.checker_support(net, rg)
    if why:
        raise netlist.NetlistError(pathlib.Path(sp).name, why)
    return net, rg


def motion(rg, box, lf):
    rad = np.array([(hi - lo) / 2 / D for lo, hi in box])
    Sx = np.array(lf.S, float) / D
    jT = rg.param_names.index("T")
    tl, th = check.theta_bounds(box[jT][0], box[jT][1], check.from_ratio_dn(*rg.t0))
    per = np.abs(Sx[:, :-1]) * rad
    per[:, jT] += np.abs(Sx[:, -1]) * (th - tl) / 2 / D
    return per          # node x parameter


class DCGate:
    """The DC check of the states search's records against the minimal spec (states.min_spec):
    LEAF dc of the Lean checker executable on a circuit with that claim, one process for the
    search; one float context (one search gate process) for the records' leaves."""

    def __init__(self, net, rg, B):
        from . import routing
        self.net, self.rg = net, rg
        self.rg0, self.claim = states.min_spec(net, rg, B)
        self.ctx = search.Ctx(net, rg, check.DEFAULT_RULE)
        from . import leanexe
        routing.route(net, self.rg0)        # no executable route: RoutingError (exit 6)
        self.lean = leanexe.LeanChecker(net, self.rg0, claim=self.claim)

    def leaf(self, box, x0):
        return search.try_box(self.ctx, box, x0)

    def ok(self, box, lf) -> bool:
        return self.lean.check_leaf(box, lf)[0]

    def close(self):
        self.lean.close()
        search.close_gates()


def dc_records(net, rg, box, W, B, gate=None):
    own = gate is None
    gate = gate or DCGate(net, rg, B)
    try:
        recs = []
        for win in W:
            x0 = np.array([(lo + hi) / 2 / D for lo, hi in win])
            lf, _ = gate.leaf(box, x0)
            if lf is None:
                return None
            if any(not (lo <= c <= hi) for c, (lo, hi) in zip(lf.c0, win)):
                return None
            if not gate.ok(box, lf):
                return None
            recs.append(lf)
        return recs
    finally:
        if own:
            gate.close()


def choose_wide(ln, lf, win, slope="mvt"):
    n = len(lf.c0)
    rec = {"c0": lf.c0, "S": lf.S, "C": lf.C, "w": lf.w, "regions": lf.regions}
    cmin, cmax = ln.centre_hull(rec)
    for r in WIDE:
        wide = [max(int(r * D), v) for v in lf.w]
        rec["wide"] = wide
        if not states.region_check(ln, rec, win, cmin, cmax, slope):
            return rec, (cmin, cmax)
    return None, None


def node_tree(ln, recs, hulls, B, hmin, budget):
    """Node tree over B by the integer tests; None if a box gets narrower than hmin·B or the
    budget (nodes) runs out."""
    n = len(B)
    W0 = [hi - lo for lo, hi in B]
    count = [0]

    def go(YL, YH):
        count[0] += 1
        if count[0] > budget:
            return None
        for k, rec in enumerate(recs):
            if states.inside_ok(rec, *hulls[k], YL, YH):
                return {"inside": k}
        for i in range(n):
            if states.excl_ok(ln, i, YL, YH):
                return {"excl": ln.net.nodes[i]}
        j, cut = None, None
        for k, rec in enumerate(recs):
            cmin, cmax = hulls[k]
            w = rec["wide"]
            lo_c = [cmax[i] - w[i] for i in range(n)]
            hi_c = [cmin[i] + w[i] for i in range(n)]
            if all(YH[i] > lo_c[i] and YL[i] < hi_c[i] for i in range(n)):
                for jj in range(n):
                    for f in (lo_c[jj], hi_c[jj]):
                        if YL[jj] < f < YH[jj]:
                            j, cut = jj, f
                            break
                    if j is not None:
                        break
            if j is not None:
                break
        if j is None:
            wn = [(YH[i] - YL[i]) / W0[i] if W0[i] else 0.0 for i in range(n)]
            j = max(range(n), key=lambda i: wn[i])
            if wn[j] < hmin:
                return None
            cut = (YL[j] + YH[j]) // 2
        h1 = list(YH); h1[j] = cut
        l2 = list(YL); l2[j] = cut
        a = go(YL, h1)
        if a is None:
            return None
        b = go(l2, YH)
        if b is None:
            return None
        return {"split": {"node": ln.net.nodes[j], "at": cut}, "lo": a, "hi": b}

    return go([lo for lo, hi in B], [hi for lo, hi in B])


def split_param(box, score):
    """Index of the parameter to split: the highest score among those whose box can still be
    halved (width ≥ 2). An exhausted parameter is skipped, not chosen again; RuntimeError when no
    parameter can be split."""
    ok = [j for j, (lo, hi) in enumerate(box) if hi - lo >= 2]
    if not ok:
        raise RuntimeError("cannot split any parameter further")
    return max(ok, key=lambda j: (score[j], -j))


def produce(net, rg, mot=0.04, time_cap=480.0, hmin=1e-6, budget=200000, log=None,
            slope="mvt"):
    B, W = states.statement(net, rg)
    root = check.root_box(net, rg)
    t0 = time.time()
    stats = dict(leaves=0, splits=0, dc_fail=0, motion=0, wide_fail=0, tree_fail=0)

    def build(box, depth):
        if time.time() - t0 > time_cap:
            raise TimeoutError
        recs = dc_records(net, rg, box, W, B, gate) if depth < states.MAX_DEPTH else None
        j = None
        if recs is None:
            stats["dc_fail"] += 1
        else:
            per = sum(motion(rg, box, lf) for lf in recs)
            if max(motion(rg, box, lf).sum(1).max() for lf in recs) > mot:
                stats["motion"] += 1
                j = split_param(box, per.max(0))
            else:
                ln = states.LeafNums(net, rg, box)
                srecs, hulls = [], []
                for lf, win in zip(recs, W):
                    rec, h = choose_wide(ln, lf, win, slope)
                    if rec is None:
                        break
                    srecs.append(rec)
                    hulls.append(h)
                if len(srecs) < len(recs):
                    stats["wide_fail"] += 1
                    j = split_param(box, per.max(0))
                else:
                    xt = node_tree(ln, srecs, hulls, B, hmin, budget)
                    if xt is not None:
                        stats["leaves"] += 1
                        if log:
                            log(f"leaf {stats['leaves']} at depth {depth}")
                        return {"leaf": {"states": srecs, "xtree": xt}}
                    stats["tree_fail"] += 1
                    j = split_param(box, per.max(0))
        if j is None:
            j = split_param(box, [(hi - lo) / max(r[1] - r[0], 1) for (lo, hi), r in zip(box, root)])
        lo, hi = box[j]
        mid = (lo + hi) // 2
        b1 = list(box); b1[j] = (lo, mid)
        b2 = list(box); b2[j] = (mid, hi)
        stats["splits"] += 1
        return {"split": {"param": rg.param_names[j], "at": mid},
                "lo": build(b1, depth + 1), "hi": build(b2, depth + 1)}

    gate = DCGate(net, rg, B)
    try:
        tree = build(root, 0)
    finally:
        gate.close()
    stats["wall"] = time.time() - t0
    return tree, stats


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("deck")
    ap.add_argument("ranges")
    ap.add_argument("-o", "--out", required=True)
    ap.add_argument("--text")
    ap.add_argument("--motion", type=float, default=0.04)
    ap.add_argument("--time", type=float, default=480.0)
    a = ap.parse_args(argv)
    from . import outguard
    why = outguard.problem("states_search", [("the certificate (-o)", a.out),
                                             ("the text (--text)", a.text)],
                           [("the netlist", a.deck), ("the ranges file", a.ranges)]
                           + outguard.ranges_inputs(a.ranges))
    if why:
        print(why, file=sys.stderr)
        return 2
    net, rg = load(a.deck, a.ranges)
    try:
        tree, st = produce(net, rg, a.motion, a.time)
    except TimeoutError:
        print(f"search stopped at the time cap ({a.time} s)", file=sys.stderr)
        return 1
    states.write(a.out, tree)
    print(f"produced: {st}", flush=True)
    if a.text:
        with open(a.text, "w") as f:
            f.write(states.to_text(tree, net, rg))
    return 0


if __name__ == "__main__":
    sys.exit(main())
