"""Feasibility check of a folded-cascode config.

    envcheck.py <config.toml> [--samples N] [--seed S]

Prints what the envelope side conditions can prove (`fcenv.provable`) and every failed side
condition (from the model module's `derived(cfg)`, the list gen/instance.py checks), then
samples the true model: the share of samples with every device in region, the worst-case gain at the
reference temperature alone and over the full range, and the sample that gives it.
Half of the samples are range corners (every value at a random end), half uniform draws.

Exits 1, with a one-line reason on stderr, when: a side condition fails; no sample (full range
or reference temperature) has every device in region; a sample that meets the theorem's
hypotheses (operating point found, every device vds >= 0, values in their ranges as sampled)
is out of region while every side condition holds (this contradicts the theorem; the sample
is printed); or the sampled worst-case gain over the full range is below the proven
`gain_min` (the envelope argument would then be unsound).
"""
import argparse
import random
import sys

import fcconfig
import fcenv
import fcnum
import models


def f(x, nd=4):
    return f"{float(x):.{nd}f}"


def report_provable(cfg, prov, failed):
    """Print the provable bounds `prov` (`fcenv.evaluate`) and the failed side conditions
    `failed`, which come from the model module's `derived(cfg)` as in gen/instance.py."""
    print(f"theta bounds: [{f(prov.thLo)}, {f(prov.thHi)}]")
    print("device   dLo      dHi      slack@Tlo  slack@Thi  (V; provable headroom, needs > 0)")
    for n in fcconfig.DEVICES:
        dLo, dHi = prov.d[n]
        s = prov.slack[n]
        print(f"{n:<6} {f(dLo):>8} {f(dHi):>8} {f(s['Tlo']):>10} {f(s['Thi']):>10}")
    lo, hi = prov.vout_window
    print(f"provable vout window: ({f(lo)}, {f(hi)})  width {1000 * float(hi - lo):.1f} mV;"
          f" configured [{f(cfg.bias.vout[0])}, {f(cfg.bias.vout[1])}]")
    print("gain blocks: " + ", ".join(f"{k}={float(v):.6g}" for k, v in prov.blocks.items()))
    print(f"largest provable gain: {fcenv.gain_text(prov.gain)}"
          f" (at reference temperature: {fcenv.gain_text(prov.gain_ref)});"
          f" gain_min {float(cfg.gain_min):g}")
    if failed:
        for c in failed:
            print(c.failure())
    else:
        print("all side conditions hold")


def sample(cfg, model, n, rng, T=None):
    """(share in region, share without operating point, worst gain, its sample,
    min headroom per device, first sample meeting the hypotheses but out of region) over n
    samples. The last is (sample, devices out of region) or None."""
    margin = float(cfg.region.margin)
    inreg = noop = 0
    worst = (float("inf"), None)
    minhead = {d: float("inf") for d in fcconfig.DEVICES}
    bad = None
    for k in range(n):
        s = fcnum.draw_sample(cfg, model, rng, corner=(k % 2 == 0), T=T)
        op = fcnum.operating_point(model, s)
        if op is None:
            noop += 1
            continue
        for d, h in fcnum.headroom(model, s, op, margin).items():
            minhead[d] = min(minhead[d], h)
        ok = fcnum.region_ok(model, s, op, margin)
        if not all(ok.values()):
            # the theorem's hypotheses: operating point (above) and no reverse-biased device
            if bad is None and all(op.bias[d][1] >= 0 for d in fcconfig.DEVICES):
                bad = (s, [d for d, v in ok.items() if not v])
            continue
        inreg += 1
        g = fcnum.gain(fcnum.small_signals(model, s, op))
        if g < worst[0]:
            worst = (g, s)
    return inreg / n, noop / n, worst, minhead, bad


def describe(s):
    ext = ", ".join(f"{k}={s[k]:.4g}" for k in ("T", "vdd", "vcm", "vout", "vb2", "vb3", "gL"))
    dev = "; ".join(f"{n}: I={s['I'][n]:.4g} " + " ".join(
        f"{k}={v:.4g}" for k, v in vars(s["p"][n]).items() if k not in ("kappa", "T0"))
        for n in fcconfig.DEVICES)
    return f"  {ext}\n  {dev}"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("config")
    ap.add_argument("--samples", type=int, default=5000)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args(argv)
    if args.samples < 1:
        print(f"--samples must be at least 1 (got {args.samples})", file=sys.stderr)
        return 1
    try:
        cfg = fcconfig.load(args.config)
    except fcconfig.ConfigError as e:
        print(f"config error: {e.key}: {e.message}", file=sys.stderr)
        return 1
    except OSError as e:
        print(f"cannot read config: {e}", file=sys.stderr)
        return 1
    model = models.get(cfg.model)
    print(f"config {args.config}  sha256 {cfg.sha256[:16]}…  model {cfg.model}")
    failed = model.derived(cfg).failed()
    report_provable(cfg, fcenv.evaluate(cfg), failed)

    rng = random.Random(args.seed)
    n = args.samples
    share, noop, (gw, sw), minhead, bad = sample(cfg, model, n, rng)
    share_r, _, (gr, _), _, bad_r = sample(cfg, model, n, rng, T=cfg.temperature.ref)
    print(f"\nsampled ({n} full range + {n} at reference temperature, seed {args.seed}):")
    print(f"share with every device in region: {100 * share:.2f} %"
          f" (no operating point: {100 * noop:.2f} %); at reference temperature: {100 * share_r:.2f} %")
    print("min sampled headroom (V): " + ", ".join(f"{d} {h:.4f}" for d, h in minhead.items()))
    print(f"worst-case gain at reference temperature: {gr:.2f}")
    print(f"worst-case gain over the full range: {gw:.2f}")
    if sw is not None:
        print("corner giving it:\n" + describe(sw))
    print(f"proven gain_min: {float(cfg.gain_min):g}  numeric worst case: {gw:.2f}")
    reason = None
    if failed:
        reason = f"{len(failed)} side condition(s) failed"
    elif bad or bad_r:
        s, devs = bad or bad_r
        print(f"sample meeting the hypotheses, out of region: {', '.join(devs)}\n" + describe(s))
        reason = ("a sample meeting the theorem's hypotheses is out of region while every side"
                  " condition holds: this contradicts the theorem")
    elif share == 0 or share_r == 0:
        reason = "no sample has every device in region (gain not checked)"
    elif gw < cfg.gain_min:
        print("numeric worst-case gain is below the proven gain_min: the envelope is unsound")
        reason = "numeric worst-case gain is below the proven gain_min"
    if reason:
        print(f"envcheck: {reason}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
