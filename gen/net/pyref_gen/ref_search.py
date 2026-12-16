"""DEPRECATED (user ruling 2026-12-14): the reference search of the conformance-vector generators.

The vectors of NetCheckTests/Dev.lean, DevBD.lean and DevGain.lean compare the Python integer
checker with the Lean checker over the demonstration models level1lin and level1bd, which have no
Lean checker executable route. Their certificates are made by the search with each leaf judged
by the Python integer checker and the claim taken from its cover check, as before the
deprecation. This module is the only way to run that search: `installed()` (in-process, around
devgain_vectors.devgain_file) and `python -m gen.net.pyref_gen.ref_search <search arguments>` (the
subprocess vectors.load_certified starts). No shipped command or ./analog path imports it
(gen/tests/net/test_pyref_static.py); ANALOG_GATE=python-reference stays refused (exit 7). The
checker's entry points it calls still need ANALOG_PYREF_UNIT=1 (routing.require_reference).
"""
import contextlib
import sys

from .. import cert, check, routing, search

NOTICE = ("DEPRECATED: the conformance-vector generators' reference search (the Python integer "
          "checker judges each leaf; maintainer tooling, never a result)")


class _Reference:
    """search._VECTOR_REFERENCE: the Python integer checker's leaf check and cover claim."""

    @staticmethod
    def leaf_check(ctx, leaf):
        return check.check_leaf(ctx.net, ctx.rg, leaf, ctx.settings)

    @staticmethod
    def split_leaf_ok(net, rg, lf):
        """freq_search.gate_leaf: a DC+gain leaf made when a leaf is split for its slices."""
        return check.check_leaf(net, rg, lf).ok

    @staticmethod
    def claim(net, rg, out, args, log):
        tree2, sett, base = cert.read(out, net, rg, allow_non_normative=True)
        res, _ = cert.check_cover_parallel(net, rg, tree2, sett, args.jobs, base=base)
        if not res.ok:
            log("  no claim: the certificate does not pass the check")
            return 1
        cert.write_claim(out + ".claim.json", cert.claim_from_cover(net, rg, res))
        log(f"  claim written to {out}.claim.json")
        return 0


@contextlib.contextmanager
def installed():
    """The reference search for the duration of the block (this process only)."""
    print(NOTICE, file=sys.stderr)
    routing.require_reference("ref_search")
    prev = search._VECTOR_REFERENCE
    search._VECTOR_REFERENCE = _Reference
    try:
        yield
    finally:
        search._VECTOR_REFERENCE = prev


def main(argv=None) -> int:
    from .. import cli
    with installed():
        return cli.main(["search", *(sys.argv[1:] if argv is None else argv)])


if __name__ == "__main__":
    sys.exit(main())
