"""Lean text of states certificate pieces (records, node trees), shared by `signoff` and the
deprecated states vector generators (gen/net/pyref_gen/). Text only: no check."""
from . import check


def lvec(v):
    return "[" + ", ".join(str(x) for x in v) + "]"


def lmat(M):
    return "[" + ", ".join(lvec(r) for r in M) + "]"


def lsrec(rec, mos):
    """An NS1 record ⟨leaf, wide⟩ as `NetCheck.SRec`."""
    from .vectors import lleaf
    lf = check.Leaf(box=None, c0=rec["c0"], S=rec["S"], C=rec["C"], w=rec["w"],
                    regions=rec["regions"])
    return f"(⟨{lleaf(lf, mos)}, {lvec(rec['wide'])}⟩ : NetCheck.SRec)"


def lrec(rec):
    """An NS2 record ⟨c0, C, wide⟩ as `NetCheck.SRec2`."""
    return f"(⟨{lvec(rec['c0'])}, {lmat(rec['C'])}, {lvec(rec['wide'])}⟩ : NetCheck.SRec2)"


def li(x):
    return f"({x})" if x < 0 else str(x)


def lntree(xt, net):
    """A node tree as `NetCheck.NTree`."""
    idx = {nd: i for i, nd in enumerate(net.nodes)}
    if "split" in xt:
        return (f"(.split {idx[xt['split']['node']]} {li(xt['split']['at'])} "
                f"{lntree(xt['lo'], net)} {lntree(xt['hi'], net)})")
    if "excl" in xt:
        return f"(.excl {idx[xt['excl']]})"
    return f"(.inside {xt['inside']})"
