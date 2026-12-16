"""Parameter expressions (spec §16; the Lean checker's `NetCheck.PExpr`): exact rational constants,
variables (parameter names of the ranges file), `+`, `-`, `*` and parentheses. No division (a
reciprocal of a ranged quantity needs a primitive the checker does not have).

AST: ("const", Fraction) | ("var", name) | ("add" | "sub" | "mul", a, b).
"""
import re
from fractions import Fraction

TOKEN = re.compile(r"\s*(?:(\d+\.?\d*(?:[eE][+-]?\d+)?|\.\d+(?:[eE][+-]?\d+)?)|([A-Za-z_][\w.]*)|(.))")


class ExprError(ValueError):
    pass


def parse(text: str):
    """The AST of `text`, or ExprError."""
    toks = []
    for num, name, op in TOKEN.findall(text.strip()):
        if num:
            toks.append(("num", Fraction(num)))
        elif name:
            toks.append(("name", name))
        elif op.strip():
            if op not in "+-*()":
                raise ExprError(f"{text!r}: unexpected {op!r} (only + - * and parentheses)")
            toks.append(("op", op))
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else ("end", None)

    def take():
        t = peek()
        pos[0] += 1
        return t

    def atom():
        k, v = take()
        if k == "num":
            return ("const", v)
        if k == "name":
            return ("var", v)
        if (k, v) == ("op", "-"):
            return ("sub", ("const", Fraction(0)), atom())
        if (k, v) == ("op", "("):
            e = expr()
            if take() != ("op", ")"):
                raise ExprError(f"{text!r}: missing ')'")
            return e
        raise ExprError(f"{text!r}: expected a number, a name or '('")

    def term():
        e = atom()
        while peek() == ("op", "*"):
            take()
            e = ("mul", e, atom())
        return e

    def expr():
        e = term()
        while peek() in (("op", "+"), ("op", "-")):
            op = take()[1]
            e = ("add" if op == "+" else "sub", e, term())
        return e

    if not toks:
        raise ExprError("empty expression")
    e = expr()
    if peek()[0] != "end":
        raise ExprError(f"{text!r}: unexpected {peek()[1]!r}")
    return e


def names(e) -> list:
    """Variable names of `e`, in first-appearance order."""
    if e[0] == "var":
        return [e[1]]
    if e[0] == "const":
        return []
    out = names(e[1])
    return out + [n for n in names(e[2]) if n not in out]


def evaluate(e, value):
    """`e` at `value(name)` (floats or Fractions)."""
    k = e[0]
    if k == "const":
        return e[1]
    if k == "var":
        return value(e[1])
    a, b = evaluate(e[1], value), evaluate(e[2], value)
    return a + b if k == "add" else a - b if k == "sub" else a * b


def interval(e, rng):
    """Exact (lo, hi) of `e` over the box `rng(name) -> (lo, hi)` (interval arithmetic)."""
    k = e[0]
    if k == "const":
        return e[1], e[1]
    if k == "var":
        return rng(e[1])
    (a, b), (c, d) = interval(e[1], rng), interval(e[2], rng)
    if k == "add":
        return a + c, b + d
    if k == "sub":
        return a - d, b - c
    prods = (a * c, a * d, b * c, b * d)
    return min(prods), max(prods)


def text(e) -> str:
    k = e[0]
    if k == "const":
        return str(e[1])
    if k == "var":
        return e[1]
    op = {"add": "+", "sub": "-", "mul": "*"}[k]
    return f"({text(e[1])} {op} {text(e[2])})"
