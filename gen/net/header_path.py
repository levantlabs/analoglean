"""How a module header records a file path, and how a reader recovers it: the one rule shared by
the generator (prove.relpath / prove.resolve) and the independent audits (scripts/
check_cert_values.py loads this file by path; it imports only the standard library, so the value
audit still reads nothing of gen/net's model code).

`encode`: '%' -> '%25', every whitespace character -> its UTF-8 bytes as '%XX', a
'-' next to '/' -> '%2D' (so no path can open "/-" or close "-/" a Lean comment, or split the
header's space-separated fields). Every other character, unicode included, is kept.
`decode`: percent-decoding (UTF-8), the exact inverse on every encoded text."""
import re
import urllib.parse


def encode(s: str) -> str:
    s = s.replace("%", "%25")
    s = re.sub(r"\s", lambda m: "".join("%{:02X}".format(b) for b in m.group().encode()), s)
    return re.sub(r"(?<=/)-|-(?=/)", "%2D", s)


def decode(s: str) -> str:
    return urllib.parse.unquote(s)
