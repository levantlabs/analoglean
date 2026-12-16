"""Stub of the Lean checker executable (`lake exe netcheck`) for the tests of leanexe.py: speaks
the protocol, checks nothing. Behaviour from the environment:
  STUB_LOG       file to append one JSON line per request (op, args, payload)
  STUB_CIRCUIT   reply to CIRCUIT (default "ok")
  STUB_LEAF      comma-separated replies to LEAF, cycled (default "okw"); "okw" is "ok" followed by
                 the windows [-1, 2] V for every node (n read from the circuit's Netlist type)
  STUB_CERT      reply to CERT (default "ok")
  STUB_EVAL      reply to EVAL (default "ok")
  STUB_DIE_AFTER exit without a reply at request k (1-based)
  STUB_HANG      an operation (LEAF, CERT, EVAL, ...) answered by silence: the stub sleeps"""
import json
import os
import re
import sys


def main():
    inp, out = sys.stdin.buffer, sys.stdout.buffer
    leaf = os.environ.get("STUB_LEAF", "okw").split(",")
    die = int(os.environ.get("STUB_DIE_AFTER", "0"))
    log = os.environ.get("STUB_LOG")
    n, k, nleaf = 0, 0, 0
    while True:
        head = inp.readline()
        if not head:
            return
        parts = head.decode().split()
        op, args, nb = parts[0], parts[1:-1], int(parts[-1])
        payload = inp.read(nb).decode()
        k += 1
        if log:
            with open(log, "a") as f:
                f.write(json.dumps({"op": op, "args": args, "payload": payload}) + "\n")
        if op == "QUIT":
            return
        if die and k >= die:
            sys.exit(3)
        if op == os.environ.get("STUB_HANG"):
            import time
            while True:
                time.sleep(3600)
        if op == "CIRCUIT":
            m = re.search(r"NetCheck\.Netlist (\d+) (\d+) (\d+)", payload)
            n = int(m.group(1)) if m else 0
            rep = os.environ.get("STUB_CIRCUIT", "ok")
        elif op == "LEAF":
            rep = leaf[nleaf % len(leaf)]
            nleaf += 1
            if rep == "okw":
                rep = "ok " + " ".join(f"{-10 ** 12} {2 * 10 ** 12}" for _ in range(n))
        elif op == "CERT":
            rep = os.environ.get("STUB_CERT", "ok")
        elif op == "EVAL":
            rep = os.environ.get("STUB_EVAL", "ok")
        else:
            rep = f"err unknown op {op}"
        out.write((rep + "\n").encode())
        out.flush()


if __name__ == "__main__":
    main()
