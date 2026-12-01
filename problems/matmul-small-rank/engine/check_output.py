#!/usr/bin/env python3
"""Check fg output JSON files with the reference checker (stdlib only).

    python3 engine/check_output.py out1.json [out2.json ...]

For each file: load it with scheme_io.load (shape and rank-field checks),
require ring F2 and 0/1 coefficients, then count failing Brent equations with
scheme_io.brent_failures(..., modulus=2). Prints one line per file:

    <file>: <n>x<m>x<p> rank <r> reached=<true|false|?> failures=<k>

Exit status: 0 if every file has 0 failures, 1 otherwise.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts"))
import scheme_io  # noqa: E402


def check(path):
    d = scheme_io.load(path)
    n, m, p = d["format"]
    terms = d["terms"]
    if d.get("ring") != "F2":
        raise ValueError(f"ring is {d.get('ring')!r}, expected 'F2'")
    if any(x not in (0, 1) for t in terms for k in "UVW" for row in t[k] for x in row):
        raise ValueError("non-0/1 coefficient")
    fails = scheme_io.brent_failures(terms, n, m, p, modulus=2)
    reached = d.get("meta", {}).get("reached", "?")
    if isinstance(reached, bool):
        reached = "true" if reached else "false"
    print(f"{path}: {n}x{m}x{p} rank {len(terms)} reached={reached} failures={len(fails)}")
    for f in fails[:5]:
        print(f"  failing equation (i,k,k',j,i',j')={f[0]} lhs={f[1]} rhs={f[2]}")
    return len(fails)


def main(argv):
    if not argv:
        print(__doc__.strip())
        return 2
    bad = 0
    for path in argv:
        try:
            if check(path):
                bad += 1
        except Exception as e:  # malformed file counts as a failure
            print(f"{path}: ERROR {e}")
            bad += 1
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
