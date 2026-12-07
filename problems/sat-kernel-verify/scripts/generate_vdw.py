#!/usr/bin/env python3
"""Emit the two-color, three-term AP avoidance CNF in Lean encoder order."""
import argparse
from pathlib import Path


def vdw23(n):
    clauses = []
    for a in reversed(range(n)):
        for d in reversed(range(1, n + 1)):
            if a + 2 * d < n:
                progression = [a + 1, a + d + 1, a + 2 * d + 1]
                clauses += [progression, [-v for v in progression]]
    return clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.n < 0:
        parser.error("n must be nonnegative")
    clauses = vdw23(args.n)
    args.output.write_text(f"c Two-color 3-AP avoidance on 1..{args.n}\n"
                           f"p cnf {args.n} {len(clauses)}\n" +
                           "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))


if __name__ == "__main__":
    main()
