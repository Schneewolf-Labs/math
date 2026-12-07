#!/usr/bin/env python3
"""Emit the two-color 3- or 4-term AP avoidance CNF in Lean encoder order."""
import argparse
from pathlib import Path


def vdw2k(n, k):
    # Match the corresponding Lean encoder exactly: the phase-1 3-AP encoder
    # descends with positive clauses first; the 4-AP encoder ascends with
    # negative clauses first. Kernel equality checks certify both orderings.
    clauses = []
    starts = reversed(range(n)) if k == 3 else range(n)
    for a in starts:
        steps = reversed(range(1, n + 1)) if k == 3 else range(1, n + 1)
        for d in steps:
            if a + (k - 1) * d < n:
                progression = [a + j * d + 1 for j in range(k)]
                negative = [-v for v in progression]
                clauses += [progression, negative] if k == 3 else [negative, progression]
    return clauses


def vdw23(n):
    return vdw2k(n, 3)


def vdw24(n):
    return vdw2k(n, 4)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--length", type=int, choices=(3, 4), default=3)
    args = parser.parse_args()
    if args.n < 0:
        parser.error("n must be nonnegative")
    clauses = vdw2k(args.n, args.length)
    args.output.write_text(f"c Two-color {args.length}-AP avoidance on 1..{args.n}\n"
                           f"p cnf {args.n} {len(clauses)}\n" +
                           "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))


if __name__ == "__main__":
    main()
