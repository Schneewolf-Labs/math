#!/usr/bin/env python3
"""Four-color Schur CNF, no symmetry assumptions or at-most-one clauses."""
import argparse
from pathlib import Path


def schur(n):
    if n < 0:
        raise ValueError("negative interval size")
    def var(i, color):
        return (i - 1) * 4 + color
    clauses = [[var(i, color) for color in range(1, 5)] for i in range(1, n + 1)]
    for a in range(1, n + 1):
        for b in range(a, n - a + 1):
            for color in range(1, 5):
                points = [a, a + b] if a == b else [a, b, a + b]
                clauses.append([-var(i, color) for i in points])
    return clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.n < 0:
        parser.error("negative interval size")
    clauses = schur(args.n)
    args.output.write_text(f"c Four-color Schur avoidance on 1..{args.n}\n"
                          f"p cnf {4 * args.n} {len(clauses)}\n" +
                          "".join(" ".join(map(str, c + [0])) + "\n" for c in clauses))


if __name__ == "__main__":
    main()
