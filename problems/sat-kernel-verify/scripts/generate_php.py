#!/usr/bin/env python3
"""Emit the standard PHP(4,3) CNF, using only the Python standard library."""
import argparse
from itertools import combinations
from pathlib import Path


def php43():
    # Variable 3*p+h+1 means pigeon p occupies hole h.
    clauses = [[3 * p + h + 1 for h in range(3)] for p in range(4)]
    clauses += [[-(3 * p + h + 1), -(3 * q + h + 1)]
                for h in range(3) for p, q in combinations(range(4), 2)]
    return clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    clauses = php43()
    args.output.write_text("c PHP(4,3): four pigeons, three holes\n"
                           f"p cnf 12 {len(clauses)}\n" +
                           "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))


if __name__ == "__main__":
    main()
