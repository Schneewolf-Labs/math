#!/usr/bin/env python3
"""Three-color 3-AP avoidance, in encodeVdW3_3's exact order (untrusted)."""
import argparse
from pathlib import Path


def vdw33(n):
    def var(i, c):
        return 3 * i + c + 1
    clauses = [[var(i, c) for c in range(3)] for i in range(n)]
    for a in range(n):
        for d in range(1, n + 1):
            if a + 2 * d < n:
                for c in range(3):
                    clauses.append([-var(a + j * d, c) for j in range(3)])
    return clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.n < 0:
        parser.error('n must be nonnegative')
    clauses = vdw33(args.n)
    args.output.write_text(f'p cnf {3 * args.n} {len(clauses)}\n' +
                          ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))


if __name__ == '__main__':
    main()
