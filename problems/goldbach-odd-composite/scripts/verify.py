#!/usr/bin/env python3
"""Search for odd composites n that CANNOT be written as n = p + 2*k^2 (p prime, k >= 1).

Deterministic: sieve primes up to LIMIT, then for each odd composite n try every k
with 2k^2 < n and check whether n - 2k^2 is prime.

Usage: python3 verify.py [LIMIT]   (default 1_000_000)
"""
import sys


def sieve(n):
    is_p = bytearray([1]) * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i :: i] = bytearray(len(is_p[i * i :: i]))
    return is_p


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    is_p = sieve(limit)
    counterexamples = []
    checked = 0
    for n in range(9, limit + 1, 2):
        if is_p[n]:
            continue  # only odd composites
        checked += 1
        k = 1
        ok = False
        while 2 * k * k < n:
            if is_p[n - 2 * k * k]:
                ok = True
                break
            k += 1
        if not ok:
            counterexamples.append(n)
    print(f"odd composites checked in [9, {limit}]: {checked}")
    print(f"counterexamples: {counterexamples}")
    # Show the full failure table for each counterexample, so it's checkable by hand
    for n in counterexamples:
        print(f"\n{n} = " + " * ".join(str(f) for f in factor(n)) + "  (composite)")
        k = 1
        while 2 * k * k < n:
            r = n - 2 * k * k
            print(f"  k={k:>2}: {n} - {2*k*k:>5} = {r:>5}  = " + " * ".join(str(f) for f in factor(r)))
            k += 1


def factor(m):
    fs, d = [], 2
    while d * d <= m:
        while m % d == 0:
            fs.append(d)
            m //= d
        d += 1
    if m > 1:
        fs.append(m)
    return fs


if __name__ == "__main__":
    main()
