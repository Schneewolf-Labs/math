#!/usr/bin/env python3
"""Independently validate native-engine JSON using the existing Brent checker."""
import argparse
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import scheme_io


def check(path):
    data = scheme_io.load(path)
    if (len(data["format"]) != 3 or
            any(type(x) is not int or not 1 <= x <= 8 for x in data["format"])):
        raise ValueError("format dimensions must be integers in 1..8")
    if data["ring"] != "F2":
        raise ValueError("expected ring F2")
    if any(type(x) is not int or x not in (0, 1)
           for t in data["terms"] for key in "UVW" for row in t[key] for x in row):
        raise ValueError("F2 coefficients must be integer 0/1")
    failures = scheme_io.brent_failures(data["terms"], *data["format"], modulus=2)
    print(f"{path}: {len(failures)} failures (rank {data['rank']})")
    if failures:
        print(f"first failure: {failures[0]}", file=sys.stderr)
    return not failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+")
    args = parser.parse_args()
    ok = True
    for path in args.files:
        try:
            ok = check(path) and ok
        except (ValueError, KeyError, TypeError, OSError) as error:
            print(f"{path}: {error}", file=sys.stderr)
            ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
