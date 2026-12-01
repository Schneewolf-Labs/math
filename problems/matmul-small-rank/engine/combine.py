#!/usr/bin/env python3
"""Compose F2 matmul schemes; validate inputs and output with the Brent oracle."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import scheme_io

AXES = {"n": 0, "m": 1, "p": 2}
FACTOR_AXES = {"U": (0, 1), "V": (1, 2), "W": (0, 2)}


def validate(data):
    dims = data["format"]
    if len(dims) != 3 or any(type(d) is not int or d < 1 for d in dims):
        raise ValueError("format must contain three positive integers")
    terms = data["terms"]
    if data["ring"] != "F2" or type(data["rank"]) is not int or data["rank"] != len(terms):
        raise ValueError("expected F2 ring and rank equal to the number of terms")
    if not scheme_io.shape_ok(terms, *dims):
        raise ValueError("malformed factor shapes")
    for term in terms:
        for key in FACTOR_AXES:
            values = [v for row in term[key] for v in row]
            if any(type(v) is not int or v not in (0, 1) for v in values) or not any(values):
                raise ValueError("factors must be nonzero matrices of integer 0/1 coefficients")
    failures = scheme_io.brent_failures(terms, *dims, modulus=2)
    if failures:
        raise ValueError(f"{len(failures)} failing Brent equations modulo 2")
    return data


def result(dims, terms, method):
    return validate({"format": list(dims), "rank": len(terms), "ring": "F2",
                     "terms": terms, "meta": {"tool": "combine.py", "method": method}})


def direct_sum(left, right, axis):
    """Split n (rows), m (inner dimension), or p (columns). Rank adds."""
    validate(left)
    validate(right)
    axis = AXES[axis]
    a, b = left["format"], right["format"]
    if any(a[i] != b[i] for i in range(3) if i != axis):
        raise ValueError("unsplit dimensions must agree")
    dims = [a[i] + b[i] if i == axis else a[i] for i in range(3)]
    terms = []
    for source, offset in ((left, 0), (right, a[axis])):
        for term in source["terms"]:
            out = {}
            for key, (r_axis, c_axis) in FACTOR_AXES.items():
                matrix = [[0] * dims[c_axis] for _ in range(dims[r_axis])]
                for r, row in enumerate(term[key]):
                    for c, value in enumerate(row):
                        matrix[r + (offset if r_axis == axis else 0)][
                            c + (offset if c_axis == axis else 0)] = value
                out[key] = matrix
            terms.append(out)
    return result(dims, terms, f"direct sum along {list(AXES)[axis]}")


def kronecker(a, b):
    return [[x * y for x in row_a for y in row_b] for row_a in a for row_b in b]


def tensor(left, right):
    """Pair indices lexicographically, consistently in U, V, and W."""
    validate(left)
    validate(right)
    dims = [a * b for a, b in zip(left["format"], right["format"])]
    terms = [{key: kronecker(a[key], b[key]) for key in FACTOR_AXES}
             for a in left["terms"] for b in right["terms"]]
    return result(dims, terms, "tensor product")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="operation", required=True)
    for name in ("direct-sum", "tensor"):
        sub = commands.add_parser(name)
        if name == "direct-sum":
            sub.add_argument("--axis", choices=AXES, required=True)
        sub.add_argument("left", type=Path)
        sub.add_argument("right", type=Path)
        sub.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    try:
        left, right = scheme_io.load(args.left), scheme_io.load(args.right)
        data = (direct_sum(left, right, args.axis) if args.operation == "direct-sum"
                else tensor(left, right))
        data["meta"]["inputs"] = [str(args.left), str(args.right)]
        scheme_io.dump(data, args.out)
    except (OSError, ValueError, KeyError, TypeError, IndexError) as exc:
        parser.exit(2, f"combine: {exc}\n")
    print(f"{args.out}: {'x'.join(map(str, data['format']))} rank {data['rank']}; Brent failures=0")


if __name__ == "__main__":
    main()
