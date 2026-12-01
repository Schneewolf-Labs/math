"""Shared helpers for matmul-small-rank scripts (stdlib only).

Scheme JSON format (written by flipgraph.py / lift.py, read by lift.py / to_lean.py):

    {
      "format": [n, m, p],
      "rank": r,
      "ring": "F2" | "Z",          # F2: coefficients are 0/1 and valid mod 2;
                                   # Z: integer coefficients, valid exactly
      "terms": [ {"U": [[..]], "V": [[..]], "W": [[..]]}, ... ],
      "meta": { ... run metadata ... }
    }

Index convention (identical to SchneewolfMath/MatMul.lean and the README):
U is n x m, V is m x p, W is n x p (W indexed like C, NOT transposed), and the
scheme is correct iff for all i, i' < n; k, k' < m; j, j' < p

    sum_t U_t[i][k] * V_t[k'][j] * W_t[i'][j'] == [k == k' and i == i' and j == j'].

Bitmask packing used by the F2 search (flipgraph.py):
    U bit  i*m + k,   V bit  k*p + j,   W bit  i*p + j.

`brent_failures` below is deliberately a naive, independent re-implementation
of the Brent equations on nested lists (it does not use the bitmask code), so it
serves as a cross-check of the search's own invariant.
"""

import itertools
import json


def unpack(mask, rows, cols):
    """Bitmask -> row-major 0/1 matrix (bit r*cols + c is entry [r][c])."""
    return [[(mask >> (r * cols + c)) & 1 for c in range(cols)] for r in range(rows)]


def pack(mat, rows, cols):
    """Row-major matrix -> bitmask of its entries mod 2."""
    mask = 0
    for r in range(rows):
        for c in range(cols):
            if mat[r][c] % 2:
                mask |= 1 << (r * cols + c)
    return mask


def bits_to_terms(bits, n, m, p):
    return [{"U": unpack(u, n, m), "V": unpack(v, m, p), "W": unpack(w, n, p)}
            for (u, v, w) in bits]


def terms_to_bits(terms, n, m, p):
    return [(pack(t["U"], n, m), pack(t["V"], m, p), pack(t["W"], n, p)) for t in terms]


def shape_ok(terms, n, m, p):
    def ok(M, r, c):
        return len(M) == r and all(len(row) == c for row in M)
    return all(ok(t["U"], n, m) and ok(t["V"], m, p) and ok(t["W"], n, p) for t in terms)


def brent_failures(terms, n, m, p, modulus=None, limit=None):
    """List of failing Brent equations ((i,k,k',j,i',j'), lhs, rhs).

    modulus=None checks exactly over Z; modulus=q checks lhs == rhs (mod q).
    """
    bad = []
    for i, k, k2, j, i2, j2 in itertools.product(
            range(n), range(m), range(m), range(p), range(n), range(p)):
        lhs = 0
        for t in terms:
            u = t["U"][i][k]
            if u:
                v = t["V"][k2][j]
                if v:
                    lhs += u * v * t["W"][i2][j2]
        rhs = 1 if (k == k2 and i == i2 and j == j2) else 0
        ok = (lhs == rhs) if modulus is None else ((lhs - rhs) % modulus == 0)
        if not ok:
            bad.append(((i, k, k2, j, i2, j2), lhs, rhs))
            if limit is not None and len(bad) >= limit:
                break
    return bad


def load(path):
    with open(path) as f:
        d = json.load(f)
    n, m, p = d["format"]
    if not shape_ok(d["terms"], n, m, p):
        raise ValueError(f"{path}: malformed term shapes")
    if d["rank"] != len(d["terms"]):
        raise ValueError(f"{path}: rank field {d['rank']} != {len(d['terms'])} terms")
    return d


def dump(d, path):
    """Write JSON with one term per line (diff-friendly, still valid JSON)."""
    head = {k: v for k, v in d.items() if k != "terms"}
    lines = ["{"]
    for k, v in head.items():
        lines.append(f"  {json.dumps(k)}: {json.dumps(v, sort_keys=True)},")
    lines.append('  "terms": [')
    tl = [f"    {json.dumps(t, separators=(', ', ': '))}" for t in d["terms"]]
    lines.append(",\n".join(tl))
    lines.append("  ]")
    lines.append("}")
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")
