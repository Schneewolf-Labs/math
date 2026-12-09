#!/usr/bin/env python3
"""Class-23 SAT route (independent of apn8_search.c): orbit-compressed CNF for
"permutation G of F_2^n with G o A = B o G and DU <= bound".

Self-contained: matrices, orbits, centralizers, verification are all recomputed here.
See NOTES.md, "Class 23 SAT route", for the encoding and the symmetry-breaking proofs.

Encoding
  y(r,v)   r = representative of an A-orbit of length L, v any value whose B-orbit has length L.
           Meaning G(r)=v; then G(A^i r) = B^i v (forced by commutation).
  o(r,k)   bit k of G(r) (reps only); o(x,k) for x=A^i r is the XOR of o(r,.) given by row k of B^i
           (Tseitin chain, shared per point).
  e(p,k)   bit k of G(x)^G(x^a) for pair p={x,x^a}, a in a set of reps of A-orbits on F_2^n \\ 0.
  d(p,b)   implied (one-directional) by e(p)=b.
  Rows: ALO_v y(r,v);   y(r,v) -> o(r,.)=v;  o(r,.)=v -> y(r,v) (allowed v) / forbidden (other v).
  Columns: for each B-orbit O' of values, exactly one y(r,v) with v in O' (seq. counter AMO + ALO).
  Cells: for each a-rep and b, at most bound/2 of d(p,b) over the 2^(n-1) pairs (Sinz seq. counter).
  Equivariance: pairs {A^j x, A^j x ^ A^j a} land in cell (A^j a, B^j b) with the same multiplicity,
  so cells of a-reps suffice (lossless).
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import random
import subprocess
import sys
import time

CADICAL = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical")


# ---------------------------------------------------------------- linear algebra
def apply(cols, x):
    y, i = 0, 0
    while x:
        if x & 1:
            y ^= cols[i]
        x >>= 1
        i += 1
    return y


def companion_cols(blocks):
    """Ones on subdiagonal, coefficients in last column, first block on low bits."""
    cols, off = [], 0
    for p in blocks:
        d = p.bit_length() - 1
        for i in range(d):
            c = (1 << (i + 1)) if i + 1 < d else (p ^ (1 << d))
            cols.append(c << off)
        off += d
    return cols


def rank(vecs):
    piv = {}
    r = 0
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                r += 1
                break
    return r


def commutant_basis(Acols, n):
    """Basis of {X : XA = AX}, each X as a tuple of n column ints (Gaussian elimination over GF2)."""
    N = n * n
    rows = []  # equations on the n*n unknowns X[i][j] (bit i of column j) -> var index j*n+i
    for j in range(n):          # column j of XA - AX
        for i in range(n):      # bit i
            eq = 0
            # (XA)_col j = X applied to Acols[j] = sum_{l in Acols[j]} Xcol l
            for l in range(n):
                if Acols[j] >> l & 1:
                    eq ^= 1 << (l * n + i)
            # (AX)_col j bit i = sum_m A[i][m] X[m][j]
            for m in range(n):
                if Acols[m] >> i & 1:
                    eq ^= 1 << (j * n + m)
            rows.append(eq)
    # nullspace of rows
    piv = {}
    for eq in rows:
        for h, pv in piv.items():
            if eq >> h & 1:
                eq ^= pv
        if eq:
            h = eq.bit_length() - 1
            for k in list(piv):
                if piv[k] >> h & 1:
                    piv[k] ^= eq
            piv[h] = eq
    free = [v for v in range(N) if v not in piv]
    basis = []
    for f in free:
        sol = 1 << f
        for h, pv in piv.items():
            if pv >> f & 1:
                sol |= 1 << h
        basis.append(tuple((sol >> (j * n)) & ((1 << n) - 1) for j in range(n)))
    return basis


def centralizer(Acols, n):
    basis = commutant_basis(Acols, n)
    group = []
    for mask in range(1 << len(basis)):
        cols = [0] * n
        for t, B in enumerate(basis):
            if mask >> t & 1:
                cols = [c ^ b for c, b in zip(cols, B)]
        if rank(cols) == n:
            group.append(tuple(cols))
    return len(basis), group


def cycles(T):
    seen, out = set(), []
    for x in range(len(T)):
        if x in seen:
            continue
        c, y = [], x
        while y not in seen:
            c.append(y)
            seen.add(y)
            y = T[y]
        out.append(c)
    return out


# ---------------------------------------------------------------- instances
CLASSES = {
    ("7", "23"): ([7, 7, 9], [7, 7, 9]),
    ("7", "4"): ([191], [253]),
    ("7", "5"): ([193], [253]),
    ("6", "5"): ([0x7f], [0x7f]),
    ("6", "1"): ([0x4d], [0x7b]),
    ("6", "2"): ([0x6f], [0x7b]),
    ("6", "3"): ([0x71], [0x7b]),
}


class Inst:
    def __init__(self, n, ablocks, bblocks):
        self.n, self.N = n, 1 << n
        self.Ac, self.Bc = companion_cols(ablocks), companion_cols(bblocks)
        assert len(self.Ac) == n and len(self.Bc) == n
        self.A = [apply(self.Ac, x) for x in range(self.N)]
        self.B = [apply(self.Bc, x) for x in range(self.N)]
        assert sorted(self.A) == list(range(self.N)) and sorted(self.B) == list(range(self.N))
        self.aorb = cycles(self.A)           # input orbits; rep = first element = min? ensure min
        self.aorb = [sorted_cycle(c, self.A) for c in self.aorb]
        self.borb = [sorted_cycle(c, self.B) for c in cycles(self.B)]
        self.blen = {v: len(c) for c in self.borb for v in c}
        self.bidx = {v: i for i, c in enumerate(self.borb) for v in c}
        self.where = {}  # x -> (orbit index, i) with x = A^i rep
        for oi, c in enumerate(self.aorb):
            for i, x in enumerate(c):
                self.where[x] = (oi, i)
        # B^i as column lists
        self.Bpow = [list(range(0))]
        P = [1 << k for k in range(n)]
        self.Bpow = []
        for i in range(max(len(c) for c in self.aorb) + 1):
            self.Bpow.append(P)
            P = [apply(self.Bc, c) for c in P]

    def bpow_apply(self, i, v):
        return apply(self.Bpow[i], v)


def sorted_cycle(c, T):
    r = min(c)
    out, y = [r], T[r]
    while y != r:
        out.append(y)
        y = T[y]
    return out


# ---------------------------------------------------------------- CNF builder
class CNF:
    def __init__(self):
        self.nv = 0
        self.cls = []

    def var(self):
        self.nv += 1
        return self.nv

    def add(self, c):
        self.cls.append(c)

    def atmost(self, lits, k):
        """Sinz sequential counter, at most k of lits."""
        m = len(lits)
        if m <= k:
            return
        if k == 1 and m <= 5:
            for a, b in itertools.combinations(lits, 2):
                self.add([-a, -b])
            return
        s = [[self.var() for _ in range(k)] for _ in range(m - 1)]
        self.add([-lits[0], s[0][0]])
        for j in range(1, k):
            self.add([-s[0][j]])
        for i in range(1, m - 1):
            self.add([-lits[i], s[i][0]])
            self.add([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                self.add([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.add([-s[i - 1][j], s[i][j]])
            self.add([-lits[i], -s[i - 1][k - 1]])
        self.add([-lits[m - 1], -s[m - 2][k - 1]])

    def xor(self, lits):
        """Return a literal equal to XOR of lits (lits nonempty) or None for constant 0."""
        if not lits:
            return None
        cur = lits[0]
        for l in lits[1:]:
            z = self.var()
            a, b = cur, l
            self.add([-z, a, b]); self.add([-z, -a, -b]); self.add([z, -a, b]); self.add([z, a, -b])
            cur = z
        return cur

    def write(self, path, extra=()):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nv} {len(self.cls) + len(extra)}\n")
            for c in self.cls:
                f.write(" ".join(map(str, c)) + " 0\n")
            for c in extra:
                f.write(" ".join(map(str, c)) + " 0\n")


def build(I: Inst, bound: int, sym: int, info: dict):
    n, N = I.n, I.N
    F = CNF()
    Y = {}
    reps = [c[0] for c in I.aorb]
    for oi, c in enumerate(I.aorb):
        L = len(c)
        for v in range(N):
            if I.blen[v] == L:
                Y[oi, v] = F.var()
    O = {oi: [F.var() for _ in range(n)] for oi in range(len(I.aorb))}
    # rows
    for oi, c in enumerate(I.aorb):
        vals = [v for v in range(N) if (oi, v) in Y]
        F.add([Y[oi, v] for v in vals])
        for v in vals:
            for k in range(n):
                F.add([-Y[oi, v], O[oi][k] if v >> k & 1 else -O[oi][k]])
        for v in range(N):
            pat = [(-O[oi][k] if v >> k & 1 else O[oi][k]) for k in range(n)]
            F.add(pat + ([Y[oi, v]] if (oi, v) in Y else []))
    # columns: each B-orbit hit exactly once
    for bi, bc in enumerate(I.borb):
        lits = [Y[oi, v] for v in bc for oi in range(len(I.aorb)) if (oi, v) in Y]
        F.add(lits)
        F.atmost(lits, 1)
    # per-point output bits: o(x) = B^i o(rep)
    PB = {}
    for x in range(N):
        oi, i = I.where[x]
        cols = I.Bpow[i]
        PB[x] = []
        for k in range(n):
            src = [O[oi][l] for l in range(n) if cols[l] >> k & 1]
            PB[x].append(F.xor(src))
    nv_core = F.nv
    # a-reps: reps of A-orbits on nonzero differences
    arep = [c[0] for c in I.aorb if c[0] != 0]
    npairs = 0
    for a in arep:
        pairs = [(x, x ^ a) for x in range(N) if x < x ^ a]
        D = {b: [] for b in range(N)}
        for (x, z) in pairs:
            npairs += 1
            e = []
            for k in range(n):
                p, q = PB[x][k], PB[z][k]
                if p is None and q is None:
                    e.append(None)
                elif p is None or q is None:
                    e.append(p if q is None else q)
                else:
                    e.append(F.xor([p, q]))
            for b in range(N):
                cl, ok = [], True
                for k in range(n):
                    bit = b >> k & 1
                    if e[k] is None:
                        if bit:
                            ok = False
                            break
                    else:
                        cl.append(-e[k] if bit else e[k])
                if not ok:
                    continue
                if b == 0:
                    F.add(cl)  # outputs must differ (also implied by bijectivity)
                    continue
                d = F.var()
                F.add(cl + [d])
                D[b].append(d)
        for b in range(1, N):
            F.atmost(D[b], bound // 2)
    info.update(n_orbits=len(I.aorb), n_arep=len(arep), n_pairs_encoded=npairs, y_vars=len(Y),
                core_vars=nv_core)
    # ------------------------------------------------ symmetry breaking
    units = []
    zero_oi = I.where[0][0]
    if sym >= 0:  # S0: G(0)=0 (output translation by G(0) in Fix(B))
        units.append([Y[zero_oi, 0]])
    sb = {}
    if sym >= 1:
        _, CB = centralizer(I.Bc, n)
        _, CA = centralizer(I.Ac, n)
        sb.update(order_CA=len(CA), order_CB=len(CB))
        # r0: first rep of an orbit of maximal length (non-fixed)
        o0 = max(range(len(I.aorb)), key=lambda oi: (len(I.aorb[oi]), -oi))
        r0 = I.aorb[o0][0]
        vorb = orbits_under(CB, N)
        mins = {min(o) for o in vorb}
        allowed0 = sorted(v for v in mins if (o0, v) in Y)
        for v in range(N):
            if (o0, v) in Y and v not in allowed0:
                units.append([-Y[o0, v]])
        sb.update(r0=r0, allowed_G_r0=allowed0, out_orbits=len(vorb))
        if sym >= 2:
            stab = [M for M in CA if apply(M, r0) == r0]
            iorb = orbits_under(stab, N)
            imins = {min(o) for o in iorb}
            sb.update(stab_in_r0=len(stab), stab_orbits=len(iorb), S2={})
            for v0 in allowed0:
                # u: least value with B-orbit length equal to len(orbit r0), not in B-orbit of v0
                us = [w for w in range(N) if I.blen[w] == I.blen[v0] and I.bidx[w] != I.bidx[v0]]
                if not us:  # single orbit of this length: S2 not applicable
                    sb["S2"][str(v0)] = None
                    continue
                u = min(us)
                forb = []
                for x in range(N):
                    if x in imins:
                        continue
                    oi, i = I.where[x]
                    # G(x)=u  <=>  y(oi, B^{-i} u)
                    L = len(I.aorb[oi])
                    v = I.bpow_apply((L - i) % L, u)
                    if (oi, v) in Y:
                        F.add([-Y[o0, v0], -Y[oi, v]])
                        forb.append(x)
                sb["S2"][str(v0)] = {"u": u, "forbidden_preimages": len(forb)}
    for u in units:
        F.add(u)
    info["sym"] = sb
    info.update(vars=F.nv, clauses=len(F.cls))
    return F, Y


def orbits_under(group, N):
    parent = list(range(N))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for M in group:
        for x in range(N):
            a, b = find(x), find(apply(M, x))
            if a != b:
                parent[a] = b
    res = {}
    for x in range(N):
        res.setdefault(find(x), []).append(x)
    return list(res.values())


# ---------------------------------------------------------------- decode/verify (independent)
def decode(I, Y, true):
    G = [None] * I.N
    for (oi, v), var in Y.items():
        if var in true:
            c = I.aorb[oi]
            for i, x in enumerate(c):
                assert G[x] is None
                G[x] = I.bpow_apply(i, v)
    return G


def verify(I, G, bound):
    N = I.N
    assert sorted(G) == list(range(N)), "not a permutation"
    assert all(G[I.A[x]] == I.B[G[x]] for x in range(N)), "does not commute"
    du = 0
    for a in range(1, N):
        cnt = [0] * N
        for x in range(N):
            cnt[G[x] ^ G[x ^ a]] += 1
        du = max(du, max(cnt))
    assert du <= bound, du
    return du


def solve(path, timeout, cadical=CADICAL, extra=()):
    t0 = time.time()
    try:
        r = subprocess.run([cadical, "-q", "-t", str(timeout), *extra, path],
                           capture_output=True, text=True, timeout=timeout + 60)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", time.time() - t0, set()
    dt = time.time() - t0
    true = {int(t) for line in r.stdout.splitlines() if line.startswith("v ")
            for t in line.split()[1:] if int(t) > 0}
    res = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "UNKNOWN")
    return res, dt, true


def facts23(I):
    fix = [x for x in range(I.N) if I.A[x] == x]
    lens = sorted(len(c) for c in I.aorb)
    k, CA = centralizer(I.Ac, I.n)
    assert fix == [0, 112], fix
    assert lens == [1, 1] + [3] * 42, lens
    assert len(CA) == 181440, len(CA)
    return {"fix": fix, "orbits_len3": 42, "commutant_dim": k, "centralizer_order": len(CA)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", default="7")
    ap.add_argument("--cls", default="23")
    ap.add_argument("--bound", type=int, default=2)
    ap.add_argument("--sym", type=int, default=2)
    ap.add_argument("--out", required=True)
    ap.add_argument("--solve", type=int, default=0, help="timeout seconds; 0 = write only")
    a = ap.parse_args()
    ab, bb = CLASSES[a.n, a.cls]
    I = Inst(int(a.n), ab, bb)
    info = {"n": int(a.n), "class": a.cls, "bound": a.bound, "sym_level": a.sym}
    if (a.n, a.cls) == ("7", "23"):
        info["facts"] = facts23(I)
    F, Y = build(I, a.bound, a.sym, info)
    F.write(a.out)
    info["cnf"] = a.out
    if a.solve:
        res, dt, true = solve(a.out, a.solve)
        info.update(result=res, seconds=round(dt, 2))
        if res == "SAT":
            G = decode(I, Y, true)
            info.update(model=G, model_du=verify(I, G, a.bound), verified=True)
    print(json.dumps(info))


if __name__ == "__main__":
    main()
