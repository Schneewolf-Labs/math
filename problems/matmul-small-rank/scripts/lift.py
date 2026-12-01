#!/usr/bin/env python3
"""Lift an F2 matrix-multiplication scheme to an integer scheme with the same support.

Input: a scheme JSON with ring "F2" (from flipgraph.py). Output: a scheme JSON with
ring "Z" whose Brent equations hold *exactly* over Z, and whose nonzero entries
are exactly the 1-entries of the input. Exits 0 on success, 2 if lifting fails
(a failure is reported honestly in the output and in --report JSON).

Method (two stages, both restricted to the support: zero entries stay 0):

 1. Hensel lifting, as in Kauers-Moosbauer arXiv:2212.01175, Sec. 5. Write
    x = x_s + 2^s * delta. Then Brent(x) - rhs = Brent(x_s) - rhs
    + 2^s * J(x_0) delta (mod 2^(s+1)), so every step solves a linear system
    over F2 with the *same* Jacobian J(x_0) mod 2. Stage 1 lifts to
    mod 2^K (default K = 32) with free variables = 0, then tries the symmetric
    residue and rational reconstruction ([KM] use rational reconstruction) as an
    integer candidate, and checks it exactly. If the very first system
    (Z2 -> Z4) is inconsistent, no lift with the same support exists. As a
    diagnostic we then also solve that system with *all* entries as unknowns,
    to say whether any Z4 lift exists at all (cf. [KM, Sec. 5]: no rank-47
    <4,4,4> scheme lifts to Z4).

 2. Sign search (used when stage 1's candidate is not an exact integer
    scheme). On the support, an odd entry is 1 + 2*delta mod 4, so the Z4 step
    *is* a choice of signs +-1. The solutions of that F2 system form an affine
    space (after fixing the per-term rescaling gauge: the first support entry
    of each term's U and V is +1). We search that space for a sign vector whose
    Brent equations hold exactly over Z. The search is a seeded random walk /
    annealing over nullspace basis vectors, minimising the L1 error
    sum_E |lhs_E - rhs_E|. It only finds schemes with coefficients in {-1,0,1}.

Usage: lift.py IN.json --out OUT.json [--seed s] [--tries T] [--report R.json]
"""

import argparse
import math
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scheme_io  # noqa: E402

VERSION = "lift.py 1.0"


# ---------------------------------------------------------------- F2 linear algebra
class F2System:
    """Row-reduce rows (mask, b) over F2; columns are bits of `mask`."""

    def __init__(self, nvars):
        self.nvars = nvars
        self.piv = {}  # highest bit -> (mask, b)
        self.consistent = True

    def add(self, mask, b):
        piv = self.piv
        while mask:
            hb = mask.bit_length() - 1
            if hb in piv:
                pm, pb = piv[hb]
                mask ^= pm
                b ^= pb
            else:
                piv[hb] = (mask, b)
                return
        if b:
            self.consistent = False

    def solve(self, rhs_override=None, free_vals=0):
        """Solution with free variables taken from bitmask `free_vals`.
        rhs_override: dict pivot -> b replacing stored right-hand sides (used for
        Hensel steps, where only the rhs changes); requires the rows were added
        with tracked combinations (see HenselSolver)."""
        x = free_vals & ~self.pivot_mask()
        for hb in sorted(self.piv):
            pm, pb = self.piv[hb]
            if rhs_override is not None:
                pb = rhs_override[hb]
            rest = pm & ~(1 << hb)
            if (bin(rest & x).count("1") & 1) ^ pb:
                x |= 1 << hb
        return x

    def pivot_mask(self):
        m = 0
        for hb in self.piv:
            m |= 1 << hb
        return m

    def nullspace(self):
        free = [c for c in range(self.nvars) if c not in self.piv]
        basis = []
        saved = dict(self.piv)
        self.piv = {hb: (pm, 0) for hb, (pm, pb) in saved.items()}
        for f in free:
            basis.append(self.solve(free_vals=1 << f))
        self.piv = saved
        return basis


class Problem:
    """Brent equations of a fixed-support scheme, with variables = support entries."""

    def __init__(self, d, all_entries=False):
        self.n, self.m, self.p = n, m, p = d["format"]
        self.r = len(d["terms"])
        self.shapes = [(n, m), (m, p), (n, p)]
        # variables: (term, pos, row, col)
        self.vars = []
        self.x0 = []
        for t, term in enumerate(d["terms"]):
            for pos, key in enumerate("UVW"):
                R, C = self.shapes[pos]
                for a in range(R):
                    for b in range(C):
                        bit = term[key][a][b] % 2
                        if bit or all_entries:
                            self.vars.append((t, pos, a, b))
                            self.x0.append(bit)
        self.index = {v: i for i, v in enumerate(self.vars)}
        # equations: (i,k,k',j,i',j') <-> (U entry (i,k), V entry (k',j), W entry (i',j'))
        self.eqs = []
        for i in range(n):
            for k in range(m):
                for k2 in range(m):
                    for j in range(p):
                        for i2 in range(n):
                            for j2 in range(p):
                                rhs = 1 if (k == k2 and i == i2 and j == j2) else 0
                                self.eqs.append(((i, k), (k2, j), (i2, j2), rhs))
        # for each equation, list of (iu, iv, iw) variable triples (all present)
        self.monos = []
        for (uk, vk, wk, rhs) in self.eqs:
            lst = []
            for t in range(self.r):
                iu = self.index.get((t, 0) + uk)
                iv = self.index.get((t, 1) + vk)
                iw = self.index.get((t, 2) + wk)
                if iu is not None and iv is not None and iw is not None:
                    lst.append((iu, iv, iw))
            self.monos.append(lst)

    def residuals(self, x):
        return [sum(x[a] * x[b] * x[c] for (a, b, c) in mon) - eq[3]
                for mon, eq in zip(self.monos, self.eqs)]

    def jacobian_rows(self):
        """Rows of J(x0) mod 2, as bitmasks over variables."""
        x0 = self.x0
        rows = []
        for mon in self.monos:
            mask = 0
            for (a, b, c) in mon:
                if x0[b] & x0[c]:
                    mask ^= 1 << a
                if x0[a] & x0[c]:
                    mask ^= 1 << b
                if x0[a] & x0[b]:
                    mask ^= 1 << c
            rows.append(mask)
        return rows

    def to_terms(self, x):
        n, m, p = self.n, self.m, self.p
        terms = [{"U": [[0] * m for _ in range(n)], "V": [[0] * p for _ in range(m)],
                  "W": [[0] * p for _ in range(n)]} for _ in range(self.r)]
        for val, (t, pos, a, b) in zip(x, self.vars):
            terms[t]["UVW"[pos]][a][b] = val
        return terms


class HenselSolver:
    """Solve J delta = c (mod 2) for many right-hand sides c with one elimination."""

    def __init__(self, rows, nvars):
        self.sys = F2System(nvars)
        self.nrows = len(rows)
        # track which original rows make up each stored pivot row
        self.combo = {}
        piv = self.sys.piv
        self.dependent = []  # combos of original rows that reduce to 0 (consistency)
        for idx, mask in enumerate(rows):
            comb = 1 << idx
            while mask:
                hb = mask.bit_length() - 1
                if hb in piv:
                    mask ^= piv[hb][0]
                    comb ^= self.combo[hb]
                else:
                    piv[hb] = (mask, 0)
                    self.combo[hb] = comb
                    break
            if mask == 0:
                self.dependent.append(comb)

    def solve(self, c_bits, free_vals=0):
        """c_bits: int bitmask over rows. Returns delta bitmask or None."""
        for comb in self.dependent:
            if bin(comb & c_bits).count("1") & 1:
                return None
        rhs = {hb: bin(self.combo[hb] & c_bits).count("1") & 1 for hb in self.sys.piv}
        return self.sys.solve(rhs_override=rhs, free_vals=free_vals)


def ratrec(a, M):
    """Rational reconstruction of a mod M: (num, den) with |num|, den <= sqrt(M/2)."""
    bound = math.isqrt(M // 2)
    r0, r1 = M, a % M
    s0, s1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        return None
    if s1 < 0:
        r1, s1 = -r1, -s1
    if math.gcd(r1, s1) != 1:
        return None
    return r1, s1


def hensel(prob, K, rng=None):
    """Lift x0 to a solution mod 2^K. Returns (x mod 2^K, steps) or (None, s_fail)."""
    nv = len(prob.vars)
    solver = HenselSolver(prob.jacobian_rows(), nv)
    x = list(prob.x0)
    M = 1 << K
    for s in range(1, K):
        res = prob.residuals(x)
        if any(v % (1 << s) for v in res):
            raise AssertionError(f"Hensel invariant broken at s={s}")
        c = 0
        for e, v in enumerate(res):
            if (v >> s) & 1:
                c |= 1 << e
        free = rng.getrandbits(nv) if rng else 0
        delta = solver.solve(c, free_vals=free)
        if delta is None:
            return None, s
        for i in range(nv):
            if (delta >> i) & 1:
                x[i] = (x[i] + (1 << s)) % M
    return x, K


# ---------------------------------------------------------------- sign search
class SignSearch:
    """Search {+-1}-assignments on the support satisfying the Brent equations over Z."""

    def __init__(self, prob):
        self.prob = prob
        nv = len(prob.vars)
        rows = prob.jacobian_rows()
        # mod-4 condition: J s = (|S_E| - rhs)/2 mod 2, with x = 1 + 2 s, s in {0,1}
        sysm = F2System(nv)
        for mon, eq, row in zip(prob.monos, prob.eqs, rows):
            cnt = len(mon)
            assert (cnt - eq[3]) % 2 == 0, "input is not valid mod 2"
            sysm.add(row, ((cnt - eq[3]) // 2) & 1)
        # gauge: for each term, the first support entry of U and of V is +1
        first = {}
        for i, (t, pos, a, b) in enumerate(prob.vars):
            if pos < 2 and (t, pos) not in first:
                first[(t, pos)] = i
        self.gauge_fixed = len(first)
        for i in first.values():
            sysm.add(1 << i, 0)
        self.consistent = sysm.consistent
        if not self.consistent:
            return
        self.particular = sysm.solve()
        self.basis = [b for b in sysm.nullspace() if b]
        # term structure for fast evaluation
        self.term_vars = [[[], [], []] for _ in range(prob.r)]
        for i, (t, pos, a, b) in enumerate(prob.vars):
            self.term_vars[t][pos].append(i)
        n, m, p = prob.n, prob.m, prob.p
        self.vidx = []
        for (t, pos, a, b) in prob.vars:
            self.vidx.append(a * (m if pos == 0 else p) + b)
        self.MP, self.NP = m * p, n * p
        size = n * m * m * p * n * p
        self.target = [0] * size
        for i in range(n):
            for k in range(m):
                for j in range(p):
                    self.target[((i * m + k) * self.MP + (k * p + j)) * self.NP + i * p + j] = 1

    def contrib(self, t, s):
        out = []
        U, V, W = self.term_vars[t]
        vi = self.vidx
        MP, NP = self.MP, self.NP
        for a in U:
            sa = -1 if (s >> a) & 1 else 1
            ba = vi[a] * MP
            for b in V:
                sab = -sa if (s >> b) & 1 else sa
                bb = (ba + vi[b]) * NP
                for c in W:
                    out.append((bb + vi[c], -sab if (s >> c) & 1 else sab))
        return out

    def run(self, rng, max_moves, temp0=1.0):
        prob = self.prob
        var_term = [t for (t, _, _, _) in prob.vars]
        s = self.particular
        for b in self.basis:
            if rng.getrandbits(1):
                s ^= b
        T = [0] * len(self.target)
        contribs = [self.contrib(t, s) for t in range(prob.r)]
        for cl in contribs:
            for idx, v in cl:
                T[idx] += v
        err = sum(abs(a - b) for a, b in zip(T, self.target))
        tgt = self.target
        basis_terms = [sorted({var_term[i] for i in range(len(prob.vars)) if (b >> i) & 1})
                       for b in self.basis]
        best = err
        temp = temp0
        for mv in range(max_moves):
            if err == 0:
                return s, 0, mv
            k = rng.randrange(len(self.basis))
            s2 = s ^ self.basis[k]
            touched = {}
            for t in basis_terms[k]:
                for idx, v in contribs[t]:
                    touched[idx] = touched.get(idx, 0) - v
                nc = self.contrib(t, s2)
                for idx, v in nc:
                    touched[idx] = touched.get(idx, 0) + v
            d = 0
            for idx, dv in touched.items():
                if dv:
                    d += abs(T[idx] + dv - tgt[idx]) - abs(T[idx] - tgt[idx])
            if d <= 0 or rng.random() < math.exp(-d / temp):
                s = s2
                for idx, dv in touched.items():
                    T[idx] += dv
                for t in basis_terms[k]:
                    contribs[t] = self.contrib(t, s)
                err += d
                best = min(best, err)
            temp = max(0.05, temp * 0.9995)
        return s, err, max_moves


def main():
    ap = argparse.ArgumentParser(description="Lift an F2 scheme to Z (same support).")
    ap.add_argument("inp")
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--K", type=int, default=32, help="Hensel precision 2^K")
    ap.add_argument("--tries", type=int, default=50, help="sign-search restarts")
    ap.add_argument("--moves", type=int, default=20000, help="moves per sign-search try")
    ap.add_argument("--sign-only", action="store_true",
                    help="skip stage 1 (Hensel) and use only the sign search (testing)")
    a = ap.parse_args()
    t0 = time.time()
    d = scheme_io.load(a.inp)
    n, m, p = d["format"]
    if scheme_io.brent_failures(d["terms"], n, m, p, modulus=2, limit=1):
        print("input is not a valid F2 scheme", file=sys.stderr)
        return 1
    rng = random.Random(a.seed)
    prob = Problem(d)
    report = {"tool": VERSION, "input": os.path.basename(a.inp), "seed": a.seed,
              "support_size": len(prob.vars)}
    found = None

    # stage 1: Hensel with free variables = 0, then reconstruction
    x, s = (None, None) if a.sign_only else hensel(prob, a.K)
    if a.sign_only:
        report["hensel"] = "skipped (--sign-only)"
    elif x is None:
        report["hensel"] = f"no lift with this support beyond Z/2^{s}"
        if s == 1:
            full = Problem(d, all_entries=True)
            xf, sf = hensel(full, 2)
            report["hensel_any_support_Z4"] = "exists" if xf is not None else "none"
    else:
        M = 1 << a.K
        sym = [v - M if v > M // 2 else v for v in x]
        rr = [ratrec(v, M) for v in x]
        cands = [("symmetric residue", sym)]
        if all(q is not None and q[1] == 1 for q in rr):
            cands.append(("rational reconstruction", [q[0] for q in rr]))
        report["hensel"] = f"lifted to Z/2^{a.K}"
        report["hensel_rational_denominators"] = sorted({q[1] for q in rr if q} | (
            {"fail"} if any(q is None for q in rr) else set()), key=str)
        for name, cand in cands:
            terms = prob.to_terms(cand)
            if not scheme_io.brent_failures(terms, n, m, p, limit=1):
                found = (f"Hensel lifting to 2^{a.K} + {name}", terms)
                break
        report["hensel_candidate_exact"] = found is not None

    # stage 2: sign search on the Z4 affine space
    if found is None:
        ss = SignSearch(prob)
        report["sign_gauge_fixed"] = getattr(ss, "gauge_fixed", None)
        if not ss.consistent:
            report["sign_search"] = "mod-4 sign system inconsistent: no +-1 lift"
        else:
            report["sign_space_dim"] = len(ss.basis)
            best_err = None
            for tr in range(a.tries):
                sv, err, mv = ss.run(rng, a.moves)
                best_err = err if best_err is None else min(best_err, err)
                if err == 0:
                    vals = [-1 if (sv >> i) & 1 else 1 for i in range(len(prob.vars))]
                    terms = prob.to_terms(vals)
                    if not scheme_io.brent_failures(terms, n, m, p, limit=1):
                        found = (f"sign search (try {tr}, {mv} moves)", terms)
                        report["sign_search"] = f"exact in try {tr} after {mv} moves"
                        break
            if found is None:
                report["sign_search"] = (f"no exact +-1 scheme in {a.tries} tries x "
                                         f"{a.moves} moves (best L1 error {best_err})")
    report["seconds"] = round(time.time() - t0, 3)
    if found is None:
        report["success"] = False
        print(f"LIFT FAILED: {report}")
        out = dict(d)
        out["meta"] = dict(d.get("meta", {}), lift=report)
        scheme_io.dump(out, a.out + ".failed.json")
        return 2
    method, terms = found
    # same support check + exact Brent check (independent list-based checker)
    for t_in, t_out in zip(d["terms"], terms):
        for key in "UVW":
            for r_in, r_out in zip(t_in[key], t_out[key]):
                for v_in, v_out in zip(r_in, r_out):
                    assert (v_in % 2 == 1) == (v_out != 0), "support changed"
    assert not scheme_io.brent_failures(terms, n, m, p)
    report["success"] = True
    report["method"] = method
    coeffs = sorted({v for t in terms for k in "UVW" for row in t[k] for v in row})
    report["coefficients"] = coeffs
    out = {"format": [n, m, p], "rank": len(terms), "ring": "Z", "terms": terms,
           "meta": {"source_F2": d.get("meta", {}), "lift": report}}
    scheme_io.dump(out, a.out)
    print(f"lifted <{n},{m},{p}> rank {len(terms)} to Z via {method}; "
          f"coefficients {coeffs}; {report['seconds']}s -> {a.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
