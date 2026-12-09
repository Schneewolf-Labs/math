#!/usr/bin/env python3
"""Validation (d) + soundness smoke test of S0-S2: take the saved DU=4 class-23 witness, re-verify it
independently, normalize it by explicit group elements (S0 translation, S1 L in C(A), S2 M in
Stab_C(A)(r0)), then check the normalized table satisfies the DU<=4, sym-2 CNF: (i) fully assigned as a
cube (all 44 y-units), (ii) with only the first k orbits assigned, letting CaDiCaL complete it."""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c23_sat as C  # noqa: E402

here = os.path.dirname(os.path.abspath(__file__))
G = json.load(open(os.path.join(here, "..", "results", "T3_constructed_witness.json")))["table"]
I = C.Inst(7, [7, 7, 9], [7, 7, 9])
out = {"witness_du_raw": C.verify(I, G, 4)}
info = {}
F, Y = C.build(I, 4, 2, info)
sb = info["sym"]
r0 = sb["r0"]
_, CA = C.centralizer(I.Ac, 7)
# S0
c = G[0]
G = [g ^ c for g in G]
# S1: L with L(G(r0)) = min of its orbit
best = min(CA, key=lambda L: C.apply(L, G[r0]))
G = [C.apply(best, g) for g in G]
assert G[r0] in sb["allowed_G_r0"]
v0 = G[r0]
s2 = sb["S2"][str(v0)]
u = s2["u"]
stab = [M for M in CA if C.apply(M, r0) == r0]
Ginv = {g: x for x, g in enumerate(G)}
x = Ginv[u]
# G' = G o M ; G'^{-1}(u) = M^{-1} x ; choose M minimizing M^{-1}x, i.e. any group element N=M^{-1}
N = min(stab, key=lambda N: C.apply(N, x))
# M = N^{-1}: compute by searching the stabilizer for the inverse
Minv = next(M for M in stab if all(C.apply(M, C.apply(N, 1 << k)) == 1 << k for k in range(7)))
G = [G[C.apply(Minv, y)] for y in range(128)]
out["normalized_du"] = C.verify(I, G, 4)
out.update(normalized_G_r0=G[r0], preimage_of_u=G.index(u))
reps = [c[0] for c in I.aorb]
units = [[Y[oi, G[r]]] for oi, r in enumerate(reps)]
path = "/tmp/c23s/witness_full.cnf"
F.write(path, extra=units)
res, dt, _ = C.solve(path, 120)
out["full_cube"] = [res, round(dt, 2)]
for k in (30, 20):
    F.write(path, extra=units[:k])
    res, dt, true = C.solve(path, 300)
    rec = [res, round(dt, 2)]
    if res == "SAT":
        rec.append(C.verify(I, C.decode(I, Y, true), 4))
    out[f"first_{k}_orbits"] = rec
print(json.dumps(out))
