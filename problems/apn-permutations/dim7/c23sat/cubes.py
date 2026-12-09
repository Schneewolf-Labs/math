#!/usr/bin/env python3
"""Cube-and-conquer measurement for class 23 (DU<=2, sym level 2).

Cubes = plain enumeration of the y-values of the first `depth` orbits (orbit o0 = the S1-normalized
one, then the next non-fixed orbits in index order). Every complete assignment satisfies exactly one
cube, so the cubes partition the search space (cubes contradicting S1 / injectivity are dropped:
they are refuted by unit propagation and contribute ~0 time). A uniform random sample is solved.
"""
import json
import os
import random
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c23_sat as C  # noqa: E402

depth, nsample, timeout, workers, seed = (int(x) for x in sys.argv[1:6])
out = sys.argv[6]
I = C.Inst(7, [7, 7, 9], [7, 7, 9])
info = {}
F, Y = C.build(I, 2, 2, info)
sb = info["sym"]
o0 = next(oi for oi, c in enumerate(I.aorb) if c[0] == sb["r0"])
others = [oi for oi, c in enumerate(I.aorb) if len(c) == 3 and oi != o0][: depth - 1]
orbs = [o0] + others
vals = {oi: [v for v in range(128) if (oi, v) in Y] for oi in orbs}
vals[o0] = sb["allowed_G_r0"]
cubes = [[]]
for oi in orbs:
    cubes = [cu + [(oi, v)] for cu in cubes for v in vals[oi]
             if all(I.bidx[v] != I.bidx[w] for _, w in cu)]
rng = random.Random(seed)
sample = rng.sample(range(len(cubes)), min(nsample, len(cubes)))
os.makedirs("/tmp/c23s/cubes", exist_ok=True)


def run(ci):
    path = f"/tmp/c23s/cubes/d{depth}_{ci}.cnf"
    F.write(path, extra=[[Y[oi, v]] for oi, v in cubes[ci]])
    res, dt, true = C.solve(path, timeout)
    rec = {"cube": ci, "assign": cubes[ci], "result": res, "seconds": round(dt, 2)}
    if res == "SAT":
        G = C.decode(I, Y, true)
        rec.update(model=G, model_du=C.verify(I, G, 2))
    os.remove(path)
    with open(out, "a") as f:
        f.write(json.dumps(rec) + "\n")
    return rec


with open(out, "a") as f:
    f.write(json.dumps({"header": True, "depth": depth, "orbits": orbs, "n_cubes": len(cubes),
                        "sample": len(sample), "timeout": timeout, "workers": workers, "seed": seed,
                        "vars": info["vars"], "clauses": info["clauses"],
                        "started": time.strftime("%Y-%m-%dT%H:%M:%S")}) + "\n")
with ThreadPoolExecutor(workers) as ex:
    list(ex.map(run, sample))
