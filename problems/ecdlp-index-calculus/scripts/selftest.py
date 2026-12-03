"""Fast self-test (< 60 s). Exit nonzero on any failure."""
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ec  # noqa: E402
import semaev  # noqa: E402
from baselines import bsgs, rho  # noqa: E402
from index_calculus import index_calculus  # noqa: E402

t0 = time.time()
fails = []


def check(name, cond):
    print(f"[{'PASS' if cond else 'FAIL'}] {name}")
    if not cond:
        fails.append(name)


check("ec: prime-order counting vs brute force, n*R = O, group law", ec.self_check(seed=1))
check("semaev: S3 and S4 vanishing / non-vanishing", semaev.verify(seed=7, bits_list=(20, 40), trials=500))

rng = random.Random(20261203)
E, n, P = ec.gen_curve(24, rng)
for t in range(3):
    k = rng.randrange(1, n)
    Q = E.mul(k, P)
    kb, ob = bsgs(E, n, P, Q)
    kr, orh = rho(E, n, P, Q, rng)
    print(f"  {E} n={n}: k={k} bsgs={kb} ({ob} ops) rho={kr} ({orh} ops)")
    check(f"BSGS 2^24 DLP #{t}", kb == k and E.mul(kb, P) == Q)
    check(f"rho 2^24 DLP #{t}", kr == k and E.mul(kr, P) == Q)

for bits, B in ((16, 128), (18, 256)):
    E, n, P = ec.gen_curve(bits, rng)
    for decomp in ("semaev", "table"):
        k = rng.randrange(1, n)
        Q = E.mul(k, P)
        r = index_calculus(E, n, P, Q, B, rng, decomp)
        print(f"  {E} n={n} B={B} {decomp}: |F|={r['F']} trials={r['trials']} rels={r['rels']} "
              f"k={r['k']} (true {k})")
        check(f"index calculus ({decomp}) 2^{bits} DLP", r["ok"] and r["k"] == k)

print(f"selftest: {len(fails)} failure(s), {time.time() - t0:.1f}s")
sys.exit(1 if fails else 0)
