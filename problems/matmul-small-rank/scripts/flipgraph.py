#!/usr/bin/env python3
"""Flip-graph random walk for matrix multiplication schemes over F2 (stdlib only).

Method: M. Kauers and J. Moosbauer, "Flip graphs for matrix multiplication",
arXiv:2212.01175 (2022), referred to as [KM] below. Section numbers are those
of arXiv v1.

  * scheme  = list of rank-one tensors u (x) v (x) w over F2. Each factor is a
              bitmask: U bit i*m+k (n x m), V bit k*p+j (m x p), W bit i*p+j
              (n x p; W indexed like C, i.e. NOT transposed; same convention as
              SchneewolfMath/MatMul.lean). The scheme is correct iff
              sum_t U_t (x) V_t (x) W_t equals the matrix multiplication tensor
              (the Brent equations mod 2).
  * flip    [KM, Def. 4, Sec. 3]: two terms sharing a factor x,
                x(x)y(x)z + x(x)y'(x)z'  ->  x(x)(y+y')(x)z + x(x)y'(x)(z+z'),
              in each of the three positions (over F2, signs vanish).
  * reduction [KM, Def. 2 + Prop. 3, Sec. 2]: a set I of terms that agree in
              one factor x and whose factors y_i in a second position are
              linearly dependent, y_t = sum_{i in J} y_i (J subset I \ {t}).
              Drop term t and add z_t to z_i for i in J; the rank drops by 1
              (by more if some z_i becomes 0, and zero terms are dropped).
              The common special case is two terms sharing two factors.
  * walk    [KM, Alg. 1, Sec. 4]: from a scheme, take random flips; stop as
              soon as a reduction applies (checked after every flip on the
              groups the flip touched) or after the path-length limit L.
              Not implemented: line 4 of Alg. 1 (look one flip ahead for a
              reducible neighbour).
  * pool    [KM, Alg. 2, Sec. 5]: keep up to s schemes of the current level,
              start each Alg. 1 walk from a random pool member, and collect s
              schemes of the next level. With s = 1 this is a single chain that
              retries from the last level's scheme when a walk fails.
  * plus transition (to escape plateaus): NOT part of [KM]. [KM] adds no edges
              to higher levels (Sec. 3 mentions only "splits"; Sec. 6, Question
              3 leaves it open). Plus transitions come from Y. Arai, Y. Ichikawa,
              K. Hukushima, "Adaptive flip graph algorithm for matrix
              multiplication", arXiv:2312.16960 (v2, 2024), Sec. 4.1, Def. 4.1
              and Alg. 3 [AIH]. For two terms differing in all three factors:
                a(x)b(x)c + a'(x)b'(x)c'
                  -> a(x)(b+b')(x)c + a(x)b'(x)(c'-c) + (a'-a)(x)b'(x)c'
              (signs vanish over F2), in any permutation of the positions. This
              raises the rank by 1 and creates shared factors, hence new flips.
              Here: inside a walk, after `--plus-after` flips without a
              reduction, apply one plus transition (at most one level above the
              walk's starting rank). [AIH, Sec. 6.1] use L = 5*10^3. Off by
              default (--plus-after 0).

Invariant: the full tensor sum_t u(x)v(x)w, as one big int bitset, is compared
against the matrix multiplication tensor built directly from the Brent
right-hand side. This runs every --check-every flips, after every level, and at
the end. scheme_io.brent_failures (an independent list-based checker) re-checks
the final scheme before writing.

Usage:
  flipgraph.py --format n m p --target r --seed s --max-steps N --out file.json
  flipgraph.py --selftest      # CI: <2,2,2> rank 8 -> 7, invariant checks, exit 0/1
"""

import argparse
import os
import random
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import scheme_io  # noqa: E402

VERSION = "flipgraph.py 1.0"


class InvariantError(RuntimeError):
    pass


def iter_bits(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


class Format:
    def __init__(self, n, m, p):
        self.n, self.m, self.p = n, m, p
        self.NM, self.MP, self.NP = n * m, m * p, n * p
        self.target_tensor = self._mm_tensor()

    def tensor_index(self, ua, vb, wc):
        return (ua * self.MP + vb) * self.NP + wc

    def _mm_tensor(self):
        """Matrix multiplication tensor, built from the Brent RHS
        [k == k' and i == i' and j == j'] (not from the standard scheme)."""
        n, m, p = self.n, self.m, self.p
        T = 0
        for i in range(n):
            for k in range(m):
                for k2 in range(m):
                    for j in range(p):
                        for i2 in range(n):
                            for j2 in range(p):
                                if k == k2 and i == i2 and j == j2:
                                    T |= 1 << self.tensor_index(i * m + k, k2 * p + j, i2 * p + j2)
        return T

    def tensor(self, terms):
        T = 0
        NP, MP = self.NP, self.MP
        for (u, v, w) in terms:
            for a in iter_bits(u):
                base = a * MP
                for b in iter_bits(v):
                    T ^= w << ((base + b) * NP)
        return T

    def standard(self):
        n, m, p = self.n, self.m, self.p
        return [(1 << (i * m + k), 1 << (k * p + j), 1 << (i * p + j))
                for i in range(n) for k in range(m) for j in range(p)]


def find_dependency(vecs):
    """Over F2: return (t, J) with vecs[t] == XOR of vecs[J] (J excludes t), or None.

    vecs are nonzero ints. Standard incremental elimination keeping, for each
    basis vector, the set (bitmask over list positions) of inputs it combines.
    """
    basis = []  # list of (pivot_bit, vec, combo)
    for idx, v in enumerate(vecs):
        combo = 1 << idx
        for (pb, bv, bc) in basis:
            if (v >> pb) & 1:
                v ^= bv
                combo ^= bc
        if v == 0:
            # combo has bit idx set; vecs[idx] = XOR of the others in combo
            J = [i for i in iter_bits(combo) if i != idx]
            return idx, J
        basis.append((v.bit_length() - 1, v, combo))
    return None


class Walker:
    """Mutable scheme with factor -> term-index maps for each position."""

    def __init__(self, fmt, terms, rng):
        self.fmt = fmt
        self.rng = rng
        self.T = []
        self.G = ({}, {}, {})
        self.dirty = set()
        for t in terms:
            self._add(list(t))
        self.dirty.clear()
        self.stats = {"flips": 0, "reductions": 0, "plus": 0, "zero_drops": 0}

    # -- bookkeeping ------------------------------------------------------
    def rank(self):
        return len(self.T)

    def terms(self):
        return [tuple(t) for t in self.T]

    def _add(self, t):
        i = len(self.T)
        self.T.append(t)
        for pos in range(3):
            self.G[pos].setdefault(t[pos], []).append(i)
            self.dirty.add((pos, t[pos]))

    def _set(self, i, pos, val):
        t = self.T[i]
        old = t[pos]
        lst = self.G[pos][old]
        lst.remove(i)
        if not lst:
            del self.G[pos][old]
        else:
            self.dirty.add((pos, old))
        t[pos] = val
        self.G[pos].setdefault(val, []).append(i)
        # the term's membership changed in its other groups' contents too
        for q in range(3):
            self.dirty.add((q, t[q]))

    def _remove(self, i):
        last = len(self.T) - 1
        t = self.T[i]
        for pos in range(3):
            lst = self.G[pos][t[pos]]
            lst.remove(i)
            if not lst:
                del self.G[pos][t[pos]]
            else:
                self.dirty.add((pos, t[pos]))
        if i != last:
            tl = self.T[last]
            for pos in range(3):
                lst = self.G[pos][tl[pos]]
                lst[lst.index(last)] = i
            self.T[i] = tl
        self.T.pop()

    def _remove_many(self, idxs):
        for i in sorted(set(idxs), reverse=True):
            self._remove(i)

    # -- moves ------------------------------------------------------------
    def random_flip(self):
        """[KM, Def. 4]. Returns False if the scheme has no flip at all."""
        rng = self.rng
        T, G = self.T, self.G
        R = len(T)
        for _ in range(64):
            t = rng.randrange(R)
            pos = rng.randrange(3)
            g = G[pos][T[t][pos]]
            L = len(g)
            if L > 1:
                break
        else:
            cands = [(pos, g) for pos in range(3) for g in G[pos].values() if len(g) > 1]
            if not cands:
                return False
            pos, g = cands[rng.randrange(len(cands))]
            t = g[rng.randrange(len(g))]
            L = len(g)
        k = rng.randrange(L - 1)
        s = g[k]
        if s == t:
            s = g[L - 1]
        y = (pos + 1) % 3
        z = (pos + 2) % 3
        # t: x(x)y(x)z, s: x(x)y'(x)z'  ->  t: x(x)(y+y')(x)z, s: x(x)y'(x)(z+z')
        ty = T[t][y] ^ T[s][y]
        sz = T[s][z] ^ T[t][z]
        self._set(t, y, ty)
        self._set(s, z, sz)
        self.stats["flips"] += 1
        zeros = [i for i in (t, s) if T[i][y] == 0 or T[i][z] == 0]
        if zeros:  # only if the pair already shared two factors (was reducible)
            self.stats["zero_drops"] += len(zeros)
            self._remove_many(zeros)
        return True

    def reduce_dirty(self):
        """Apply [KM, Prop. 3] reductions on the touched groups until none apply.
        Returns the number of rank-lowering reductions applied."""
        count = 0
        T, G = self.T, self.G
        while self.dirty:
            pos, val = self.dirty.pop()
            g = G[pos].get(val)
            if g is None or len(g) < 2:
                continue
            for q in ((pos + 1) % 3, (pos + 2) % 3):
                if len(g) == 2:
                    a, b = g
                    if T[a][q] != T[b][q]:
                        continue
                    dep = (1, [0])
                else:
                    dep = find_dependency([T[i][q] for i in g])
                    if dep is None:
                        continue
                r = 3 - pos - q
                ti = g[dep[0]]
                Js = [g[j] for j in dep[1]]
                zt = T[ti][r]
                dead = [ti]
                for i in Js:
                    nz = T[i][r] ^ zt
                    self._set(i, r, nz)
                    if nz == 0:
                        dead.append(i)
                        self.stats["zero_drops"] += 1
                self._remove_many(dead)
                count += 1
                self.stats["reductions"] += 1
                self.dirty.add((pos, val))
                break
        return count

    def plus_transition(self):
        """[AIH, Def. 4.1] plus transition on two terms differing in all factors:
        a(x)b(x)c + a'(x)b'(x)c' -> a(x)(b+b')(x)c + a(x)b'(x)(c'+c) + (a'+a)(x)b'(x)c'.
        Applied with a random rotation of the three positions. Returns False if
        no suitable pair was found."""
        rng = self.rng
        T = self.T
        R = len(T)
        for _ in range(100):
            i, j = rng.sample(range(R), 2)
            ti, tj = T[i], T[j]
            if ti[0] != tj[0] and ti[1] != tj[1] and ti[2] != tj[2]:
                break
        else:
            return False
        rot = rng.randrange(3)
        A, B, C = rot, (rot + 1) % 3, (rot + 2) % 3
        a, b, c = ti[A], ti[B], ti[C]
        a2, b2, c2 = tj[A], tj[B], tj[C]
        new = [None, None, None]
        new[0] = (a, b ^ b2, c)
        new[1] = (a, b2, c ^ c2)
        new[2] = (a ^ a2, b2, c2)
        self._remove_many([i, j])
        for (x, y, z) in new:
            t = [0, 0, 0]
            t[A], t[B], t[C] = x, y, z
            self._add(t)
        self.dirty.clear()  # do not immediately undo it by reducing
        self.stats["plus"] += 1
        return True

    # -- invariant ----------------------------------------------------------
    def check(self, where=""):
        for t in self.T:
            if 0 in t:
                raise InvariantError(f"zero factor in term {t} {where}")
        if self.fmt.tensor(self.T) != self.fmt.target_tensor:
            raise InvariantError(f"Brent equations mod 2 violated {where}")


def walk_alg1(W, limit, check_every, plus_after, counter):
    """[KM, Alg. 1]: random flips until a reduction fires or `limit` flips.
    With plus_after > 0, apply a plus transition after that many flips without
    a reduction (never more than one level above the starting rank).
    Returns True if the rank dropped below the starting rank."""
    r0 = W.rank()
    if W.reduce_dirty():
        pass
    since = 0
    for _ in range(limit):
        if W.rank() < r0:
            return True
        if not W.random_flip():
            return W.rank() < r0
        counter[0] += 1
        since += 1
        if check_every and counter[0] % check_every == 0:
            W.check(f"at step {counter[0]}")
        if W.reduce_dirty():
            since = 0
            if W.rank() < r0:
                return True
        if plus_after and since >= plus_after and W.rank() <= r0:
            if W.plus_transition():
                since = 0
    return W.rank() < r0


def search(n, m, p, target, seed, max_steps, path_limit, pool_size, plus_after,
           check_every, restarts=1, start=None, log=None, time_limit=None):
    """Alg. 2 of [KM] with pool size `pool_size`, run for up to `restarts`
    independent restarts from the standard algorithm (or `start`), each with a
    budget of `max_steps` flips. Returns (best_terms, meta)."""
    fmt = Format(n, m, p)
    rng = random.Random(seed)
    t0 = time.time()
    best = None
    history = []
    total_steps = 0
    totals = {"flips": 0, "reductions": 0, "plus": 0, "zero_drops": 0}
    invariant_checks = 0
    success = False
    restart_used = 0
    for restart in range(restarts):
        restart_used = restart + 1
        init = start if start is not None else fmt.standard()
        W0 = Walker(fmt, init, rng)
        W0.check("on the start scheme")
        invariant_checks += 1
        pool = [W0.terms()]
        level = W0.rank()
        counter = [0]
        if best is None or level < len(best):
            best = list(pool[0])
        if log:
            log(f"restart {restart}: start rank {level}")
        while level > target and counter[0] < max_steps:
            if time_limit and time.time() - t0 > time_limit:
                break
            nxt = []
            while len(nxt) < pool_size and counter[0] < max_steps:
                if time_limit and time.time() - t0 > time_limit:
                    break
                S = pool[rng.randrange(len(pool))]
                W = Walker(fmt, S, rng)
                ok = walk_alg1(W, min(path_limit, max_steps - counter[0]),
                               check_every, plus_after, counter)
                for k in totals:
                    totals[k] += W.stats[k]
                if ok:
                    W.check(f"after reaching rank {W.rank()}")
                    invariant_checks += 1
                    nxt.append(W.terms())
            if not nxt:
                break
            pool = nxt
            level = min(len(s) for s in pool)
            pool = [s for s in pool if len(s) == level] or pool
            history.append({"restart": restart, "rank": level,
                            "step": counter[0], "seconds": round(time.time() - t0, 3)})
            if log:
                log(f"  rank {level} at step {counter[0]} ({time.time() - t0:.1f}s)")
            if level < len(best):
                best = list(pool[0])
        total_steps += counter[0]
        if len(best) <= target:
            success = True
            break
        if time_limit and time.time() - t0 > time_limit:
            break
    # final invariant check, then the independent list-based checker
    fmt_check = Walker(fmt, best, rng)
    fmt_check.check("on the final scheme")
    invariant_checks += 1
    terms = scheme_io.bits_to_terms(best, n, m, p)
    fails = scheme_io.brent_failures(terms, n, m, p, modulus=2, limit=5)
    if fails:
        raise InvariantError(f"independent checker rejects final scheme: {fails}")
    meta = {
        "tool": VERSION,
        "method": "flip graph random walk over F2 (Kauers-Moosbauer arXiv:2212.01175 "
                  "Alg. 1/Alg. 2)" + (" + plus transitions (Arai-Ichikawa-Hukushima arXiv:2312.16960 Def. 4.1)"
                                       if plus_after else ""),
        "seed": seed, "target": target, "reached_rank": len(best),
        "success": success, "max_steps": max_steps, "path_limit": path_limit,
        "pool_size": pool_size, "plus_after": plus_after, "check_every": check_every,
        "restarts_allowed": restarts, "restarts_used": restart_used,
        "steps_total": total_steps, "seconds": round(time.time() - t0, 3),
        "history": history, "invariant_checks": invariant_checks,
        **totals,
    }
    return best, meta


def git_commit():
    try:
        return subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True,
                              text=True, timeout=5,
                              cwd=os.path.dirname(os.path.abspath(__file__))).stdout.strip()
    except Exception:
        return ""


def write_json(path, n, m, p, terms, meta):
    d = {"format": [n, m, p], "rank": len(terms), "ring": "F2",
         "terms": scheme_io.bits_to_terms(terms, n, m, p), "meta": meta}
    scheme_io.dump(d, path)


def selftest():
    ok = True
    t0 = time.time()
    fmt = Format(2, 2, 2)
    # 1. the invariant check accepts the standard scheme and rejects corruptions
    std = fmt.standard()
    Walker(fmt, std, random.Random(0)).check("standard")
    for idx in range(len(std)):
        for pos in range(3):
            bad = [list(t) for t in std]
            bad[idx][pos] ^= 1 << 1 if bad[idx][pos] != 2 else 1
            try:
                Walker(fmt, bad, random.Random(0)).check("corrupt")
                print(f"FAIL: corruption of term {idx} pos {pos} not detected")
                ok = False
            except InvariantError:
                pass
    print("[1] invariant check: standard <2,2,2> accepted, 24 single-bit corruptions rejected"
          if ok else "[1] invariant check FAILED")
    # 2. flips preserve the invariant (checked after every single step)
    W = Walker(Format(3, 3, 3), Format(3, 3, 3).standard(), random.Random(1))
    for s in range(3000):
        W.random_flip()
        W.reduce_dirty()
        W.check(f"selftest flip {s}")
        if s % 500 == 0:
            W.plus_transition()
            W.check(f"selftest plus {s}")
    print(f"[2] 3000 random <3,3,3> flips/reductions + 6 plus transitions, invariant "
          f"checked every step: OK (rank now {W.rank()}, {W.stats})")
    # 3. the search reaches Strassen's rank 7 from the standard rank-8 scheme
    best, meta = search(2, 2, 2, target=7, seed=1, max_steps=200000, path_limit=20000,
                        pool_size=1, plus_after=0, check_every=1, restarts=5)
    terms = scheme_io.bits_to_terms(best, 2, 2, 2)
    fails = scheme_io.brent_failures(terms, 2, 2, 2, modulus=2)
    print(f"[3] <2,2,2>: rank {len(best)} after {meta['steps_total']} flips, "
          f"{meta['seconds']}s, independent Brent check mod 2: {len(fails)} failures")
    ok &= len(best) == 7 and not fails
    # 4. <3,3,3> with a small budget gets below 27 (sanity, not the record)
    best3, meta3 = search(3, 3, 3, target=25, seed=1, max_steps=300000, path_limit=100000,
                          pool_size=1, plus_after=0, check_every=1000, restarts=1)
    print(f"[4] <3,3,3>: rank {len(best3)} after {meta3['steps_total']} flips "
          f"({meta3['seconds']}s)")
    ok &= len(best3) < 27
    print(f"selftest {'PASSED' if ok else 'FAILED'} in {time.time() - t0:.1f}s")
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--format", nargs=3, type=int, metavar=("N", "M", "P"))
    ap.add_argument("--target", type=int)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--max-steps", type=int, default=10**6,
                    help="flip budget per restart")
    ap.add_argument("--path-limit", type=int, default=10**6,
                    help="L in [KM, Alg. 1]: max flips per walk before giving up")
    ap.add_argument("--pool", type=int, default=1, help="s in [KM, Alg. 2]")
    ap.add_argument("--plus-after", type=int, default=0,
                    help="plus transition after this many flips w/o reduction (0 = off)")
    ap.add_argument("--restarts", type=int, default=1)
    ap.add_argument("--check-every", type=int, default=10000,
                    help="invariant check period in flips (0 = only per level/end)")
    ap.add_argument("--time-limit", type=float, default=None, help="seconds")
    ap.add_argument("--out")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    if not a.format or a.target is None or not a.out:
        ap.error("--format, --target and --out are required (or use --selftest)")
    n, m, p = a.format
    log = None if a.quiet else (lambda s: print(s, flush=True))
    best, meta = search(n, m, p, a.target, a.seed, a.max_steps, a.path_limit, a.pool,
                        a.plus_after, a.check_every, a.restarts, log=log,
                        time_limit=a.time_limit)
    meta["git_commit"] = git_commit()
    meta["argv"] = sys.argv[1:]
    write_json(a.out, n, m, p, best, meta)
    print(f"<{n},{m},{p}> seed {a.seed}: rank {len(best)} (target {a.target}, "
          f"{'reached' if meta['success'] else 'NOT reached'}), {meta['steps_total']} flips, "
          f"{meta['seconds']}s -> {a.out}")
    return 0 if meta["success"] else 2


if __name__ == "__main__":
    sys.exit(main())
