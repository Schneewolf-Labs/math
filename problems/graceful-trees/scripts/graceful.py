#!/usr/bin/env python3
"""Graceful Tree Conjecture: exhaustive small-case search (stdlib only, deterministic).

A graceful labeling of a tree T with n vertices (m = n - 1 edges) is a bijection
f : V -> {0, ..., m} such that {|f(u) - f(v)| : uv in E} = {1, ..., m}.

Components
  * free_trees(n)        WROM constant-time generator of all non-isomorphic free
                         trees (Wright, Richmond, Odlyzko, McKay, SIAM J. Comput.
                         15 (1986)), via level sequences.
  * canon(adj)           AHU canonical form (rooted at the centre / bicentre), used
                         to check that the generated trees are pairwise
                         non-isomorphic, plus an independent leaf-extension
                         enumerator for cross-checking small n.
  * find_graceful(adj)   complete backtracking search, driven by edge differences
                         d = m, m-1, ..., 1 (see docstring).
  * is_graceful(adj, f)  the independent verifier (the finite certificate check).

Usage
  graceful.py --selftest                       (< 60 s)
  graceful.py --run NMIN NMAX [--jobs J] [--cert-max N] [--cert-out FILE]
  graceful.py --verify-certs FILE              (re-check a certificate file)
"""
import argparse
import hashlib
import json
import os
import sys
import time

# OEIS A000055: number of free (unlabeled) trees with n nodes, n = 0, 1, 2, ...
A000055 = [1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741,
           19320, 48629, 123867, 317955, 823065, 2144505, 5623756, 14828074,
           39299897, 104636890]


# --------------------------------------------------------------------------
# Tree enumeration: WROM algorithm on level sequences (root level 0).
# --------------------------------------------------------------------------

def _next_rooted_tree(pred, p=None):
    """Beyer-Hedetniemi successor of a rooted level sequence (None when done)."""
    if p is None:
        p = len(pred) - 1
        while pred[p] == 1:
            p -= 1
    if p == 0:
        return None
    q = p - 1
    while pred[q] != pred[p] - 1:
        q -= 1
    res = list(pred)
    for i in range(p, len(res)):
        res[i] = res[i - p + q]
    return res


def _split_tree(layout):
    """Split into the subtree of the first child of the root (re-levelled) and the rest."""
    m = None
    seen_one = False
    for i in range(len(layout)):
        if layout[i] == 1:
            if seen_one:
                m = i
                break
            seen_one = True
    if m is None:
        m = len(layout)
    left = [layout[i] - 1 for i in range(1, m)]
    rest = [0] + [layout[i] for i in range(m, len(layout))]
    return left, rest


def _next_tree(cand):
    left, rest = _split_tree(cand)
    lh, rh = max(left), max(rest)
    valid = rh >= lh
    if valid and rh == lh:
        if len(left) > len(rest):
            valid = False
        elif len(left) == len(rest) and left > rest:
            valid = False
    if valid:
        return cand
    p = len(left)
    new = _next_rooted_tree(cand, p)
    if cand[p] > 2:
        nl, _ = _split_tree(new)
        nlh = max(nl)
        suffix = list(range(1, nlh + 2))
        new[-len(suffix):] = suffix
    return new


def free_trees(n):
    """Yield one level sequence per isomorphism class of free trees on n vertices."""
    if n == 1:
        yield [0]
        return
    if n == 2:
        yield [0, 1]
        return
    layout = list(range(n // 2 + 1)) + list(range(1, (n + 1) // 2))
    while layout is not None:
        layout = _next_tree(layout)
        if layout is not None:
            yield layout
            layout = _next_rooted_tree(layout)


def parents_from_levels(levels):
    """parent[i] for i >= 1 (parent[0] = -1) from a level sequence."""
    n = len(levels)
    par = [-1] * n
    last = {}
    for i, l in enumerate(levels):
        if l > 0:
            par[i] = last[l - 1]
        last[l] = i
    return par


def adj_from_parents(par):
    adj = [[] for _ in par]
    for i, p in enumerate(par):
        if p >= 0:
            adj[i].append(p)
            adj[p].append(i)
    return [tuple(a) for a in adj]


def edges_of(adj):
    return [(u, v) for u in range(len(adj)) for v in adj[u] if u < v]


# --------------------------------------------------------------------------
# Canonical form (AHU) and an independent enumerator for cross-checking.
# --------------------------------------------------------------------------

def centers(adj):
    n = len(adj)
    if n <= 2:
        return list(range(n))
    deg = [len(a) for a in adj]
    layer = [v for v in range(n) if deg[v] == 1]
    left = n
    while left > 2:
        left -= len(layer)
        nxt = []
        for v in layer:
            for w in adj[v]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        layer = nxt
    return layer


def _rooted_code(adj, root, parent):
    # iterative post-order AHU encoding
    stack = [(root, parent, False)]
    code = {}
    while stack:
        v, p, done = stack.pop()
        if done:
            code[v] = "(" + "".join(sorted(code[w] for w in adj[v] if w != p)) + ")"
        else:
            stack.append((v, p, True))
            for w in adj[v]:
                if w != p:
                    stack.append((w, v, False))
    return code[root]


def canon(adj):
    """Canonical string of an unrooted tree: equal iff isomorphic."""
    c = centers(adj)
    if len(c) == 1:
        return _rooted_code(adj, c[0], -1)
    a, b = c
    ca, cb = _rooted_code(adj, a, b), _rooted_code(adj, b, a)
    return "B" + min(ca, cb) + max(ca, cb)


def trees_by_leaf_extension(nmax):
    """Independent enumerator: grow every class on n-1 vertices by one leaf, dedup by canon.
    Returns {n: count}. Only for small n (cross-check of WROM)."""
    counts = {1: 1}
    cur = {canon([()]): [()]}
    for n in range(2, nmax + 1):
        nxt = {}
        for adj in cur.values():
            for v in range(len(adj)):
                new = [list(a) for a in adj] + [[v]]
                new[v].append(n - 1)
                new = [tuple(a) for a in new]
                k = canon(new)
                if k not in nxt:
                    nxt[k] = new
        cur = nxt
        counts[n] = len(cur)
    return counts


# --------------------------------------------------------------------------
# Verifier (the certificate check).
# --------------------------------------------------------------------------

def is_graceful(edges, n, f):
    """Independent check: f is a bijection V -> {0..m} and edge diffs are exactly {1..m}."""
    m = n - 1
    if len(edges) != m or len(f) != n:
        return False
    if sorted(f) != list(range(m + 1)):
        return False
    diffs = sorted(abs(f[u] - f[v]) for u, v in edges)
    return diffs == list(range(1, m + 1))


def is_tree(edges, n):
    if len(edges) != n - 1:
        return False
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n):
            return False
        ru, rv = find(u), find(v)
        if ru == rv:
            return False
        parent[ru] = rv
    return True


# --------------------------------------------------------------------------
# Graceful-labeling search.
# --------------------------------------------------------------------------


class BudgetExceeded(Exception):
    pass


class Search:
    """Complete backtracking search for a graceful labeling.

    Differences are realised in decreasing order d = m, m-1, ..., 1.  Let d be
    the largest difference not yet realised.  The edge that will carry d has
    labels {a, a+d} for some 0 <= a <= m-d, and exactly one of these holds:
      (1)  one of the labels a, a+d is already on a vertex s and the other is
           unused: an unlabelled neighbour of s receives the other label;
      (2)  both labels are unused: some edge with both endpoints unlabelled
           receives them (in either orientation).
    (If both labels are already used, their vertices are non-adjacent, otherwise
    d would already be realised.)  Every graceful labeling is therefore reached
    by this branching, so a return value of None means "no graceful labeling".
    A new vertex label is accepted only if every difference it creates with an
    already-labelled neighbour is unused (and these are pairwise distinct).

    Symmetry breaking: f -> m - f maps graceful labelings to graceful labelings
    and swaps which endpoint of the difference-m edge carries 0.  So for the
    difference-m edge we try each unordered edge {u, v} in one orientation only.
    Twin leaves: in case (1), unlabelled leaves adjacent to s are interchangeable
    (swapping them is an automorphism fixing every labelled vertex), so only the
    first is tried.
    Branch order: case (1) before case (2); first edges by decreasing degree sum.
    """

    __slots__ = ("adj", "n", "m", "lab", "vert", "used", "nodes", "edges", "isleaf",
                 "budget", "connected_only", "seed")

    def __init__(self, adj, m=None, budget=None, connected_only=False, seed=0):
        # m defaults to n-1 (trees).  Passing m = #edges allows the same search on a
        # connected graph (graceful = injective labels in 0..m); used only in --selftest.
        self.adj = adj
        self.n = len(adj)
        self.edges = edges_of(adj)
        self.m = self.n - 1 if m is None else m
        assert len(self.edges) == self.m
        self.isleaf = [len(a) == 1 for a in adj]
        self.budget = budget                  # raise BudgetExceeded after this many nodes
        self.connected_only = connected_only  # skip case (2): fast but INCOMPLETE heuristic
        self.seed = seed                      # 0 = canonical order; >0 = seeded shuffle
        if seed:
            import random
            rng = random.Random(seed)
            rank = list(range(self.n))
            rng.shuffle(rank)
            self.adj = [tuple(sorted(a, key=lambda x: rank[x])) for a in adj]
        self.lab = [-1] * self.n
        self.vert = [-1] * (self.m + 1)
        self.used = [False] * (self.m + 1)
        self.nodes = 0

    def place(self, w, L):
        """Label w with L. Returns the list of realised diffs, or None (no change) if inconsistent."""
        lab, used = self.lab, self.used
        got = []
        for z in self.adj[w]:
            lz = lab[z]
            if lz >= 0:
                dd = L - lz if L > lz else lz - L
                if used[dd]:
                    for x in got:
                        used[x] = False
                    return None
                used[dd] = True
                got.append(dd)
        lab[w] = L
        self.vert[L] = w
        return got

    def unplace(self, w, got):
        self.vert[self.lab[w]] = -1
        self.lab[w] = -1
        used = self.used
        for x in got:
            used[x] = False

    def run(self):
        if self.n == 1:
            return [0]
        m, adj = self.m, self.adj
        order = sorted(self.edges, key=lambda e: (-(len(adj[e[0]]) + len(adj[e[1]])), e))
        if self.seed:
            import random
            random.Random(-self.seed).shuffle(order)
        for u, v in order:
            if len(adj[v]) > len(adj[u]):
                u, v = v, u           # heuristic only: label 0 on the higher-degree end
            g1 = self.place(u, 0)
            g2 = self.place(v, m)
            if self._rec(m - 1):
                return list(self.lab)
            self.unplace(v, g2)
            self.unplace(u, g1)
            # the orientation (u:m, v:0) is the complement f -> m - f: no need to try it
        return None

    def _rec(self, d):
        used = self.used
        while d > 0 and used[d]:
            d -= 1
        if d == 0:
            return True
        self.nodes += 1
        if self.budget is not None and self.nodes > self.budget:
            raise BudgetExceeded
        m, lab, vert, adj, isleaf = self.m, self.lab, self.vert, self.adj, self.isleaf
        # case (1): grow from an already-labelled endpoint
        for a in range(0, m - d + 1):
            b = a + d
            u, v = vert[a], vert[b]
            if u >= 0:
                if v >= 0:
                    continue
                s, L = u, b
            elif v >= 0:
                s, L = v, a
            else:
                continue
            leaf_tried = False
            for w in adj[s]:
                if lab[w] < 0:
                    if isleaf[w]:
                        # unlabelled leaves of s are interchangeable (automorphism fixing
                        # every labelled vertex): trying one of them is complete
                        if leaf_tried:
                            continue
                        leaf_tried = True
                    g = self.place(w, L)
                    if g is not None:
                        if self._rec(d - 1):
                            return True
                        self.unplace(w, g)
        if self.connected_only:
            return False
        # case (2): a fresh edge with both endpoints unlabelled
        for a in range(0, m - d + 1):
            b = a + d
            if vert[a] >= 0 or vert[b] >= 0:
                continue
            for x, y in self.edges:
                if lab[x] >= 0 or lab[y] >= 0:
                    continue
                for p, q in ((x, y), (y, x)):
                    g1 = self.place(p, a)
                    if g1 is None:
                        continue
                    g2 = self.place(q, b)
                    if g2 is not None:
                        if self._rec(d - 1):
                            return True
                        self.unplace(q, g2)
                    self.unplace(p, g1)
        return False


RESTARTS = 40          # seeded connected-only attempts before the complete search
BUDGET0 = 100          # node budget of the first attempt; grows by 3/2 per restart


def find_graceful(adj, restarts=RESTARTS):
    """Return (labeling or None, total search nodes, phase).

    Phase 'heuristic': seeded connected-only attempts (seed 0, 1, 2, ...) with
    growing node budgets.  These are incomplete and only ever used to FIND a
    labeling.  Phase 'complete': the full Search with no budget; only its None
    answer means 'no graceful labeling'.  Deterministic for a given tree.
    """
    total = 0
    budget = BUDGET0
    for seed in range(restarts):
        s = Search(adj, budget=budget, connected_only=True, seed=seed)
        try:
            f = s.run()
        except BudgetExceeded:
            f = None
        total += s.nodes
        if f is not None:
            return f, total, "heuristic"
        budget = budget * 3 // 2
    s = Search(adj)
    f = s.run()
    return f, total + s.nodes, "complete"


def brute_force_graceful(adj):
    """Exhaustive over all (m+1)! labelings - tiny n only (cross-check of completeness)."""
    from itertools import permutations
    n = len(adj)
    ed = edges_of(adj)
    for f in permutations(range(n)):
        if is_graceful(ed, n, list(f)):
            return list(f)
    return None


# --------------------------------------------------------------------------
# Driver.
# --------------------------------------------------------------------------

def _work(batch):
    """Process a batch of level sequences. Returns a summary dict."""
    n = len(batch[0])
    keep_certs = _work.keep_certs
    canons, certs, fails = [], [], []
    top = []
    total_nodes = 0
    ncomplete = 0
    for levels in batch:
        par = parents_from_levels(levels)
        adj = adj_from_parents(par)
        canons.append(hashlib.blake2b(canon(adj).encode(), digest_size=16).digest())
        f, nodes, phase = find_graceful(adj)
        total_nodes += nodes
        if phase == "complete":
            ncomplete += 1
        ed = edges_of(adj)
        if f is None or not is_graceful(ed, n, f):
            fails.append((list(levels), f))
            continue
        if keep_certs:
            certs.append([par[1:], f])
        top.append((nodes, list(levels), f))
        if len(top) > 40:
            top.sort(key=lambda t: -t[0])
            del top[10:]
    top.sort(key=lambda t: -t[0])
    return dict(canons=canons, certs=certs, fails=fails, top=top[:10],
                nodes=total_nodes, count=len(batch), ncomplete=ncomplete)


_work.keep_certs = False


def _init_worker(keep):
    _work.keep_certs = keep


def _batches(n, size):
    batch = []
    for t in free_trees(n):
        batch.append(list(t))
        if len(batch) == size:
            yield batch
            batch = []
    if batch:
        yield batch


def run_n(n, jobs, keep_certs, pool_cache={}):
    t0 = time.time()
    if jobs > 1:
        import multiprocessing as mp
        key = (jobs, keep_certs)
        if key not in pool_cache:
            for p in pool_cache.values():
                p.close()
            pool_cache.clear()
            pool_cache[key] = mp.Pool(jobs, initializer=_init_worker, initargs=(keep_certs,))
        results = pool_cache[key].imap(_work, _batches(n, 500), chunksize=1)
    else:
        _init_worker(keep_certs)
        results = map(_work, _batches(n, 500))
    seen = set()
    dup = 0
    count = 0
    nodes = 0
    ncomplete = 0
    certs, fails, top = [], [], []
    for r in results:
        for c in r["canons"]:
            if c in seen:
                dup += 1
            seen.add(c)
        count += r["count"]
        nodes += r["nodes"]
        ncomplete += r["ncomplete"]
        certs.extend(r["certs"])
        fails.extend(r["fails"])
        top.extend(r["top"])
        top.sort(key=lambda t: -t[0])
        del top[5:]
    return dict(n=n, count=count, distinct=len(seen), dup=dup, nodes=nodes, ncomplete=ncomplete,
                fails=fails, top=top, certs=certs, secs=time.time() - t0)


def verify_cert_file(path):
    with open(path) as fh:
        data = json.load(fh)
    ok = True
    tot = 0
    for key, entries in data["trees"].items():
        n = int(key)
        seen = set()
        for par_tail, f in entries:
            par = [-1] + par_tail
            ed = [(i, p) for i, p in enumerate(par) if p >= 0]
            if not (is_tree(ed, n) and is_graceful(ed, n, f)):
                print(f"BAD certificate n={n}: {par_tail} {f}")
                ok = False
            seen.add(canon(adj_from_parents(par)))
        if len(entries) != A000055[n] or len(seen) != A000055[n]:
            print(f"n={n}: {len(entries)} entries, {len(seen)} iso classes, expected {A000055[n]}")
            ok = False
        tot += len(entries)
    print(f"certificate file {path}: {tot} labelings over n={min(map(int, data['trees']))}.."
          f"{max(map(int, data['trees']))}: {'ALL OK' if ok else 'FAILED'}")
    return ok


def selftest():
    t0 = time.time()
    ok = True

    def check(cond, msg):
        nonlocal ok
        print(("  ok   " if cond else "  FAIL ") + msg)
        ok = ok and cond

    # 1. WROM counts vs A000055, and pairwise non-isomorphism, n <= 13
    for n in range(1, 14):
        trees = list(free_trees(n))
        cs = {canon(adj_from_parents(parents_from_levels(t))) for t in trees}
        check(len(trees) == A000055[n] and len(cs) == len(trees),
              f"n={n}: WROM gives {len(trees)} trees, {len(cs)} distinct (A000055: {A000055[n]})")
    # 2. independent leaf-extension enumerator agrees, n <= 11
    le = trees_by_leaf_extension(11)
    check(all(le[n] == A000055[n] for n in range(1, 12)),
          f"leaf-extension enumerator matches A000055 for n<=11: {[le[n] for n in range(1, 12)]}")
    # 3. known labelings
    p5 = [(0, 1), (1, 2), (2, 3), (3, 4)]
    check(is_graceful(p5, 5, [0, 4, 1, 3, 2]), "P5 with labels 0,4,1,3,2 is graceful")
    star = [(0, i) for i in range(1, 6)]
    check(is_graceful(star, 6, [0, 1, 2, 3, 4, 5]), "K_{1,5} with centre 0 is graceful")
    # 4. verifier rejects non-graceful / non-bijective labelings
    check(not is_graceful(p5, 5, [0, 1, 2, 3, 4]), "P5 with labels 0,1,2,3,4 rejected (diffs all 1)")
    check(not is_graceful(star, 6, [1, 0, 2, 3, 4, 5]), "K_{1,5} with centre 1 rejected (diffs 1,1,2,3,4)")
    check(not is_graceful(p5, 5, [0, 4, 1, 3, 3]), "non-bijective labeling rejected")
    check(not is_graceful(p5[:3], 5, [0, 4, 1, 3, 2]), "wrong edge count rejected")
    # 5. search completeness on tiny trees vs brute force (existence agrees) n <= 7
    agree = True
    for n in range(1, 8):
        for t in free_trees(n):
            adj = adj_from_parents(parents_from_levels(t))
            f = Search(adj).run()            # complete search, no heuristics
            g = brute_force_graceful(adj)
            agree &= (f is None) == (g is None)
    check(agree, "complete search vs brute force: existence agrees for all trees n<=7")
    # 5a. the complete search alone (no heuristic phase) labels every tree n <= 10
    okc = all(Search(adj_from_parents(parents_from_levels(t))).run() is not None
              for n in range(1, 11) for t in free_trees(n))
    check(okc, "complete search alone finds labelings for all trees n<=10")
    # 5c. forcing the complete fallback still works (restarts=0)
    okf = all(is_graceful(edges_of(a), len(a), find_graceful(a, restarts=0)[0])
              for t in free_trees(9) for a in [adj_from_parents(parents_from_levels(t))])
    check(okf, "find_graceful with restarts=0 (complete fallback only) labels all trees n=9")
    # 5b. the 'None' path of the same search, on cycles (graceful iff n = 0, 3 mod 4; Rosa 1967)
    for k in range(3, 10):
        cyc = [tuple(sorted(((i - 1) % k, (i + 1) % k))) for i in range(k)]
        f = Search(cyc, m=k).run()
        ced = [(i, (i + 1) % k) for i in range(k)]
        good = f is not None and len(set(f)) == k and max(f) <= k and \
            sorted(abs(f[u] - f[v]) for u, v in ced) == list(range(1, k + 1))
        check(good == (k % 4 in (0, 3)) and (f is None) == (k % 4 in (1, 2)),
              f"C{k}: search {'finds a verified labeling' if good else 'returns None'}"
              f" (expected {'graceful' if k % 4 in (0, 3) else 'none'})")
    # 6. every tree n <= 11 has a verified labeling
    for n in range(1, 12):
        r = run_n(n, 1, False)
        check(r["count"] == A000055[n] and not r["fails"] and r["dup"] == 0,
              f"n={n}: all {r['count']} trees graceful (search nodes {r['nodes']})")
    el = time.time() - t0
    print(f"selftest {'PASSED' if ok else 'FAILED'} in {el:.1f}s")
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--run", nargs=2, type=int, metavar=("NMIN", "NMAX"))
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--cert-max", type=int, default=0, help="save certificates for n <= this")
    ap.add_argument("--cert-out", default=None)
    ap.add_argument("--verify-certs", default=None)
    args = ap.parse_args()
    if args.selftest:
        sys.exit(0 if selftest() else 1)
    if args.verify_certs:
        sys.exit(0 if verify_cert_file(args.verify_certs) else 1)
    if not args.run:
        ap.print_help()
        sys.exit(2)
    nmin, nmax = args.run
    certs = {}
    all_ok = True
    print(f"# graceful.py --run {nmin} {nmax} --jobs {args.jobs}  (python {sys.version.split()[0]})")
    print(f"{'n':>3} {'trees':>10} {'A000055':>10} {'distinct':>10} {'fails':>5} "
          f"{'nodes':>12} {'max_nodes':>10} {'fallback':>8} {'secs':>9}")
    t_all = time.time()
    for n in range(nmin, nmax + 1):
        r = run_n(n, args.jobs, n <= args.cert_max)
        good = (r["count"] == A000055[n] and r["distinct"] == r["count"] and not r["fails"])
        all_ok &= good
        mx = r["top"][0][0] if r["top"] else 0
        print(f"{n:>3} {r['count']:>10} {A000055[n]:>10} {r['distinct']:>10} {len(r['fails']):>5} "
              f"{r['nodes']:>12} {mx:>10} {r['ncomplete']:>8} {r['secs']:>9.1f}", flush=True)
        for nodes, levels, f in r["top"][:3]:
            print(f"      hard: nodes={nodes} parents={parents_from_levels(levels)[1:]} labels={f}")
        for levels, f in r["fails"]:
            print(f"!!!!! NO GRACEFUL LABELING FOUND: n={n} parents={parents_from_levels(levels)[1:]}")
        if not good:
            print(f"!!!!! n={n} FAILED (count/distinct/fails)", flush=True)
        if n <= args.cert_max:
            certs[str(n)] = r["certs"]
    if args.cert_out and certs:
        with open(args.cert_out, "w") as fh:
            fh.write('{"format":"parents[1..n-1] (parent of vertex i, root 0), labels f[0..n-1]",\n'
                     ' "trees":{\n')
            keys = list(certs)
            for i, k in enumerate(keys):
                fh.write(f'  "{k}":[\n')
                rows = [json.dumps(c, separators=(",", ":")) for c in certs[k]]
                fh.write(",\n".join("   " + r for r in rows))
                fh.write("\n  ]" + ("," if i < len(keys) - 1 else "") + "\n")
            fh.write("}}\n")
        print(f"wrote {sum(len(v) for v in certs.values())} certificates to {args.cert_out}")
    print(f"total {time.time() - t_all:.1f}s: {'ALL TREES GRACEFUL' if all_ok else 'FAILURE'}")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
