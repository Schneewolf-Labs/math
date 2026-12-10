#!/usr/bin/env python3
"""Literal finite-model reference for the specified Written on the Wall II statements.

Standard library only. Vertex/edge subsets and path permutations are enumerated;
no graph library, floating point, or conjectural identity is used. Docstring file
names are relative to FormalConjecturesForMathlib/Combinatorics/SimpleGraph unless
prefixed with Mathlib/ or GraphConjecture (see README_py.md).
"""

import argparse
from fractions import Fraction
from functools import cached_property
from itertools import combinations, permutations
import sys


class Graph:
    """A finite simple graph, with vertices 0, ..., n-1."""

    def __init__(self, n, edges):
        self.n = n
        self.vertices = frozenset(range(n))
        adj = [set() for _ in range(n)]
        for u, v in edges:
            if not (0 <= u < n and 0 <= v < n) or u == v:
                raise ValueError("not a simple graph")
            adj[u].add(v)
            adj[v].add(u)
        self.adj = tuple(frozenset(row) for row in adj)
        self.edges = tuple((u, v) for u in range(n) for v in range(u + 1, n)
                           if v in self.adj[u])
        self.degrees = tuple(len(row) for row in self.adj)
        self.path_cache = {}

    def induce(self, vertices):
        """Mathlib/Combinatorics/SimpleGraph/Basic.lean: SimpleGraph.induce."""
        vertices = sorted(vertices)
        return Graph(len(vertices), ((i, j) for i, j in combinations(range(len(vertices)), 2)
                                     if vertices[j] in self.adj[vertices[i]]))

    def complement(self):
        """Mathlib/Combinatorics/SimpleGraph/Basic.lean: SimpleGraph.compl."""
        return Graph(self.n, ((u, v) for u, v in combinations(range(self.n), 2)
                              if v not in self.adj[u]))

    @cached_property
    def distances(self):
        """BFS distances; None represents infinite extended distance, never a float."""
        rows = []
        for start in range(self.n):
            row = [None] * self.n
            row[start] = 0
            queue = [start]
            for v in queue:
                for w in self.adj[v]:
                    if row[w] is None:
                        row[w] = row[v] + 1
                        queue.append(w)
            rows.append(tuple(row))
        return tuple(rows)


def subsets(vertices, descending=False):
    """Enumerate all finite subsets by cardinality using itertools."""
    vertices = tuple(sorted(vertices))
    sizes = range(len(vertices), -1, -1) if descending else range(len(vertices) + 1)
    for size in sizes:
        for subset in combinations(vertices, size):
            yield frozenset(subset)


def nat_sub(a, b):
    """Lean Nat.sub: subtraction truncated at zero."""
    return max(0, a - b)


def getD(values, index, default=0):
    """Lean List.getD: zero-based lookup with the stated default."""
    return values[index] if 0 <= index < len(values) else default


def connected_components(G, vertices=None):
    """Mathlib/.../Connectivity/Connected.lean: ConnectedComponent (finite count)."""
    unseen = set(G.vertices if vertices is None else vertices)
    count = 0
    while unseen:
        count += 1
        queue = [unseen.pop()]
        for v in queue:
            new = G.adj[v] & unseen
            unseen.difference_update(new)
            queue.extend(new)
    return count


def connected(G, vertices=None):
    """Mathlib/.../Connectivity/Connected.lean: Connected; empty is false."""
    return connected_components(G, vertices) == 1


def minDegree(G):
    """Mathlib/Combinatorics/SimpleGraph/Finite.lean: minDegree (Nat)."""
    return min(G.degrees, default=0)


def maxDegree(G):
    """Mathlib/Combinatorics/SimpleGraph/Finite.lean: maxDegree (Nat)."""
    return max(G.degrees, default=0)


def IsIndepSet(G, S):
    """Mathlib/Combinatorics/SimpleGraph/Clique.lean: IsIndepSet."""
    return all(v not in G.adj[u] for u, v in combinations(S, 2))


def indepNum(G):
    """Mathlib/.../Clique.lean: indepNum; Independence.lean: computable_indep_num."""
    return next((len(S) for S in subsets(G.vertices, True) if IsIndepSet(G, S)), 0)


def dist(G, u, v):
    """Mathlib/Combinatorics/SimpleGraph/Metric.lean: dist; unreachable = 0."""
    d = G.distances[u][v]
    return 0 if d is None else d


def eccent(G, v):
    """Mathlib/Combinatorics/SimpleGraph/Diam.lean: eccent; None = ENat top."""
    row = G.distances[v]
    return None if None in row else max(row, default=0)


def radius(G):
    """Mathlib/Combinatorics/SimpleGraph/Diam.lean: radius.toNat; top.toNat = 0."""
    if not connected(G):
        return 0
    return min(eccent(G, v) for v in G.vertices)


def center(G):
    """Mathlib/Combinatorics/SimpleGraph/Diam.lean: center (before toNat)."""
    r = radius(G) if connected(G) else None
    return frozenset(v for v in G.vertices if eccent(G, v) == r)


def Ls(G):
    """SpanningTree.lean: Ls (Real sSup); enumerate all spanning trees' edges.

    A nonempty n-vertex graph with n-1 edges is a tree iff it is connected.
    Degree-one vertices are leaves; the singleton tree has zero leaves.
    """
    if not connected(G):
        return Fraction(0)
    best = 0
    for edges in combinations(G.edges, G.n - 1):
        degrees = [0] * G.n
        for u, v in edges:
            degrees[u] += 1
            degrees[v] += 1
        leaves = degrees.count(1)
        if leaves > best and connected(Graph(G.n, edges)):
            best = leaves
            if best == (2 if G.n == 2 else G.n - 1):
                break  # absolute upper bound, attained by this explicit tree
    return Fraction(best)


def IsBipartite(G, S):
    """Mathlib/.../Coloring.lean: IsBipartite, existence of a two-coloring."""
    colors = {}
    for start in S:
        if start in colors:
            continue
        colors[start] = 0
        queue = [start]
        for u in queue:
            for v in G.adj[u] & S:
                if v in colors:
                    if colors[u] == colors[v]:
                        return False
                else:
                    colors[v] = 1 - colors[u]
                    queue.append(v)
    return True


def largestInducedBipartiteSubgraphSize(G):
    """Induced.lean: largestInducedBipartiteSubgraphSize (Nat sSup)."""
    return next(len(S) for S in subsets(G.vertices, True) if IsBipartite(G, S))


def b(G):
    """Induced.lean: b, largestInducedBipartiteSubgraphSize cast to Real."""
    return Fraction(largestInducedBipartiteSubgraphSize(G))


def internalEdges(G, S):
    """Independence.lean: internalEdges; unordered edges with both ends in S."""
    return tuple((u, v) for u, v in G.edges if u in S and v in S)


def largestInducedTreeSize(G):
    """LargestInducedTree.lean: largestInducedTreeSize (Nat sSup; empty = 0)."""
    return next((len(S) for S in subsets(G.vertices, True)
                 if S and len(internalEdges(G, S)) == len(S) - 1 and connected(G, S)), 0)


def vertexConnectivity(G):
    """Connectivity.lean: vertexConnectivity (Nat sInf, complete case n-1)."""
    if G.n <= 1:
        return 0
    return next(len(S) for S in subsets(G.vertices)
                if not connected(G, G.vertices - S) or len(S) == G.n - 1)


def has_path_on(G, S):
    """Mathlib/.../Paths.lean: Walk.IsPath with support exactly the nonempty S."""
    S = frozenset(S)
    if S not in G.path_cache:
        G.path_cache[S] = bool(S) and any(
            all(v in G.adj[u] for u, v in zip(p, p[1:])) for p in permutations(sorted(S)))
    return G.path_cache[S]


def hamiltonian_path(G):
    """Mathlib/.../Hamiltonian.lean: exists a b (p : Walk a b), p.IsHamiltonian."""
    return int(has_path_on(G, G.vertices))


def degreeMultiset(G):
    """Degrees.lean: degreeMultiset (one entry per vertex, repetitions retained)."""
    return G.degrees


def degreeSequence(G):
    """Degrees.lean: degreeSequence, sorted in nondecreasing order."""
    return sorted(degreeMultiset(G))


def degreeSequenceMultiplicity(G):
    """Degrees.lean: degreeSequenceMultiplicity (Nat; empty list default 0)."""
    ds = degreeSequence(G)
    return max((ds.count(d) for d in ds), default=0)


def secondSmallestDegree(G):
    """Degrees.lean: secondSmallestDegree = degreeSequence.getD 1 0."""
    return getD(degreeSequence(G), 1)


def sortedDegree(G, k):
    """GraphConjecture389a.lean: sortedDegree; Nat k-1 and getD default 0."""
    return getD(degreeSequence(G), nat_sub(k, 1))


def annihilationNumber(G):
    """AnnihilationNumber.lean: annihilationNumber, NOT annihilationNumber'.

    Vertex subsets realize all submultisets of the degree multiset (possibly
    repeatedly), so their maximum cardinality is the specified Finset.Iic sup.
    """
    return next(len(S) for S in subsets(G.vertices, True)
                if sum(G.degrees[v] for v in S) <= len(G.edges))


def IsDominating(G, D):
    """Domination.lean: IsDominating; closed domination."""
    return all(v in D or G.adj[v] & D for v in G.vertices)


def IsTotalDominating(G, D):
    """Domination.lean: IsTotalDominating; vertices of D also need a neighbor."""
    return all(G.adj[v] & D for v in G.vertices)


def totalDominationNumber(G):
    """Domination.lean: totalDominationNumber (Nat sInf; no witness gives 0)."""
    return next((len(D) for D in subsets(G.vertices) if IsTotalDominating(G, D)), 0)


def IsKDominating(G, k, D):
    """Domination.lean: IsKDominating; at least k neighbors, only outside D."""
    return all(len(G.adj[v] & D) >= k for v in G.vertices - D)


def kDominationNumber(G, k):
    """Domination.lean: kDominationNumber (Nat sInf)."""
    return next(len(D) for D in subsets(G.vertices) if IsKDominating(G, k, D))


def IsIndepDominating(G, D):
    """Domination.lean: IsIndepDominating."""
    return IsIndepSet(G, D) and IsDominating(G, D)


def indepDominationNumber(G):
    """Domination.lean: indepDominationNumber (Nat sInf)."""
    return next(len(D) for D in subsets(G.vertices) if IsIndepDominating(G, D))


def matchingNumber(G):
    """Matching.lean: matchingNumber (Real sSup over Subgraph.IsMatching)."""
    for k in range(G.n // 2, -1, -1):
        for edges in combinations(G.edges, k):
            endpoints = [v for edge in edges for v in edge]
            if len(set(endpoints)) == 2 * k:
                return Fraction(k)


def IsPathCover(G, P):
    """PathCover.lean: IsPathCover, disjoint path supports covering all vertices."""
    return (all(not (s & t) for s, t in combinations(P, 2))
            and frozenset().union(*P) == G.vertices
            and all(has_path_on(G, s) for s in P))


def pathCoverNumber(G):
    """PathCover.lean: pathCoverNumber (Nat sInf).

    Enumerate partitions into nonempty path supports, choosing the block
    containing the first remaining vertex to avoid duplicate block orders.
    Memoization only avoids enumerating the same remaining-set problem twice.
    """
    cache = {frozenset(): 0}

    def cover(S):
        if S not in cache:
            if has_path_on(G, S):
                cache[S] = 1
            else:
                first = min(S)
                cache[S] = min(1 + cover(S - T) for T in subsets(S)
                               if first in T and has_path_on(G, T))
        return cache[S]

    return cover(G.vertices)


def numTrianglesAtVertex(G, v):
    """Degrees.lean: numTrianglesAtVertex (3-cliques containing v)."""
    return sum(w in G.adj[u] for u, w in combinations(G.adj[v], 2))


def indepNeighborsCard(G, v):
    """Independence.lean: indepNeighborsCard = indepNum of induced open neighbors."""
    return indepNum(G.induce(G.adj[v]))


def szekeresWilfNumber(G):
    """Degrees.lean: szekeresWilfNumber; max induced min-degree, empty term 0."""
    return max((min(len(G.adj[v] & S) for v in S)
                for S in subsets(G.vertices) if S), default=0)


def distEven(G, v):
    """VertexDistance.lean: distEven; Even (G.dist v w), INCLUDING distance zero."""
    return sum(dist(G, v, w) % 2 == 0 for w in G.vertices)


def maxEccentricityVertices(G):
    """Eccentricity.lean: maxEccentricityVertices = {v | eccent v = ediam}."""
    es = [eccent(G, v) for v in range(G.n)]
    diameter = None if None in es else max(es, default=0)
    return frozenset(v for v in G.vertices if es[v] == diameter)


def distToSet(G, v, S):
    """VertexDistance.lean: distToSet; min natural distance, empty default 0."""
    return min((dist(G, v, s) for s in S), default=0)


def ecc(G, S):
    """VertexDistance.lean: ecc; max distToSet over vertices OUTSIDE S, else 0."""
    return max((distToSet(G, v, S) for v in G.vertices - S), default=0)


def neighborhood(G, S):
    """GraphConjecture392f/418b.lean: local N; union of open neighborhoods."""
    return frozenset(v for v in G.vertices if any(v in G.adj[u] for u in S))


def has_four_cycle(G):
    """GraphConjecture298.lean: four distinct vertices forming any C4, chords OK."""
    return any(b in G.adj[a] and c in G.adj[b] and d in G.adj[c] and a in G.adj[d]
               for a, b, c, d in permutations(range(G.n), 4))


def WP(G):
    """GraphConjecture399c.lean: local WP uses degreeSequence G (not complement)."""
    return max((k for k in range(G.n + 1)
                if 0 < k and k + getD(degreeSequence(G), nat_sub(k, 1)) <= G.n), default=0)


INVARIANTS = ('n', 'm', 'dmin', 'dmax', 'alpha', 'rad', 'Ls', 'b', 'tree', 'kappa',
              'hp', 'd2nd', 'annih', 'gt', 'g2', 'idom', 'mu', 'pc', 'swc', 'mde')
CONJECTURES = ('c84', 'c180', 'c190', 'c199', 'c298', 'c384b', 'c389a', 'c389af',
               'c389ac', 'c392f', 'c399c', 'c402', 'c418b', 'c434d', 'c434e')


def invariants(G):
    """Compute each requested invariant from its own definition."""
    values = (G.n, len(G.edges), minDegree(G), maxDegree(G), indepNum(G), radius(G),
              Ls(G), b(G), largestInducedTreeSize(G), vertexConnectivity(G),
              hamiltonian_path(G), secondSmallestDegree(G), annihilationNumber(G),
              totalDominationNumber(G), kDominationNumber(G, 2), indepDominationNumber(G),
              matchingNumber(G), pathCoverNumber(G), szekeresWilfNumber(G.complement()),
              max((distEven(G, v) for v in G.vertices), default=0))
    return dict(zip(INVARIANTS, values))


def conjectures(G, I):
    """GraphConjecture{84,...,434e}.lean: the 15 category-research-open theorems.

    Each entry is (all hypotheses, left side, right side). Hypotheses include
    Connected, Nontrivial (n >= 2), cardinality, divisibility, and antecedents.
    All Real expressions here are rational, represented by Fraction.
    """
    n = G.n
    conn = connected(G)
    h2, h3, h4 = conn and n >= 2, conn and n > 2, conn and n > 3
    Ad = frozenset(v for v in G.vertices if G.degrees[v] == I['dmin'])
    AD = frozenset(v for v in G.vertices if G.degrees[v] == I['dmax'])
    A2 = frozenset(v for v in G.vertices if G.degrees[v] == 2)
    a2_le = sum(d <= 2 for d in G.degrees)
    NA, NA2 = neighborhood(G, Ad), neighborhood(G, A2)
    T = {numTrianglesAtVertex(G, v) for v in G.vertices}
    local_alpha = [indepNeighborsCard(G, v) for v in range(n)]
    M = sum(x == min(local_alpha) for x in local_alpha)
    multiplicity = degreeSequenceMultiplicity(G)
    B = maxEccentricityVertices(G)
    NB = B | neighborhood(G, B)

    def quartile_rhs(k):
        # RHS has type Int: the final subtraction is NOT Nat subtraction.
        return multiplicity * (sortedDegree(G, k) + a2_le) - 1

    return {
        'c84': (h2 and I['dmin'] > 0,
                Fraction(2 * I['rad'], I['dmin']) if I['dmin'] else Fraction(0), I['tree']),
        'c180': (h2, 1 + I['alpha'] + I['mde'], I['Ls'] + I['b']),
        'c190': (h2 and (I['Ls'] + 1) / 2 <= I['d2nd'], 1, I['hp']),
        'c199': (h2 and nat_sub(I['tree'], 2) <= I['kappa'], 1, I['hp']),
        'c298': (h3, I['gt'], I['annih'] + (0 if has_four_cycle(G) else 1)),
        'c384b': (h3, I['g2'], (2 * n - len(T)) // 2),
        'c389a': (h3 and n % 4 == 0, I['g2'], quartile_rhs(n // 4)),
        'c389af': (h3, I['g2'], quartile_rhs(max(1, n // 4))),
        'c389ac': (h3, I['g2'], quartile_rhs((n + 3) // 4)),
        'c392f': (h3, I['g2'], I['mu'] + matchingNumber(G.induce(NA2))
                  + sum(len(G.adj[v] & NA) == 1 for v in G.vertices)),
        'c399c': (h3, I['g2'], Fraction(2, 3) * WP(G) + 2 * M),
        'c402': (h3, I['g2'], 2 * (sum(not (G.adj[v] & Ad) for v in Ad)
                 + sum(len(G.adj[v] & AD) == 1 for v in G.vertices) + I['gt'])),
        'c418b': (h4, I['idom'], indepNum(G.induce(G.vertices - Ad))
                  + len(internalEdges(G, NA)) * I['pc']),
        'c434d': (h4, I['idom'], I['swc'] - connected_components(G, NB) + 2),
        'c434e': (h4, I['idom'], I['swc'] - ecc(G, center(G)) + 2),
    }


def parse_graph6(text):
    """Decode graph6's column-major upper triangle; tolerate an inline header."""
    text = text.strip()
    if text.startswith('>>graph6<<'):
        text = text[len('>>graph6<<'):]
    if not text:
        raise ValueError('missing graph6 graph')
    data = [ord(c) - 63 for c in text]
    if any(not 0 <= x <= 63 for x in data):
        raise ValueError('invalid graph6 character')
    if data[0] < 63:
        n, offset = data[0], 1
    else:
        if len(data) < 4:
            raise ValueError('truncated graph6 order')
        offset = 8 if data[1] == 63 else 4
        if len(data) < offset:
            raise ValueError('truncated graph6 order')
        n = 0
        for x in data[2:8] if offset == 8 else data[1:4]:
            n = 64 * n + x
    bits_needed = n * (n - 1) // 2
    if len(data) != offset + (bits_needed + 5) // 6:
        raise ValueError('incorrect graph6 payload length')
    edges = []
    bit = 0
    for v in range(n):
        for u in range(v):
            if data[offset + bit // 6] & (1 << (5 - bit % 6)):
                edges.append((u, v))
            bit += 1
    if bits_needed % 6 and data[-1] & ((1 << (6 - bits_needed % 6)) - 1):
        raise ValueError('nonzero graph6 padding')
    return text, Graph(n, edges)


def format_number(value):
    """Exact integer or reduced p/q, with no decimal floating point."""
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else str(value)


def dump_line(text, G):
    I = invariants(G)
    C = conjectures(G, I)
    fields = [text] + [key + '=' + format_number(I[key]) for key in INVARIANTS]
    for key in CONJECTURES:
        h, left, right = C[key]
        fields.append(key + '=' + ('1:' + format_number(left) + ':' + format_number(right)
                                  if h else '0:-:-'))
    return ' '.join(fields)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dump', action='store_true', help='print exact invariants (default)')
    parser.parse_args()
    for lineno, line in enumerate(sys.stdin, 1):
        line = line.strip()
        if not line or line == '>>graph6<<':
            continue
        try:
            text, G = parse_graph6(line)
            if not connected(G):
                raise ValueError('input graph must be nonempty and connected')
            print(dump_line(text, G), flush=True)
        except ValueError as exc:
            print(f'line {lineno}: {exc}', file=sys.stderr)
            return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
