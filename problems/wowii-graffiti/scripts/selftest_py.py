#!/usr/bin/env python3
"""Hand calculations, CLI contract checks, and all connected graphs through n=6."""

from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import os
import subprocess
import sys

import wowii_ref as ref


SCRIPT = Path(__file__).with_name('wowii_ref.py')
GENG = os.environ.get('GENG', '/home/nbeerbower/opt/nauty2_9_3/geng')


def run_cli(text, *args):
    return subprocess.run([sys.executable, '-B', str(SCRIPT), *args], input=text,
                          text=True, capture_output=True, check=True).stdout


def read_dump(line):
    parts = line.split(' ')
    assert len(parts) == 1 + len(ref.INVARIANTS) + len(ref.CONJECTURES), line
    assert [p.split('=')[0] for p in parts[1:]] == list(ref.INVARIANTS + ref.CONJECTURES)
    values = dict(p.split('=') for p in parts[1:])
    for key in ref.INVARIANTS:
        number = Fraction(values[key])
        assert ref.format_number(number) == values[key]
        assert number.denominator == 1 and number >= 0
    for key in ref.CONJECTURES:
        h, left, right = values[key].split(':')
        assert h in ('0', '1')
        if h == '0':
            assert values[key] == '0:-:-'
        else:
            assert ref.format_number(Fraction(left)) == left
            assert ref.format_number(Fraction(right)) == right
    return parts[0], values


# Expected values below are hand calculations, not captured reference output.
# P4 has the forced two middle total dominators, three 2-dominators, and two
# independent dominators. Its complement is another P4. K4's complement is empty.
HAND = {
    '@': dict(n=1, m=0, dmin=0, dmax=0, alpha=1, rad=0, Ls=0, b=1, tree=1,
              kappa=0, hp=1, d2nd=0, annih=1, gt=0, g2=1, idom=1, mu=0,
              pc=1, swc=0, mde=1),
    'A_': dict(n=2, m=1, dmin=1, dmax=1, alpha=1, rad=1, Ls=2, b=2, tree=2,
               kappa=1, hp=1, d2nd=1, annih=1, gt=2, g2=2, idom=1, mu=1,
               pc=1, swc=0, mde=1, c190='0:-:-', c199='1:1:1'),
    'Bg': dict(n=3, m=2, alpha=2, rad=1, Ls=2, b=3, tree=3, kappa=1, g2=2,
               gt=2, idom=1, c180='1:5:5', c298='1:2:3', c389a='0:-:-'),
    'Bw': dict(n=3, m=3, alpha=1, b=2, tree=2, kappa=2, g2=2, gt=2,
               c298='1:2:2', c399c='1:2:20/3'),
    'Ch': dict(n=4, m=3, dmin=1, dmax=2, alpha=2, rad=2, Ls=2, b=4, tree=4,
               kappa=1, hp=1, d2nd=1, annih=2, gt=2, g2=3, idom=2, mu=2,
               pc=1, swc=1, mde=2, c84='1:4:4', c199='0:-:-', c418b='1:2:2',
               c434d='1:2:2', c434e='1:2:2'),
    'Cl': dict(n=4, m=4, alpha=2, rad=2, Ls=2, b=4, tree=3, kappa=2,
               gt=2, g2=2, idom=2, mu=2, swc=1, mde=2, c298='1:2:2'),
    'C~': dict(n=4, m=6, dmin=3, dmax=3, alpha=1, rad=1, Ls=3, b=2, tree=2,
               kappa=3, hp=1, d2nd=3, annih=2, gt=2, g2=2, idom=1, mu=2,
               pc=1, swc=0, mde=1, c84='1:2/3:2', c389a='1:2:11',
               c434d='1:1:1', c434e='1:1:2'),
    # K4 with one pendant vertex: degrees [1,3,3,3,4]. The two quartile
    # indices are 1 and 2, so q is 1 or 3; |M|=3 and |A2|=1.
    'D~_': dict(n=5, m=7, g2=3, c389a='0:-:-', c389af='1:3:5', c389ac='1:3:11'),
    # Odd cycle: remove one vertex for a maximum induced tree/bipartite graph.
    # Two total dominators cannot cover C5; three consecutive vertices do.
    'Dhc': dict(n=5, m=5, dmin=2, dmax=2, alpha=2, rad=2, Ls=2, b=4, tree=4,
                kappa=2, hp=1, d2nd=2, annih=2, gt=3, g2=3, idom=2, mu=2,
                pc=1, swc=2, mde=3, c298='1:3:3', c384b='1:3:4'),
    # A star's leaves are forced into every 2-dominating set; only one path
    # can contain its center, covering at most two leaves.
    'Ds_': dict(n=5, m=4, alpha=4, rad=1, Ls=4, b=5, tree=5, kappa=1,
                hp=0, d2nd=1, annih=4, gt=2, g2=4, idom=1, mu=1, pc=3,
                swc=3, mde=4),
    'GsaCC?': dict(n=8, m=7, alpha=7, Ls=7, tree=8, hp=0, gt=2, g2=7,
                   idom=1, mu=1, pc=6, swc=6, mde=7),
    # K_{a,b}: complement K_a disjoint union K_b. Induced trees are stars.
    # Two vertices in the size-two part 2-dominate K_{2,3}; a double-star
    # spanning tree has three leaves. K_{3,3} needs three 2-dominators.
    'D]o': dict(n=5, m=6, dmin=2, dmax=3, alpha=3, rad=2, Ls=3, b=5, tree=4,
                kappa=2, hp=1, annih=3, gt=2, g2=2, idom=2, mu=2, pc=1,
                swc=2, mde=3),
    'EFz_': dict(n=6, m=9, dmin=3, dmax=3, alpha=3, rad=2, Ls=4, b=6, tree=4,
                 kappa=3, hp=1, annih=3, gt=2, g2=3, idom=3, mu=3, pc=1,
                 swc=2, mde=3),
    'E]r?': dict(n=6, m=8, alpha=4, Ls=4, b=6, tree=5, kappa=2,
                 hp=0, gt=2, g2=2, idom=2, mu=2, pc=2, swc=3, mde=4),
    # Petersen: cubic, diameter two, independence four, 3-connected; a
    # Hamiltonian path exists and the five spokes form a perfect matching.
    # The regular degree-six complement has SW=6. Avoid asserting the less
    # immediately hand-checkable domination/tree/spanning-leaf invariants.
    'IheA@GUAo': dict(n=10, m=15, dmin=3, dmax=3, alpha=4, rad=2, kappa=3,
                      hp=1, annih=5, mu=5, pc=1, swc=6, mde=7),
}


def check_hand():
    graphs = list(HAND)
    output = run_cli('\n'.join(graphs) + '\n', '--dump')
    lines = output.splitlines()
    assert len(lines) == len(graphs)
    for g6, line in zip(graphs, lines):
        name, values = read_dump(line)
        assert name == g6
        for key, expected in HAND[g6].items():
            assert values[key] == str(expected), (g6, key, values[key], expected)
    # Both header forms, blank lines, and the default mode must be equivalent.
    assert run_cli('>>graph6<<\n\n>>graph6<<A_\nC~\n') == run_cli('A_\nC~\n', '--dump')
    for bad in ('?', 'A?', 'A', 'A`', ':A_'):
        result = subprocess.run([sys.executable, '-B', str(SCRIPT)], input=bad + '\n',
                                text=True, capture_output=True)
        assert result.returncode != 0 and not result.stdout and result.stderr, bad


def encode_small(G):
    """Independent graph6 packing for relabeling/decoder checks, n <= 62."""
    bits = ''.join('1' if i in G.adj[j] else '0'
                   for j in range(G.n) for i in range(j))
    bits += '0' * (-len(bits) % 6)
    return chr(G.n + 63) + ''.join(chr(63 + int(bits[k:k + 6], 2))
                                  for k in range(0, len(bits), 6))


def check_conventions():
    empty = ref.Graph(0, [])
    isolated = ref.Graph(3, [])
    assert not ref.connected(empty)
    assert ref.pathCoverNumber(empty) == 0
    assert ref.hamiltonian_path(empty) == 0
    assert ref.indepNum(empty) == ref.b(empty) == ref.Ls(empty) == 0
    assert ref.totalDominationNumber(isolated) == 0  # Nat.sInf of empty set
    assert ref.radius(isolated) == 0                # top.toNat
    assert ref.center(isolated) == isolated.vertices
    assert ref.distEven(isolated, 0) == 3           # unreachable dist = 0
    _, path = ref.parse_graph6('Ch')
    assert ref.degreeSequence(path) == [1, 1, 2, 2]
    assert ref.sortedDegree(path, 0) == ref.sortedDegree(path, 1) == 1
    assert ref.sortedDegree(path, 5) == 0
    assert ref.secondSmallestDegree(path) == 1     # not second distinct degree
    assert ref.degreeSequenceMultiplicity(path) == 2
    assert ref.nat_sub(1, 2) == 0
    assert ref.distToSet(path, 0, frozenset()) == ref.ecc(path, frozenset()) == 0
    assert ref.ecc(path, ref.center(path)) == 1
    _, complete = ref.parse_graph6('C~')
    assert ref.has_four_cycle(complete)            # chords are permitted
    assert ref.numTrianglesAtVertex(complete, 0) == 3
    assert ref.IsPathCover(complete, [complete.vertices])  # paths need not be induced
    # Extended graph6 order decoding, without computing expensive invariants.
    for n, prefix in ((63, '~??~'), (64, '~?@?')):
        _, G = ref.parse_graph6(prefix + '?' * ((n * (n - 1) // 2 + 5) // 6))
        assert G.n == n and not G.edges


def check_exhaustive():
    counts = {1: 1, 2: 1, 3: 2, 4: 6, 5: 21, 6: 112}
    graphs = []
    trees = {}
    for n, expected in counts.items():
        data = subprocess.check_output([GENG, '-q', '-c', str(n)], text=True).splitlines()
        assert len(data) == expected, (n, len(data))
        graphs.extend(data)
        trees[n] = list(prufer_trees(n))
    lines = run_cli('\n'.join(graphs) + '\n').splitlines()
    assert len(lines) == len(graphs)
    for g6, line in zip(graphs, lines):
        name, values = read_dump(line)
        assert name == g6
        I = {k: int(values[k]) for k in ref.INVARIANTS}
        _, G = ref.parse_graph6(g6)
        assert encode_small(G) == g6
        assert sum(G.degrees) == 2 * I['m']
        assert I['alpha'] <= I['b'] <= I['n']
        assert I['tree'] <= I['b']
        assert (I['hp'] == 1) == (I['pc'] == 1)
        assert I['kappa'] <= I['dmin']
        assert 2 * I['mu'] <= I['n']
        assert I['idom'] <= I['alpha'] <= I['annih']
        assert 1 <= I['pc'] <= I['n']
        assert 1 <= I['g2'] <= I['n']
        if I['n'] > 1:
            assert 2 <= I['Ls'] <= max(2, I['n'] - 1)
            assert 2 <= I['gt'] <= I['n']
        # Independent brute-force checks for the two more involved searches.
        # Each permutation/cut describes a disjoint path cover, allowing
        # singleton paths. The minimal necessary cuts give its exact size.
        pc = min(1 + sum(v not in G.adj[u] for u, v in zip(p, p[1:]))
                 for p in permutations(range(G.n)))
        assert pc == I['pc'], (g6, 'pc', pc, I['pc'])
        # Enumerate all labeled trees by Prüfer words, independently of the
        # reference's enumeration of edge subsets; retain trees contained in G.
        edges = set(G.edges)
        leaves = max(leaves for tree, leaves in trees[G.n] if tree <= edges)
        assert leaves == I['Ls'], (g6, 'Ls', leaves, I['Ls'])
        # Relabel every graph by reversing vertex order; no numeric field changes.
        H = ref.Graph(G.n, ((G.n - 1 - u, G.n - 1 - v) for u, v in G.edges))
        relabeled = ref.dump_line(encode_small(H), H).split(' ', 1)[1]
        assert relabeled == line.split(' ', 1)[1], g6
    return len(graphs)


def prufer_trees(n):
    """Every labeled tree, with its degree-one count, from its Prüfer word."""
    if n == 1:
        yield frozenset(), 0
        return
    for word in product(range(n), repeat=n - 2):
        degrees = [1 + word.count(v) for v in range(n)]
        leaves = degrees.count(1)
        edges = []
        for v in word:
            u = degrees.index(1)
            edges.append(tuple(sorted((u, v))))
            degrees[u] -= 1
            degrees[v] -= 1
        edges.append(tuple(v for v, degree in enumerate(degrees) if degree == 1))
        yield frozenset(edges), leaves


def main():
    check_hand()
    check_conventions()
    count = check_exhaustive()
    print(f'PASS: {len(HAND)} hand graphs, boundary/format checks, and {count} connected graphs n<=6')


if __name__ == '__main__':
    main()
