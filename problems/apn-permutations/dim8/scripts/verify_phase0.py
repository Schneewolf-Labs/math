#!/usr/bin/env python3
"""Independent full-DDT certificates and small-tree differential tests.

The reference DFS rebuilds pair counts from scratch, using Python dictionaries;
it shares no incremental state or rollback code with the C search.
"""
import collections
import gzip
import itertools
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LOG = HERE.parent / 'logs'
sys.path.insert(0, str(HERE.parent.parent / 'scripts'))
import apn_lib as lib


def companion(polys):
    columns = []
    offset = 0
    for p in polys:
        degree = p.bit_length()-1
        columns.extend((1 << (i+1) if i+1 < degree else p ^ (1 << degree)) << offset for i in range(degree))
        offset += degree
    return [__import__('functools').reduce(int.__xor__, (col for i, col in enumerate(columns) if x >> i & 1), 0) for x in range(1 << offset)]


def cycles(A):
    remaining = set(range(len(A)))
    result = []
    while remaining:
        x = min(remaining)
        cycle = [x]
        while A[cycle[-1]] != x:
            cycle.append(A[cycle[-1]])
        remaining.difference_update(cycle)
        result.append(cycle)
    return sorted(result, key=lambda c: (len(c), c[0]))


def polynomial_group(B, sym):
    N = len(B)
    identity = list(range(N))
    if sym == 0:
        return [identity]
    if sym == 1:
        g = identity
        result = []
        while not result or g != identity:
            result.append(g)
            g = [B[x] for x in g]
        return result
    powers = [identity]
    for _ in range(N.bit_length()-2):
        powers.append([B[x] for x in powers[-1]])
    result = set()
    for bits in range(N):
        g = tuple(__import__('functools').reduce(int.__xor__, (p[x] for i, p in enumerate(powers) if bits >> i & 1), 0) for x in range(N))
        if len(set(g)) == N:
            result.add(g)
    return sorted(result)


def reference_tree(A, B, du, group):
    domain = [c for c in cycles(A) if c != [0]]
    ranges = {x: c for c in cycles(B) for x in c}
    nodes, solutions = 0, 0
    def visit(d, F, stabilizer):
        nonlocal nodes, solutions
        nodes += 1
        if d == len(domain):
            solutions += 1
            return
        cycle = domain[d]
        for y in range(1, len(B)):
            if y in F.values() or len(ranges[y]) != len(cycle) or any(g[y] < y for g in stabilizer):
                continue
            new = F.copy()
            z = y
            for x in cycle:
                new[x] = z
                z = B[z]
            counts = collections.Counter((x ^ z, new[x] ^ new[z]) for x, z in itertools.combinations(new, 2))
            if max(counts.values(), default=0) <= du//2:
                visit(d+1, new, [g for g in stabilizer if g[y] == y])
    visit(0, {0: 0}, group)
    return nodes, solutions


def run(binary, *args):
    p = subprocess.run([binary, *map(str, args)], text=True, capture_output=True, check=True, timeout=60)
    return [json.loads(s) for s in p.stdout.splitlines()]


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else '/tmp/apn8_search'
    result = {'matrix_checks': [], 'tree_checks': [], 'certificates': []}
    specs = [(6,1,[0x4d],[0x7b]), (6,2,[0x6f],[0x7b]), (6,3,[0x71],[0x7b]),
             (6,5,[0x7f],[0x7f]), (8,2,[0x1d7],[0x1d7]),
             (8,22,[31,31],[31,31]), (8,30,[3,3,5,5,5],[3,3,5,5,5])]
    for n, cls, ap, bp in specs:
        config = run(binary, '--n',n,'--class',cls,'--info')[0]
        assert config['A'] == companion(ap) and config['B'] == companion(bp)
        hist = dict(collections.Counter(map(len, cycles(config['A']))))
        result['matrix_checks'].append({'n':n, 'class':cls, 'cycle_histogram':hist, 'group_size':config['group_size']})
    mul = lambda a,b: lib.gf_mul(a,b,4,31)
    gl = [(a,b,c,d) for a,b,c,d in itertools.product(range(16), repeat=4) if mul(a,d) != mul(b,c)]
    assert len(gl) == (16**2-1)*(16**2-16) == 61200
    assert len({tuple(m) for m in gl}) == 61200
    result['GL2_16_order'] = len(gl)
    tests = [(3,[3,3,3],2,s) for s in (0,1,2)] + [(4,[7,7],d,s) for d in (2,4) for s in (0,1,2)]
    for n, blocks, du, sym in tests:
        args = ['--n',n,'--a-blocks',','.join(map(str,blocks)),'--du',du,'--sym',sym,'--all']
        records = run(binary,*args)
        config, summary = records[0],records[-1]
        expected = reference_tree(companion(blocks),companion(blocks),du,polynomial_group(companion(blocks),sym))
        assert summary['complete'] and (summary['nodes'],summary['solutions']) == expected, (args,summary,expected)
        for row in records:
            if row['type']=='solution':
                assert lib.is_perm(row['table']) and lib.differential_uniformity(row['table']) <= du
        result['tree_checks'].append({'args':args,'nodes':expected[0],'solutions':expected[1]})
    for cls, ap in ((1,[0x4d]),(2,[0x6f]),(3,[0x71])):
        records=run(binary,'--n',6,'--class',cls,'--sym',0,'--all')
        expected=reference_tree(companion(ap),companion([0x7b]),2,[list(range(64))])
        assert records[-1]['complete'] and (records[-1]['nodes'],records[-1]['solutions'])==expected
        result['tree_checks'].append({'n':6,'class':cls,'sym':0,'nodes':expected[0],'solutions':expected[1]})
    args=['--n',8,'--class',4,'--a-blocks','0x175','--b-blocks','0x1fd','--sym',2,'--all']
    records=run(binary,*args)
    A,B=companion([0x175]),companion([0x1fd])
    assert records[0]['A']==A and records[0]['B']==B
    expected=reference_tree(A,B,2,polynomial_group(B,2))
    assert records[-1]['complete'] and (records[-1]['nodes'],records[-1]['solutions'])==expected==(4,0)
    result['tree_checks'].append({'n':8,'class':4,'args':args,'nodes':4,'solutions':0})
    # A full prefix partition, not merely successful-prefix replay.
    args=['--n',3,'--a-blocks','3,3,3','--sym',0,'--all']
    root=run(binary,*args)[-1]
    children=[run(binary,*args,'--prefix',y)[-1] for y in range(1,8)]
    assert root['nodes']==1+sum(c['nodes'] for c in children)
    assert root['solutions']==sum(c['solutions'] for c in children)
    result['prefix_partition']={'root_nodes':root['nodes'],'child_nodes':[c['nodes'] for c in children]}
    # Exercise nontrivial stabilizer state across prefix boundaries as well.
    A=B=companion([0x7f])
    H=polynomial_group(B,2)
    cycle=[c for c in cycles(A) if c!=[0]][0]
    prefixes=[]
    for y in range(1,64):
        if any(g[y]<y for g in H):continue
        partial={0:0};z=y
        for a in cycle:partial[a]=z;z=B[z]
        counts=collections.Counter((a^b,partial[a]^partial[b]) for a,b in itertools.combinations(partial,2))
        if max(counts.values())==1:prefixes.append(y)
    full=run(binary,'--n',6,'--class',5,'--sym',2,'--all')[-1]
    children=[run(binary,'--n',6,'--class',5,'--sym',2,'--all','--prefix',y)[-1] for y in prefixes]
    assert full['nodes']==1+sum(c['nodes'] for c in children)
    assert full['solutions']==sum(c['solutions'] for c in children)
    assert all(c['complete'] for c in children)
    result['stabilizer_prefix_partition']={'n':6,'class':5,'sym':2,'prefix_values':prefixes,
                                          'root_nodes':full['nodes'],'child_nodes':[c['nodes'] for c in children]}
    invalid=subprocess.run([binary,*map(str,args),'--prefix','0'],capture_output=True)
    assert invalid.returncode==2
    randargs=['--n',6,'--class',5,'--random','--seed',17,'--max-nodes',50000]
    first,second=run(binary,*randargs),run(binary,*randargs)
    assert first[:-1]==second[:-1]
    assert first[-1]['nodes']==second[-1]['nodes']
    assert run(binary,'--n',6,'--class',5,'--max-nodes',100)[-1]['nodes']==100
    result['deterministic_replay_and_limits']='passed'
    for name in ('n6_c5_positive','n6_c5_s0_exact','n6_c5_s1_exact','n6_c5_s2_exact','n6_c5_s2_probes','n8_c22_du4_hint_search'):
        path=LOG/(name+'.jsonl')
        data=path.read_text() if path.exists() else gzip.decompress(path.with_suffix('.jsonl.gz').read_bytes()).decode()
        rows=[json.loads(s) for s in data.splitlines()]
        config=rows[0]; count=0
        for r in rows:
            if r['type']!='solution':continue
            F=r['table']; assert len(F)==1<<config['n'] and lib.is_perm(F)
            actual_du=lib.differential_uniformity(F)
            assert actual_du==config['du']
            assert all(F[config['A'][x]]==config['B'][F[x]] for x in range(len(F)))
            count+=1
        assert count>0
        result['certificates'].append({'log':name+'.jsonl','checked_tables':count,'DU':config['du'],'permutation':True,'intertwines':True})
    result['status']='passed'
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
