#!/usr/bin/env python3
"""Independent checks of new symmetry/order and existing preset search paths."""
import json
import pathlib
import subprocess
import sys
from common import *

BIN = str(pathlib.Path(sys.argv[1]).resolve())
RED = json.loads((BASE/'results/reductions.json').read_text())['targets']

def engine(args):
    p = subprocess.run([BIN,*map(str,args)],capture_output=True,text=True,timeout=90,check=True)
    return [json.loads(s) for s in p.stdout.splitlines()]

def kernel(A, fb):
    kb = packed_commutant(A, fb)
    v = 0
    cols = []
    for i in range(1 << len(kb)):
        if i:
            v ^= kb[(i & -i).bit_length()-1]
        c = tuple((1 << j) ^ ((v >> (7*j)) & 127) for j in range(7))
        if len(basis(c)) == 7:
            cols.append(c)
    return cols

def main():
    result = []
    for name, r in RED.items():
        A, fb = r['A'], r['fixed_basis']
        args = ['--n',7,'--class',r['class'],'--a-blocks',','.join(map(str,r['blocks']))]
        K = kernel(A, fb)
        expected = {'T1':15,'T2':180,'T3':181440}[name]
        assert len(K) == len(set(K)) == expected
        # The binary algebra construction exhausts all commuting maps fixing Fix.
        # Independently verify every accepted column map, without the C generator.
        for c in K:
            assert all(apply(c,A[1 << j]) == A[c[j]] for j in range(7))
            assert all(apply(c,x) == x for x in fb)
        for grouped in (False,True):
            flags = ['--grouped-order'] if grouped else []
            config = engine(args+['--sym',3,'--fixed-values',','.join(map(str,r['fixed_values'])),'--info']+flags)[0]
            orbits = [o for o in cycles(A) if len(o)>1]
            key = lambda o:(len(o), min(x ^ A[x] for x in o), min(o)) if grouped else (len(o),min(o))
            expected_reps = [min(o) for o in sorted(orbits,key=key)]
            assert config['A'] == A == config['B']
            assert config['group_size'] == config['root_group_size'] == expected
            assert config['representatives'] == expected_reps
            # Preset path and the same fixed entries given as ordinary prefix.
            # sym0 makes all valid fixed prefixes legal; every Knuth sample must agree.
            pre = engine(args+['--sym',0,'--fixed-values',','.join(map(str,r['fixed_values'])),'--probes',100,'--seed',123]+flags)
            raw = engine(args+['--sym',0,'--prefix',','.join(map(str,r['fixed_values'][1:])),'--probes',100,'--seed',123]+flags)
            pp = [x for x in pre if x['type']=='probe']
            rp = [x for x in raw if x['type']=='probe']
            assert len(pp) == len(rp) == 100
            assert all(p['log10_nodes']==q['log10_nodes'] and p['depth']+len(r['fixed'])-1==q['depth'] for p,q in zip(pp,rp))
        # Finite pair proof independently via pairs over all x<y with equal orbit IDs.
        ids = {x:i for i,o in enumerate(cycles(A)) for x in o}
        counts = collections.Counter(x^y for x in range(128) for y in range(x+1,128) if ids[x]==ids[y])
        assert all(counts[row['a']] == row['required_pairs'] for row in r['capacity']['rows'])
        result.append({'target':name,'kernel_size':len(K),'kernel_algebra_dimension':len(r['restriction_kernel_algebra_basis']), 'independent_kernel_checks':True,'orders_checked':2,'preset_prefix_probes_equal':200,'capacity_pair_check':True})
        print(result[-1], flush=True)
    (BASE/'results/engine_checks.json').write_text(json.dumps({'passed':True,'targets':result},indent=2)+'\n')

if __name__ == '__main__':main()
