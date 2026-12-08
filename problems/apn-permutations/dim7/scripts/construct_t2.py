#!/usr/bin/env python3
"""Exact DU4 witness with the APN fixed preset for target 2.

Begin with two inverse-square layers over GF64 and scalar c=58 in GF4.
The order-3 map is Frobenius square, fixing GF4. Correct the fixed projection
by a permutation so the restriction is exactly g0; verify the full DDT.
The correction's DU is checked, not inferred from affine invariance.
"""
import json
import pathlib
import subprocess
import sys
from common import *

BIN = str(pathlib.Path(sys.argv[1]).resolve())
R = json.loads((BASE/'results/reductions.json').read_text())['targets']['T2']
power = lambda a,e: lib.gf_pow(a,e,6,67)
mul = lambda a,b: lib.gf_mul(a,b,6,67)
Afield = [(x&64)^power(x&63,4) for x in range(128)]
fb = basis(x for x in range(128) if Afield[x] == x)
P = [x ^ Afield[x] ^ Afield[Afield[x]] for x in range(128)]
coords = {apply(fb,x):x for x in range(8)}
g0 = [0,1,2,4,3,6,7,5]
c = 58
assert power(c,4) == c
h = [power(x,61) for x in range(64)]
raw = h+[64^mul(c,h[x]) for x in range(64)]
invfix = {coords[raw[apply(fb,x)]]:x for x in range(8)}
correction = [g0[invfix[x]] for x in range(8)]
corrected = [y ^ P[y] ^ apply(fb,correction[coords[P[y]]]) for y in raw]
verify(corrected,Afield,Afield,4)

def complement_basis(A, projection):
    b = []
    for x in range(1,128):
        if projection[x] == 0 and len(basis(b+[x])) > len(b):
            b.extend([x,A[x]])
    return b
field_basis = complement_basis(Afield,P)+fb
bb = complement_basis(R['A'],R['projection'])+R['fixed_basis']
assert len(field_basis) == len(bb) == 7
conversion = {apply(bb,x):apply(field_basis,x) for x in range(128)}
inverse = {v:k for k,v in conversion.items()}
assert all(conversion[R['A'][x]] == Afield[conversion[x]] for x in range(128))
table = [inverse[corrected[conversion[x]]] for x in range(128)]
assert [table[x] for x in R['fixed']] == R['fixed_values']
report = {'construction':'two inverse-square GF64 layers, corrected on the Frobenius-square fixed projection', 'poly':67,'c':c,'field_fixed_basis':fb,'field_basis':field_basis,'BBL_basis':bb,'fixed_correction':correction,'table':table,'verification':verify(table,R['A'],R['A'],4),'engine_runs':[]}
for sym in (0,3):
    for grouped in (False,True):
        name = f'T2_du4_hint_s{sym}_g{int(grouped)}'
        cmd = [BIN,'--n','7','--class','22','--a-blocks','3,9,9','--sym',str(sym),'--fixed-values',','.join(map(str,R['fixed_values'])),'--du','4','--hint',','.join(map(str,table)),'--max-seconds','30']+(['--grouped-order'] if grouped else [])
        p = subprocess.run(cmd,capture_output=True,text=True,check=True,timeout=45)
        (BASE/'results'/f'{name}.jsonl').write_text(p.stdout)
        rows = [json.loads(line) for line in p.stdout.splitlines()]
        solution = next(r['table'] for r in rows if r['type']=='solution')
        report['engine_runs'].append({'name':name,'command':cmd,'summary':rows[-1],'verification':verify(solution,R['A'],R['A'],4)})
(BASE/'results/T2_constructed_witness.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'verification':report['verification'],'engine_nodes':[r['summary']['nodes'] for r in report['engine_runs']]},indent=2))
