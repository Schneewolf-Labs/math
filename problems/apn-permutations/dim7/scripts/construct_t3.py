#!/usr/bin/env python3
"""Construct and independently check a DU4 target-3 hint, then exercise DFS.

Two layers (t,x) -> (t,c^t*x^61) over F2 x GF64. Search all c; no
unproved differential claim is used. Conjugate scalar order-3 action to BBL.
"""
import json
import pathlib
import subprocess
import sys
from common import *

BIN = str(pathlib.Path(sys.argv[1]).resolve())
R = json.loads((BASE/'results/reductions.json').read_text())['targets']['T3']
A = R['A']
mul = lambda a,b: lib.gf_mul(a,b,6,67)
w = next(x for x in range(2,64) if mul(x,x)^x == 1)
field_basis = []
for x in range(1,64):
    if len(basis(field_basis+[x])) > len(field_basis):
        field_basis.extend([x,mul(w,x)])
assert len(field_basis) == 6
bb = []
for x in range(1,128):
    if R['projection'][x] == 0 and len(basis(bb+[x])) > len(bb):
        bb.extend([x,A[x]])
assert len(bb) == 6
bb.append(112)
field_basis.append(64)
to_field = {apply(bb,x):apply(field_basis,x) for x in range(128)}
from_field = {v:k for k,v in to_field.items()}
assert all(to_field[A[x]] == (to_field[x]&64) ^ mul(w,to_field[x]&63) for x in range(128))
h = lib.power_map(61,6,67)
for c in range(2,64):
    raw = [h[x] for x in range(64)]+[64^mul(c,h[x]) for x in range(64)]
    if lib.differential_uniformity(raw) == 4:
        break
else:
    raise AssertionError('no DU4 layer multiplier')
table = [from_field[raw[to_field[x]]] for x in range(128)]
checked = verify(table,A,A,4)
report = {'construction':'(t,x) -> (t,c^t*x^61) in F2 x GF64, polynomial 67', 'c':c,'omega':w,'field_basis':field_basis,'BBL_basis':bb,'table':table,'verification':checked,'engine_runs':[]}
for sym in (0,3):
    for grouped in (False,True):
        name = f'T3_du4_hint_s{sym}_g{int(grouped)}'
        cmd = [BIN,'--n','7','--class','23','--a-blocks','7,7,9','--sym',str(sym),'--fixed-values','0,112','--du','4','--hint',','.join(map(str,table)),'--max-seconds','30']+(['--grouped-order'] if grouped else [])
        p = subprocess.run(cmd,capture_output=True,text=True,check=True,timeout=45)
        (BASE/'results'/f'{name}.jsonl').write_text(p.stdout)
        rows = [json.loads(line) for line in p.stdout.splitlines()]
        solution = next(r['table'] for r in rows if r['type']=='solution')
        result = {'name':name,'command':cmd,'summary':rows[-1],'verification':verify(solution,A,A,4)}
        report['engine_runs'].append(result)
(BASE/'results/T3_constructed_witness.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'c':c,'verification':checked,'engine_runs':[{k:r[k] for k in ('name','summary')} for r in report['engine_runs']]},indent=2))
