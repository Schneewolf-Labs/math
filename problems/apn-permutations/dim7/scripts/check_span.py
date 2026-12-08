#!/usr/bin/env python3
"""Independent span-order verification and complete reference class-17 DFS."""
import json
import pathlib
import subprocess
import sys
from common import *

BIN = str(pathlib.Path(sys.argv[1]).resolve())
RED = json.loads((BASE/'results/reductions.json').read_text())['targets']
checked = []
for name,r in RED.items():
    args = [BIN,'--n','7','--class',str(r['class']),'--a-blocks',','.join(map(str,r['blocks'])),'--sym','3','--fixed-values',','.join(map(str,r['fixed_values'])),'--grouped-order','--span-order','--info']
    config = json.loads(subprocess.check_output(args,text=True))
    orbits = sorted((o for o in cycles(r['A']) if len(o)>1),key=lambda o:(len(o),len(basis(o)),min(x^r['A'][x] for x in o),min(o)))
    assert config['representatives']==[min(o) for o in orbits]
    checked.append(name)

A = companion([129]);B = companion([11,29])
args = [BIN,'--n','7','--class','17','--a-blocks','129','--b-blocks','11,29','--sym','0','--span-order','--all']
rows = [json.loads(s) for s in subprocess.check_output(args,text=True).splitlines()]
config = rows[0]
orbits = sorted((o for o in cycles(A) if min(o)>0),key=lambda o:(len(o),len(basis(o)),min(o)))
assert config['representatives']==[min(o) for o in orbits]
blength = {x:len(o) for o in cycles(B) for x in o}
nodes = solutions = 0

def search(d, table):
    global nodes,solutions
    nodes += 1
    if d==len(orbits):
        solutions += 1
        return
    orbit = orbits[d]
    for y in range(1,128):
        if y in table.values() or blength[y]!=len(orbit):
            continue
        extension = dict(table)
        value = y
        for x in orbit:
            extension[x]=value
            value=B[value]
        if len(set(extension.values()))!=len(extension):
            continue
        # Independent full recomputation of all unordered pairs, no rollback.
        cells=set();good=True
        entries=list(extension.items())
        for i,(x,fx) in enumerate(entries):
            for z,fz in entries[i+1:]:
                key=(x^z,fx^fz)
                if key in cells:
                    good=False
                    break
                cells.add(key)
            if not good:break
        if good:search(d+1,extension)

search(0,{0:0})
assert rows[-1]['complete'] and rows[-1]['nodes']==nodes==2 and rows[-1]['solutions']==solutions==0
report={'passed':True,'target_span_orders_checked':checked,'independent_class17_nodes':nodes,'independent_class17_solutions':solutions,'class17_command':args,'class17_C_summary':rows[-1]}
(BASE/'results/span_checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
