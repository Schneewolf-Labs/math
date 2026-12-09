#!/usr/bin/env python3
"""Mandatory complete controls, nonempty suffix trees, and independent algebra."""
import argparse
import os
import random
import numpy as np
from c23_common import *
from common import CONTROLS


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('binary')
    args = parser.parse_args()
    binary = str(pathlib.Path(args.binary).resolve())
    OUT.mkdir(exist_ok=True)
    manifest = {**provenance(binary), 'pid': os.getpid(), 'workers': 1,
                'resume': f'python3 problems/apn-permutations/dim7/scripts/c23_validate.py {binary}'}
    save(OUT/'validation_manifest.json',manifest)
    runs=[]
    for cls in (4,5,17):
        a,b=CONTROLS[cls]
        command=['--n',7,'--class',cls,'--a-blocks',','.join(map(str,a)),
                 '--b-blocks',','.join(map(str,b)),'--sym',2,'--span-order',
                 '--two-sided','--all','--max-seconds',100]
        rows, report=run(binary,f'control7_{cls}',command)
        tables=[r['table'] for r in rows if r['type']=='solution']
        assert rows[-1]['complete'] and bool(tables)==(cls in (4,5))
        report['verified']=[verify(t,rows[0]['A'],rows[0]['B'],2) for t in tables]
        runs.append(report)
    rows,report=run(binary,'control6_5',['--n',6,'--class',5,'--sym',2,'--two-sided','--all','--max-seconds',100])
    tables=[r['table'] for r in rows if r['type']=='solution']
    assert rows[-1]['complete'] and tables
    report['verified']=[verify(t,rows[0]['A'],rows[0]['B'],2) for t in tables]
    runs.append(report)
    fixed_reps=json.loads((BASE.parent/'dim8/phase1/apn5_representatives.json').read_text())['representatives']
    for i,g in enumerate(fixed_reps):
        fixed=[apply([1,2,4,8,112],y) for y in g]
        rows,report=run(binary,f'control7_24_{i}',['--n',7,'--class',24,'--a-blocks','3,3,3,3,9',
             '--sym',3,'--fixed-values',','.join(map(str,fixed)),'--span-order','--two-sided','--all','--max-seconds',100])
        assert rows[-1]['complete'] and rows[-1]['solutions']==0
        runs.append(report)
    print('Complete positive and negative controls passed',flush=True)
    rows,_=run(binary,'config',ARGS+['--two-sided','--info'])
    reps=rows[0]['representatives']
    # Enumerate C(A) independently as images of a GF4 basis, with numpy only
    # for evaluation. Exhaustively verify its order, invertibility, commutation.
    columns=[]
    for p in W[1:]:
        for q in W[1:]:
            if q in (p,A[p],A[A[p]]): continue
            plane={a^b for a in (0,p,A[p],p^A[p]) for b in (0,q,A[q],q^A[q])}
            for r in W:
                if r not in plane: columns.append([p,A[p],q,A[q],r,A[r],112])
    assert len(columns)==181440
    cols=np.array(columns,dtype=np.uint8)
    group=np.zeros((len(columns),128),dtype=np.uint8)
    for bits in range(128):
        x=apply(BB,bits)
        for j in range(7):
            if bits>>j&1: group[:,x]^=cols[:,j]
    assert np.all(np.sort(group,axis=1)==np.arange(128))
    assert np.all(group[:,A]==np.array(A)[group])
    rng=random.Random(2307)
    normalization=[]
    for i in range(80):
        values=rng.sample(range(128),5)
        expected=group[:,values]
        for j in range(5): expected=expected[expected[:,j]==expected[:,j].min()]
        assert normalize(values)==expected[0].tolist()
        normalization.append({'values':values,'minimum':expected[0].tolist()})
    assert all(SIGMA[SIGMA[x]]==x and SIGMA[A[SIGMA[x]]]==A[A[x]] for x in range(128))
    print('181440 independent maps and 80 exact output normalization checks passed',flush=True)
    witness=json.loads((BASE/'results/T3_constructed_witness.json').read_text())['table']
    witness=normalize_witness(witness,reps)
    verify(witness,A,A,4)
    prefix=[witness[x] for x in reps]
    # These are complete, nonempty class-23 suffix trees. Their raw solution
    # sets agree, which is stronger than equality modulo any specified group.
    # Separate plane checks above and transformed witness below test early cuts.
    comparisons=[]
    for length,bound in ((39,4),(40,6),(41,6)):
        solutions=[]
        for enabled in (False,True):
            name=f'subtree_{length}_du{bound}_s{int(enabled)}'
            command=ARGS+['--du',bound,'--prefix',','.join(map(str,prefix[:length])),
                          '--all','--max-seconds',100]+(['--two-sided'] if enabled else [])
            rs,r=run(binary,name,command)
            ts={tuple(row['table']) for row in rs if row['type']=='solution'}
            assert rs[-1]['complete'] and ts
            for t in ts: verify(t,A,A,bound)
            solutions.append(ts)
            runs.append(r)
        assert solutions[0]==solutions[1]
        comparisons.append({'prefix_length':length,'DU_bound':bound,'solutions_each':len(solutions[0]),
                            'raw_sets_equal':True,'therefore_group_quotients_equal':True})
    # Replay the entire normalized witness with symmetry ON; every early
    # acceptance predicate runs, including the nontrivial plane rejection sites.
    rs,r=run(binary,'witness_replay',ARGS+['--du',4,'--two-sided','--prefix',','.join(map(str,prefix)),'--all'])
    assert rs[-1]['complete'] and rs[-1]['solutions']==1
    runs.append(r)
    # A known transformed witness must be accepted unpruned; if rejected with
    # pruning it is represented by the normalized witness in the group orbit.
    original=json.loads((BASE/'results/T3_constructed_witness.json').read_text())['table']
    original_values=normalize([original[x] for x in [0,112]+reps])
    original_prefix=original_values[2:]
    unpruned,_=run(binary,'witness_unpruned',ARGS+['--du',4,'--prefix',','.join(map(str,original_prefix)),'--all'])
    assert unpruned[-1]['solutions']==1
    rejected=subprocess.run([binary,*ARGS,'--du','4','--two-sided','--prefix',','.join(map(str,original_prefix)),'--all'],capture_output=True,text=True)
    (OUT/'witness_pruned_attempt.jsonl').write_text(rejected.stdout)
    assert rejected.returncode==2 and 'prefix is not in the pruned tree' in rejected.stderr
    report={**provenance(binary),'passed':True,'runs':runs,'comparisons':comparisons,
            'independent_centralizer_order':len(group),'normalization_checks':normalization,
            'normalized_witness':witness,'early_rejection_has_group_equivalent_survivor':True,
            'limitations':['Suffix comparisons share a canonical prefix; early cuts are separately checked algebraically and by an equivalent witness.']}
    save(OUT/'validation.json',report)
    print('VALIDATION PASSED',flush=True)

if __name__=='__main__': main()
