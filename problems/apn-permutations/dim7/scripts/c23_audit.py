#!/usr/bin/env python3
"""Independent first-plane quotient audit, prefix partition, and raw estimates."""
import argparse
import gzip
import math
import statistics
from c23_common import *


def main():
    parser=argparse.ArgumentParser();parser.add_argument('binary');args=parser.parse_args()
    binary=str(pathlib.Path(args.binary).resolve())
    groups=[]
    plane=set(range(16))
    for transform,semi in plane_transforms():
        if {transform[x] for x in plane}==plane:groups.append((transform,semi))
    assert len(groups)==120
    partition=[]
    for enabled in (False,True):
        rows,report=run(binary,f'plane_partition_{int(enabled)}',ARGS+['--split-depth',5,'--max-seconds',30]+(['--two-sided'] if enabled else []))
        assert rows[-1]['partition_complete'] and not rows[-1]['complete']
        prefixes={tuple(r['prefix']) for r in rows if r['type']=='prefix'}
        partition.append((prefixes,report))
    def key(prefix):
        f={0:0,112:112}
        for x,y in zip((1,4,5,6,7),prefix):
            for _ in range(3):f[x]=y;x=A[x];y=A[y]
        return min(tuple(normalize([SIGMA[f[r[x]]] if semi else f[r[x]] for x in (1,4,5,6,7)])) for r,semi in groups)
    raw={key(p) for p in partition[0][0]}
    pruned={key(p) for p in partition[1][0]}
    assert raw==pruned==partition[1][0]
    # Check partition node accounting and solution coverage on a genuinely
    # complete, nontrivial positive tree using generic two-sided leaf pruning.
    command=['--n',6,'--class',5,'--sym',2,'--two-sided','--all','--max-seconds',100]
    rows,root=run(binary,'partition_control_root',command)
    split,report=run(binary,'partition_control_split',command+['--split-depth',1])
    assert rows[-1]['complete'] and split[-1]['partition_complete']
    children=[];tables=set()
    for i,row in enumerate(r for r in split if r['type']=='prefix'):
        rs,r=run(binary,f'partition_control_child_{i}',command+['--prefix',','.join(map(str,row['prefix']))])
        assert rs[-1]['complete']
        children.append(r)
        tables.update(tuple(x['table']) for x in rs if x['type']=='solution')
    assert tables=={tuple(x['table']) for x in rows if x['type']=='solution'}
    assert root['summary']['nodes']==report['summary']['nodes']-len(children)+sum(c['summary']['nodes'] for c in children)
    save(OUT/'structural_audit.json',{**provenance(binary),'passed':True,'raw_plane_prefixes':len(partition[0][0]),
        'pruned_plane_prefixes':len(partition[1][0]),'independent_plane_orbits':len(raw),
        'quotients_equal':True,'group_restrictions':len(groups),'partition_control':{'root':root,'split':report,'children':children}})
    print('STRUCTURAL AUDIT PASSED',flush=True)
    decision=OUT/'decision.json'
    if decision.exists():
        manifest=json.loads((OUT/'measurement_manifest.json').read_text())
        recorded=json.loads(decision.read_text())
        target=[];cal={}
        for job in manifest['jobs']:
            assert job['status']=='complete'
            with gzip.open(OUT/(job['name']+'.jsonl.gz'),'rt') as f:rs=[json.loads(l) for l in f]
            probes=[r for r in rs if r['type']=='probe']
            assert len(probes)==rs[-1]['probes_completed']==20000
            mean=statistics.fmean(10**r['log10_nodes'] for r in probes)
            assert math.isclose(mean,job['nodes'],rel_tol=1e-12)
            if job['target']:target.append(mean)
            else:cal.setdefault(job['name'].rsplit('_',1)[0],[]).append((mean,job['exact_nodes']))
        speedrows=[]
        for seed in (23101,23102,23103):
            rows=[json.loads(l) for l in (OUT/f'speed_{seed}.jsonl').read_text().splitlines()]
            speedrows.append(rows[-1])
        speed=sum(r['nodes'] for r in speedrows)/sum(r['seconds'] for r in speedrows)
        hours=statistics.fmean(target)/speed/3600
        assert math.isclose(hours,recorded['projected_core_hours'],rel_tol=1e-12)
        assert recorded['eligible']==(hours<=1500)
        save(OUT/'measurement_audit.json',{'passed':True,'jobs':len(manifest['jobs']),'target_samples':60000,
            'projected_core_hours':hours,'decision_matches':True,'calibration_ratios':{
                name:statistics.fmean(m/e for m,e in values) for name,values in cal.items()}})
        print('MEASUREMENT AUDIT PASSED',hours,flush=True)

if __name__=='__main__':main()
