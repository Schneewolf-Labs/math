#!/usr/bin/env python3
"""Resumable, detached, six-worker measurements; never starts a full search."""
import argparse
import concurrent.futures
import gzip
import math
import os
import statistics
import threading
from c23_common import *

SEEDS=(23001,23002,23003)
PROBES=20000
STOP=threading.Event()
LOCK=threading.Lock()
RUNNING=set()


def inspect_solution(config, table):
    checked=verify(table,config['A'],config['B'],2)
    save(OUT/'APN_SOLUTION.json',{'table':table,'config':config,'verification':checked})
    # Aggregate graph difference and absolute graph Walsh spectra are CCZ
    # invariants. Agreement is necessary only, never an equivalence certificate.
    import numpy as np
    from common import lib
    def invariants(table):
        f=np.array(table,dtype=np.int16)
        x=np.arange(128)
        ddt=np.array([np.bincount(f^f[x^a],minlength=128) for a in range(1,128)])
        parity=np.array([i.bit_count()%2 for i in range(128)])
        walsh=1-2*parity[np.bitwise_and(x[:,None],f[None,:])]
        for h in (1,2,4,8,16,32,64):
            for start in range(0,128,2*h):
                a=walsh[:,start:start+h].copy(); b=walsh[:,start+h:start+2*h].copy()
                walsh[:,start:start+h]=a+b; walsh[:,start+h:start+2*h]=a-b
        def histogram(a):
            values,counts=np.unique(a,return_counts=True)
            return {str(int(v)):int(c) for v,c in zip(values,counts)}
        return {'DU':int(ddt.max()),'DDT_multiset':histogram(ddt),'extended_absolute_Walsh':histogram(abs(walsh))}
    target=invariants(table)
    controls=[]
    for exponent in range(1,127):
        inv=invariants(lib.power_map(exponent,7,131))
        if inv['DU']==2:
            controls.append({'exponent':exponent,'invariants':inv,'matches':inv==target})
    save(OUT/'APN_CCZ_invariants.json',{'target':target,'monomial_APN_controls_GF128_polynomial':131,
         'controls':controls,'interpretation':'Matching invariants do not prove CCZ equivalence; differing invariants rule it out.'})


def read(path):
    values=[];depths=[]; config=summary=None
    with gzip.open(path,'rt') as f:
        for line in f:
            r=json.loads(line)
            if r['type']=='config':config=r
            elif r['type']=='probe':values.append(10**r['log10_nodes']);depths.append(r['depth'])
            elif r['type']=='summary':summary=r
    assert summary and len(values)==summary['probes_completed']==PROBES
    mean=statistics.fmean(values)
    return {'mean_nodes':mean,'log10_mean_nodes':math.log10(mean),'samples':len(values),
        'relative_standard_error':statistics.stdev(values)/math.sqrt(len(values))/mean,
        'depth_min':min(depths),'depth_max':max(depths),'full_depth_hits':depths.count(config['orbits']),
        'summary':summary}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('binary');args=parser.parse_args()
    binary=str(pathlib.Path(args.binary).resolve())
    gate=json.loads((OUT/'validation.json').read_text())
    assert gate['passed'] and all(gate[k]==v for k,v in provenance(binary).items())
    cpus=sorted(os.sched_getaffinity(0))[:6]
    jobs=[]
    for seed in SEEDS:
        jobs.append({'name':f'target_{seed}','target':True,'command':[binary,*ARGS,'--two-sided',
            '--probes',str(PROBES),'--seed',str(seed),'--max-seconds','1100']})
    controls=[r for r in gate['runs'] if r['name'] in ('control7_4','control7_5','control7_17','control6_5','control7_24_0')]
    for control in controls:
        for seed in SEEDS:
            cmd=control['command'].copy();cmd.remove('--all')
            jobs.append({'name':f"{control['name']}_{seed}",'target':False,'exact_nodes':control['summary']['nodes'],
                'command':cmd+['--probes',str(PROBES),'--seed',str(seed),'--max-seconds','1100']})
    for i,job in enumerate(jobs):
        job['command']=['taskset','-c',str(cpus[i%len(cpus)]),*job['command']]
        job.update(status='pending',nodes=None,solutions=None,seconds=None)
    path=OUT/'measurement_manifest.json'
    manifest={**provenance(binary),'workers':6,'pid':os.getpid(),'cpus':cpus,'probes_per_seed':PROBES,'seeds':SEEDS,
        'resume':f'python3 problems/apn-permutations/dim7/scripts/c23_measure.py {binary}','jobs':jobs}
    if path.exists():
        old=json.loads(path.read_text())
        assert all(old[k]==v for k,v in provenance(binary).items())
    save(path,manifest)
    def job_run(job):
        if STOP.is_set():return None
        log=OUT/(job['name']+'.jsonl.gz')
        result=None
        if log.exists():
            try:result=read(log)
            except (AssertionError,EOFError,json.JSONDecodeError):pass
        if result is None:
            with LOCK:job['status']='running';save(path,manifest)
            with gzip.open(log,'wt') as f:
                p=subprocess.Popen(job['command'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
                with LOCK:
                    RUNNING.add(p)
                    if STOP.is_set():p.terminate()
                config=None
                try:
                    for line in p.stdout:
                        f.write(line)
                        r=json.loads(line)
                        if r['type']=='config':config=r
                        if r['type']=='solution' and job['target']:
                            with LOCK:
                                first = not STOP.is_set()
                                STOP.set()
                                for other in RUNNING:other.terminate()
                            if first:inspect_solution(config,r['table'])
                    stderr=p.stderr.read();rc=p.wait(timeout=30)
                finally:
                    with LOCK:RUNNING.discard(p)
            if STOP.is_set():
                with LOCK:job['status']='stopped_on_solution';save(path,manifest)
                return None
            assert rc==0,(job['name'],rc,stderr)
            result=read(log)
        with LOCK:
            job.update(status='complete',nodes=result['mean_nodes'],solutions=result['summary']['solutions'],seconds=result['summary']['seconds'])
            save(path,manifest)
        save(OUT/(job['name']+'.json'),result)
        print(json.dumps({'name':job['name'],**{k:result[k] for k in ('mean_nodes','relative_standard_error','depth_min','depth_max')}}),flush=True)
        return result
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        results=list(pool.map(job_run,jobs))
    if STOP.is_set():return
    calibration=[]
    for control in controls:
        entries=[r for j,r in zip(jobs,results) if j['name'].startswith(control['name']+'_')]
        mean=statistics.fmean(r['mean_nodes'] for r in entries)
        exact=control['summary']['nodes']
        calibration.append({'control':control['name'],'exact_nodes':exact,'estimated_nodes':mean,'ratio':mean/exact})
    benchmarks=[]
    for seed in (23101,23102,23103):
        rows,report=run('taskset',f'speed_{seed}',['-c',cpus[0],binary,*ARGS,'--two-sided','--random','--seed',seed,
            '--all','--max-seconds',3,'--max-nodes',2000000])
        for r in rows:
            if r['type']=='solution':inspect_solution(rows[0],r['table']);return
        benchmarks.append(report)
    target=results[:3]
    mean=statistics.fmean(r['mean_nodes'] for r in target)
    speed=sum(r['summary']['nodes'] for r in benchmarks)/sum(r['summary']['seconds'] for r in benchmarks)
    hours=mean/speed/3600
    report={**provenance(binary),'samples':3*PROBES,'seeds':SEEDS,'per_seed':target,'mean_nodes':mean,
       'nodes_per_second':speed,'projected_core_hours':hours,'threshold_core_hours':1500,
       'eligible':hours<=1500,'additional_speedup_needed':max(1,hours/1500),'calibration':calibration,'benchmarks':benchmarks,
       'limitations':['Finite Knuth samples may miss heavy tails.','Pinned wall time is not CPU isolation.',
                      'Partial plane lex pruning retains duplicates under the full group.']}
    save(OUT/'decision.json',report)
    print(json.dumps({k:report[k] for k in ('projected_core_hours','eligible','additional_speedup_needed')}),flush=True)

if __name__=='__main__':main()
