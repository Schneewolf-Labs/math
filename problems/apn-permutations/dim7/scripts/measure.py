#!/usr/bin/env python3
"""Validated 3x20,000-probe measurements, calibration, and pinned timings.

Run detached. At most eight workers; each engine invocation <=1100 seconds.
Rerun with the same binary to resume completed, audited probe logs.
"""
import concurrent.futures
import gzip
import hashlib
import json
import math
import os
import pathlib
import statistics
import subprocess
import sys
import threading
from common import *

BIN = str(pathlib.Path(sys.argv[1]).resolve())
OUT = BASE/'results/measurement'
OUT.mkdir(exist_ok=True)
RED = json.loads((BASE/'results/reductions.json').read_text())['targets']
GATE = json.loads((BASE/'results/validation_gate.json').read_text())
SOURCE = BASE.parent/'dim8/scripts/apn8_search.c'
assert GATE['passed']
assert GATE['source_sha256'] == hashlib.sha256(SOURCE.read_bytes()).hexdigest()
assert GATE['binary_sha256'] == hashlib.sha256(pathlib.Path(BIN).read_bytes()).hexdigest()
CPUS = sorted(os.sched_getaffinity(0))[:8]
SEEDS = (7101,7102,7103)
PROBES = 20000
stopping = threading.Event()
lock = threading.Lock()
running = set()


def command(name,sym,grouped):
    r = RED[name]
    return [BIN,'--n','7','--class',str(r['class']),'--a-blocks',','.join(map(str,r['blocks'])),'--sym',str(sym),'--fixed-values',','.join(map(str,r['fixed_values'])),'--max-seconds','1100']+(['--grouped-order'] if grouped else [])


def read_log(path, target=False):
    config = summary = None
    values, depths = [], []
    unique = set()
    with gzip.open(path,'rt') as f:
        for line in f:
            r = json.loads(line)
            if r['type'] == 'config':config = r
            elif r['type'] == 'probe':
                values.append(10**r['log10_nodes'])
                depths.append(r['depth'])
            elif r['type'] == 'summary':summary = r
            elif r['type'] == 'solution':
                t = tuple(r['table'])
                if t not in unique:
                    verify(list(t),config['A'],config['B'],2)
                    unique.add(t)
                if target:
                    (OUT/'APN_SOLUTION.json').write_text(json.dumps({'config':config,'table':list(t),'verified':True},indent=2)+'\n')
                    stopping.set()
    assert config and summary and summary['probes_completed'] == len(values) == PROBES
    mean = statistics.fmean(values)
    sd = statistics.stdev(values)
    return {'samples':len(values),'mean_nodes':mean,'log10_mean_nodes':math.log10(mean),
            'sample_relative_standard_error':sd/math.sqrt(len(values))/mean,
            'maximum_probe_nodes':max(values),'depth_min':min(depths),'depth_max':max(depths),
            'full_depth':config['orbits'],'full_depth_hits':depths.count(config['orbits']),
            'group_size':config['root_group_size'],'summary':summary}


def probe_job(job):
    name,args,target = job
    if stopping.is_set():return None
    path = OUT/(name+'.jsonl.gz')
    if path.exists():
        try:
            result = read_log(path,target)
            return {'name':name,'command':args,**result}
        except (AssertionError,EOFError,json.JSONDecodeError):
            pass
    with gzip.open(path,'wt') as f:
        p = subprocess.Popen(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        with lock:running.add(p)
        try:
            for line in p.stdout:
                f.write(line)
                if target and '"type":"solution"' in line:
                    # Stop the batch immediately. Independent check occurs below.
                    stopping.set()
                    with lock:
                        for other in running:
                            other.terminate()
            stderr = p.stderr.read()
            rc = p.wait(timeout=30)
        finally:
            with lock:running.discard(p)
    if stopping.is_set():
        rows = [json.loads(s) for s in gzip.open(path,'rt')]
        config = rows[0]
        for r in rows:
            if r['type']=='solution':
                checked = verify(r['table'],config['A'],config['B'],2)
                (OUT/'APN_SOLUTION.json').write_text(json.dumps({'config':config,'table':r['table'],'verification':checked},indent=2)+'\n')
        return None
    assert rc == 0, (name,rc,stderr)
    result = {'name':name,'command':args,**read_log(path,target)}
    (OUT/(name+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('name','log10_mean_nodes','depth_min','depth_max','sample_relative_standard_error')}),flush=True)
    return result


def main():
    jobs = []
    for name in RED:
        for sym in (0,3):
            for grouped in (False,True):
                for seed in SEEDS:
                    label = f'{name}_s{sym}_g{int(grouped)}_seed{seed}'
                    args = ['taskset','-c',str(CPUS[len(jobs)%len(CPUS)]),*command(name,sym,grouped),'--probes',str(PROBES),'--seed',str(seed)]
                    jobs.append((label,args,True))
    # A nontrivial complete negative tree plus known positive/negative counts.
    calibrations = {'c4':(BASE/'results/control_c4_s2_verification.json'),
                    'c5':(BASE/'results/control_c5_s2_verification.json'),
                    'c17':(BASE/'results/control_c17_span_s0_verification.json'),
                    'c24':(BASE/'results/control_c24_case0_verification.json')}
    exact = {}
    for label,path in calibrations.items():
        r = json.loads(path.read_text());assert r['summary']['complete']
        exact[label] = r['summary']['nodes']
        args = [BIN,*r['command'][1:]]
        args.remove('--all')
        for seed in SEEDS:
            jobs.append((f'calibration_{label}_seed{seed}', ['taskset','-c',str(CPUS[len(jobs)%len(CPUS)]),*args,'--probes',str(PROBES),'--seed',str(seed)],False))
    manifest = {'source_sha256':GATE['source_sha256'],'binary_sha256':GATE['binary_sha256'],
                'workers':8,'cpus':CPUS,'seeds':SEEDS,'probes_per_seed':PROBES,'jobs':jobs,
                'calibration_exact_nodes':exact,'budget_core_hours':8064,
                'T1_capacity_obstruction_enabled_in_DFS':False}
    manifest_path = OUT/'manifest.json'
    if manifest_path.exists():
        old = json.loads(manifest_path.read_text())
        assert old['source_sha256']==manifest['source_sha256'] and old['binary_sha256']==manifest['binary_sha256']
    manifest_path.write_text(json.dumps(manifest,indent=2)+'\n')
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(probe_job,jobs))
    if stopping.is_set():
        print('STOPPED: target APN solution; inspect APN_SOLUTION.json',flush=True)
        return
    byname = {r['name']:r for r in results}
    calibration = []
    for label in exact:
        rows = [byname[f'calibration_{label}_seed{s}'] for s in SEEDS]
        mean = statistics.fmean(r['mean_nodes'] for r in rows)
        calibration.append({'control':label,'exact_nodes':exact[label],'estimated_nodes':mean,'ratio':mean/exact[label],'per_seed_ratios':[r['mean_nodes']/exact[label] for r in rows]})
    modes = []
    # Sequential pinned DFS timings. Three bounded starts avoid a single timing.
    for name in RED:
        for sym in (0,3):
            for grouped in (False,True):
                label = f'{name}_s{sym}_g{int(grouped)}'
                bench = []
                for seed in (7201,7202,7203):
                    args = ['taskset','-c',str(CPUS[0]),*command(name,sym,grouped),'--random','--seed',str(seed),'--all','--max-seconds','3','--max-nodes','2000000']
                    p = subprocess.run(args,capture_output=True,text=True,check=True,timeout=30)
                    (OUT/f'{label}_speed{seed}.jsonl').write_text(p.stdout)
                    rows = [json.loads(s) for s in p.stdout.splitlines()]
                    for row in rows:
                        if row['type']=='solution':
                            checked = verify(row['table'],rows[0]['A'],rows[0]['B'],2)
                            (OUT/'APN_SOLUTION.json').write_text(json.dumps({'config':rows[0],'table':row['table'],'verification':checked},indent=2)+'\n')
                            print('STOPPED: APN solution in speed run',flush=True)
                            return
                    bench.append({'command':args,**rows[-1]})
                throughput = sum(r['nodes'] for r in bench)/sum(r['seconds'] for r in bench)
                samples = [byname[f'{label}_seed{s}'] for s in SEEDS]
                mean = statistics.fmean(r['mean_nodes'] for r in samples)
                hours = mean/throughput/3600
                mode = {'target':name,'sym':sym,'grouped':grouped,'samples':3*PROBES,'seed_log10_means':[r['log10_mean_nodes'] for r in samples],
                        'mean_nodes':mean,'log10_mean_nodes':math.log10(mean),'depth_min':min(r['depth_min'] for r in samples),'depth_max':max(r['depth_max'] for r in samples),
                        'full_depth':samples[0]['full_depth'],'full_depth_hits':sum(r['full_depth_hits'] for r in samples),'group_size':samples[0]['group_size'],
                        'pinned_nodes_per_second':throughput,'throughput_range':[min(r['nodes_per_second'] for r in bench),max(r['nodes_per_second'] for r in bench)],
                        'projected_core_hours':hours,'budget_multiple':hours/8064,'benchmarks':bench,
                        'recommendation':'capacity obstruction; no production search needed' if name=='T1' else ('go' if hours<=8064 else 'no-go')}
                modes.append(mode)
                (OUT/'summary.partial.json').write_text(json.dumps({'modes':modes,'calibration':calibration},indent=2)+'\n')
                print(json.dumps({k:v for k,v in mode.items() if k!='benchmarks'}),flush=True)
    summary = {'validated':True,'budget_core_hours':8064,'modes':modes,'calibration':calibration,
               'limitations':['Knuth arithmetic means are unbiased in principle; finite samples can miss heavy tails.','Per-seed variation is diagnostic, not a confidence bound.','Pinned timings are not CPU isolation and depend on visited depths.','T1 raw trees ignore the independently verified capacity obstruction.','No input-centralizer or inverse-map pruning is used.']}
    (OUT/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('MEASUREMENTS COMPLETE',flush=True)

if __name__ == '__main__':main()
