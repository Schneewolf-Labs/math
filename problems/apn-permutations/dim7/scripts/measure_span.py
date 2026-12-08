#!/usr/bin/env python3
"""Additional cheap ordering: span dimension, then grouped key, full kernel."""
import concurrent.futures
from measure import *

jobs = []
for name in RED:
    for seed in SEEDS:
        label = f'{name}_span_s3_g1_seed{seed}'
        args = ['taskset','-c',str(CPUS[4+len(jobs)%3]),*command(name,3,True),'--span-order','--probes',str(PROBES),'--seed',str(seed)]
        jobs.append((label,args,True))
manifest = {'source_sha256':GATE['source_sha256'],'binary_sha256':GATE['binary_sha256'],'workers':3,'jobs':jobs}
(OUT/'span_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
    results = list(ex.map(probe_job,jobs))
if stopping.is_set():
    raise SystemExit('APN solution found; stop and inspect')
byname = {r['name']:r for r in results}
modes = []
for name in RED:
    label = f'{name}_span_s3_g1'
    bench = []
    for seed in (7201,7202,7203):
        args = ['taskset','-c',str(CPUS[7]),*command(name,3,True),'--span-order','--random','--seed',str(seed),'--all','--max-seconds','3','--max-nodes','2000000']
        p = subprocess.run(args,capture_output=True,text=True,check=True,timeout=30)
        (OUT/f'{label}_speed{seed}.jsonl').write_text(p.stdout)
        rows = [json.loads(s) for s in p.stdout.splitlines()]
        assert not any(r['type']=='solution' for r in rows), 'APN solution: inspect saved speed log'
        bench.append({'command':args,**rows[-1]})
    samples = [byname[f'{label}_seed{s}'] for s in SEEDS]
    mean = statistics.fmean(r['mean_nodes'] for r in samples)
    throughput = sum(r['nodes'] for r in bench)/sum(r['seconds'] for r in bench)
    hours = mean/throughput/3600
    mode = {'target':name,'sym':3,'grouped':True,'span_order':True,'samples':60000,
            'seed_log10_means':[r['log10_mean_nodes'] for r in samples],'mean_nodes':mean,'log10_mean_nodes':math.log10(mean),
            'depth_min':min(r['depth_min'] for r in samples),'depth_max':max(r['depth_max'] for r in samples),
            'full_depth':samples[0]['full_depth'],'full_depth_hits':sum(r['full_depth_hits'] for r in samples),
            'group_size':samples[0]['group_size'],'pinned_nodes_per_second':throughput,
            'throughput_range':[min(r['nodes_per_second'] for r in bench),max(r['nodes_per_second'] for r in bench)],
            'projected_core_hours':hours,'budget_multiple':hours/8064,'benchmarks':bench}
    modes.append(mode)
    print(json.dumps({k:v for k,v in mode.items() if k!='benchmarks'}),flush=True)
(OUT/'span_summary.json').write_text(json.dumps({'modes':modes},indent=2)+'\n')
