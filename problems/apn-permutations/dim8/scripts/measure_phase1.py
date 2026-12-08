#!/usr/bin/env python3
"""Uniform case sampling, Knuth means, and pinned DFS throughput.
Run detached. Eight workers; each engine invocation is capped at 1100 s.
"""
import concurrent.futures,gzip,hashlib,json,math,os,pathlib,random,statistics,subprocess,sys,threading
HERE=pathlib.Path(__file__).resolve().parent;BASE=HERE.parent/'phase1'
SYM=int(sys.argv[2]) if len(sys.argv)>2 else 0
QUOTIENT='--quotient-order' in sys.argv[3:]
OUT=BASE/('kernel_quotient' if SYM else 'quotient') if QUOTIENT else (BASE if SYM==0 else BASE/'kernel')
OUT.mkdir(exist_ok=True)
sys.path.insert(0,str(HERE.parent.parent/'scripts'))
import apn_lib as lib
BIN=str(pathlib.Path(sys.argv[1]).resolve())
SAMPLE=100;PROBES=20000;SEED=2026120830
stopping=threading.Event();lock=threading.Lock();running=set()
def quantiles(values):
    v=sorted(values)
    def q(p):
        t=(len(v)-1)*p;i=int(t);return v[i]+(v[min(i+1,len(v)-1)]-v[i])*(t-i)
    return {'min':v[0],'p05':q(.05),'median':q(.5),'p95':q(.95),'max':v[-1]}
def command(case,*extra):
    return [BIN,'--n','8','--class','30','--sym',str(SYM),'--fixed-values',','.join(map(str,case['fixed_values'])),'--max-seconds','1100',*(['--quotient-order'] if QUOTIENT else []),*map(str,extra)]
def checked_solution(row,config):
    f=row['table'];assert len(f)==256 and lib.is_perm(f) and lib.differential_uniformity(f)==2
    assert all(f[config['A'][x]]==config['A'][f[x]] for x in range(256))
    (OUT/'APN_SOLUTION_VERIFIED.json').write_text(json.dumps({'table':f,'permutation':True,'DU':2,'commutes':True},indent=2)+'\n')
    stopping.set()
    with lock:
        for p in running:p.terminate()
def probe_case(item):
    i,case=item
    if stopping.is_set():return None
    args=['taskset','-c',str(i%8+1),*command(case,'--probes',PROBES,'--seed',SEED+case['id'])]
    vals=[];depths=[];summary=None;config=None
    with gzip.open(OUT/f'probes_{case["id"]}.jsonl.gz','wt') as out:
        p=subprocess.Popen(args,stdout=subprocess.PIPE,text=True)
        with lock:running.add(p)
        try:
            for line in p.stdout:
                out.write(line);r=json.loads(line)
                if r['type']=='config':config=r
                elif r['type']=='solution':checked_solution(r,config)
                elif r['type']=='probe':vals.append(r['log10_nodes']);depths.append(r['depth'])
                elif r['type']=='summary':summary=r
            rc=p.wait(timeout=30)
        finally:
            with lock:running.discard(p)
    if stopping.is_set():return None
    assert rc==0 and summary and summary['probes_completed']==PROBES and len(vals)==PROBES
    mean=statistics.fmean(10**x for x in vals)
    result={'case':case['id'],'g0':case['g0'],'r1':case['r1'],'r2':case['r2'],'probes':len(vals),'mean_nodes':mean,'log10_mean_nodes':math.log10(mean),'individual_log10_nodes':quantiles(vals),'depth_min':min(depths),'depth_max':max(depths),'full_depth_hits':depths.count(112),'summary':summary}
    print(json.dumps(result),flush=True)
    return result
def main():
    info=json.loads((BASE/'cases_summary.json').read_text());count=info['cases']
    ids=set(random.Random(SEED).sample(range(count),SAMPLE));cases=[]
    with gzip.open(BASE/'cases.jsonl.gz','rt') as f:
        for line in f:
            c=json.loads(line)
            if c['id'] in ids:cases.append(c)
    manifest={'seed':SEED,'sampling':'uniform without replacement over all indexed triples','case_count':count,'sample_count':SAMPLE,'probes_per_case':PROBES,'workers':8,'symmetry':SYM,'quotient_order':QUOTIENT,'sample_ids':[c['id'] for c in cases],'source_sha256':hashlib.sha256((HERE/'apn8_search.c').read_bytes()).hexdigest(),'binary_sha256':hashlib.sha256(pathlib.Path(BIN).read_bytes()).hexdigest(),'commands':[['taskset','-c',str(i%8+1),*command(c,'--probes',PROBES,'--seed',SEED+c['id'])] for i,c in enumerate(cases)]}
    (OUT/'measurement_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:results=list(ex.map(probe_case,enumerate(cases)))
    if stopping.is_set():print('APN solution: stopped all measurements',flush=True);return
    # Accepted-node throughput on three cases near low/median/high estimates.
    ordered=sorted(zip(results,cases),key=lambda z:z[0]['mean_nodes'])
    bench=[]
    indices=[len(ordered)//10,len(ordered)//2,9*len(ordered)//10]
    if SYM==3 and QUOTIENT:indices.append(len(ordered)-1)
    for index in indices:
        result,c=ordered[index]
        args=['taskset','-c','0',*command(c,'--max-nodes',2000000,'--all')]
        p=subprocess.run(args,capture_output=True,text=True,check=True,timeout=1170)
        (OUT/f'speed_{c["id"]}.jsonl').write_text(p.stdout)
        rows=[json.loads(s) for s in p.stdout.splitlines()]
        for r in rows:
            if r['type']=='solution':checked_solution(r,rows[0]);return
        s=rows[-1];bench.append({'case':c['id'],'command':args,**s})
    throughput=sum(r['nodes'] for r in bench)/sum(r['seconds'] for r in bench)
    mean=statistics.fmean(r['mean_nodes'] for r in results)
    hours=count*mean/throughput/3600
    report={'case_count':count,'sample_count':SAMPLE,'probes_per_case':PROBES,'per_case_log10_mean_nodes':quantiles([r['log10_mean_nodes'] for r in results]),'mean_per_case_nodes':mean,'depth_min':min(r['depth_min'] for r in results),'depth_max':max(r['depth_max'] for r in results),'full_depth_hits':sum(r['full_depth_hits'] for r in results),'full_depth':112,'pinned_nodes_per_second':throughput,'projected_core_hours':hours,'budget_core_hours':8064,'budget_multiple':hours/8064,'recommendation':'go' if hours<=8064 else 'no-go','benchmarks':bench,'cases':results,'limitations':['Arithmetic means of Knuth estimates, not geometric means.','Finite samples do not bound unseen heavy tails or prove nonexistence.','Throughput depends on depth and case; CPU pinning is not isolation.','24-worker projection assumes ideal scaling; host has 12 physical cores.']}
    (OUT/'measurement_summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('cases','benchmarks')},indent=2),flush=True)
if __name__=='__main__':main()
