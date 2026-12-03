#!/usr/bin/env python3
"""Generate untrusted BB4 slim-leaf certificates; no Python verdict is trusted.

The generalized ghost-window checker checks arbitrary history schemes by
checking each supplied ghost write's underlying bit and all overlap successors.
"""
import argparse
from collections import Counter
import gzip
import json
import multiprocessing as mp
from pathlib import Path
import time
import bb4_survey as survey
import bb4_tnf2 as tnf

HARD = {'1RB0RB_1LC1RB_---0LD_1RA1LD': 1,
        '1RB1LA_1LA0RC_1LD1RC_---0LA': 2}
STAGES = [(1,0,1000),(2,0,1000),(3,0,1000),(3,2,10000),
          (4,2,50000),(2,4,20000),(3,4,20000),(2,6,20000),
          (3,6,20000),(2,8,20000),(3,8,20000),(2,'lru',10000),
          (3,'lru',50000),(4,10,50000),(6,2,50000),
          (6,0,20000),(8,0,20000),(12,0,20000),(16,0,50000)]

def encode_cert(machine, cert, width, history):
    left,right,configs=cert
    rows=[]
    for q,here,ls,rs in sorted(configs):
        w,_,_=machine[2*q+here%2]
        written=survey.history_write(q,here,w,4,history)
        rows.append([q,here,list(ls),list(rs),written])
    return dict(width=width, history=history,left=sorted(left),right=sorted(right),configs=rows)

def work(job):
    index, seed, directory = job
    path=Path(directory)/f'part-{index:03d}.jsonl.gz'
    counts=Counter(); sizes=Counter(); unknown=[]; started=time.monotonic()
    with gzip.open(path,'wt') as out:
        def leaf(partial,verdict,detail):
            name=survey.verify.machine_string(partial)
            row=dict(machine=name)
            if verdict=='halt':
                assert detail<=107
                row.update(kind='halt',steps=detail)
            elif name in HARD:
                row.update(kind='hard',index=HARD[name])
                assert [i for i,a in enumerate(partial) if a is None]==[4 if HARD[name]==1 else 6]
            else:
                total=survey.completion(partial)
                if survey.abstract_decide(total):
                    row.update(kind='abstract')
                else:
                    for width,history,limit in STAGES:
                        cert,reason=survey.ngram_certificate(total,width,limit,history)
                        if cert is not None:
                            assert survey.check_ngram(total,cert,width,history)
                            row.update(kind='ngram',certificate=encode_cert(total,cert,width,history))
                            sizes[f'w{width}/h{history}']+=1
                            sizes['configs']+=len(cert[2])
                            break
                    else:
                        row.update(kind='unknown'); unknown.append(name)
            counts[row['kind']]+=1
            out.write(json.dumps(row,separators=(',',':'))+'\n')
        partial,introduced,config=seed
        tnf.visit(4,107,list(partial),introduced,config,leaf,lambda *args:None)
    result=dict(part=index,counts=counts,sizes=sizes,unknown=unknown,seconds=time.monotonic()-started)
    path.with_suffix('.summary.json').write_text(json.dumps(result,indent=2)+'\n')
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--workers',type=int,choices=range(1,5),default=4)
    args=parser.parse_args(); args.output.mkdir(parents=True,exist_ok=True)
    seeds=[]; root=[]
    tnf.visit(4,107,[None]*8,1,(0,0,0,0),lambda p,v,d:root.append((tuple(p),1,(0,0,0,0))),
              lambda *a:None,2,seeds)
    seeds=root+seeds
    counts=Counter(); sizes=Counter(); unknown=[]
    with mp.Pool(args.workers) as pool:
        for result in pool.imap_unordered(work,[(i,s,str(args.output)) for i,s in enumerate(seeds)]):
            counts.update(result['counts']); sizes.update(result['sizes']); unknown+=result['unknown']
            print(json.dumps(result),flush=True)
    report=dict(counts=counts,sizes=sizes,unknown=unknown,parts=len(seeds),leaves=sum(counts.values()))
    (args.output/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    assert report['leaves']==858909, report
    print(json.dumps(report),flush=True)
    if unknown: raise SystemExit(1)

if __name__=='__main__': main()
