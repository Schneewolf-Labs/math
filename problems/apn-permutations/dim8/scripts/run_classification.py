#!/usr/bin/env python3
"""Bounded, eight-way exact classification; run under setsid nohup."""
import concurrent.futures, hashlib, json, pathlib, subprocess, sys
HERE=pathlib.Path(__file__).resolve().parent
OUT=HERE.parent/'phase1'
BINARY=sys.argv[1]
front=subprocess.check_output([BINARY,'5','30','0','8'],text=True)
(OUT/'frontier8.jsonl').write_text(front)
rows=[json.loads(s) for s in front.splitlines()]
assert rows[-1]['complete']
prefixes=[r['table'] for r in rows if r['type']=='representative']
commands=[[BINARY,'5','1100',','.join(map(str,p))] for p in prefixes]
(OUT/'classification_manifest.json').write_text(json.dumps({'commands':commands,'workers':8,'source_sha256':hashlib.sha256((HERE/'apn5_classify.c').read_bytes()).hexdigest(),'binary_sha256':hashlib.sha256(pathlib.Path(BINARY).read_bytes()).hexdigest()},indent=2)+'\n')
def run(i):
    with (OUT/f'classify_{i}.jsonl').open('w') as f:
        subprocess.run(commands[i],stdout=f,check=True,timeout=1190)
    print('finished',i,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:list(ex.map(run,range(len(prefixes))))
parts=[[json.loads(s) for s in (OUT/f'classify_{i}.jsonl').read_text().splitlines()] for i in range(len(prefixes))]
complete=all(p[-1]['complete'] for p in parts)
reps=[r['table'] for p in parts for r in p if r['type']=='representative']
result={'complete':complete,'class_count':len(reps) if complete else None,'representatives_found':len(reps),'representatives':reps,'summaries':[p[-1] for p in parts]}
(OUT/'apn5_representatives.json').write_text(json.dumps(result,indent=2)+'\n')
print('complete',complete,'representatives',len(reps),flush=True)
