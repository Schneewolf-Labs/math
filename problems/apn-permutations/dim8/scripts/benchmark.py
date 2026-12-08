#!/usr/bin/env python3
"""Sequential single-logical-CPU benchmarks; each run has a 90-second cap."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LOG = HERE.parent / 'logs'
binary = Path(sys.argv[1] if len(sys.argv)>1 else '/tmp/apn8_search').resolve()
cpu = min(os.sched_getaffinity(0))
manifest = {'cpu':cpu, 'affinity_before':sorted(os.sched_getaffinity(0)),
            'source_sha256':hashlib.sha256((HERE/'apn8_search.c').read_bytes()).hexdigest(),
            'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(), 'jobs':[]}
for cls in (22,30):
    for sym in (0,1,2):
        name=f'n8_c{cls}_s{sym}_speed_pinned'
        cmd=[str(binary),'--n','8','--class',str(cls),'--sym',str(sym),
             '--max-nodes',str(5000000 if cls==22 else 10000000),'--max-seconds','90']
        with (LOG/(name+'.jsonl')).open('w') as f:
            p=subprocess.run(cmd,stdout=f,check=True,timeout=110,preexec_fn=lambda:os.sched_setaffinity(0,{cpu}))
        manifest['jobs'].append({'name':name,'argv':cmd,'returncode':p.returncode})
        print(name,flush=True)
(LOG/'benchmark_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
