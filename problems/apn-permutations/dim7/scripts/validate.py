#!/usr/bin/env python3
"""Bounded n=7 validation jobs; launch detached. Reruns replace own logs."""
import concurrent.futures
import hashlib
import json
import os
import pathlib
import subprocess
import sys
from common import *

BIN = str(pathlib.Path(sys.argv[1]).resolve())
OUT = BASE/'results'
RED = json.loads((OUT/'reductions.json').read_text())['targets']
CPUS = sorted(os.sched_getaffinity(0))[:8]

def run(job):
    name, args, expected, bound = job
    command = [BIN, *map(str,args)]
    path = OUT/(name+'.jsonl')
    with path.open('w') as out:
        p = subprocess.run(command, stdout=out, stderr=subprocess.PIPE, text=True, timeout=1250)
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    assert p.returncode == 0, (name, p.stderr)
    config, summary = rows[0], rows[-1]
    tables = [r['table'] for r in rows if r['type'] == 'solution']
    verified = [verify(f, config['A'], config['B'], bound) for f in tables]
    passed = (summary['complete'] and bool(tables) == bool(expected)) if expected is not None else bool(tables)
    result = {'name': name, 'command': command, 'summary': summary, 'verified': verified, 'passed': passed}
    (OUT/(name+'_verification.json')).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result), flush=True)
    return result

def main():
    jobs = []
    for cls, (a,b) in CONTROLS.items():
        for sym in (0,2):
            jobs.append((f'control_c{cls}_s{sym}', ['--n',7,'--class',cls,'--a-blocks',','.join(map(str,a)), '--b-blocks',','.join(map(str,b)), '--sym',sym,'--all','--max-seconds',120], cls in (4,5),2))
    for name, r in RED.items():
        jobs.append((f'{name}_du4', ['--n',7,'--class',r['class'],'--a-blocks',','.join(map(str,r['blocks'])), '--sym',3,'--fixed-values',','.join(map(str,r['fixed_values'])), '--du',4,'--random','--seed',701,'--max-seconds',100],None,4))
    manifest = {'source_sha256': hashlib.sha256((BASE.parent/'dim8/scripts/apn8_search.c').read_bytes()).hexdigest(), 'binary_sha256':hashlib.sha256(pathlib.Path(BIN).read_bytes()).hexdigest(),'max_workers':8,'jobs':jobs}
    (OUT/'validation_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(run, jobs))
    report = {'passed':all(r['passed'] for r in results),'runs':results}
    (OUT/'validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print('VALIDATION', report['passed'], flush=True)

if __name__ == '__main__': main()
