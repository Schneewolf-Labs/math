#!/usr/bin/env python3
"""Bounded alternate-order DU4 witness search for target 2."""
import concurrent.futures
import json
from validate import *
r = RED['T2']
jobs = [(f'T2_du4_span_seed{seed}', ['--n',7,'--class',22,'--a-blocks','3,9,9','--sym',3,'--fixed-values',','.join(map(str,r['fixed_values'])),'--du',4,'--random','--seed',seed,'--span-order','--max-seconds',120],None,4) for seed in (703,704,705)]
(OUT/'relaxed_t2_manifest.json').write_text(json.dumps({'jobs':jobs,'max_workers':3},indent=2)+'\n')
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(run,jobs))
