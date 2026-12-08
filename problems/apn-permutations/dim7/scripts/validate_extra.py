#!/usr/bin/env python3
"""Full-kernel negative controls and alternative-order relaxed witnesses."""
import concurrent.futures
import json
from validate import *

jobs = []
for cls in (17,18):
    a,b = CONTROLS[cls]
    B = companion(b)
    fixed = [x for x in range(128) if B[x] == x]
    jobs.append((f'control_c{cls}_s3', ['--n',7,'--class',cls,'--a-blocks',','.join(map(str,a)), '--b-blocks',','.join(map(str,b)), '--sym',3,'--fixed-values',','.join(map(str,fixed)),'--all','--max-seconds',600],False,2))
for name in ('T2','T3'):
    r = RED[name]
    jobs.append((f'{name}_du4_grouped', ['--n',7,'--class',r['class'],'--a-blocks',','.join(map(str,r['blocks'])), '--sym',3,'--fixed-values',','.join(map(str,r['fixed_values'])), '--du',4,'--random','--seed',702,'--grouped-order','--max-seconds',300],None,4))
(OUT/'validation_extra_manifest.json').write_text(json.dumps({'jobs':jobs,'max_workers':4},indent=2)+'\n')
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    results = list(ex.map(run,jobs))
(OUT/'validation_extra.json').write_text(json.dumps(results,indent=2)+'\n')
