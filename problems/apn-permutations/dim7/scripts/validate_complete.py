#!/usr/bin/env python3
"""Complete Table-1 negative controls using sound fixed-space/order reductions."""
import json
from validate import *

results = []
for sym in (0,3):
    results.append(run((f'control_c17_span_s{sym}', ['--n',7,'--class',17,'--a-blocks',129,'--b-blocks','11,29','--sym',sym,'--span-order','--all','--max-seconds',100],False,2)))
reps = json.loads((BASE.parent/'dim8/phase1/apn5_representatives.json').read_text())['representatives']
assert len(reps) == 5
fb = [1,2,4,8,112]
for i,g in enumerate(reps):
    fixed = [apply(fb,y) for y in g]
    results.append(run((f'control_c24_case{i}', ['--n',7,'--class',24,'--a-blocks','3,3,3,3,9','--sym',3,'--fixed-values',','.join(map(str,fixed)),'--span-order','--all','--max-seconds',100],False,2)))
report = {'passed':all(r['passed'] for r in results),'runs':results,'coverage_c24':'odd-order averaging lifts all GL(5,2); five complete affine-classification representatives from dim8/phase1 cover every fixed restriction'}
(OUT/'complete_negative_validation.json').write_text(json.dumps(report,indent=2)+'\n')
print('COMPLETE NEGATIVE VALIDATION',report['passed'])
