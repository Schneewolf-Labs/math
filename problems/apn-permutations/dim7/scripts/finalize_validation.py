#!/usr/bin/env python3
"""Strict measurement gate assembled from completed controls and checked witnesses."""
import hashlib
import json
import pathlib
import subprocess
import sys
from common import *

BIN = str(pathlib.Path(sys.argv[1]).resolve())
OUT = BASE/'results'
RED = json.loads((OUT/'reductions.json').read_text())['targets']

# T1 random witness, now replayed through each measurement mode.
rows = [json.loads(s) for s in (OUT/'T1_du4.jsonl').read_text().splitlines()]
table = next(r['table'] for r in rows if r['type']=='solution')
r = RED['T1']
replay = []
for sym in (0,3):
    for grouped in (False,True):
        name = f'T1_du4_hint_s{sym}_g{int(grouped)}'
        cmd = [BIN,'--n','7','--class','16','--a-blocks','3,3,33','--sym',str(sym),'--fixed-values',','.join(map(str,r['fixed_values'])),'--du','4','--hint',','.join(map(str,table)),'--max-seconds','30']+(['--grouped-order'] if grouped else [])
        p = subprocess.run(cmd,capture_output=True,text=True,check=True,timeout=45)
        (OUT/f'{name}.jsonl').write_text(p.stdout)
        rr = [json.loads(s) for s in p.stdout.splitlines()]
        f = next(s['table'] for s in rr if s['type']=='solution')
        replay.append({'name':name,'command':cmd,'summary':rr[-1],'verification':verify(f,r['A'],r['A'],4)})

positive = [json.loads((OUT/f'control_c{cls}_s{sym}_verification.json').read_text()) for cls in (4,5) for sym in (0,2)]
negative = json.loads((OUT/'complete_negative_validation.json').read_text())
checks = json.loads((OUT/'engine_checks.json').read_text())
witnesses = {name:json.loads((OUT/f'{name}_constructed_witness.json').read_text()) for name in ('T2','T3')}
assert all(r['passed'] and r['summary']['complete'] and r['summary']['solutions']>0 for r in positive)
assert negative['passed'] and all(r['summary']['complete'] and r['summary']['solutions']==0 for r in negative['runs'])
assert checks['passed']
for name,w in witnesses.items():
    rr = RED[name]
    verify(w['table'],rr['A'],rr['A'],4)
    assert [w['table'][x] for x in rr['fixed']] == rr['fixed_values']
    assert len(w['engine_runs']) == 4
    for run in w['engine_runs']:
        assert run['summary']['solutions'] == 1
report = {'passed':True,'source_sha256':hashlib.sha256((BASE.parent/'dim8/scripts/apn8_search.c').read_bytes()).hexdigest(),'binary_sha256':hashlib.sha256(pathlib.Path(BIN).read_bytes()).hexdigest(),'positive_controls':[{'class':cls,'sym':sym,'solutions':json.loads((OUT/f'control_c{cls}_s{sym}_verification.json').read_text())['summary']['solutions']} for cls in (4,5) for sym in (0,2)],'negative_classes':[17,24],'negative_runs':negative['runs'],'T1_witness_replays':replay,'T2_T3_witnesses':[f'{name}_constructed_witness.json' for name in witnesses],'all_target_witnesses_DU4':True,'all_target_witnesses_use_APN_fixed_preset':True,'all_four_modes_accept_each_witness':True,'engine_checks':'engine_checks.json'}
(OUT/'validation_gate.json').write_text(json.dumps(report,indent=2)+'\n')
print('VALIDATION GATE PASSED: positive 4/5, complete negatives 17/24, preset DU4 witnesses T1/T2/T3, all four modes')
