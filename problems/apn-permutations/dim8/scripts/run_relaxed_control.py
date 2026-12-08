#!/usr/bin/env python3
"""Additional DU>=6 diagnostics; never relabel these as the requested DU4."""
import concurrent.futures,json,pathlib,subprocess,sys
from build_phase1_cases import embed
HERE=pathlib.Path(__file__).resolve().parent;OUT=HERE.parent/'phase1';BIN=sys.argv[1]
reps=json.loads((OUT/'apn5_representatives.json').read_text())['representatives']
def run(du):
    args=[BIN,'--n','8','--class','30','--sym','3','--du',str(du),'--fixed-values',','.join(str(embed(x)) for x in reps[3]),'--random','--seed','3050','--max-seconds','60']
    (OUT/f'du{du}_relaxed_command.json').write_text(json.dumps(args)+'\n')
    with (OUT/f'du{du}_relaxed.jsonl').open('w') as f:subprocess.run(args,stdout=f,check=True,timeout=90)
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:list(ex.map(run,(6,8)))
