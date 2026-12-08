#!/usr/bin/env python3
"""Independently re-read every raw probe and recompute all published estimates."""
import gzip
import hashlib
import json
import math
import pathlib
import statistics
from common import *

OUT = BASE/'results/measurement'
reports = [json.loads((OUT/'summary.json').read_text()),json.loads((OUT/'span_summary.json').read_text())]
red = json.loads((BASE/'results/reductions.json').read_text())['targets']
manifest = json.loads((OUT/'manifest.json').read_text())
span_manifest = json.loads((OUT/'span_manifest.json').read_text())
assert manifest['source_sha256'] == span_manifest['source_sha256'] == hashlib.sha256((BASE.parent/'dim8/scripts/apn8_search.c').read_bytes()).hexdigest()
probes = {}
for label,command,target in manifest['jobs']+span_manifest['jobs']:
    with gzip.open(OUT/(label+'.jsonl.gz'),'rt') as f:
        rows = [json.loads(line) for line in f]
    c, s = rows[0], rows[-1]
    assert c['type']=='config' and s['type']=='summary'
    pp = [r for r in rows if r['type']=='probe']
    assert [r['probe'] for r in pp] == list(range(20000))
    assert s['probes_completed'] == 20000
    assert not s['complete']
    if target:
        name = label.split('_')[0]
        r = red[name]
        assert c['n']==7 and c['class']==r['class'] and c['du']==2
        assert c['A']==c['B']==companion(r['blocks'])
        assert c['fixed_values']==r['fixed_values'] and not c['hint'] and not c['prefix']
        assert all(p['depth']<=c['orbits'] for p in pp)
        assert not any(row['type']=='solution' for row in rows)
    # Stable arithmetic mean of node estimates (never a geometric mean).
    logs = [p['log10_nodes'] for p in pp]
    shift = max(logs)
    mean = 10**shift * math.fsum(10**(x-shift) for x in logs)/len(logs)
    probes[label] = {'mean':mean,'depths':[p['depth'] for p in pp],'config':c}

modes = reports[0]['modes']+reports[1]['modes']
for m in modes:
    span = m.get('span_order',False)
    label = f"{m['target']}_{'span_' if span else ''}s{m['sym']}_g{int(m['grouped'])}"
    rs = [probes[f'{label}_seed{seed}'] for seed in manifest['seeds']]
    mean = math.fsum(r['mean'] for r in rs)/3
    assert math.isclose(mean,m['mean_nodes'],rel_tol=1e-12)
    assert math.isclose(math.log10(mean),m['log10_mean_nodes'],abs_tol=1e-11)
    assert min(min(r['depths']) for r in rs)==m['depth_min']
    assert max(max(r['depths']) for r in rs)==m['depth_max']
    assert sum(r['depths'].count(r['config']['orbits']) for r in rs)==m['full_depth_hits']
    speeds = []
    for seed,b in zip((7201,7202,7203),m['benchmarks']):
        rows = [json.loads(s) for s in (OUT/f'{label}_speed{seed}.jsonl').read_text().splitlines()]
        assert not any(r['type']=='solution' for r in rows)
        assert rows[0]['max_seconds']==3 and rows[0]['max_nodes']==2000000
        assert rows[-1]['nodes']==b['nodes'] and rows[-1]['seconds']==b['seconds']
        speeds.append(rows[-1])
    speed = sum(s['nodes'] for s in speeds)/sum(s['seconds'] for s in speeds)
    hours = mean/speed/3600
    assert math.isclose(speed,m['pinned_nodes_per_second'],rel_tol=1e-12)
    assert math.isclose(hours,m['projected_core_hours'],rel_tol=1e-12)
    assert math.isclose(hours/8064,m['budget_multiple'],rel_tol=1e-12)

for c in reports[0]['calibration']:
    vals = [probes[f"calibration_{c['control']}_seed{seed}"]['mean'] for seed in manifest['seeds']]
    mean = math.fsum(vals)/3
    assert math.isclose(mean,c['estimated_nodes'],rel_tol=1e-12)
    assert c['exact_nodes']==manifest['calibration_exact_nodes'][c['control']]

best = []
for name in red:
    winner = min((m for m in modes if m['target']==name),key=lambda m:m['projected_core_hours'])
    best.append({k:winner[k] for k in ('target','sym','grouped','log10_mean_nodes','depth_min','depth_max','full_depth','pinned_nodes_per_second','projected_core_hours','budget_multiple')} | {'span_order':winner.get('span_order',False)})
pilot = {'threshold_core_hours':50,'eligible_targets':[r['target'] for r in best if r['projected_core_hours']<=50], 'best_modes':best,'launched':False}
assert not pilot['eligible_targets'], 'A cheap target requires the requested exhaustive pilot'
(OUT/'pilot_decision.json').write_text(json.dumps(pilot,indent=2)+'\n')
audit = {'passed':True,'target_modes':len(modes),'target_probes':15*60000,'calibration_probes':12*20000,'probe_log_files':len(probes),'all_raw_probes_recomputed':True,'all_timings_recomputed':True,'best_modes':best,'calibration':reports[0]['calibration']}
(OUT/'audit.json').write_text(json.dumps(audit,indent=2)+'\n')
lines = ['| Target | Mode | log10(mean T) | Depth / full | Pinned nodes/s | Core-hours | ×8,064 |', '|---|---|---:|---|---:|---:|---:|']
for m in modes:
    mode = ('span + ' if m.get('span_order') else '')+('grouped' if m['grouped'] else 'numeric')+(' + kernel' if m['sym'] else '')
    lines.append(f"| {m['target']} | {mode} | {m['log10_mean_nodes']:.3f} | {m['depth_min']}–{m['depth_max']} / {m['full_depth']} | {m['pinned_nodes_per_second']:,.0f} | {m['projected_core_hours']:.3g} | {m['budget_multiple']:.3g} |")
(OUT/'table.md').write_text('\n'.join(lines)+'\n')
print(json.dumps(audit,indent=2))
