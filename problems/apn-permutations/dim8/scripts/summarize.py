#!/usr/bin/env python3
"""Summarize raw Knuth samples, separating mean(log N) from log(mean N)."""
import gzip
import json
import math
from pathlib import Path
import re
import statistics

LOG = Path(__file__).resolve().parent.parent / 'logs'


def rows(path):
    read = gzip.open if path.suffix == '.gz' else open
    with read(path, 'rt') as f:
        return [json.loads(line) for line in f]


def quantile(values, p):
    z = sorted(values)
    r = (len(z)-1)*p
    i = int(r)
    return z[i]+(z[min(i+1,len(z)-1)]-z[i])*(r-i)


def main():
    # A fresh rerun may coexist with an archived gzip copy: prefer the fresh log.
    by_name = {p.name.removesuffix('.gz'):p for p in LOG.glob('*.jsonl.gz')}
    by_name.update({p.name:p for p in LOG.glob('*.jsonl')})
    paths = [by_name[name] for name in sorted(by_name)]
    individual, pooled, controls = {}, {}, {}
    for path in paths:
        name = path.name.removesuffix('.gz').removesuffix('.jsonl')
        data = rows(path)
        if not data or data[-1]['type'] != 'summary':
            continue
        config, summary = data[0],data[-1]
        logs = [r['log10_nodes'] for r in data if r['type']=='probe']
        if not logs:
            controls[name] = summary
            continue
        nodes = [10**x for x in logs]
        mean = statistics.mean(nodes)
        stats = {'samples':len(logs), 'mean_nodes':mean,'median_nodes':10**statistics.median(logs),
                 'log10_mean_nodes':math.log10(mean),'mean_log10_nodes':statistics.mean(logs),
                 'median_log10_nodes':statistics.median(logs),
                 'p05_log10_nodes':quantile(logs,.05),'p95_log10_nodes':quantile(logs,.95),
                 'relative_standard_error':statistics.stdev(nodes)/math.sqrt(len(nodes))/mean,
                 'depth_min':min(r['depth'] for r in data if r['type']=='probe'),
                 'depth_max':max(r['depth'] for r in data if r['type']=='probe'),
                 'seconds':summary['seconds']}
        individual[name]=stats
        # Pool the three planned measurement seeds, never sanitizer smoke probes.
        if re.fullmatch(r'n8_c(22|30)_s[012]_probes(?:_r[23])?', name):
            assert config['n']==8 and config['class'] in (22,30) and config['du']==2
            key=f"c{config['class']}_s{config['sym']}"
            pooled.setdefault(key,[]).extend(logs)
    results={}
    for key, logs in sorted(pooled.items()):
        values=[10**x for x in logs]
        mean=statistics.mean(values)
        speedname='n8_'+key+'_speed_pinned'
        if speedname not in controls:
            speedname='n8_'+key+'_speed'
        speed=controls[speedname]['nodes_per_second']
        hours=mean/speed/3600
        results[key]={'samples':len(logs),'median_log10_nodes':statistics.median(logs),
                      'mean_log10_nodes':statistics.mean(logs),'p05_log10_nodes':quantile(logs,.05),
                      'p95_log10_nodes':quantile(logs,.95),'mean_nodes':mean,'log10_mean_nodes':math.log10(mean),
                      'nodes_per_second':speed,'speed_log':speedname,
                      'core_hours':hours,'ideal_24_worker_days':hours/(24*24),
                      'two_week_24_worker_budget_ratio':hours/8064,
                      'relative_standard_error':statistics.stdev(values)/math.sqrt(len(values))/mean}
    calibration={}
    for name, values in individual.items():
        if not name.startswith('n6_'):continue
        exact=controls[name.replace('_probes','_exact')]
        assert exact['complete']
        calibration[name]={'true_nodes':exact['nodes'],'mean_estimate':values['mean_nodes'],
                           'estimate_over_truth':values['mean_nodes']/exact['nodes'],
                           'relative_standard_error':values['relative_standard_error']}
    output={'pooled':results,'calibration':calibration,'individual_probes':individual,'searches':controls,
            'interval_warning':'p05/p95 describe individual-probe log estimates, not a confidence interval for the tree total. Arithmetic mean of node estimates is the Knuth estimator. Rare deep paths can be missed.'}
    (LOG/'summary.json').write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps({'pooled':results,'calibration':calibration},indent=2))


if __name__=='__main__':
    main()
