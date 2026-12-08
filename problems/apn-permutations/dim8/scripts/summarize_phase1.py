#!/usr/bin/env python3
"""Audit raw probe files and consolidate the measured modes."""
import collections,gzip,hashlib,json,math,pathlib,random,statistics
HERE=pathlib.Path(__file__).resolve().parent;BASE=HERE.parent/'phase1'
MODES=[('numeric',''),('output_kernel','kernel'),('quotient_order','quotient'),('kernel_and_quotient','kernel_quotient')]
def main():
    reports={};sample_ids=None;total=0
    for mode,folder in MODES:
        out=BASE/folder
        summary=json.loads((out/'measurement_summary.json').read_text())
        manifest=json.loads((out/'measurement_manifest.json').read_text())
        ids=manifest['sample_ids']
        assert len(ids)==len(set(ids))==100
        assert ids==sorted(random.Random(manifest['seed']).sample(range(manifest['case_count']),100))
        if sample_ids is None:sample_ids=ids
        assert ids==sample_ids
        assert summary['case_count']==120125 and summary['probes_per_case']==20000
        means=[];depths=collections.Counter()
        for c in summary['cases']:
            values=[];case_depths=collections.Counter();config=None;end=None
            with gzip.open(out/f'probes_{c["case"]}.jsonl.gz','rt') as f:
                for line in f:
                    row=json.loads(line)
                    if row['type']=='config':config=row
                    elif row['type']=='probe':
                        values.append(10**row['log10_nodes']);case_depths[row['depth']]+=1
                    elif row['type']=='summary':end=row
                    else:raise AssertionError('Unexpected solution record; stop and verify it')
            assert len(values)==20000 and end['probes_completed']==20000
            assert config['preset_points']==32 and config['orbits']==112 and config['du']==2
            assert config['sym']==manifest['symmetry']
            assert bool(config['quotient_order'])==('quotient' in folder)
            fixed=config['fixed_values'];assert len(set(fixed))==32 and fixed[0]==0
            args=manifest['commands'][ids.index(c['case'])]
            assert fixed==list(map(int,args[args.index('--fixed-values')+1].split(',')))
            assert config['seed']==int(args[args.index('--seed')+1])
            assert all(config['A'][v]==v for v in fixed)
            pairs=collections.Counter((i^j,fixed[i]^fixed[j]) for i in range(32) for j in range(i))
            assert max(pairs.values())==1
            mean=math.fsum(values)/len(values)
            assert math.isclose(mean,c['mean_nodes'],rel_tol=1e-12)
            assert min(case_depths)==c['depth_min'] and max(case_depths)==c['depth_max']
            means.append(mean);depths.update(case_depths);total+=len(values)
        mean=math.fsum(means)/100
        speed=sum(b['nodes'] for b in summary['benchmarks'])/sum(b['seconds'] for b in summary['benchmarks'])
        hours=120125*mean/speed/3600
        assert math.isclose(hours,summary['projected_core_hours'],rel_tol=1e-12)
        assert math.isclose(mean,summary['mean_per_case_nodes'],rel_tol=1e-12)
        report={k:v for k,v in summary.items() if k!='cases'}
        report['largest_sample_case_fraction']=max(means)/sum(means)
        report['probe_depth_histogram']=dict(sorted(depths.items()))
        report['probe_elapsed_seconds_sum']=sum(c['summary']['seconds'] for c in summary['cases'])
        report['grouped_by_affine_class']={str(g):{'sampled_cases':len(cs),'mean_nodes':statistics.fmean(c['mean_nodes'] for c in cs)} for g in range(5) if (cs:=[c for c in summary['cases'] if c['g0']==g])}
        report['measurement_source_sha256']=manifest['source_sha256']
        reports[mode]=report
        print(mode,'raw probes audited:',len(means)*20000,'core-hours:',hours,flush=True)
    report={'total_probes_audited':total,'same_100_uniform_cases_in_every_mode':True,'case_count':120125,'modes':reports,'raw_probe_audit_passed':True}
    (BASE/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
