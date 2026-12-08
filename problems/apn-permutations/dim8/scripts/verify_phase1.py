#!/usr/bin/env python3
"""Independent preset checks and full-DFS/preset subtree comparisons."""
import collections,gzip,itertools,json,pathlib,random,subprocess,sys
from build_phase1_cases import embed
HERE=pathlib.Path(__file__).resolve().parent;OUT=HERE.parent/'phase1'
sys.path.insert(0,str(HERE.parent.parent/'scripts'))
import apn_lib as lib
BIN=sys.argv[1]
def run(args):
    p=subprocess.run([BIN,*map(str,args)],capture_output=True,text=True,timeout=60,check=True)
    return [json.loads(s) for s in p.stdout.splitlines()]
def swap(x,n):
    offset=n-6;y=x&((1<<offset)-1)
    for i in range(offset,n,2):y|=((x>>i)&1)<<(i+1)|((x>>(i+1))&1)<<i
    return y
def children(F,x,A,du=2):
    pairs=collections.Counter((a^b,F[a]^F[b]) for a,b in itertools.combinations(F,2))
    used=set(F.values());result=[]
    for y in range(len(A)):
        if y in used or A[y]==y:continue
        added=collections.Counter()
        for u,v in ((x,y),(A[x],A[y])):
            for a,b in F.items():added[u^a,v^b]+=1
        added[x^A[x],y^A[y]]+=1
        if all(pairs[k]+v<=du//2 for k,v in added.items()):result.append(y)
    return result
def main():
    report={'preset_subtrees':[],'quotient_root_checks':[],'invalid_presets':[]}
    r3=[0,1,2,4,3,6,7,5]
    args=['--n',3,'--a-blocks','3,3,3','--sym',0,'--all','--fixed-values',','.join(map(str,r3))]
    rows=run(args);assert rows[-1]['complete'] and rows[-1]['solutions']==1 and rows[-1]['nodes']==1
    assert rows[1]['table']==r3
    report['fully_preset_positive_control']=rows[-1]
    invalids=[r3[:-1],[0]*8,list(range(8)),[0,1,2,4,3,6,7,8]]
    for fixed in invalids:
        p=subprocess.run([BIN,*map(str,args[:-2]),'--fixed-values',','.join(map(str,fixed))],capture_output=True,text=True)
        assert p.returncode==2
        report['invalid_presets'].append(p.stderr.strip())
    p=subprocess.run([BIN,'--n','3','--a-blocks','3,3,3','--du','4','--fixed-values','0,1,2,3,4,6,7,5'],capture_output=True,text=True)
    assert p.returncode==2
    report['non_APN_preset_rejected_even_with_relaxed_full_bound']=True
    wanted={0,24100,43245,48077}
    cases=[]
    with gzip.open(OUT/'cases.jsonl.gz','rt') as f:
        for line in f:
            r=json.loads(line)
            if r['id'] in wanted:cases.append(r)
    A=[swap(x,8) for x in range(256)]
    domain=[x for x in range(1,256) if x<A[x]]
    rng=random.Random(304)
    for case in cases:
        values=case['fixed_values'];F=dict(zip(map(embed,range(32)),values))
        assert len(set(values))==32 and all(A[y]==y for y in values)
        assert max(collections.Counter((a^b,F[a]^F[b]) for a,b in itertools.combinations(F,2)).values())==1
        common=['--n',8,'--class',30,'--sym',0,'--quotient-order','--all','--max-nodes',10000]
        qa=run(common+['--fixed-values',','.join(map(str,values))])
        qb=run(common+['--prefix',','.join(map(str,values[1:]))])
        assert qa[0]['representatives']==sorted(domain,key=lambda x:(x^A[x],x))
        for key in ('nodes','attempts','solutions','complete'):assert qa[-1][key]==qb[-1][key]
        assert qa[-1]['max_depth']+31==qb[-1]['max_depth']
        report['quotient_root_checks'].append({'case':case['id'],'nodes':qa[-1]['nodes'],'complete':qa[-1]['complete'],'depth':qa[-1]['max_depth']})
        prefix=[]
        for x in domain:
            choices=children(F,x,A)
            if not choices:break
            y=rng.choice(choices);prefix.append(y);F[x]=y;F[A[x]]=A[y]
        # Probe a root, a shallow partial subtree, and near a terminal branch.
        for pfx in ([],prefix[:2],prefix[:-1]):
            common=['--n',8,'--class',30,'--sym',0,'--all','--max-nodes',10000]
            fixedtext=','.join(map(str,values))
            preset=run(common+['--fixed-values',fixedtext]+(['--prefix',','.join(map(str,pfx))] if pfx else []))
            direct=run(common+['--prefix',','.join(map(str,values[1:]+pfx))])
            a,b=preset[-1],direct[-1]
            for key in ('nodes','attempts','solutions','complete'):assert a[key]==b[key],(case['id'],key,a,b)
            assert a['max_depth']+31==b['max_depth']
            assert [r for r in preset if r['type']=='solution']==[r for r in direct if r['type']=='solution']
            report['preset_subtrees'].append({'case':case['id'],'prefix':pfx,'nodes':a['nodes'],'solutions':a['solutions'],'complete':a['complete'],'direct_depth':b['max_depth'],'preset_depth':a['max_depth']})
        # Same Knuth tree and RNG sequence, with exactly the fixed-depth offset.
        common=['--n',8,'--class',30,'--sym',0,'--probes',100,'--seed',998]
        a=run(common+['--fixed-values',fixedtext])
        b=run(common+['--prefix',','.join(map(str,values[1:]))])
        pa=[r for r in a if r['type']=='probe'];pb=[r for r in b if r['type']=='probe']
        assert len(pa)==len(pb)==100
        assert all(x['log10_nodes']==y['log10_nodes'] and x['depth']+31==y['depth'] for x,y in zip(pa,pb))
    report['knuth_replay_cases']=len(cases)
    for n,cls,expected in ((6,14,512),(8,30,32768)):
        config=run(['--n',n,'--class',cls,'--sym',3,'--info'])[0]
        assert config['group_size']==expected
    report['kernel_orders']={'n6':512,'n8':32768}
    control=['--n',6,'--class',14,'--quotient-order','--fixed-values','0,3,12,48,15,60,63,51','--all']
    direct=run(control+['--sym',0]);reduced=run(control+['--sym',3])
    A=direct[0]['A'];domain=direct[0]['representatives']
    initial=dict(zip([x for x in range(64) if A[x]==x],direct[0]['fixed_values']))
    ref_nodes=0
    def reference(F,d):
        nonlocal ref_nodes
        ref_nodes+=1
        assert d<len(domain), 'unexpected six-bit APN solution'
        x=domain[d];used=set(F.values())
        for y in range(1,64):
            if y in used or A[y]==y:continue
            new={**F,x:y,A[x]:A[y]}
            pairs=collections.Counter((a^b,new[a]^new[b]) for a,b in itertools.combinations(new,2))
            if max(pairs.values())==1:reference(new,d+1)
    reference(initial,0)
    assert direct[-1]['complete'] and reduced[-1]['complete']
    assert direct[-1]['solutions']==reduced[-1]['solutions']==0
    assert direct[-1]['nodes']==ref_nodes==3481 and reduced[-1]['nodes']==58
    report['n6_class14']={'cases':1,'complete':True,'solutions':0,'reference_nodes':ref_nodes,'kernel_nodes':58}
    certificate=OUT/'du6_verified.json'
    if certificate.exists():
        cert=json.loads(certificate.read_text());f=cert['table']
        assert lib.is_perm(f) and lib.differential_uniformity(f)==6
        A=[swap(x,8) for x in range(256)]
        assert all(f[A[x]]==A[f[x]] for x in range(256))
        rows=run(['--n',8,'--class',30,'--sym',3,'--du',6,'--fixed-values',','.join(map(str,cert['fixed_values'])),'--hint',','.join(map(str,f))])
        found=[r['table'] for r in rows if r['type']=='solution']
        assert len(found)==1 and lib.is_perm(found[0]) and lib.differential_uniformity(found[0])==6
        assert all(found[0][A[x]]==A[found[0][x]] for x in range(256))
        assert rows[-1]['max_depth']==112 and rows[-1]['nodes']==113
        report['DU6_full_depth_replay']={'nodes':113,'depth':112,'DU':6,'permutation':True,'commutes':True}

    (OUT/'preset_verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
