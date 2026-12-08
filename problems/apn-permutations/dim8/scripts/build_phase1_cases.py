#!/usr/bin/env python3
"""Exact 155-by-155 parabolic coset construction. No case deduplication."""
import gzip,itertools,json,pathlib
HERE=pathlib.Path(__file__).resolve().parent
OUT=HERE.parent/'phase1'
def table(cols):
    out=[0]
    for c in cols:out += [x^c for x in out]
    return out
def inverse(t):
    r=[0]*len(t)
    for x,y in enumerate(t):r[y]=x
    return r
def subspaces():
    found={}
    for b in itertools.combinations(range(1,32),3):
        s=table(b)
        if len(set(s))==8:found.setdefault(tuple(sorted(s)),b)
    return sorted(found.items())
def embed(x):return (x&3)|((12 if x&4 else 0))|((48 if x&8 else 0))|((192 if x&16 else 0))
def main():
    data=json.loads((OUT/'apn5_representatives.json').read_text())
    verification=json.loads((OUT/'classification_verification.json').read_text())
    assert data['complete'] and verification['complete']
    left=[];spaces=[]
    for space,basis in subspaces():
        span=list(space);complement=[]
        for _ in range(2):
            c=next(x for x in range(1,32) if x not in span)
            complement.append(c);span += [x^c for x in span]
        m=table(complement+list(basis));assert len(set(m))==32
        left.append(m);spaces.append(space)
    right=list(map(inverse,left));W=list(range(0,32,4))
    assert len(left)==155
    assert len({tuple(sorted(m[x] for x in W)) for m in left})==155
    assert len({tuple(sorted(inverse(m)[x] for x in W)) for m in right})==155
    (OUT/'cosets.json').write_text(json.dumps({'W':W,'left_rP':left,'right_Pr':right,'spaces':spaces},separators=(',',':'))+'\n')
    count=0
    with gzip.open(OUT/'cases.jsonl.gz','wt') as f:
        for g0,g in enumerate(data['representatives']):
            for i,r1 in enumerate(right):
                for j,r2 in enumerate(left):
                    values=[embed(r1[g[r2[x]]]) for x in range(32)]
                    row={'id':count,'g0':g0,'r1':i,'r2':j,'fixed_values':values}
                    f.write(json.dumps(row,separators=(',',':'))+'\n');count+=1
    summary={'complete_classification':True,'classes':len(data['representatives']),'right_cosets':155,'left_cosets':155,'cases':count,'deduplicated':False,'fixed_points':[embed(x) for x in range(32)]}
    (OUT/'cases_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))
if __name__=='__main__':main()
