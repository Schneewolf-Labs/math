#!/usr/bin/env python3
"""Independent DDT and exact-affine coverage cross-checks."""
import hashlib,itertools,json,pathlib,random,subprocess,sys
HERE=pathlib.Path(__file__).resolve().parent
OUT=HERE.parent/'phase1'
sys.path.insert(0,str(HERE.parent.parent/'scripts'))
import apn_lib as lib
BIN=sys.argv[1]
def equiv(a,b):
    n=(len(a)-1).bit_length()
    return subprocess.check_output([BIN,str(n),'equiv',','.join(map(str,a)),','.join(map(str,b))],text=True).strip()=='true'
def apn(f):
    return len(set(f))==len(f) and lib.differential_uniformity(f)==2
r3=[0,1,2,4,3,6,7,5]
count=0
# Brute force all permutations on 3 bits with zero fixed. Output translations
# cover the remaining seven choices of F(0); no APN code from C is shared.
for p in itertools.permutations(range(1,8)):
    f=[0,*p]
    if apn(f):
        assert equiv(r3,f)
        count+=1
assert count==1344
report={'n3_zero_fixed_APN_permutations':count,'n3_all_APN_permutations':8*count}
controls=[]
for n,expected in ((3,1),(4,0)):
    rows=[json.loads(s) for s in subprocess.check_output([BIN,str(n),'30'],text=True,timeout=60).splitlines()]
    assert rows[-1]['complete'] and rows[-1]['representatives']==expected
    controls.append(rows[-1])
report['normalized_enumeration_controls']=controls
result=json.loads((OUT/'apn5_representatives.json').read_text())
assert result['complete'], 'Cannot certify an incomplete classification'
reps=result['representatives']
for f in reps:assert apn(f) and equiv(f,f)
for a,b in itertools.combinations(reps,2):assert not equiv(a,b)
powers=[]
for d in range(1,31):
    f=[lib.gf_pow(x,d,5,0x25) for x in range(32)]
    if apn(f):
        matches=[i for i,r in enumerate(reps) if equiv(r,f)]
        assert len(matches)==1,(d,matches)
        powers.append({'exponent':d,'class':matches[0]})
# Random affine changes, including translations on both sides, must match.
rng=random.Random(305)
def matrix():
    span=[0];cols=[]
    for _ in range(5):
        v=rng.choice([v for v in range(32) if v not in span]);cols.append(v)
        span += [v^x for x in span]
    return span
for r in reps:
    for _ in range(3):
        a,b=matrix(),matrix();c,d=rng.randrange(32),rng.randrange(32)
        f=[a[r[b[x]^d]]^c for x in range(32)]
        assert equiv(r,f)
report.update({'complete':True,'class_count':len(reps),'all_representatives_independent_DDT':True,'pairwise_exact_inequivalence':True,'power_field_polynomial':'0x25','APN_powers':powers,'random_affine_checks':3*len(reps),'source_sha256':hashlib.sha256((HERE/'apn5_classify.c').read_bytes()).hexdigest(),'local_literature':'bbl2020.txt cites Brinkmann–Leander [9] for n<=5 classification, but gives no five-bit affine class count; its CCZ-to-monomial statement does not give an affine class count.'})
(OUT/'classification_verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
