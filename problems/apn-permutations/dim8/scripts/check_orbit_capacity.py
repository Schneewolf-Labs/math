#!/usr/bin/env python3
"""Independent finite check of the DU<=4 non-vacuity discrepancy."""
import collections,json,pathlib
OUT=pathlib.Path(__file__).resolve().parent.parent/'phase1'
def A(x):
    y=x&3
    for i in (2,4,6):y|=((x>>i)&1)<<(i+1)|((x>>(i+1))&1)<<i
    return y
image=sorted({x^A(x) for x in range(256)})
fibers={a:[(x,A(x)) for x in range(256) if x<A(x) and x^A(x)==a] for a in image if a}
assert len(image)==8 and all(len(pairs)==16 for pairs in fibers.values())
for a,pairs in fibers.items():
    assert len({x for p in pairs for x in p})==32
    assert all(x^y==a for x,y in pairs)
result={'matrix_columns':[A(1<<j) for j in range(8)],'image_A_minus_I':image,'orbit_pairs_by_input_difference':fibers,'available_nonzero_output_differences':7,'unordered_pair_capacity_at_DU4':14,'required_pairs_per_difference':16,'DU_lower_bound_from_orbit_pairs':6,'argument':'For a commuting permutation G, the disjoint pair {x,Ax} has output difference G(x)+G(Ax)=(I+A)G(x), a nonzero element of Im(I+A). Sixteen such pairs with the same input difference share seven possible nonzero output differences. At DU<=4 each output difference permits at most two unordered pairs: capacity 14 < 16. This conflicts with the requested DU<=4 positive control, independently of presets.'}
(OUT/'du4_capacity_check.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='orbit_pairs_by_input_difference'},indent=2))
