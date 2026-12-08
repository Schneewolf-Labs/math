#!/usr/bin/env python3
"""Exact restriction-image certificates and independent orbit-pair counts."""
import itertools
import json
import math
from common import *

def analyze(name, cls, blocks):
    A = companion(blocks)
    fixed = [x for x in range(128) if A[x] == x]
    fb = basis(fixed)
    k = len(fb)
    # Odd-order averaging projection: P=sum A^i, with ker P=Im(I+A).
    order = math.lcm(*(len(o) for o in cycles(A)))
    P = []
    for x in range(128):
        y, z = x, 0
        for _ in range(order):
            z ^= y
            y = A[y]
        P.append(z)
    assert order % 2 and all(P[P[x]] == P[x] and A[P[x]] == P[x] for x in range(128))
    coords = {apply(fb, x): x for x in range(1 << k)}
    lifts = []
    for cols in itertools.product(range(1, 1 << k), repeat=k):
        if len(basis(cols)) != k:
            continue
        lift = [x ^ P[x] ^ apply(fb, apply(cols, coords[P[x]])) for x in range(128)]
        assert sorted(lift) == list(range(128))
        assert all(lift[A[x]] == A[lift[x]] for x in range(128))
        assert all(lift[apply(fb, x)] == apply(fb, apply(cols, x)) for x in range(1 << k))
        lifts.append([lift[1 << j] for j in range(7)])
    expected = math.prod((1 << k)-(1 << j) for j in range(k))
    assert len(lifts) == expected
    g0 = [0, 1, 2, 4, 3, 6, 7, 5] if k == 3 else [0, 1]
    preset = [apply(fb, g0[coords[x]]) for x in fixed]
    assert lib.differential_uniformity(g0) == 2
    cap = capacity(A, A)
    hist = collections.Counter((r['required_pairs'], r['available'], r['du_lower_bound']) for r in cap['rows'])
    return {'target': name, 'class': cls, 'table1': '?', 'blocks': blocks, 'A': A,
            'order': order, 'fixed': fixed, 'fixed_basis': fb, 'fixed_values': preset,
            'projection': P, 'commutant_dimension': len(packed_commutant(A)),
            'restriction_kernel_algebra_basis': packed_commutant(A, fb),
            'restriction_image_size': len(lifts), 'GL_fixed_size': expected,
            'restriction_lift_columns': lifts, 'extendable': True, 'cases': 1,
            'baudrin_fixed_sum': 2*k, 'baudrin_limit': 8,
            'capacity_histogram': [{'required': p, 'available': q, 'bound': d, 'differences': count} for (p,q,d),count in sorted(hist.items())],
            'capacity': cap}

def main():
    result = {name: analyze(name, cls, blocks) for name, (cls, blocks) in TARGETS.items()}
    # All n=7 Table-1 yes rows; and the unique n=6 yes row.
    yes = {1: ([129], [129]), 4: ([191], [253]), 5: ([193], [253]),
           7: ([229], [253]), 8: ([239], [253]), 9: ([241], [253]), 10: ([247], [253])}
    checks = []
    for cls, (a,b) in yes.items():
        cap = capacity(companion(a), companion(b))
        assert cap['du_lower_bound'] == 2
        checks.append({'n': 7, 'class': cls, 'table1': 'yes', 'bound': 2})
    assert capacity(companion([127]), companion([127]))['du_lower_bound'] == 2
    checks.append({'n': 6, 'class': 5, 'table1': 'yes', 'bound': 2})
    (BASE/'results/reductions.json').write_text(json.dumps({'targets': result, 'table1_yes_crosschecks': checks}, indent=2)+'\n')
    for name, r in result.items():
        print(name, {k:r[k] for k in ('class','order','fixed_basis','fixed_values','commutant_dimension','restriction_image_size','capacity_histogram')})

if __name__ == '__main__': main()
