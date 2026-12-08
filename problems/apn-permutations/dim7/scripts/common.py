"""Independent binary linear algebra and BBL companion convention."""
import collections
import pathlib
import sys

BASE = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE.parent / 'scripts'))
import apn_lib as lib

TARGETS = {'T1': (16, [3, 3, 33]), 'T2': (22, [3, 9, 9]), 'T3': (23, [7, 7, 9])}
CONTROLS = {4: ([191], [253]), 5: ([193], [253]),
            17: ([129], [11, 29]), 18: ([13, 23], [11, 29])}

def apply(cols, x):
    y = 0
    while x:
        b = x & -x
        y ^= cols[b.bit_length() - 1]
        x ^= b
    return y

def companion(blocks):
    cols = []
    offset = 0
    for p in blocks:
        d = p.bit_length() - 1
        cols.extend(((1 << (i+1)) if i+1 < d else p ^ (1 << d)) << offset for i in range(d))
        offset += d
    return [apply(cols, x) for x in range(1 << offset)]

def basis(vectors):
    piv = {}
    result = []
    for original in vectors:
        x = original
        while x:
            h = x.bit_length()-1
            if h in piv:
                x ^= piv[h]
            else:
                piv[h] = x
                result.append(original)
                break
    return result

def nullspace(images):
    piv, result = {}, []
    for i, image in enumerate(images):
        x, c = image, 1 << i
        while x:
            h = x.bit_length()-1
            if h in piv:
                x ^= piv[h][0]
                c ^= piv[h][1]
            else:
                piv[h] = (x, c)
                break
        if not x:
            result.append(c)
    return result

def cycles(A):
    result, seen = [], set()
    for x in range(len(A)):
        if x in seen:
            continue
        cycle, y = [], x
        while y not in seen:
            cycle.append(y)
            seen.add(y)
            y = A[y]
        result.append(cycle)
    return result

def packed_commutant(A, fix_zero=()):
    n = len(A).bit_length()-1
    def constraints(v):
        c = [(v >> (n*j)) & ((1 << n)-1) for j in range(n)]
        outputs = [apply(c, A[1 << j]) ^ A[c[j]] for j in range(n)]
        outputs += [apply(c, x) for x in fix_zero]
        return sum(x << (n*j) for j, x in enumerate(outputs))
    return nullspace([constraints(1 << i) for i in range(n*n)])

def capacity(A, B):
    """Count every unordered pair in one A orbit, by length and input XOR.

    Output pairs must lie in a B orbit of the SAME length. Unioning their
    differences gives a necessary capacity bound (no independence assumed).
    """
    ac, bc = cycles(A), cycles(B)
    available = collections.defaultdict(set)
    for orbit in bc:
        for i, x in enumerate(orbit):
            for y in orbit[i+1:]:
                available[len(orbit)].add(x ^ y)
    pairs = collections.defaultdict(list)
    for orbit in ac:
        for i, x in enumerate(orbit):
            for y in orbit[i+1:]:
                pairs[x ^ y].append((x, y, len(orbit)))
    rows = []
    lower = 2
    for a in range(1, len(A)):
        ps = pairs[a]
        outputs = set().union(*(available[length] for _, _, length in ps)) if ps else set()
        bound = 2*((len(ps)+len(outputs)-1)//len(outputs)) if outputs else (0 if not ps else len(A)+2)
        lower = max(lower, bound)
        rows.append({'a': a, 'pairs': ps, 'available_differences': sorted(outputs),
                     'required_pairs': len(ps), 'available': len(outputs), 'du_lower_bound': bound})
    return {'du_lower_bound': lower, 'rows': rows}

def verify(table, A, B, bound):
    assert lib.is_perm(table)
    du = lib.differential_uniformity(table)
    assert du <= bound
    assert all(table[A[x]] == B[table[x]] for x in range(len(A)))
    return {'permutation': True, 'DU': du, 'FA_equals_BF': True}
