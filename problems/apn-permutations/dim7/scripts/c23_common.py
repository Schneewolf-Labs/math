"""Independent GF(4) checks and shared class-23 experiment provenance."""
import hashlib
import json
import pathlib
import subprocess
from common import BASE, apply, basis, companion, verify

OUT = BASE / 'results/c23'
SOURCE = BASE.parent / 'dim8/scripts/apn8_search.c'
A = companion([7, 7, 9])
BB = [1, 2, 4, 8, 48, 96, 112]
SIGMA = {apply(BB, x): apply([1, 3, 4, 12, 48, 80, 112], x) for x in range(128)}
PROJ = [x ^ A[x] ^ A[A[x]] for x in range(128)]
W = [x for x in range(128) if not PROJ[x]]
ARGS = ['--n','7','--class','23','--a-blocks','7,7,9','--sym','3',
        '--fixed-values','0,112','--span-order','--grouped-order']


def digest(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def save(path, data):
    path = pathlib.Path(path)
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(data, indent=2) + '\n')
    tmp.replace(path)


def provenance(binary):
    return {'source_sha256': digest(SOURCE), 'binary_sha256': digest(binary)}


def run(binary, name, args, timeout=120):
    cmd = [binary, *map(str, args)]
    result = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, check=True)
    (OUT / (name + '.jsonl')).write_text(result.stdout)
    rows = [json.loads(s) for s in result.stdout.splitlines()]
    return rows, {'name': name, 'command': cmd, 'summary': rows[-1]}


def normalize(values):
    """Greedy submodule isomorphism using dictionaries, independent of C."""
    mapping = {0: 0}
    result = []
    for value in values:
        t = PROJ[value]
        w = value ^ t
        if w not in mapping:
            image = min(t ^ z for z in W if z not in mapping.values()) ^ t
            old = list(mapping.items())
            for u, v in ((w,image),(A[w],A[image]),(w^A[w],image^A[image])):
                for a, b in old:
                    mapping[a ^ u] = b ^ v
        result.append(t ^ mapping[w])
    return result


def plane_transforms():
    for p in W[1:]:
        if p != min(p,A[p],A[A[p]]):
            continue
        for q in W[1:]:
            if q in (p,A[p],A[A[p]]):
                continue
            plane = {a ^ b for a in (0,p,A[p],p^A[p]) for b in (0,q,A[q],q^A[q])}
            r = next(x for x in W if x not in plane)
            for semi in (False,True):
                power = lambda x: A[A[x]] if semi else A[x]
                cols = [p,power(p),q,power(q),r,power(r),112]
                mapping = {apply(BB,x):apply(cols,x) for x in range(128)}
                yield mapping, semi


def normalize_witness(table, reps):
    order = [0,112] + reps + [x for x in range(128) if x not in [0,112,*reps]]
    best = None
    for mapping, semi in plane_transforms():
        values = [table[mapping[x]] for x in order]
        if semi:
            values = [SIGMA[x] for x in values]
        values = normalize(values)
        if best is None or values < best:
            best = values
    return [best[order.index(x)] for x in range(128)]
