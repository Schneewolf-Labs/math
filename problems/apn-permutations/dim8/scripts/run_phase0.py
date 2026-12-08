#!/usr/bin/env python3
"""Reproducible bounded phase-zero batch. Launch detached; at most 8 workers.

Build first: cc -D_DEFAULT_SOURCE -O3 -std=gnu11 -Wall -Wextra -Werror
  apn8_search.c -lm -o /tmp/apn8_search
"""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
LOG = HERE.parent / 'logs'
sys.path.insert(0, str(HERE.parent.parent / 'scripts'))
import apn_lib as lib


def du4_hint():
    """Conjugate x^-4 over GF(256) into BBL's two degree-four blocks."""
    mul = lambda a, b: lib.gf_mul(a, b, 8)
    power = lambda a, k: lib.gf_pow(a, k, 8)
    z = next(x for x in range(2, 256) if power(x, 5) == 1)
    basis = [power(z, j) for j in range(4)]
    lin = lambda bs, x: __import__('functools').reduce(int.__xor__, (b for j, b in enumerate(bs) if x >> j & 1), 0)
    subfield = {lin(basis, x) for x in range(16)}
    w = next(x for x in range(1, 256) if x not in subfield)
    basis += [mul(w, power(z, j)) for j in range(4)]
    M = [lin(basis, x) for x in range(256)]
    inverse = {v: x for x, v in enumerate(M)}
    F = [inverse[power(M[x], 251)] for x in range(256)]
    assert lib.is_perm(F) and lib.differential_uniformity(F) == 4
    return {'zeta': z, 'basis': basis, 'table': F, 'DU': 4}


def main():
    binary = Path(sys.argv[1] if len(sys.argv) > 1 else '/tmp/apn8_search').resolve()
    hint = du4_hint()
    (LOG / 'du4_constructed_hint.json').write_text(json.dumps(hint, indent=2) + '\n')
    jobs = []
    def add(name, n, cls, sym, *args):
        jobs.append((name, [str(binary), '--n', str(n), '--class', str(cls), '--sym', str(sym), *map(str, args)]))
    for cls in (1, 2, 3):
        for sym in (0, 1, 2):
            add(f'n6_c{cls}_s{sym}_exact', 6, cls, sym, '--all', '--max-seconds', 60)
            add(f'n6_c{cls}_s{sym}_probes', 6, cls, sym, '--probes', 20000, '--seed', 100+cls, '--max-seconds', 60)
    add('n6_c5_positive', 6, 5, 2, '--max-seconds', 60)
    add('n6_c5_s2_exact', 6, 5, 2, '--all', '--max-seconds', 90)
    add('n6_c5_s2_probes', 6, 5, 2, '--probes', 20000, '--seed', 105, '--max-seconds', 90)
    add('n8_c22_du4_hint_search', 8, 22, 2, '--du', 4, '--hint', ','.join(map(str, hint['table'])), '--max-seconds', 60)
    add('n8_c4_s2_exact', 8, 4, 2, '--a-blocks', '0x175', '--b-blocks', '0x1fd', '--all', '--max-seconds', 60)
    # Six independent single-thread probe jobs, plus two bounded DFS jobs.
    for cls in (22, 30):
        for sym in (0, 1, 2):
            add(f'n8_c{cls}_s{sym}_probes', 8, cls, sym, '--probes', 30000, '--seed', 800+cls, '--max-seconds', 600)
    add('n8_c2_s2_exact', 8, 2, 2, '--all', '--max-seconds', 900)
    add('n8_c22_random', 8, 22, 2, '--random', '--seed', 20261208, '--max-seconds', 600)
    for cls in (22, 30):
        for sym in (0, 1, 2):
            add(f'n8_c{cls}_s{sym}_speed', 8, cls, sym, '--max-nodes', 2000000, '--max-seconds', 45)
    extra = '--extra' in sys.argv
    if extra:
        jobs.clear()
        for cls in (22, 30):
            for sym in (0, 1, 2):
                for replicate in (2, 3):
                    add(f'n8_c{cls}_s{sym}_probes_r{replicate}', 8, cls, sym,
                        '--probes', 30000, '--seed', 10000*replicate+cls, '--max-seconds', 110)
        for sym in (0, 1):
            add(f'n6_c5_s{sym}_exact', 6, 5, sym, '--all', '--max-seconds', 110)
            add(f'n6_c5_s{sym}_probes', 6, 5, sym, '--probes', 30000, '--seed', 105, '--max-seconds', 110)
        add('n8_c2_s2_probes', 8, 2, 2, '--probes', 30000, '--seed', 802, '--max-seconds', 110)
    manifest = {'started_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
                'platform': platform.platform(), 'logical_cpus': os.cpu_count(), 'workers': 8,
                'source_sha256': hashlib.sha256((HERE / 'apn8_search.c').read_bytes()).hexdigest(),
                'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
                'jobs': [{'name': name, 'argv': cmd} for name, cmd in jobs]}
    suffix = '_extra' if extra else ''
    (LOG / f'manifest{suffix}.json').write_text(json.dumps(manifest, indent=2) + '\n')
    def run(job):
        name, cmd = job
        t = time.monotonic()
        with (LOG / (name + '.jsonl')).open('w') as out, (LOG / (name + '.stderr')).open('w') as err:
            p = subprocess.run(cmd, stdout=out, stderr=err, timeout=1180)
        result = {'job': name, 'returncode': p.returncode, 'wall_seconds': time.monotonic()-t}
        print(json.dumps(result), flush=True)
        return result
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        results = list(pool.map(run, jobs))
    (LOG / f'batch_results{suffix}.json').write_text(json.dumps(results, indent=2) + '\n')
    if any(r['returncode'] for r in results):
        raise SystemExit('one or more jobs failed')


if __name__ == '__main__':
    main()
