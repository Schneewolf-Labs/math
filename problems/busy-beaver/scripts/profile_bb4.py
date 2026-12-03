#!/usr/bin/env python3
"""Profile legacy generated BB4 data elaboration and N certificate checks.

Run this script under setsid nohup; scratch files are outside the source tree.
The data-only case omits proofs and their dependent payloads, adding no axioms.
A legacy Part file can be regenerated using the generator at d67aa44.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
from build_lean import run_with_rss_guard


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--jobs', type=int, choices=range(1, 5), default=3)
    parser.add_argument('--counts', type=int, nargs='+', default=[1, 16, 64, 256])
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    out = args.output.resolve()
    source = args.source.read_text()
    head = source[:source.index('noncomputable def c0M')]
    namespace = re.search(r'^namespace (\S+)', head, re.M)[1]
    end = '\nend ' + namespace + '\n'
    certs = re.split(r'(?=^noncomputable def c\d+M :)',
                     source[:source.index('noncomputable def db')], flags=re.M)[1:]
    decls = re.split(r'(?=^(?:noncomputable def|theorem) )', source, flags=re.M)[1:]
    data = [d for d in decls if d.startswith('noncomputable def ')
            and not re.match(r'noncomputable def (?:c\d+|db) :', d)]
    cases = {'data': head + ''.join(data) + end,
             'allcert': head + ''.join(certs) + end}
    cases.update({f'check{n}': head + ''.join(certs[:n]) + end for n in args.counts})
    for name, text in cases.items():
        (out / (name + '.lean')).write_text(text)
    (out / 'source.json').write_text(json.dumps(dict(source=str(args.source.resolve()),
        sha256=hashlib.sha256(source.encode()).hexdigest(), certificates=len(certs)), indent=2))
    os.chdir(ROOT)
    os.environ['PATH'] = str(Path.home() / '.elan/bin') + os.pathsep + os.environ['PATH']

    def run(name):
        tick = time.monotonic()
        with (out / (name + '.log')).open('w') as log:
            proc = run_with_rss_guard(['/usr/bin/time', '-v', '-o', str(out / (name + '.time')),
                'lake', 'env', 'lean', '-j1', '-s65536', str(out / (name + '.lean'))], log, 3100*1024)
        timing = (out / (name + '.time')).read_text()
        rss = re.search(r'Maximum resident set size \(kbytes\): (\d+)', timing)
        row = dict(name=name, rc=proc.returncode, rss_kib=int(rss[1]),
                   wall_s=round(time.monotonic()-tick, 2))
        print(json.dumps(row), flush=True)
        return row

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(run, cases))
    (out / 'results.json').write_text(json.dumps(results, indent=2) + '\n')


if __name__ == '__main__':
    main()
