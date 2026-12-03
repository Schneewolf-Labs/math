#!/usr/bin/env python3
"""Detached cold BB4 build, guarded below 3.3 decimal GB per compiler.

The generator partitions certificate work, tree reductions, and assembly into
separate modules. Resource failures reduce the relevant cost budget, not merely
the depth of declarations inside an already oversized file. Other failures stop.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
DEFS_SHA256 = '092da37fa180d60e30369d2e92c083e8915ff4f4070b6615f63e425eff993627'
DEFAULTS = {'certificate-work': 60000, 'check-work': 40000, 'tree-nodes': 32,
            'module-nodes': 256, 'join-nodes': 24}


def verify_defs():
    actual = hashlib.sha256((ROOT/'SchneewolfMath/BusyBeaver/Defs.lean').read_bytes()).hexdigest()
    if actual != DEFS_SHA256:
        raise SystemExit('TRUSTED Defs.lean changed: ' + actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--profile', type=Path, required=True)
    parser.add_argument('--certificates', type=Path, required=True)
    parser.add_argument('--cold', action='store_true')
    parser.add_argument('--preflight-target', action='append', default=[])
    args = parser.parse_args()
    args.profile.mkdir(parents=True, exist_ok=False)
    os.chdir(ROOT)
    os.environ['PATH'] = str(Path.home()/'.elan/bin') + os.pathsep + os.environ['PATH']
    os.environ['LEAN_NUM_THREADS'] = '1'
    verify_defs()
    start = time.monotonic()
    if args.cold:
        subprocess.run(['lake', 'clean'], check=True)
    budgets = {}
    attempt = 0
    targets = args.preflight_target or ['SchneewolfMath.BusyBeaver.BB4']
    preflight = bool(args.preflight_target)
    while True:
        directory = args.profile/f'attempt-{attempt:03d}'
        command = [sys.executable, 'scripts/build_lean.py', '--jobs', '4', '--profile', str(directory),
                   '--max-rss-mib', '3100', '--enforce-rss']
        for target in targets:
            command += ['--target', target]
        print('BUILD', attempt, targets, flush=True)
        proc = subprocess.run(command)
        result = json.loads((directory/'results.json').read_text())
        if proc.returncode == 0:
            if preflight:
                preflight = False
                targets = ['SchneewolfMath.BusyBeaver.BB4']
                attempt += 1
                continue
            break
        failed = [r for r in result['results'] if r['rc']]
        if not failed:
            raise SystemExit(proc.returncode)
        changes = {}
        for row in failed:
            module = row['module']
            match = re.fullmatch(r'SchneewolfMath.BusyBeaver.BB4.Part(\d{3})(.*)', module)
            log = (directory/(module+'.log')).read_text()
            if match is None or not any(m in log for m in ('RSS guard:', 'Stack overflow detected')):
                raise SystemExit('UNRESOLVED BUILD ERROR: '+module)
            index, suffix = int(match[1]), match[2]
            if suffix.startswith('Cert'):
                knobs = ['certificate-work']
            elif 'Check' in suffix:
                knobs = ['check-work']
            elif suffix.startswith('Tree'):
                knobs = ['tree-nodes', 'module-nodes']
            elif suffix.startswith('Join'):
                knobs = ['join-nodes']
            else:
                raise SystemExit('RESOURCE FAILURE REQUIRES DATA/IMPORT REVIEW: '+module)
            changes.setdefault(index, set()).update(knobs)
        for index, knobs in sorted(changes.items()):
            limits = budgets.setdefault(index, DEFAULTS.copy())
            for knob in knobs:
                old = limits[knob]
                limits[knob] = max(1, old//2)
                if limits[knob] == old:
                    raise SystemExit(f'RESOURCE FAILURE AT MINIMUM BUDGET: Part{index:03d} {knob}')
            print('REPARTITION', index, limits, flush=True)
            command = [sys.executable, 'problems/busy-beaver/scripts/generate_bb4_checks.py',
                       '--certificates', str(args.certificates), '--only', str(index)]
            for key, value in limits.items():
                command += ['--'+key, str(value)]
            subprocess.run(command, check=True)
        (args.profile/'budgets.json').write_text(json.dumps(budgets, indent=2)+'\n')
        attempt += 1
    print('BB4 MODULES PASSED; BUILD REMAINING LIBRARY', flush=True)
    subprocess.run([sys.executable, 'scripts/build_lean.py', '--jobs', '4', '--profile',
        str(args.profile/'remaining'), '--max-rss-mib', '3100', '--enforce-rss'], check=True)
    verify_defs()
    subprocess.run(['./scripts/verify_lean.sh'], check=True)
    with (args.profile/'bb4-axioms.txt').open('w') as out:
        subprocess.run(['lake', 'env', 'lean', 'problems/busy-beaver/scripts/inspect_bb4_final.lean'],
                       stdout=out, check=True)
    verify_defs()
    print((args.profile/'bb4-axioms.txt').read_text(), flush=True)
    print('COMPLETE elapsed_seconds='+str(round(time.monotonic()-start, 2)), flush=True)


if __name__ == '__main__':
    main()
