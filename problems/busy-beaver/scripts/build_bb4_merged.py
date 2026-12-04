#!/usr/bin/env python3
"""Profile merged BB4 modules, split resource failures, then run the full gate.

Launch detached; at most four Lean compilers run. --cold removes Lake artifacts,
not source. The original split sources must be kept outside the output directory.
Only RSS/stack failures trigger repartition; every other failure stops the run.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
DEFS_HASH = '092da37fa180d60e30369d2e92c083e8915ff4f4070b6615f63e425eff993627'
PREFIX = 'SchneewolfMath.BusyBeaver.BB4.'


def verify_defs():
    path = ROOT / 'SchneewolfMath/BusyBeaver/Defs.lean'
    if hashlib.sha256(path.read_bytes()).hexdigest() != DEFS_HASH:
        raise RuntimeError('TRUSTED Defs.lean changed')


def summarize(directory, elapsed, complete=False):
    """Keep a source-hashed cold measurement table, never count cached successes."""
    rows = {}
    for report in sorted(directory.glob('*/results.json')):
        for row in json.loads(report.read_text())['results']:
            path = ROOT / (row['module'].replace('.', '/') + '.lean')
            if row['rc'] == 0 and row['compiled'] and path.exists():
                if hashlib.sha256(path.read_bytes()).hexdigest() == row['source_sha256']:
                    rows[row['module']] = row
    names = ['SchneewolfMath.BusyBeaver.BB4'] + [PREFIX+p.stem for p in
             sorted((ROOT/'SchneewolfMath/BusyBeaver/BB4').glob('*.lean'))]
    missing = sorted(set(names) - rows.keys())
    if complete and missing:
        raise RuntimeError('No cold measurement for: ' + ', '.join(missing))
    table = sorted(rows.values(), key=lambda r: r['module'])
    with (directory/'modules.csv').open('w') as out:
        writer = csv.DictWriter(out, fieldnames=['module', 'rss_kib', 'wall_s', 'source_sha256'])
        writer.writeheader()
        writer.writerows({key: row[key] for key in writer.fieldnames} for row in table)
    bb4 = [rows[n] for n in names if n in rows]
    result = dict(bb4_modules=len(names), verified_cold_bb4_modules=len(bb4),
                  missing_cold_modules=missing, cold_wall_s=round(elapsed, 2),
                  max_bb4_rss_kib=max((r['rss_kib'] for r in bb4), default=0),
                  max_library_rss_kib=max((r['rss_kib'] for r in table), default=0))
    (directory/'summary.json').write_text(json.dumps(result, indent=2)+'\n')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--original', type=Path, required=True,
                        help='directory containing original BB4/ and BB4.lean')
    parser.add_argument('--cost-profile', type=Path,
                        default=ROOT/'problems/busy-beaver/bb4-cold-before-merge.json')
    parser.add_argument('--profile', type=Path, required=True)
    parser.add_argument('--gate-log', type=Path, default=Path('/tmp/bb4-gate2.log'))
    parser.add_argument('--cold', action='store_true')
    parser.add_argument('--max-rss-mib', type=int, default=2800)
    args = parser.parse_args()
    args.original = args.original.resolve()
    args.profile = args.profile.resolve()
    args.profile.mkdir(parents=True, exist_ok=False)
    os.chdir(ROOT)
    os.environ['PATH'] = str(Path.home()/'.elan/bin')+os.pathsep+os.environ['PATH']
    verify_defs()
    start = time.monotonic()
    if args.cold:
        subprocess.run(['lake', 'clean'], check=True)
    attempt = 0
    while True:
        directory = args.profile/f'attempt-{attempt:03d}'
        command = [sys.executable, 'scripts/build_lean.py', '--jobs', '4',
                   '--profile', str(directory), '--target', 'SchneewolfMath.BusyBeaver.BB4',
                   '--max-rss-mib', str(args.max_rss_mib), '--enforce-rss']
        proc = subprocess.run(command)
        summarize(args.profile, time.monotonic()-start)
        if proc.returncode == 0:
            break
        report = json.loads((directory/'results.json').read_text())
        failed = [r for r in report['results'] if r['rc']]
        if not failed:
            raise RuntimeError('Completed compiler exceeded measured RSS limit; inspect '+str(directory))
        command = [sys.executable, 'problems/busy-beaver/scripts/merge_bb4_modules.py',
                   '--input', str(args.original/'BB4'), '--assembly', str(args.original/'BB4.lean'),
                   '--profile', str(args.cost_profile), '--output', 'SchneewolfMath/BusyBeaver/BB4']
        for row in failed:
            log = (directory/(row['module']+'.log')).read_text()
            if not row['module'].startswith(PREFIX) or not any(
                    token in log for token in ['RSS guard:', 'Stack overflow detected']):
                raise RuntimeError('Non-resource build failure: '+row['module'])
            command += ['--split', row['module'].removeprefix(PREFIX)]
        subprocess.run(command, check=True)
        verify_defs()
        attempt += 1
    bb4_elapsed = time.monotonic()-start
    # The old BB3 modules are measured too, but are not subject to BB4's new guard.
    subprocess.run([sys.executable, 'scripts/build_lean.py', '--jobs', '4', '--profile',
                    str(args.profile/'remaining')], check=True)
    cold_elapsed = time.monotonic()-start
    summary = summarize(args.profile, cold_elapsed, complete=True)
    summary['bb4_cold_wall_s'] = round(bb4_elapsed, 2)
    verify_defs()
    gate_start = time.monotonic()
    with args.gate_log.open('w') as out:
        proc = subprocess.run(['./scripts/verify_lean.sh'], stdout=out, stderr=subprocess.STDOUT)
        out.write(f'\nGATE_RC={proc.returncode} wall_s={time.monotonic()-gate_start:.2f}\n')
    summary.update(gate_rc=proc.returncode, gate_wall_s=round(time.monotonic()-gate_start, 2),
                   total_wall_s=round(time.monotonic()-start, 2))
    (args.profile/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
    if proc.returncode:
        raise RuntimeError('Gate failed: '+str(args.gate_log))
    with (args.profile/'bb4-axioms.txt').open('w') as out:
        subprocess.run(['lake', 'env', 'lean', 'problems/busy-beaver/scripts/inspect_bb4_final.lean'],
                       stdout=out, stderr=subprocess.STDOUT, check=True)
    verify_defs()
    print(json.dumps(summary), flush=True)
    print('COMPLETE: merged cold build and full gate passed', flush=True)


if __name__ == '__main__':
    main()
