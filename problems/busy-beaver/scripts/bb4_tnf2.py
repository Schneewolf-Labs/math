#!/usr/bin/env python3
"""Reduced four-state TNF survey, Python only; no new Lean theorem is asserted.

Reductions requiring Lean lemmas: canonical halt preserves *exact runtime*
(not final tape/head); all-live machines never halt; bijective state renaming
fixing A preserves blank-start runtime; reflection preserves runtime. Introduce
states in first-visit order; choose the first direction R. At the last missing
entry retain only halt (all earlier assigned actions are live, as reaching a
halt terminates a branch). All other missing entries remain truly undefined.

Baseline: 107-step defined halt / guarded cycle / radius-1 fuel-64 abstract /
history-2 width-3 n-gram. Also report the old Lean-only order independently.
Tuning never changes the enumerated leaves. All n-gram certificates are checked.

Run detached from the repository root, with at most four workers:
  setsid nohup sh -c 'python3 -u problems/busy-beaver/scripts/bb4_tnf2.py; echo rc=$?' > /tmp/bb4-tnf2.log 2>&1 < /dev/null &
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from itertools import product
import json
import multiprocessing as mp
import os
from pathlib import Path
import time

import bb4_survey as survey

ROOT = survey.ROOT
HALT = (1, 1, None)  # canonical runtime representative, standard 1RZ spelling


def choices(n, introduced, missing, first):
    yield HALT
    if missing == 1:
        return  # all other children are total all-live tables
    directions = (1,) if first else (-1, 1)
    yield from product((0, 1), directions, range(min(n, introduced + 1)))


def visit(n, bound, partial, introduced, config, leaf, branch, split=None, tasks=None):
    verdict, detail, config = survey.run(partial, bound, config)
    if verdict != 'query':
        leaf(partial, verdict, detail)
        return
    depth = sum(a is not None for a in partial)
    if split is not None and depth >= split:
        tasks.append((tuple(partial), introduced, config))
        return
    missing = 2 * n - depth
    # No previous halt can be present: its assignment would have stopped that path.
    assert all(a is None or a[2] is not None for a in partial)
    selected = tuple(choices(n, introduced, missing, depth == 0))
    branch(len(selected), missing == 1)
    for a in selected:
        partial[detail] = a
        live_states = introduced if a[2] is None else max(introduced, a[2] + 1)
        visit(n, bound, partial, live_states, config, leaf, branch, split, tasks)
    partial[detail] = None


def coq_name(partial):
    # The CSV represents a halt leaf by leaving the queried instruction undefined.
    return survey.verify.machine_string([None if a is not None and a[2] is None else a for a in partial])


class Results:
    def __init__(self, compare=True):
        self.counts, self.lean_counts = Counter(), Counter()
        self.histogram, self.depths, self.seconds, self.calls = (Counter() for _ in range(4))
        self.branches = self.edges = self.last_halt = 0
        self.unknown, self.lean_unknown, self.identities = [], [], []
        self.halting_identities = []
        self.compare = compare

    def timed(self, label, fn, *args):
        t = time.perf_counter()
        result = fn(*args)
        self.seconds[label] += time.perf_counter() - t
        self.calls[label] += 1
        return result

    def branch(self, children, last):
        self.branches += 1
        self.edges += children
        self.last_halt += last

    def leaf(self, partial, verdict, detail):
        name = survey.verify.machine_string(partial)
        self.depths[sum(a is not None for a in partial)] += 1
        if self.compare:
            self.identities.append(coq_name(partial))
        if verdict == 'halt':
            if detail > 107:
                raise RuntimeError(f'FATAL HALTER >107: {name} at {detail}')
            self.histogram[detail] += 1
            if self.compare:
                self.halting_identities.append(coq_name(partial))
            lean_verdict = verdict
        else:
            assert verdict == 'timeout'
            total = survey.completion(partial)
            cycle, _ = self.timed('cycler_107', survey.cycler, partial, 107)
            assert cycle not in ('halt', 'query'), (name, cycle)
            if self.timed('abstract', survey.abstract_decide, total):
                lean_verdict = 'abstract'
            else:
                cert, _ = self.timed('ngram_search', survey.ngram_certificate, total)
                lean_verdict = ('ngram' if self.timed('ngram_check', survey.check_ngram, total, cert)
                                else 'unknown')
            verdict = cycle if cycle in ('cycle', 'translated_cycle') else lean_verdict
        self.lean_counts[lean_verdict] += 1
        self.counts[verdict] += 1
        if lean_verdict == 'unknown':
            self.lean_unknown.append(name)
        if verdict == 'unknown':
            self.unknown.append(name)

    def data(self):
        return self.__dict__


def work(task):
    index, seed, n, bound, directory, signature, resume = task
    path = Path(directory) / f'tree-{index:03d}.json'
    if resume and path.exists():
        old = json.loads(path.read_text())
        if old['signature'] == signature:
            return old
    partial, introduced, config = seed
    result = Results()
    t = time.perf_counter()
    visit(n, bound, list(partial), introduced, config, result.leaf, result.branch)
    result.seconds['tree_simulation_overhead'] += time.perf_counter() - t - sum(result.seconds.values())
    data = dict(result.data(), signature=signature)
    survey.atomic_json(path, data)
    return data


# Sequential tuning schedule; each stage is applied only to surviving leaves.
# Longer histories are ghost augmentations described in the BB5 paper §4.4.2.
TUNING = [('cycle_10000', 'cycle', 0, 0, 10000),
          ('abstract_r1_f4096', 'abstract', 1, 0, 4096),
          ('abstract_r2_f4096', 'abstract', 2, 0, 4096),
          ('abstract_r4_f4096', 'abstract', 4, 0, 4096),
          ('abstract_r8_f4096', 'abstract', 8, 0, 4096),
          ('ngram_h2_w3_c50000', 'ngram', 3, 2, 50000),
          ('ngram_h2_w4_c50000', 'ngram', 4, 2, 50000)] + [
    (f'ngram_h{h}_w{w}_c20000', 'ngram', w, h, 20000)
    for h in (4, 6, 8) for w in (2, 3)
] + [('ngram_lru_w2_c10000', 'ngram', 2, 'lru', 10000),
     ('ngram_h10_w4_c50000', 'ngram', 4, 10, 50000),
     ('ngram_h2_w6_c50000', 'ngram', 6, 2, 50000),
     ('ngram_lru_w3_c50000', 'ngram', 3, 'lru', 50000)]


def tune_work(task):
    name, directory, signature, resume = task
    path = Path(directory) / ('tune-' + sha256(name.encode()).hexdigest() + '.json')
    if resume and path.exists():
        old = json.loads(path.read_text())
        if old['signature'] == signature:
            return old
    partial = survey.parse(name)
    total = survey.completion(partial)
    result = dict(machine=name, signature=signature, verdict='unknown', attempts=[])
    started = time.perf_counter()
    # Audit partial execution: a late missing entry yields a >107 halt completion.
    result['simulation_100000'] = survey.audit_simulation(partial, 100000)
    result['simulation_seconds'] = time.perf_counter() - started
    for label, kind, width, history, fuel in TUNING:
        started = time.perf_counter()
        reason, size = None, None
        if kind == 'cycle':
            value, _ = survey.cycler(partial, fuel)
            success = value in ('cycle', 'translated_cycle')
        elif kind == 'abstract':
            success = survey.abstract_decide(total, width, fuel)
        else:
            cert, reason = survey.ngram_certificate(total, width, fuel, history)
            success = survey.check_ngram(total, cert, width, history)
            if success:
                size = len(cert[2])
        result['attempts'].append(dict(stage=label, success=success, reason=reason,
                                       locals=size, seconds=time.perf_counter()-started))
        if success:
            result['verdict'] = label
            break
    if result['verdict'] == 'unknown':
        result['observations'] = survey.tape_observations(partial)
    survey.atomic_json(path, result)
    return result


def read_coq(path, identities, halters, remaining):
    """External comparison only: never feeds any local decider's verdict."""
    if not path.exists():
        return dict(available=False)
    ours = set(identities)
    assert len(ours) == len(identities), 'duplicate slim leaf identities'
    statuses, deciders = Counter(), Counter()
    halting_disagreements = []
    missing, remaining_rows, repwl = [], {}, []
    matched = 0
    with path.open() as f:
        for row in csv.DictReader(f):
            statuses[row['status']] += 1
            deciders[row['decider']] += 1
            if row['machine'] in ours:
                matched += 1
                if (row['status'] == 'halt') != (row['machine'] in halters):
                    halting_disagreements.append(row['machine'])
                ours.remove(row['machine'])
            else:
                missing.append(row['machine'])
            if row['machine'] in remaining:
                remaining_rows[row['machine']] = row
            if row['decider'].startswith('REPWL'):
                repwl.append(row['machine'])
    return dict(available=True, sha256=sha256(path.read_bytes()).hexdigest(),
                rows=sum(statuses.values()), statuses=statuses, deciders=deciders,
                exact_matches=matched, only_ours=sorted(ours), only_coq=sorted(missing),
                halting_disagreements=halting_disagreements,
                remaining_rows=remaining_rows, repwl=repwl,
                remaining_includes_all_repwl=set(repwl) <= set(remaining))


def normal_form(partial, bound):
    """Reference quotient for small exhaustive tests, independent of visit()."""
    n = len(partial) // 2
    rename = {0: 0}
    state = left = right = 0
    for _ in range(bound):
        a = partial[2 * state + (right & 1)]
        if a is None or a[2] is None:
            break
        write, direction, target = a
        if target not in rename:
            rename[target] = len(rename)
        left, right = survey.advance(left, right, write, direction)
        state = target
    for q in range(n):
        if q not in rename:
            rename[q] = len(rename)
    sign = partial[0][1]
    result = [None] * len(partial)
    for q in range(n):
        for bit in (0, 1):
            a = partial[2*q+bit]
            if a is not None:
                w, d, target = a
                a = HALT if target is None else (w, d * sign, rename[target])
            result[2*rename[q]+bit] = a
    return coq_name(result)


def selftest():
    survey.selftest()
    for n, bound in ((2, 6), (3, 21)):
        result = Results()
        visit(n, bound, [None] * (2*n), 1, (0, 0, 0, 0), result.leaf, result.branch)
        assert result.edges == result.branches + sum(result.counts.values()) - 1
        assert not result.unknown and max(result.histogram) == bound
        reference = set()
        def old_leaf(p, verdict, detail):
            if verdict != 'all_live':
                reference.add(normal_form(p, bound))
        survey.visit_tree(n, bound, [None] * (2*n), old_leaf, lambda: None)
        assert reference == set(result.identities), 'reduced tree differs from unreduced quotient'
        assert len(result.identities) == len(set(result.identities))
        print(f'TNF2 SELFTEST BB{n}: {dict(result.counts)}, leaves={sum(result.counts.values())}')
    # Canonical halts preserve exact runtime on every two-state total table.
    for machine in product(survey.actions(2), repeat=4):
        normalized = tuple(HALT if a[2] is None else a for a in machine)
        assert survey.run(machine, 6)[:2] == survey.run(normalized, 6)[:2]
    # Ghost updates project to writes for all augmentations; a halter is rejected.
    for history in (0, 1, 2, 4, 8, 10, 'lru'):
        for width in (1, 2, 3):
            cert, _ = survey.ngram_certificate(survey.parse(survey.CHAMPION), width, 1000, history)
            assert not survey.check_ngram(survey.parse(survey.CHAMPION), cert, width, history)
        symbol, visits = 0, []
        for q in range(100):
            pair = 2 * (q % 4) + symbol % 2 + 1
            if history == 'lru':
                visits = [pair] + [v for v in visits if v != pair]
            else:
                visits = ([pair] + visits)[:history]
            symbol = survey.history_write(q % 4, symbol, q % 2, 4, history)
            assert symbol % 2 == q % 2
            decoded, h = [], symbol // 2
            while h:
                h, digit = divmod(h - 1, 8)
                decoded.append(digit + 1)
            assert decoded == visits
    print('TNF2 SELFTEST PASS', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest', action='store_true')
    parser.add_argument('--workers', type=int, choices=range(1, 5), default=4)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--checkpoint-dir', type=Path, default=Path('/tmp/bb4-tnf2-checkpoints'))
    parser.add_argument('--coq-csv', type=Path, default=Path('/tmp/BB4_verified_enumeration.csv'))
    parser.add_argument('--output', type=Path, default=ROOT / 'bb4_tnf2.json')
    parser.add_argument('--undecided', type=Path, default=ROOT / 'bb4_tnf2_undecided.txt')
    parser.add_argument('--remaining', type=Path, default=ROOT / 'bb4_tnf2_remaining.txt')
    args = parser.parse_args()
    if args.selftest:
        selftest()
        return
    started = time.perf_counter()
    signature = sha256(Path(__file__).read_bytes() + Path(survey.__file__).read_bytes()).hexdigest()
    args.checkpoint_dir.mkdir(parents=True, exist_ok=True)
    total = Results()
    tasks = []
    visit(4, 107, [None] * 8, 1, (0, 0, 0, 0), total.leaf, total.branch, 2, tasks)
    print(f'START pid={os.getpid()} workers={args.workers} subtrees={len(tasks)} signature={signature}', flush=True)
    with mp.Pool(args.workers) as pool:
        jobs = [(i, t, 4, 107, str(args.checkpoint_dir), signature, args.resume) for i,t in enumerate(tasks)]
        for done, result in enumerate(pool.imap_unordered(work, jobs), 1):
            for key in ('counts', 'lean_counts', 'histogram', 'depths', 'seconds', 'calls'):
                values = result[key]
                if key in ('histogram', 'depths'):
                    values = {int(k): v for k,v in values.items()}
                getattr(total, key).update(values)
            for key in ('branches', 'edges', 'last_halt'):
                setattr(total, key, getattr(total, key) + result[key])
            for key in ('unknown', 'lean_unknown', 'identities', 'halting_identities'):
                getattr(total, key).extend(result[key])
            print(f'TREE {done}/{len(tasks)} leaves={sum(total.counts.values())} unknown={len(total.unknown)} wall={time.perf_counter()-started:.2f}s', flush=True)
    tree_wall = time.perf_counter() - started
    leaves = sum(total.counts.values())
    assert total.edges == total.branches + leaves - 1
    assert max(total.histogram) == 107
    total.unknown.sort()
    args.undecided.write_text(''.join(m + '\n' for m in total.unknown))
    # Persist the completed baseline before spending any time on tuning.
    report = {k: v for k,v in total.data().items() if k not in ('identities', 'halting_identities', 'compare')}
    report.update(complete=False, tree_complete=True, signature=signature, leaves=leaves,
                  tree_wall_seconds=tree_wall, workers=args.workers)
    survey.atomic_json(args.output, report)
    print('BASELINE ' + json.dumps(total.counts, sort_keys=True), flush=True)
    tuned, tune_seconds, attempts = [], Counter(), Counter()
    t0 = time.perf_counter()
    with mp.Pool(args.workers) as pool:
        jobs = [(m, str(args.checkpoint_dir), signature, args.resume) for m in total.unknown]
        for result in pool.imap_unordered(tune_work, jobs):
            tuned.append(result)
            tune_seconds['simulation_100000'] += result['simulation_seconds']
            for a in result['attempts']:
                tune_seconds[a['stage']] += a['seconds']
                attempts[a['stage']] += 1
            if len(tuned) % 25 == 0 or len(tuned) == len(jobs):
                print(f'TUNING {len(tuned)}/{len(jobs)} wall={time.perf_counter()-t0:.2f}s', flush=True)
    tuned.sort(key=lambda r: r['machine'])
    closures = Counter(r['verdict'] for r in tuned)
    remaining = [r['machine'] for r in tuned if r['verdict'] == 'unknown']
    args.remaining.write_text(''.join(m + '\n' for m in remaining))
    after = total.counts.copy()
    after['unknown'] = 0
    after.update(closures)
    assert sum(after.values()) == leaves
    report.update(complete=True, counts_after_tuning=after, tuning_closures=closures,
                  tuning_seconds=tune_seconds, tuning_attempts=attempts,
                  tuning_wall_seconds=time.perf_counter()-t0, remaining=remaining,
                  tuning_results=tuned, tuning_order=[s[0] for s in TUNING])
    report['coq_comparison'] = read_coq(args.coq_csv, total.identities,
                                        set(total.halting_identities), set(remaining))
    report['wall_seconds'] = time.perf_counter() - started
    survey.atomic_json(args.output, report)
    print('COMPLETE ' + json.dumps({k:report[k] for k in ('leaves','counts','counts_after_tuning','remaining','tree_wall_seconds','tuning_wall_seconds','wall_seconds')}, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
