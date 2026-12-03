#!/usr/bin/env python3
"""Python-only survey of the *unreduced* Lean TNF tree (not a proof).

TNF.lean is generic. Here BB3Check.partialBound3 is instantiated with n=4,
20 actions, depth 8 and simulation/query bound 107. No symmetry, early cycle
pruning, or extension changes the tree. A missing action is not a halt.
The baseline is all-live, halt, radius-1/64-pop abstract closure, history-2
3-gram closure (10,000-local search cap, as verify.py). NGram.lean itself
places no search cap on certificates. Every successful search is checked.

Long runs MUST be detached, e.g. from the repository root:
  setsid nohup sh -c 'python3 -u problems/busy-beaver/scripts/bb4_survey.py; echo rc=$?' > /tmp/bb4-survey.log 2>&1 < /dev/null &
At most four worker processes. Results and per-subtree checkpoints are durable;
--resume reuses checkpoints with identical parameters and source hash.
"""
import argparse
from collections import Counter, defaultdict, deque
from functools import lru_cache
from hashlib import sha256
from itertools import permutations, product
import json
import multiprocessing as mp
import os
from pathlib import Path
import time

import verify

ROOT = Path(__file__).resolve().parents[1]
HALT = (0, -1, None)
CHAMPION = verify.CHAMPIONS[2][0]


def actions(n):
    return tuple(product((0, 1), (-1, 1), (None, *range(n))))


def parse(text):
    rows = text.split('_')
    result = []
    for row in rows:
        if len(row) != 6:
            raise ValueError(text)
        for i in (0, 3):
            a = row[i:i + 3]
            if a == '---':
                result.append(None)
                continue
            w, d, q = a
            target = None if q == 'Z' else ord(q) - 65
            if w not in '01' or d not in 'LR' or not (target is None or 0 <= target < len(rows)):
                raise ValueError(text)
            result.append((int(w), -1 if d == 'L' else 1, target))
    return tuple(result)


def advance(left, right, write, direction):
    """Two binary stacks: right's low bit is the scanned cell."""
    if direction == 1:
        return (left << 1) | write, right >> 1
    return left >> 1, ((right >> 1) << 2) | (write << 1) | (left & 1)


def run(partial, bound, config=(0, 0, 0, 0)):
    """Returns verdict, detail, (state,left,right,elapsed); halts cost one step."""
    state, left, right, elapsed = config
    while elapsed < bound:
        if state is None:
            return 'halt', elapsed, (state, left, right, elapsed)
        index = 2 * state + (right & 1)
        a = partial[index]
        if a is None:
            return 'query', index, (state, left, right, elapsed)
        write, direction, state = a
        left, right = advance(left, right, write, direction)
        elapsed += 1
    return ('halt' if state is None else 'timeout'), elapsed, (state, left, right, elapsed)


def abstract_successors(machine, config, radius):
    state, here, left, right, far_left, far_right = config
    successors = []
    for bit in (0, 1):
        if not here & (1 << bit):
            continue
        write, direction, target = machine[2 * state + bit]
        if target is None:
            return None
        if direction == -1:
            successors.append((target, left[0], left[1:] + (far_left,),
                               (1 << write,) + right[:-1], far_left, far_right | right[-1]))
        else:
            successors.append((target, right[0], (1 << write,) + left[:-1],
                               right[1:] + (far_right,), far_left | left[-1], far_right))
    return successors


def abstract_decide(machine, radius=1, fuel=64):
    initial = (0, 1, (1,) * radius, (1,) * radius, 1, 1)
    todo, seen = [initial], set()
    for _ in range(fuel):
        if not todo:
            break
        c = todo.pop()
        if c in seen:
            continue
        seen.add(c)
        successors = abstract_successors(machine, c, radius)
        if successors is None:
            # Lean continues search but checkClosed necessarily rejects this c.
            return False
        todo.extend(reversed(successors))
    # Fuel counts pops including duplicates, exactly as Decider.explore.
    return initial in seen and all(
        (succ := abstract_successors(machine, c, radius)) is not None
        and all(s in seen for s in succ) for c in seen)


def history_write(state, symbol, write, n, history=2):
    """Bijective-base encoding of (bit, recent-first history).

    history=2 is exactly NGram.lean. Other lengths and LRU are Python-only
    extensions; they preserve the scanned bit and change only ghost data.
    """
    base = 2 * n
    recent = 2 * state + symbol % 2 + 1
    if history == 2:
        h = symbol // 2
        older = (h - 1) % base + 1 if h else 0
        return 2 * (recent + base * older) + write
    if history == 0:
        return write
    h = symbol // 2
    visits = []
    while h:
        h, digit = divmod(h - 1, base)
        visits.append(digit + 1)
    if history == 'lru':
        visits = [recent] + [v for v in visits if v != recent]
    else:
        visits = ([recent] + visits)[:history]
    h = 0
    for digit in reversed(visits):
        h = digit + base * h
    return 2 * h + write


def ngram_certificate(machine, width=3, limit=10000, history=2):
    """Least fixed point via indexed overlap joins; same rules as NGram.lean.

    New grams wake previously visited locals as well as future locals. This
    avoids repeated full scans without omitting any required successor.
    """
    n = len(machine) // 2
    write_symbol = lru_cache(maxsize=None)(
        lambda q, s, w: history_write(q, s, w, n, history))
    zero = (0,) * width
    grams = [{zero}, {zero}]
    indexes = [defaultdict(set), defaultdict(set)]
    indexes[0][zero[:-1]].add(zero)
    indexes[1][zero[:-1]].add(zero)
    waiting = [defaultdict(list), defaultdict(list)]
    configs = {(0, 0, zero, zero)}
    todo = deque(configs)

    def add(c):
        if c not in configs:
            configs.add(c)
            todo.append(c)

    def successor(rule, gram):
        target, scanned, other, side = rule
        return (target, scanned, gram, other) if side == 0 else (target, scanned, other, gram)

    while todo:
        state, symbol, ls, rs = todo.popleft()
        write, direction, target = machine[2 * state + symbol % 2]
        if target is None:
            return None, 'halt_reachable'
        written = write_symbol(state, symbol, write)
        side = 0 if direction == -1 else 1
        pushed = rs if side == 0 else ls
        dest = 1 - side
        if pushed not in grams[dest]:
            grams[dest].add(pushed)
            indexes[dest][pushed[:-1]].add(pushed)
            for rule in waiting[dest].get(pushed[:-1], ()):
                add(successor(rule, pushed))
                if len(configs) > limit:
                    return None, 'limit'
        scanned_side, other = (ls, rs) if side == 0 else (rs, ls)
        rule = (target, scanned_side[0], (written,) + other[:-1], side)
        suffix = scanned_side[1:]
        waiting[side][suffix].append(rule)
        for gram in indexes[side].get(suffix, ()):
            add(successor(rule, gram))
            if len(configs) > limit:
                return None, 'limit'
    return (grams[0], grams[1], configs), 'closed'


def check_ngram(machine, certificate, width=3, history=2):
    """Independent closure check; the producer's queue/joins are not trusted."""
    if certificate is None:
        return False
    left, right, configs = certificate
    zero = (0,) * width
    if zero not in left or zero not in right or (0, 0, zero, zero) not in configs:
        return False
    indexes = [defaultdict(list), defaultdict(list)]
    for i, grams in enumerate((left, right)):
        for g in grams:
            indexes[i][g[:-1]].append(g)
    for state, symbol, ls, rs in configs:
        write, direction, target = machine[2 * state + symbol % 2]
        if target is None:
            return False
        written = history_write(state, symbol, write, len(machine) // 2, history)
        if direction == -1:
            if rs not in right:
                return False
            for g in indexes[0].get(ls[1:], ()):
                if (target, ls[0], g, (written,) + rs[:-1]) not in configs:
                    return False
        else:
            if ls not in left:
                return False
            for g in indexes[1].get(rs[1:], ()):
                if (target, rs[0], (written,) + ls[:-1], g) not in configs:
                    return False
    return True


def cycler(machine, bound=107):
    """Exact cycles and one-sided translated cycles, with unvisited-tail guards.

    Equal full head-relative tapes certify translation directly. We also allow
    an abandoned trail: a rightward candidate compares (state, entire right
    half-tape) and is invalidated whenever the head moves left of its starting
    position. Thus its period never reads the discarded left half. The leftward
    check is the reflection. These are sufficient Lin-recurrence conditions,
    not comparisons of a fixed finite window and not a heuristic drift test.
    """
    state = left = right = head = 0
    seen = {}
    outward = [{}, {}]
    at_head = [defaultdict(list), defaultdict(list)]
    for step in range(bound + 1):
        if state is None:
            return 'halt', step
        key = (state, left, right)
        if key in seen:
            return ('cycle' if seen[key] == head else 'translated_cycle'), step
        seen[key] = head
        keys = ((state, left, right & 1), (state, right))
        for side, key in enumerate(keys):
            if key in outward[side]:
                old_head = outward[side][key]
                if (side == 0 and head < old_head) or (side == 1 and head > old_head):
                    return 'translated_cycle', step
            else:
                outward[side][key] = head
                at_head[side][head].append(key)
        if step == bound:
            break
        a = machine[2 * state + (right & 1)]
        if a is None:
            return 'query', step
        write, direction, state = a
        left, right = advance(left, right, write, direction)
        # Moving R crosses leftward candidates at old head; moving L crosses
        # rightward candidates there. Remaining candidates retain their guard.
        side = 0 if direction == 1 else 1
        for key in at_head[side].pop(head, ()):
            del outward[side][key]
        head += direction
    return 'unknown', bound


def completion(partial):
    return tuple(HALT if a is None or a[2] is None else a for a in partial)


def fresh_stats():
    return {k: Counter() for k in ('counts', 'weights', 'halting_times',
            'weighted_halting_times', 'comparison', 'seconds', 'calls', 'ngram_failures', 'depths')}


def visit_tree(n, bound, partial, on_leaf, on_branch, config=(0, 0, 0, 0), depth=0, stats=None):
    """Exactly BB3Check pruning; resume concrete execution at a query for speed."""
    started = time.perf_counter()
    live = all(a is not None and a[2] is not None for a in partial)
    if stats is not None:
        stats['seconds']['all_live'] += time.perf_counter() - started
        stats['calls']['all_live'] += 1
    if live:
        on_leaf(partial, 'all_live', None)
        return
    started = time.perf_counter()
    verdict, detail, config = run(partial, bound, config)
    if stats is not None:
        stats['seconds']['simulation'] += time.perf_counter() - started
        stats['calls']['simulation'] += 1
    if verdict != 'query':
        on_leaf(partial, verdict, detail)
        return
    assert depth < 2 * n and partial[detail] is None
    on_branch()
    for a in actions(n):
        partial[detail] = a
        visit_tree(n, bound, partial, on_leaf, on_branch, config, depth + 1, stats)
    partial[detail] = None


class Classifier:
    def __init__(self, n, bound, cycle_bound, ngram_limit):
        self.n, self.bound, self.cycle_bound, self.ngram_limit = n, bound, cycle_bound, ngram_limit
        self.stats = fresh_stats()
        self.unknown = []
        self.branches = 0
        self.baseline_cached = lru_cache(maxsize=32768)(self.baseline)
        self.cycle_cached = lru_cache(maxsize=32768)(self.compare)

    def timed(self, name, fn, *args):
        start = time.perf_counter()
        result = fn(*args)
        self.stats['seconds'][name] += time.perf_counter() - start
        self.stats['calls'][name] += 1
        return result

    def baseline(self, machine):
        if self.timed('abstract', abstract_decide, machine):
            return 'abstract'
        cert, reason = self.timed('ngram_search', ngram_certificate, machine, 3, self.ngram_limit)
        if self.timed('ngram_check', check_ngram, machine, cert):
            return 'ngram'
        self.stats['ngram_failures'][reason] += 1
        return 'unknown'

    def compare(self, machine):
        return self.timed('cycler', cycler, machine, self.cycle_bound)[0]

    def leaf(self, partial, verdict, detail):
        missing = partial.count(None)
        weight = len(actions(self.n)) ** missing
        if verdict == 'timeout':
            verdict = self.baseline_cached(completion(partial))
        if verdict == 'halt':
            if detail > self.bound:
                raise RuntimeError(f'FATAL HALTER BEYOND {self.bound}: {verify.machine_string(partial)} at {detail}')
            self.stats['halting_times'][detail] += 1
            self.stats['weighted_halting_times'][detail] += weight
            comparison = 'halt'
        else:
            comparison = self.cycle_cached(completion(partial)) if self.cycle_bound else 'not_run'
        self.stats['comparison'][verdict + ':' + comparison] += 1
        if verdict == 'unknown':
            self.unknown.append(verify.machine_string(partial))
        self.stats['counts'][verdict] += 1
        self.stats['weights'][verdict] += weight
        self.stats['depths'][2 * self.n - missing] += 1

    def branch(self):
        self.branches += 1

    def result(self):
        return dict(self.stats, branches=self.branches, unknown=self.unknown,
                    cache={k: getattr(self, k).cache_info()._asdict()
                           for k in ('baseline_cached', 'cycle_cached')})


def atomic_json(path, data):
    path = Path(path)
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')
    temp.replace(path)


def worker(task):
    index, partial, options, checkpoint, signature = task
    path = Path(checkpoint) / f'{index:04d}.json'
    if options['resume'] and path.exists():
        result = json.loads(path.read_text())
        if result.get('signature') == signature:
            return index, result
    start = time.perf_counter()
    c = Classifier(options['states'], options['bound'], options['cycle_bound'], options['ngram_limit'])
    visit_tree(options['states'], options['bound'], list(partial), c.leaf, c.branch,
               depth=sum(a is not None for a in partial), stats=c.stats)
    result = c.result()
    result.update(signature=signature, wall_seconds=time.perf_counter() - start)
    result['seconds']['tree_overhead'] = result['wall_seconds'] - sum(result['seconds'].values())
    atomic_json(path, result)
    return index, result


def frontier(n, bound, split=2):
    """Partition at exactly two assignments; stopped prefixes are singleton tasks."""
    tasks = []
    branches = 0
    def visit(p, depth):
        nonlocal branches
        verdict, index, _ = run(p, bound)
        if depth == split or verdict != 'query':
            tasks.append(tuple(p))
            return
        branches += 1
        for a in actions(n):
            p[index] = a
            visit(p, depth + 1)
        p[index] = None
    visit([None] * (2 * n), 0)
    return tasks, branches


def selftest():
    start = time.perf_counter()
    # Independent established enumerations and negative controls.
    verify.main()
    verify.verify_bb3()
    for n, bound in ((2, 6), (3, 21)):
        c = Classifier(n, bound, 0, 10000)
        visit_tree(n, bound, [None] * (2 * n), c.leaf, c.branch)
        if n == 3:
            assert c.stats['counts'] == {'all_live': 63360, 'halt': 28340, 'abstract': 12944, 'ngram': 1632}
            assert c.branches == 7085
            assert c.stats['weights'] == {'all_live': 63360, 'halt': 7571840, 'abstract': 9109184, 'ngram': 32832}
        else:
            # verify.py uses exhaustive total tables for BB2, not a TNF tree.
            assert c.stats['counts'] == {'halt': 148, 'abstract': 84, 'all_live': 176}
            assert c.branches == 37
            assert c.stats['weights']['halt'] == 9784
            assert sum(c.stats['weights'].values()) == 20736
            assert not c.unknown
        print(f'SELFTEST BB{n} TNF {dict(c.stats["counts"])} branches={c.branches}', flush=True)
    for machine in product(actions(2), repeat=4):
        expected = verify.simulate(machine, 6)
        verdict, elapsed, _ = run(machine, 6)
        assert (elapsed if verdict == 'halt' else None) == expected
        if expected is not None:
            assert cycler(machine, 6) == ('halt', expected)
        assert abstract_decide(machine) == verify.check_certificate(machine, verify.abstract_certificate(machine))
    m = parse(CHAMPION)
    assert run(m, 108)[:2] == ('halt', 107)
    assert cycler(m, 108) == ('halt', 107)
    assert run([None] * 8, 0)[0] == 'timeout'
    assert run([None] * 8, 1)[:2] == ('query', 0)
    assert cycler(((0, 1, 0),) * 4)[0] == 'translated_cycle'
    assert cycler(((1, 1, 0),) * 4)[0] == 'translated_cycle'
    assert cycler(((0, 1, 1),) * 2 + ((0, -1, 0),) * 2)[0] == 'cycle'
    zero = (0, 0, 0)
    singleton = ({zero}, {zero}, {(0, 0, zero, zero)})
    assert not check_ngram(m, singleton)
    assert not check_ngram(((1, 1, 0),) * 8, singleton)
    assert not check_ngram(((0, 1, 0),) * 8, (set(), {zero}, singleton[2]))
    assert verify.machine_string(m) == CHAMPION
    # Compare indexed n-gram producer with the deliberately simple reference.
    for machine in product(actions(2), repeat=2):
        total = machine * 3
        expected = verify.ngram_certificate(total, limit=500)
        cert, _ = ngram_certificate(total, limit=500)
        assert check_ngram(total, cert) == verify.check_ngram_certificate(total, expected)
        if cert is not None and expected is not None:
            assert cert == expected
    # Resuming a prefix must select exactly the same first query as restarting.
    for n in (2, 3):
        tasks, initial_branches = frontier(n, {2: 6, 3: 21}[n])
        assert len(tasks) == 1 + (len(actions(n)) - 1) * initial_branches
    assert canonical(m) == canonical(parse('1LB1RB_1RA0RC_1LZ1RD_1LD0LA'))
    try:
        # Exercise the fatal guard independently of any putative BB4 counterexample.
        audit_simulation(((0, 1, 0),) * 8, 108)
    except RuntimeError:
        raise AssertionError('a genuine nonhalter must not trigger the guard')
    elapsed = time.perf_counter() - start
    print(f'SELFTEST PASS in {elapsed:.3f}s; champion=107', flush=True)
    assert elapsed < 60, elapsed


def canonical(partial):
    """Only group extension experiments; never quotient the enumerated TNF tree.

    Fix A, permute other states, reflect directions. Halt writes/moves can be
    normalized for nonhalting checks because every such action is rejected.
    Undefined entries remain distinct, so long-run audits cannot hide a query.
    """
    n = len(partial) // 2
    candidates = []
    for rest in permutations(range(1, n)):
        rename = (0,) + rest
        for sign in (-1, 1):
            table = [None] * (2 * n)
            for q in range(n):
                for bit in (0, 1):
                    a = partial[2 * q + bit]
                    if a is not None:
                        w, d, target = a
                        a = HALT if target is None else (w, d * sign, rename[target])
                    table[2 * rename[q] + bit] = a
            candidates.append(verify.machine_string(table))
    return min(candidates)


def audit_simulation(partial, bound):
    verdict, detail, config = run(partial, bound)
    if verdict == 'query':
        # A late first query gives a real counterexample by filling it with HALT.
        elapsed = config[3]
        witness = list(partial)
        witness[detail] = HALT
        if elapsed >= 107:
            raise RuntimeError(f'FATAL HALTER >107: {verify.machine_string(witness)} steps={elapsed + 1}')
    if verdict == 'halt' and detail > 107:
        raise RuntimeError(f'FATAL HALTER >107: {verify.machine_string(partial)} steps={detail}')
    return verdict, config[3]


EXTENSIONS = [('abstract_r1_f4096', 'abstract', 1, 4096)] + [
    (f'abstract_r{r}_f4096', 'abstract', r, 4096) for r in (2, 3, 4, 6, 8)
] + [(f'ngram_w{w}_c50000', 'ngram', w, 50000) for w in (3, 4, 5, 6, 8)]


def extension_worker(task):
    name, checkpoint, signature = task
    path = Path(checkpoint) / (sha256(name.encode()).hexdigest() + '.json')
    if path.exists():
        saved = json.loads(path.read_text())
        if saved.get('signature') == signature:
            return saved
    partial = parse(name)
    machine = completion(partial)
    result = dict(machine=name, signature=signature, closes={}, seconds={}, reasons={})
    for bound in (1000, 10000, 100000):
        start = time.perf_counter()
        result.setdefault('simulation', {})[str(bound)] = audit_simulation(partial, bound)
        result['seconds'][f'simulation_{bound}'] = time.perf_counter() - start
    start = time.perf_counter()
    cycle, steps = cycler(partial, 10000)
    result['seconds']['cycler_10000'] = time.perf_counter() - start
    result['closes']['cycler_10000'] = cycle in ('cycle', 'translated_cycle')
    result['cycle'] = (cycle, steps)
    for label, kind, size, fuel in EXTENSIONS:
        start = time.perf_counter()
        if kind == 'abstract':
            success = abstract_decide(machine, size, fuel)
        else:
            cert, reason = ngram_certificate(machine, size, fuel)
            success = check_ngram(machine, cert, size)
            result['reasons'][label] = reason
        result['closes'][label] = success
        result['seconds'][label] = time.perf_counter() - start
    atomic_json(path, result)
    return result


def tape_observations(partial, bounds=(107, 1000, 10000, 100000)):
    """Finite observations only, never a nonhalting verdict or a family proof."""
    q = left = right = head = elapsed = low = high = turns = 0
    last_direction = None
    snapshots = []
    records = []
    for bound in bounds:
        while elapsed < bound:
            a = partial[2 * q + (right & 1)]
            if a is None or a[2] is None:
                raise RuntimeError('Unexpected halt/query in residual observation')
            w, d, q = a
            left, right = advance(left, right, w, d)
            head += d
            elapsed += 1
            if last_direction is not None and d != last_direction:
                turns += 1
            last_direction = d
            if head < low or head > high:
                low, high = min(low, head), max(high, head)
                if len(records) < 80:
                    records.append((elapsed, head))
        def cell(offset):
            return str((right >> offset) & 1) if offset >= 0 else str((left >> (-offset-1)) & 1)
        snapshots.append(dict(step=elapsed, state=chr(65+q), head=head,
                              visited=[low, high], ones=left.bit_count()+right.bit_count(),
                              turns=turns, head_window=''.join(cell(i) for i in range(-40, 41)),
                              tape=(''.join(cell(p-head) for p in range(low, high+1))
                                    if high-low <= 400 else None)))
    return dict(snapshots=snapshots, first_extremum_records=records)


def run_extensions(args):
    start = time.perf_counter()
    leaves = args.undecided.read_text().splitlines()
    groups = defaultdict(list)
    for leaf in leaves:
        groups[canonical(parse(leaf))].append(leaf)
    directory = args.checkpoint_dir / 'extensions'
    directory.mkdir(parents=True, exist_ok=True)
    signature = sha256(Path(__file__).read_bytes()).hexdigest()
    print(f'EXTENSIONS START leaves={len(leaves)} symmetry_classes={len(groups)}', flush=True)
    results = []
    with mp.Pool(args.workers) as pool:
        jobs = [(name, str(directory), signature) for name in sorted(groups)]
        for result in pool.imap_unordered(extension_worker, jobs):
            results.append(result)
            if len(results) % 25 == 0 or len(results) == len(jobs):
                print(f'EXTENSIONS {len(results)}/{len(jobs)} wall={time.perf_counter()-start:.1f}s', flush=True)
    results.sort(key=lambda r: r['machine'])
    independent, incremental, seconds = Counter(), Counter(), Counter()
    remaining = []
    for result in results:
        multiplicity = len(groups[result['machine']])
        closed = False
        # Count each extension independently AND in this explicit pipeline order.
        for label in ['cycler_10000'] + [e[0] for e in EXTENSIONS]:
            if result['closes'][label]:
                independent[label] += multiplicity
                if not closed:
                    incremental[label] += multiplicity
                closed = True
        seconds.update(result['seconds'])
        result['leaf_multiplicity'] = multiplicity
        if not closed:
            remaining.extend(groups[result['machine']])
            result['observations'] = tape_observations(parse(result['machine']))
    args.remaining.write_text(''.join(m + '\n' for m in sorted(remaining)))
    report = dict(complete=True, source_signature=signature,
                  baseline_undecided=len(leaves), symmetry_classes=len(groups),
                  independent_closures=independent, incremental_closures=incremental,
                  remaining_count=len(remaining), remaining_classes=sum(
                      not any(r['closes'].values()) for r in results),
                  seconds=seconds, wall_seconds=time.perf_counter()-start,
                  extension_order=['cycler_10000'] + [e[0] for e in EXTENSIONS],
                  results=results)
    atomic_json(args.extension_output, report)
    print('EXTENSIONS COMPLETE ' + json.dumps({k: v for k, v in report.items() if k != 'results'}, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest', action='store_true')
    parser.add_argument('--extensions-only', action='store_true')
    parser.add_argument('--skip-extensions', action='store_true')
    parser.add_argument('--extension-output', type=Path, default=ROOT / 'bb4_extensions.json')
    parser.add_argument('--remaining', type=Path, default=ROOT / 'bb4_remaining.txt')
    parser.add_argument('--states', type=int, choices=(2, 3, 4), default=4)
    parser.add_argument('--workers', type=int, choices=range(1, 5), default=4)
    parser.add_argument('--cycle-bound', type=int, default=107)
    parser.add_argument('--ngram-limit', type=int, default=10000)
    parser.add_argument('--output', type=Path, default=ROOT / 'bb4_survey.json')
    parser.add_argument('--undecided', type=Path, default=ROOT / 'bb4_undecided.txt')
    parser.add_argument('--checkpoint-dir', type=Path, default=Path('/tmp/bb4-survey-checkpoints'))
    parser.add_argument('--resume', action='store_true')
    args = parser.parse_args()
    if args.selftest:
        selftest()
        return
    if args.extensions_only:
        run_extensions(args)
        return
    args.bound = {2: 6, 3: 21, 4: 107}[args.states]
    assert args.cycle_bound >= 0 and args.ngram_limit > 0
    assert run(parse(CHAMPION), 108)[:2] == ('halt', 107)
    options = {k: v for k, v in vars(args).items() if not isinstance(v, Path)}
    signature_options = {k: v for k, v in options.items() if k not in ('resume', 'workers')}
    signature = sha256(Path(__file__).read_bytes() + json.dumps(signature_options, sort_keys=True).encode()).hexdigest()
    args.checkpoint_dir.mkdir(parents=True, exist_ok=True)
    tasks, branches = frontier(args.states, args.bound)
    total = fresh_stats()
    unknown = []
    started = time.perf_counter()
    print(f'START pid={os.getpid()} workers={args.workers} subtrees={len(tasks)} signature={signature}', flush=True)
    jobs = [(i, p, options, str(args.checkpoint_dir), signature) for i, p in enumerate(tasks)]
    with mp.Pool(args.workers) as pool:
        for done, (index, result) in enumerate(pool.imap_unordered(worker, jobs), 1):
            for k in total:
                values = result[k]
                if k in ('halting_times', 'weighted_halting_times', 'depths'):
                    values = {int(t): v for t, v in values.items()}
                total[k].update(values)
            branches += result['branches']
            unknown.extend(result['unknown'])
            print(f'PROGRESS {done}/{len(jobs)} subtree={index} leaves={sum(total["counts"].values())} unknown={len(unknown)} wall={time.perf_counter()-started:.1f}s', flush=True)
    leaves = sum(total['counts'].values())
    assert leaves == 1 + (len(actions(args.states)) - 1) * branches
    assert sum(total['weights'].values()) == len(actions(args.states)) ** (2 * args.states)
    max_halt = max(map(int, total['halting_times']))
    assert max_halt == args.bound
    unknown.sort()
    assert len(unknown) == len(set(unknown))
    args.undecided.write_text(''.join(m + '\n' for m in unknown))
    report = dict(total, complete=True, states=args.states, bound=args.bound,
                  leaves=leaves, branches=branches, max_halting_time=max_halt,
                  undecided_count=len(unknown), wall_seconds=time.perf_counter() - started,
                  parameters=options, signature=signature)
    atomic_json(args.output, report)
    print(json.dumps(report, indent=2, sort_keys=True), flush=True)
    print(f'COMPLETE {args.output} undecided={args.undecided}', flush=True)
    if args.states == 4 and not args.skip_extensions:
        run_extensions(args)


if __name__ == '__main__':
    main()
