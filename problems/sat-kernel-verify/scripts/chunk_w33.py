#!/usr/bin/env python3
"""Emit independent RUP-prefix checks with literal, live-clause checkpoints.

The generator is untrusted: Lean checks every prefix and the deletion-mask
transition to the next literal database. Liveness only chooses safe deletions.
"""
import argparse
from collections import Counter
import json
from pathlib import Path

from lrat_to_lean import lean_clause, read_cnf, read_lrat

PROBLEM = Path(__file__).resolve().parents[1]
ROOT = PROBLEM.parents[1]


def generate(budget=400000):
    cnf = PROBLEM / 'certificates/w33_27.cnf'
    lrat = PROBLEM / 'certificates/w33_27.lrat'
    variables, clauses = read_cnf(cnf)
    read_lrat(lrat, variables, clauses)  # Reject malformed, RAT, and deleted references.
    rows = [line.split() for line in lrat.read_text().splitlines()]
    future = Counter()
    for row in rows:
        if row[1] != 'd':
            z = row.index('0')
            future.update(map(int, row[z + 1:-1]))
    database = list(range(1, len(clauses) + 1))
    active = set(database)
    content = dict(zip(database, clauses))
    checkpoints = [[content[i] for i in database]]
    chunks, steps, cost = [], [], 0

    def flush(final=False):
        nonlocal database, steps, cost
        mask = [i in active and (future[i] > 0 or (final and not content[i]))
                for i in database]
        chunks.append((steps, mask, cost))
        database = [i for i, keep in zip(database, mask) if keep]
        checkpoints.append([content[i] for i in database])
        steps, cost = [], 0

    for row in rows:
        if row[1] == 'd':
            active.difference_update(map(int, row[2:-1]))
            continue
        z = row.index('0')
        ident = int(row[0])
        clause, hints = list(map(int, row[1:z])), list(map(int, row[z + 1:-1]))
        indices = [database.index(i) for i in hints]
        weight = sum(i + 1 for i in indices)
        if steps and (cost + weight > budget or len(steps) >= 96):
            flush()
            indices = [database.index(i) for i in hints]
            weight = sum(i + 1 for i in indices)
        steps.append((clause, indices))
        cost += weight
        database.insert(0, ident)
        content[ident] = clause
        active.add(ident)
        future.subtract(hints)
    flush(final=True)
    assert checkpoints[-1] == [[]]
    out = ROOT / 'SchneewolfMath/Sat/W33Chunks'
    out.mkdir(parents=True, exist_ok=True)
    ns = 'namespace SchneewolfMath.Sat\n\n'
    end = '\nend SchneewolfMath.Sat\n'
    files = {}
    for i, db in enumerate(checkpoints):
        literal = ',\n  '.join(map(lean_clause, db))
        files[f'Db{i:03}.lean'] = ('import SchneewolfMath.Sat.Cnf\n\n' + ns +
                                 f'def w33Db{i:03} : Cnf := [\n  {literal}\n]\n' + end)
    for i, (proof, mask, weight) in enumerate(chunks):
        literal = ',\n  '.join(f'({lean_clause(c)}, {h})' for c, h in proof)
        flags = ', '.join('true' if b else 'false' for b in mask)
        files[f'Chunk{i:03}.lean'] = (
            'import SchneewolfMath.Sat.RupChecker\n' +
            f'import SchneewolfMath.Sat.W33Chunks.Db{i:03}\n' +
            f'import SchneewolfMath.Sat.W33Chunks.Db{i+1:03}\n\n' + ns +
            f'-- {len(proof)} additions; {weight} estimated lookup cells.\n' +
            f'def w33Steps{i:03} : RupProof := [\n  {literal}\n]\n\n' +
            f'def w33Keep{i:03} : List Bool := [{flags}]\n\n' +
            'set_option maxHeartbeats 0 in\n' +
            f'theorem w33Chunk{i:03} : w33Db{i+1:03}.Unsat → w33Db{i:03}.Unsat :=\n' +
            f'  checkRupChunk_sound w33Db{i:03} w33Steps{i:03} w33Keep{i:03}\n' +
            f'    w33Db{i+1:03} (by decide +kernel) (by decide +kernel)\n' + end)
    imports = ''.join(f'import SchneewolfMath.Sat.W33Chunks.Chunk{i:03}\n'
                      for i in range(len(chunks)))
    proof = f'  have h{len(chunks)} : w33Db{len(chunks):03}.Unsat := by\n'
    proof += f'    intro a ha\n    have h := ha [] (by simp [w33Db{len(chunks):03}])\n'
    proof += '    simpa [Clause.Holds] using h\n'
    for i in reversed(range(len(chunks))):
        proof += f'  have h{i} := w33Chunk{i:03} h{i+1}\n'
    proof += '  exact h0\n'
    files['Assembly.lean'] = imports + '\n' + ns + (
        'theorem w33Chunks_unsat : w33Db000.Unsat := by\n' + proof) + end
    for name, source in files.items():
        (out / name).write_text(source)
    manifest = dict(chunks=len(chunks), additions=sum(len(c[0]) for c in chunks),
                    budget=budget, max_lookup_cells=max(c[2] for c in chunks),
                    max_checkpoint_clauses=max(map(len, checkpoints)),
                    total_lookup_cells=sum(c[2] for c in chunks))
    (PROBLEM / 'receipts/w33-chunks-manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(json.dumps(manifest))
    return files


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--budget', type=int, default=400000)
    args = parser.parse_args()
    if args.budget <= 0:
        parser.error('budget must be positive')
    generate(args.budget)
