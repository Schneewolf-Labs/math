#!/usr/bin/env python3
"""Emit small class-removal certificates; Lean recomputes every iso decision."""
import argparse
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--out', required=True, type=Path,
                    help='output Graceful directory (use a scratch checkout for Lean builds)')
parser.add_argument('--check', action='store_true', help='compare generated sources without writing')
args = parser.parse_args()
OUT = args.out / 'CanonicalStages'
if not args.check:
    OUT.mkdir(parents=True, exist_ok=True)

def write(path, text):
    if args.check:
        if not path.exists() or path.read_text() != text:
            raise SystemExit(f'generated source differs: {path}')
    else:
        path.write_text(text)

write(args.out / 'Canonical.lean',
      (ROOT / 'problems/graceful-trees/experiments/iso-enumeration/Canonical.lean').read_text())

def key(par):
    n = len(par) + 1
    adj = [[] for _ in range(n)]
    for i, p in enumerate(par, 1):
        adj[i].append(p)
        adj[p].append(i)
    def rooted(v, p):
        return '(' + ''.join(sorted(rooted(w, v) for w in adj[v] if w != p)) + ')'
    return min(rooted(v, -1) for v in range(n))

def term(par):
    s = 'ParentArray.root'
    for p in par:
        s = f'({s}.snoc {p})'
    return s

imports = []
proofs = []
for n in range(1, 8):
    rows = list(product(*(range(i) for i in range(1, n))))
    stages = []
    while rows:
        stages.append(rows)
        k = key(rows[0])
        rows = [p for p in rows[1:] if key(p) != k]
    stages.append([])
    data = 'import SchneewolfMath.Graceful.Canonical\n\nnamespace SchneewolfMath.Graceful\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
    for j, rows in enumerate(stages):
        data += f'def stage{n}_{j} : List (ParentArray {n}) := [\n  ' + ',\n  '.join(map(term, rows)) + ']\n\n'
    data += f'theorem stage{n}_start : allParentArrays {n} = stage{n}_0 := by decide +kernel\n'
    data += '\nend SchneewolfMath.Graceful\n'
    write(OUT / f'Data{n}.lean', data)
    imports.append(f'import SchneewolfMath.Graceful.CanonicalStages.Data{n}')
    for j, rows in enumerate(stages[:-1]):
        src = f'''import SchneewolfMath.Graceful.CanonicalStages.Data{n}

namespace SchneewolfMath.Graceful
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem stage{n}_{j}_filter :
    stage{n}_{j}.tail.filter (fun q => !isoTest {term(rows[0])} q) = stage{n}_{j+1} := by
  decide +kernel

theorem stage{n}_{j}_step (fuel : Nat) :
    classReps (fuel + 1) stage{n}_{j} = {term(rows[0])} :: classReps fuel stage{n}_{j+1} := by
  change {term(rows[0])} :: classReps fuel (stage{n}_{j}.tail.filter _) = _
  rw [stage{n}_{j}_filter]

end SchneewolfMath.Graceful
'''
        write(OUT / f'N{n}Step{j}.lean', src)
        imports.append(f'import SchneewolfMath.Graceful.CanonicalStages.N{n}Step{j}')
    steps = ', '.join(f'stage{n}_{j}_step' for j in range(len(stages)-1))
    length = len(stages)-1
    proofs.append(f'''theorem canonical_count_{n} : (canonicalArrays {n}).length = {length} := by
  rw [canonicalArrays, stage{n}_start]
  have hlen : stage{n}_0.length = {len(stages[0])} := by decide +kernel
  rw [hlen, {steps}]
  rfl
''')
write(OUT.parent / 'CanonicalCounts.lean', '\n'.join(imports) + '\n\nnamespace SchneewolfMath.Graceful\n\n' + '\n'.join(proofs) + '''
/-- A000055 for n=1..7; n=0 is the empty-array convention. -/
theorem canonical_counts_le_7 :
    (canonicalArrays 0).length = 1 ∧
    (canonicalArrays 1).length = 1 ∧
    (canonicalArrays 2).length = 1 ∧
    (canonicalArrays 3).length = 1 ∧
    (canonicalArrays 4).length = 2 ∧
    (canonicalArrays 5).length = 3 ∧
    (canonicalArrays 6).length = 6 ∧
    (canonicalArrays 7).length = 11 :=
  ⟨by decide +kernel, canonical_count_1, canonical_count_2, canonical_count_3,
    canonical_count_4, canonical_count_5, canonical_count_6, canonical_count_7⟩

end SchneewolfMath.Graceful
''')
print('Generated candidate count stages n=1..7; Lean validation is separate.')
