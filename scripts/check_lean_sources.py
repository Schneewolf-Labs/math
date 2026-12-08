#!/usr/bin/env python3
"""Source policy and explicit headline audit generation; no proof computation."""
import argparse
from pathlib import Path
import re

from lean_modules import ROOT, local_modules, source_files

BB4_HEADLINE = 'SchneewolfMath.BusyBeaver.bb4'
OFFLINE_HEADLINES = {BB4_HEADLINE} | {
    'SchneewolfMath.Sat.' + name for name in (
        'w33Chunks_unsat', 'w33_cnf_eq', 'w33_27_unsat', 'vdw3_3_upper', 'vdw3_3_least',
        'W3_3_spec', 'vdw3_3_ge', 'vdw3_3')} | {
    'SchneewolfMath.Graceful.' + name for name in (
        'chunks9_flatten', 'allParentArrays9_graceful', 'every_tree_graceful_le_9',
        'every_tree_graceful_le_N', 'allTrees_graceful', 'currentGracefulBound_proved')}

FORBIDDEN = re.compile(r'(?<!\w)(axiom|sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern)(?!\w)')
COMMENT_TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|/-|-/|--[^\n]*', re.S)
BLOCK_TOKEN = re.compile(r'/-|-/')
THEOREM = re.compile(r'\b(?:theorem|lemma)\s+([\w.\u00ab\u00bb]+)')
IDENTIFIER = re.compile(r'[\w]+(?:\.[\w]+)*')


def strip_comments(source):
    """Preserve newlines and strings, handling nested block comments."""
    output = []
    pos = 0
    while match := COMMENT_TOKEN.search(source, pos):
        output.append(source[pos:match.start()])
        token = match[0]
        pos = match.end()
        if token == '/-':
            depth = 1
            start = match.start()
            while depth and (end := BLOCK_TOKEN.search(source, pos)):
                depth += 1 if end[0] == '/-' else -1
                pos = end.end()
            if depth:
                pos = len(source)
            output.append('\n' * source[start:pos].count('\n') + ' ')
        elif token.startswith('--'):
            output.append(' ')
        else:
            output.append(token)
    output.append(source[pos:])
    return ''.join(output)


def violations(source):
    # Preserve the historical conservative sorry/admit scan, even in comments.
    raw = re.search(r'\b(sorry|admit)\b', source)
    if raw:
        return raw
    if not FORBIDDEN.search(source):
        return None
    return FORBIDDEN.search(strip_comments(source))


def read_headlines(path):
    names = [line.strip() for line in path.read_text().splitlines()
             if line.strip() and not line.lstrip().startswith('#')]
    if len(names) != len(set(names)) or not all(re.fullmatch(r'\w+(?:\.\w+)*', n) for n in names):
        raise SystemExit(f'ERROR: malformed or duplicate headline name in {path}')
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', type=Path, required=True)
    parser.add_argument('--ci', action='store_true', help='audit CI headlines; still scan ALL sources')
    args = parser.parse_args()
    files = source_files()
    declarations = set()
    for path in files:
        source = path.read_text()
        bad = violations(source)
        if bad:
            raise SystemExit(f'ERROR: forbidden Lean source token {bad[0]!r}: {path.relative_to(ROOT)}')
        declarations.update(n.rsplit('.', 1)[-1] for n in THEOREM.findall(source))
    full_names = read_headlines(ROOT / 'scripts/axiom_headlines.txt')
    ci_names = read_headlines(ROOT / 'scripts/axiom_headlines_ci.txt')
    if BB4_HEADLINE not in full_names:
        raise SystemExit('ERROR: full headline list must include bb4')
    if set(ci_names) != set(full_names) - OFFLINE_HEADLINES:
        raise SystemExit('ERROR: CI headlines must be exactly the full list minus bb4 and offline W(3,3)/graceful n=9 results')
    # Claim coverage always uses the FULL list, even when CI cannot compile bb4.
    covered = {n.rsplit('.', 1)[-1] for n in full_names}
    for claim in sorted((ROOT / 'problems').glob('*/claims/*.md')):
        code = ' '.join(re.findall(r'`+([^`]+)`+', claim.read_text()))
        mentioned = {n.rsplit('.', 1)[-1] for n in IDENTIFIER.findall(code)}
        missing = (mentioned & declarations) - covered
        if missing:
            raise SystemExit(f'ERROR: {claim.relative_to(ROOT)} references unaudited theorems: {sorted(missing)}')
    names = ci_names if args.ci else full_names
    modules = local_modules(ci=args.ci)
    imports = ['import Lean'] + ['import ' + name for name in modules]
    roots = ',\n    '.join('``' + n for n in names)
    args.emit.write_text('\n'.join(imports) + '''

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  -- Linear declaration census only: NEVER recursively collect for every constant.
  for (c, info) in env.constants.toList do
    unless info matches .axiomInfo _ do continue
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`SchneewolfMath).isPrefixOf mod || (`SchneewolfMathBB4).isPrefixOf mod then
      logError m!"custom axiom declared: {c}"
  let headlines : List Name := [
    ''' + roots + ''']
  for c in headlines do
    unless (env.find? c).any (fun info => info matches .thmInfo _) do
      logError m!"headline is not a theorem: {c}"
    let axs ← collectAxioms c
    let extra := axs.filter (fun a => !std.contains a)
    unless extra.isEmpty do
      logError m!"{c} depends on non-standard axioms: {extra.toList}"
    logInfo m!"{c}: {axs.toList}"
  logInfo m!"checked {headlines.length} explicit headline theorems"

''' + ('' if args.ci else '''#check @SchneewolfMath.BusyBeaver.bb4
#print axioms SchneewolfMath.BusyBeaver.bb4
'''))
    print(f'OK: source policy (ALL {len(files)} modules); claims covered by {len(full_names)} full headlines.')
    print(f"Emitted {'CI' if args.ci else 'full'} axiom check: {len(modules)} modules, {len(names)} headlines.")


if __name__ == '__main__':
    main()
