#!/usr/bin/env python3
"""Coalesce generated Lean modules without changing any declaration body.

Imports are remapped; namespaces, definitions, theorem statements, and proofs
are copied byte-for-byte. Groups stay within a TNF prefix to avoid introducing
long import chains through unrelated machines. This is an untrusted packager;
every resulting module must be compiled and the full axiom gate must pass.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re

PREFIX = 'SchneewolfMath.BusyBeaver.BB4.'


def body(source):
    return re.sub(r'^import [^\n]+\n', '', source, flags=re.M)


def topological(names, dependencies):
    pending = set(names)
    result = []
    while pending:
        ready = sorted(n for n in pending if not dependencies[n] & pending)
        if not ready:
            raise ValueError('Import cycle: ' + repr(sorted(pending)))
        result.extend(ready)
        pending.difference_update(ready)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, required=True)
    parser.add_argument('--assembly', type=Path, required=True)
    parser.add_argument('--profile', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--work-seconds', type=float, default=180)
    parser.add_argument('--max-bytes', type=int, default=1500000)
    parser.add_argument('--split', action='append', default=[])
    args = parser.parse_args()
    assert args.input.resolve() != args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    sources = {PREFIX + f.stem: f.read_text() for f in args.input.glob('*.lean')}
    deps = {n: set(re.findall(r'^import (\S+)', s, re.M)) for n, s in sources.items()}
    hashes = {n: hashlib.sha256(s.encode()).hexdigest() for n, s in sources.items()}
    costs = {}
    profiles = [args.profile] if args.profile.is_file() else sorted(args.profile.glob('*/results.json'))
    for f in profiles:
        for r in json.loads(f.read_text())['results']:
            if r['rc'] == 0 and r.get('compiled') and hashes.get(r['module']) == r.get('source_sha256'):
                costs[r['module']] = r['wall_s']
    missing = set(sources) - costs.keys()
    if missing:
        raise ValueError('Missing cold measurements: ' + repr(sorted(missing)))
    sizes = {n: len(body(s).encode()) for n, s in sources.items()}
    groups = []

    def add(name, members):
        if members:
            groups.append(dict(name=name, members=topological(members, deps)))

    def chunks(members):
        result = []
        current = []
        seconds = size = 0
        for n in topological(members, deps):
            if current and (seconds + costs[n] > args.work_seconds or size + sizes[n] > args.max_bytes):
                result.append(current)
                current = []
                seconds = size = 0
            current.append(n)
            seconds += costs[n]
            size += sizes[n]
        if current:
            result.append(current)
        return result

    if args.split:
        manifest = json.loads((args.output / 'merged-manifest.json').read_text())
        groups = manifest['groups']
        for name in args.split:
            i = next(i for i, g in enumerate(groups) if g['name'] == name)
            members = groups[i]['members']
            if len(members) < 2:
                raise ValueError('Cannot split an original module: ' + name)
            k = len(members) // 2
            groups[i:i+1] = [dict(name=name+'A', members=members[:k]),
                             dict(name=name+'B', members=members[k:])]
    else:
        parts = defaultdict(list)
        for name in sources:
            part = re.match(r'Part\d{3}', name.removeprefix(PREFIX))
            assert part, name
            parts[part[0]].append(name)
        small = []
        for part, names in sorted(parts.items()):
            if sum(costs[n] for n in names) <= 60 and sum(sizes[n] for n in names) <= args.max_bytes:
                # Entire independent prefixes can share a file without creating
                # import chains through other prefixes.
                small.extend(names)
                continue
            certs = [n for n in names if re.fullmatch(part+r'Cert\d+', n.removeprefix(PREFIX))]
            for i, ns in enumerate(chunks(certs)):
                add(part+f'MergedCert{i:03d}', ns)
            large = defaultdict(list)
            for n in names:
                m = re.fullmatch(part+r'(C\d+)(Data|Check\d+|Done)', n.removeprefix(PREFIX))
                if m:
                    large[m[1]].append(n)
            for cert, ns in sorted(large.items()):
                for i, group in enumerate(chunks(ns)):
                    add(part+cert+f'Merged{i:03d}', group)
            trees = [n for n in names if re.fullmatch(part+r'Tree\d+', n.removeprefix(PREFIX))]
            tree_groups = chunks(trees)
            assert tree_groups
            tree_groups[0].insert(0, PREFIX+part+'DB')
            joins = [n for n in names if re.fullmatch(part+r'Join\d+', n.removeprefix(PREFIX))]
            if not joins:
                assert len(tree_groups) == 1
                tree_groups[0].append(PREFIX+part)
            for i, ns in enumerate(tree_groups):
                add(part+f'MergedTree{i:03d}', ns)
            if joins:
                join_groups = chunks(joins)
                join_groups[-1].append(PREFIX+part)
                for i, ns in enumerate(join_groups):
                    add(part+f'MergedJoin{i:03d}', ns)
        # Pack each small independent component as an indivisible unit.
        small_parts = defaultdict(list)
        for n in small:
            small_parts[re.match(r'Part\d{3}', n.removeprefix(PREFIX))[0]].append(n)
        batch = []
        work = size = 0
        i = 0
        for ns in small_parts.values():
            w, s = sum(costs[n] for n in ns), sum(sizes[n] for n in ns)
            if batch and (work+w > args.work_seconds or size+s > args.max_bytes):
                add(f'MergedSmall{i:03d}', batch)
                i += 1
                batch = []
                work = size = 0
            batch.extend(ns)
            work += w
            size += s
        add(f'MergedSmall{i:03d}', batch)
    owner = {n: PREFIX+g['name'] for g in groups for n in g['members']}
    assert len(owner) == sum(len(g['members']) for g in groups) == len(sources)
    assert owner.keys() == sources.keys()
    group_deps = {}
    for g in groups:
        name = PREFIX+g['name']
        imports = {owner.get(d, d) for n in g['members'] for d in deps[n]} - {name}
        group_deps[name] = imports
        payload = ''.join(body(sources[n]) for n in g['members'])
        result = ''.join('import '+d+'\n' for d in sorted(imports))
        result += '\nset_option Elab.async false\n' + payload
        (args.output / (g['name']+'.lean')).write_text(result)
        g.update(estimated_work_s=round(sum(costs[n] for n in g['members']), 2),
                 bytes=len(result.encode()), payload_sha256=hashlib.sha256(payload.encode()).hexdigest())
    topological(group_deps, group_deps)
    expected = {g['name'] for g in groups}
    for f in args.output.glob('*.lean'):
        if f.stem not in expected:
            f.unlink()
    assembly = args.assembly.read_text()
    assembly = re.sub(r'^import (\S+)\n', lambda m: 'import '+owner.get(m[1], m[1])+'\n', assembly, flags=re.M)
    seen = set()
    assembly = ''.join(line for line in assembly.splitlines(keepends=True)
                       if not line.startswith('import ') or (line not in seen and not seen.add(line)))
    assert body(assembly) == body(args.assembly.read_text())
    (args.output.parent / 'BB4.lean').write_text(assembly)
    manifest = dict(original_modules=len(sources), merged_modules=len(groups),
                    work_seconds=args.work_seconds, max_bytes=args.max_bytes,
                    original_sha256=hashes, groups=groups)
    (args.output / 'merged-manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(json.dumps(dict(original_modules=len(sources)+1, merged_modules=len(groups)+1,
                         largest_source_bytes=max(g['bytes'] for g in groups))), flush=True)


if __name__ == '__main__':
    main()
