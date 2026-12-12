#!/usr/bin/env bash
# Run from the repository root. No files are written by this checker.
set -euo pipefail
exec python3 - "$PWD/problems/wowii-graffiti/lean/Wowii399c.lean" <<'PY'
import os
from pathlib import Path
import re
import subprocess
import sys
import time

source = Path(sys.argv[1]).resolve(strict=True)
text = source.read_text()

# Strip Lean line comments and nested block comments, respecting string literals.
code = []
i = 0
level = 0
string = False
while i < len(text):
    if level:
        if text.startswith('/-', i):
            level += 1
            i += 2
        elif text.startswith('-/', i):
            level -= 1
            i += 2
        else:
            code.append('\n' if text[i] == '\n' else ' ')
            i += 1
    elif string:
        code.append(text[i])
        if text[i] == '\\' and i + 1 < len(text):
            code.append(text[i + 1])
            i += 2
        else:
            if text[i] == '"':
                string = False
            i += 1
    elif text.startswith('--', i):
        end = text.find('\n', i)
        i = len(text) if end < 0 else end
        code.append(' ')
    elif text.startswith('/-', i):
        level = 1
        i += 2
        code.append(' ')
    else:
        string = text[i] == '"'
        code.append(text[i])
        i += 1

forbidden = (
    'sorry', 'admit', 'native_decide', 'implemented_by', 'extern',
    'unsafe', 'axiom', 'opaque', 'debug.skipKernelTC',
)
pattern = r'\b(?:' + '|'.join(map(re.escape, forbidden)) + r')\b'
found = re.findall(pattern, ''.join(code))
if found:
    sys.exit('CHECK FAILED: forbidden tokens: ' + ', '.join(sorted(set(found))))
if level or string:
    sys.exit('CHECK FAILED: unterminated comment or string')
if ''.join(code).strip().splitlines()[-1].strip() != '#print axioms conjecture399c_false':
    sys.exit('CHECK FAILED: missing final axiom audit')

env = os.environ.copy()
env['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + env.get('PATH', '')
start = time.monotonic()
result = subprocess.run(
    ['lake', 'env', 'lean', str(source)],
    cwd=os.path.expanduser(os.environ.get('MATHLIB_PROJECT', '~/Projects/grh-corollaries')),  # any project with a built Mathlib
    env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
)
elapsed = time.monotonic() - start
if result.returncode:
    print(result.stdout, end='')
    sys.exit(f'CHECK FAILED: Lean exited {result.returncode} ({elapsed:.2f}s)')
if re.search(r'\berror\b', result.stdout, re.IGNORECASE):
    print(result.stdout, end='')
    sys.exit('CHECK FAILED: error in Lean output')

matches = re.findall(
    r"^'conjecture399c_false' depends on axioms:\s*\[([^\]]*)\]",
    result.stdout, re.MULTILINE,
)
if len(matches) != 1:
    print(result.stdout, end='')
    sys.exit('CHECK FAILED: expected exactly one axiom audit')
axioms = {s.strip() for s in matches[0].split(',') if s.strip()}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
if not axioms <= allowed:
    sys.exit('CHECK FAILED: unexpected axioms: ' + ', '.join(sorted(axioms - allowed)))
if elapsed >= 600:
    sys.exit(f'CHECK FAILED: compile exceeded ten minutes ({elapsed:.2f}s)')
print("'conjecture399c_false' depends on axioms: [" + ', '.join(s.strip() for s in matches[0].split(',')) + ']')
print(f'Compile time: {elapsed:.2f}s')
print('CHECK OK')
PY
