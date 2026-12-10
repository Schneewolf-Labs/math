#!/usr/bin/env bash
# Checks problems/wowii-graffiti/lean/Wowii399c.lean. Run from the repo root.
# Exits 0 only if: the file compiles with no errors, no forbidden token occurs outside
# comments, and `#print axioms` lists only propext, Classical.choice, Quot.sound.
set -u
export PATH="$HOME/.elan/bin:$PATH"
FILE="$(pwd)/problems/wowii-graffiti/lean/Wowii399c.lean"
PROJ=/home/nbeerbower/Projects/grh-corollaries
[ -f "$FILE" ] || { echo "missing $FILE (run from repo root)"; exit 1; }

# 1. forbidden tokens outside comments (strip -- line comments and /- ... -/ block comments)
STRIPPED="$(python3 -I - "$FILE" <<'EOF'
import re, sys
s = open(sys.argv[1]).read()
out, i, depth = [], 0, 0
while i < len(s):
    if s.startswith('/-', i):
        depth += 1; i += 2; continue
    if depth and s.startswith('-/', i):
        depth -= 1; i += 2; continue
    if depth:
        i += 1; continue
    if s.startswith('--', i):
        j = s.find('\n', i); i = len(s) if j < 0 else j; continue
    out.append(s[i]); i += 1
print(''.join(out))
EOF
)" || { echo "comment stripping failed"; exit 1; }
BAD=0
for tok in sorry admit native_decide implemented_by extern unsafe axiom opaque debug.skipKernelTC; do
  if printf '%s\n' "$STRIPPED" | grep -qP "(?<![\w.])\Q$tok\E(?![\w])"; then
    echo "forbidden token: $tok"; BAD=1
  fi
done
[ $BAD -eq 0 ] || exit 1

# 2. compile
OUT="$(cd "$PROJ" && timeout 590 lake env lean "$FILE" 2>&1)"; RC=$?
if [ $RC -ne 0 ] || printf '%s\n' "$OUT" | grep -q ": error"; then
  printf '%s\n' "$OUT"; echo "compile failed (rc=$RC)"; exit 1
fi
if printf '%s\n' "$OUT" | grep -q "declaration uses 'sorry'\|declaration uses \`sorry\`"; then
  printf '%s\n' "$OUT"; echo "sorry used"; exit 1
fi

# 3. axioms
AX="$(printf '%s\n' "$OUT" | tr '\n' ' ' | grep -o "'SimpleGraph.conjecture399c_false' depends on axioms: \[[^]]*\]")"
[ -n "$AX" ] || { printf '%s\n' "$OUT"; echo "axioms line not found"; exit 1; }
echo "$AX"
LIST="$(printf '%s' "$AX" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | sed 's/^ *//;s/ *$//')"
while read -r a; do
  [ -z "$a" ] && continue
  case "$a" in propext|Classical.choice|Quot.sound) ;; *) echo "disallowed axiom: $a"; exit 1;; esac
done <<< "$LIST"
echo "CHECK OK"
