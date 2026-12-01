#!/usr/bin/env bash
# Detached batch: <3,3,4> target 29 over seeds 1..48 (plus transitions, L = 5000),
# 20 in parallel, 900 s per seed; then try to lift every rank-29 result to Z.
# Launch:  setsid nohup scripts/run_334_batch.sh > runs/batch334/batch.log 2>&1 < /dev/null &
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="$HERE/../runs/batch334"
mkdir -p "$OUT"
cd "$HERE"
start=$(date +%s)
echo "start $(date -Is) commit $(git rev-parse --short HEAD)"
seq 1 48 | xargs -P 20 -I{} sh -c '
  python3 flipgraph.py --format 3 3 4 --target 29 --seed {} --plus-after 5000 \
    --max-steps 1000000000 --path-limit 1000000 --time-limit 900 --quiet \
    --out '"$OUT"'/f{}.json > '"$OUT"'/f{}.log 2>&1
  if grep -q "\"rank\": 29" '"$OUT"'/f{}.json; then
    python3 lift.py '"$OUT"'/f{}.json --out '"$OUT"'/z{}.json > '"$OUT"'/z{}.log 2>&1
  fi
  echo "seed {}: $(cut -c1-90 '"$OUT"'/f{}.log) | lift: $(cut -c1-60 '"$OUT"'/z{}.log 2>/dev/null)"'
rc=$?
echo "reached29=$(grep -l 'reached' "$OUT"/f*.log | wc -l) lifted=$(grep -l '^lifted' "$OUT"/z*.log 2>/dev/null | wc -l)"
echo "end $(date -Is) wall_seconds=$(( $(date +%s) - start ))"
echo "rc=$rc"
