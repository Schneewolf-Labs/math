#!/usr/bin/env bash
# Seed survey: run flipgraph.py for seeds 1..NSEEDS, lift every scheme that
# reached the target, and print a summary.
#   batch.sh N M P TARGET PLUS_AFTER NSEEDS TIME_LIMIT JOBS OUTDIR
# Launch detached, e.g.:
#   setsid nohup scripts/batch.sh 3 3 3 23 0 48 300 4 runs/survey333 \
#     > runs/survey333.log 2>&1 < /dev/null &
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
n=$1 m=$2 p=$3 target=$4 plus=$5 nseeds=$6 tlim=$7 jobs=$8
mkdir -p "$9"; OUT="$(cd "$9" && pwd)"
cd "$HERE"
start=$(date +%s)
echo "start $(date -Is) commit $(git rev-parse --short HEAD) args: $*"
export n m p target plus tlim OUT
seq 1 "$nseeds" | xargs -P "$jobs" -I{} sh -c '
  python3 flipgraph.py --format $n $m $p --target $target --seed {} --plus-after $plus \
    --max-steps 1000000000 --path-limit 1000000 --time-limit $tlim --quiet \
    --out $OUT/f{}.json > $OUT/f{}.log 2>&1
  if grep -q "NOT reached" $OUT/f{}.log; then :; else
    python3 lift.py $OUT/f{}.json --out $OUT/z{}.json > $OUT/z{}.log 2>&1
  fi'
rc=$?
for f in $(ls "$OUT"/f*.log | sort -V); do
  s=$(basename "$f" .log); s=${s#f}
  lift=$(head -c 40 "$OUT/z$s.log" 2>/dev/null || true)
  echo "seed $s: $(sed -e 's/ -> .*//' "$f") | ${lift:-not attempted}"
done
echo "reached=$(grep -l '(target [0-9]*, reached)' "$OUT"/f*.log | wc -l)/$nseeds" \
     "lifted=$(grep -l '^lifted' "$OUT"/z*.log 2>/dev/null | wc -l)"
echo "end $(date -Is) wall_seconds=$(( $(date +%s) - start ))"
echo "rc=$rc"
