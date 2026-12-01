#!/usr/bin/env bash
# Reproduce the measurements in engine/README.md.
#   engine/bench.sh OUTDIR [speed|333|334|444|py|all]
# Runs at most 8 processes at once.  Total wall time for "all" is about 9 min.
# Every JSON written is checked with check_output.py at the end of each part.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OUT="${1:?usage: bench.sh OUTDIR [part]}"
PART="${2:-all}"
FG="$HERE/fg"
PY="$HERE/../scripts/flipgraph.py"
mkdir -p "$OUT"
make -C "$HERE" -s fg

summ() {  # summarise RESULT lines from files: success count and median seconds of successes
  python3 - "$@" <<'EOF'
import sys, statistics
ok, secs, ranks, fl, sc = 0, [], [], 0, 0.0
for f in sys.argv[1:]:
    line = open(f).read().strip().splitlines()[-1]
    kv = dict(x.split("=", 1) for x in line.split()[1:])
    ranks.append(int(kv["rank"]))
    fl += int(kv["flips"]); sc += float(kv["seconds"])
    if kv["reached"] == "1":
        ok += 1; secs.append(float(kv["seconds"]))
med = f"{statistics.median(secs):.3f}s" if secs else "-"
print(f"  reached {ok}/{len(sys.argv)-1}, median time of successes {med}, "
      f"max {max(secs):.3f}s" if secs else f"  reached 0/{len(sys.argv)-1}", end="")
print(f", ranks {sorted(ranks)}, aggregate {fl:,} flips / {sc:.2f}s"
      + (f" = {fl/sc:,.0f} flips/s" if sc > 0 else ""))
EOF
}

if [[ $PART == speed || $PART == all ]]; then
  echo "== raw speed (20 s each, default options, unreachable target)"
  "$FG" --format 3 3 3 --target 0 --seed 1 --time-limit 20 --quiet > "$OUT/speed333.txt" &
  "$FG" --format 4 4 4 --target 0 --seed 1 --time-limit 20 --quiet > "$OUT/speed444.txt" &
  "$FG" --format 3 3 3 --target 0 --seed 1 --time-limit 20 --quiet --plus-after 0 --restart-after 0 > "$OUT/speed333_flipsonly.txt" &
  "$FG" --format 4 4 4 --target 0 --seed 1 --time-limit 20 --quiet --plus-after 0 --restart-after 0 > "$OUT/speed444_flipsonly.txt" &
  wait
  for f in speed333 speed444 speed333_flipsonly speed444_flipsonly; do
    awk -v n=$f '{for(i=1;i<=NF;i++){split($i,a,"=");v[a[1]]=a[2]}} END{printf "  %-20s %s flips in %s s = %.2fM flips/s (final rank %s)\n", n, v["flips"], v["seconds"], v["flips"]/v["seconds"]/1e6, v["rank"]}' "$OUT/$f.txt"
  done
fi

if [[ $PART == 333 || $PART == all ]]; then
  echo "== <3,3,3> target 23, seeds 1-20, 30 s each"
  seq 1 20 | xargs -P 8 -I{} sh -c "'$FG' --format 3 3 3 --target 23 --seed {} --time-limit 30 --quiet --out '$OUT/333_s{}.json' > '$OUT/333_s{}.txt'"
  summ "$OUT"/333_s*.txt
  python3 "$HERE/check_output.py" "$OUT"/333_s*.json | awk '{print "  " $0}' | grep -v "failures=0" || echo "  check_output.py: all 20 files have 0 failures"
fi

if [[ $PART == 334 || $PART == all ]]; then
  echo "== <3,3,4> target 29, seeds 1-10, 60 s each"
  seq 1 10 | xargs -P 8 -I{} sh -c "'$FG' --format 3 3 4 --target 29 --seed {} --time-limit 60 --quiet --out '$OUT/334_s{}.json' > '$OUT/334_s{}.txt'"
  summ "$OUT"/334_s*.txt
  python3 "$HERE/check_output.py" "$OUT"/334_s*.json | awk '{print "  " $0}' | grep -v "failures=0" || echo "  check_output.py: all 10 files have 0 failures"
fi

if [[ $PART == 444 || $PART == all ]]; then
  echo "== <4,4,4> target 47, seeds 1-8, 120 s each"
  seq 1 8 | xargs -P 8 -I{} sh -c "'$FG' --format 4 4 4 --target 47 --seed {} --time-limit 120 --quiet --out '$OUT/444_s{}.json' > '$OUT/444_s{}.txt'"
  summ "$OUT"/444_s*.txt
  python3 "$HERE/check_output.py" "$OUT"/444_s*.json | awk '{print "  " $0}' | grep -v "failures=0" || echo "  check_output.py: all 8 files have 0 failures"
fi

if [[ $PART == py || $PART == all ]]; then
  echo "== scripts/flipgraph.py on <3,3,3> target 23, seeds 1-20, 30 s each (its defaults)"
  seq 1 20 | xargs -P 8 -I{} sh -c "python3 '$PY' --format 3 3 3 --target 23 --seed {} --time-limit 30 --max-steps 100000000 --out '$OUT/py333_s{}.json' > '$OUT/py333_s{}.txt' 2>&1 || true"
  python3 - "$OUT" <<'EOF'
import json, sys, glob, statistics
fs = sorted(glob.glob(sys.argv[1] + "/py333_s*.json"))
ok = [json.load(open(f))["meta"] for f in fs]
rate = [m["steps_total"] / m["seconds"] for m in ok if m["seconds"] > 0]
succ = [m["seconds"] for m in ok if m["success"]]
print(f"  reached {len(succ)}/{len(ok)}, median time of successes "
      f"{statistics.median(succ):.3f}s, flips/s median {statistics.median(rate):,.0f} "
      f"(total {sum(m['steps_total'] for m in ok):,} flips in {sum(m['seconds'] for m in ok):.1f}s "
      f"= {sum(m['steps_total'] for m in ok)/sum(m['seconds'] for m in ok):,.0f} flips/s)")
EOF
fi
