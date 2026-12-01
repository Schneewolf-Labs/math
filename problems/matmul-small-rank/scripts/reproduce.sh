#!/usr/bin/env bash
# Regenerate the committed schemes in runs/ and the Lean files from them.
# Each step: flip-graph search (F2) -> lift to Z (same support) -> Lean export.
# All runs are short (seconds). The <3,3,4> seed statistics come from the
# separate detached batch run_334_batch.sh.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RUNS="$HERE/../runs"
mkdir -p "$RUNS"
cd "$HERE"

search() {  # n m p target seed plus_after outname
  local n=$1 m=$2 p=$3 t=$4 s=$5 plus=$6 out=$7
  python3 flipgraph.py --format "$n" "$m" "$p" --target "$t" --seed "$s" \
    --max-steps 10000000 --path-limit 1000000 --plus-after "$plus" --check-every 10000 \
    --out "$RUNS/$out.json" 2>&1 | tee "$RUNS/$out.log"
}
lift() {  # in out
  python3 lift.py "$RUNS/$1.json" --out "$RUNS/$2.json" 2>&1 | tee "$RUNS/$2.log"
}

search 2 2 2 7  1 0    2x2x2_r7_f2
lift 2x2x2_r7_f2 2x2x2_r7_int
search 2 2 3 11 1 0    2x2x3_r11_f2
lift 2x2x3_r11_f2 2x2x3_r11_int
search 2 3 3 15 1 0    2x3x3_r15_f2
lift 2x3x3_r15_f2 2x3x3_r15_int
# <3,3,3>: seed 1 reaches 23 but does NOT lift (Z2->Z4 obstruction): exported as F2.
search 3 3 3 23 1 0    3x3x3_r23_f2
if lift 3x3x3_r23_f2 3x3x3_r23_seed1_int; then echo "unexpected: seed 1 lifted"; fi
# <3,3,3>: seed 3 reaches 23 and lifts: exported over Z.
search 3 3 3 23 3 0    3x3x3_r23_seed3_f2
lift 3x3x3_r23_seed3_f2 3x3x3_r23_int
# <2,3,4>: seed 1 with plus transitions (L = 5000, as in Arai et al. Sec. 6.1).
search 2 3 4 20 1 5000 2x3x4_r20_f2
lift 2x3x4_r20_f2 2x3x4_r20_int
# <3,3,4>: seed 27 with plus transitions (found by the run_334_batch.sh batch; ~6 s).
search 3 3 4 29 27 5000 3x3x4_r29_f2
lift 3x3x4_r29_f2 3x3x4_r29_int

for f in 2x2x2_r7_int 2x2x3_r11_int 2x3x3_r15_int 3x3x3_r23_f2 3x3x3_r23_int 2x3x4_r20_int 3x3x4_r29_int; do
  python3 to_lean.py "$RUNS/$f.json"
done
