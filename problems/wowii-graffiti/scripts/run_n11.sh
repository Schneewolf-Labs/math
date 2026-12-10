#!/bin/bash
# Exhaustive n=11 sweep: geng res/mod split into 20 parts, one wowii_check per part.
# Usage: scripts/run_n11.sh  (from problems/wowii-graffiti); outputs in results/n11/
G=${GENG:-/home/nbeerbower/opt/nauty2_9_3/geng}
P=${PARTS:-20}
cd "$(dirname "$0")/.."
for i in $(seq 0 $((P-1))); do
  ( $G -cq 11 $i/$P | scripts/wowii_check > results/n11/viol_$i.txt 2> results/n11/summary_$i.txt; echo "exit $? $(date -Is)" > results/n11/done_$i.txt ) &
done
wait
