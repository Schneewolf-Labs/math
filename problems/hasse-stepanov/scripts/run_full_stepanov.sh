#!/usr/bin/env bash
cd "$(dirname "$0")/.."  # problems/hasse-stepanov
# Usage: setsid nohup scripts/run_full_stepanov.sh > stepanov_full.log 2>&1 < /dev/null &
start=$(date +%s)
python3 scripts/stepanov_toy.py
rc=$?
echo "wall_seconds=$(( $(date +%s) - start ))"
echo "rc=$rc"
