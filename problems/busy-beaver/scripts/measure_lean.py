#!/usr/bin/env python3
"""Profile every module cold, with imports built first and four workers at most.

First run `lake clean`. Then run a shell wrapper DETACHED, for example:
    python3 problems/busy-beaver/scripts/measure_lean.py /tmp/bb3-profile
    echo rc=$?
Launch the wrapper with `setsid nohup bash WRAPPER > LOG 2>&1 < /dev/null &`.
The default 3300 MiB ceiling is below 3.5 decimal GB. Additional arguments are
passed to scripts/build_lean.py (for example --jobs 1 or --max-rss-mib 3000).
"""
import subprocess
import sys
from pathlib import Path

if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("usage: measure_lean.py OUTPUT_DIRECTORY [--jobs 1..4] [--max-rss-mib N]")
    root = Path(__file__).resolve().parents[3]
    raise SystemExit(subprocess.call([
        sys.executable, str(root / "scripts/build_lean.py"),
        "--profile", sys.argv[1], "--max-rss-mib", "3300", *sys.argv[2:],
    ]))
