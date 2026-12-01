#!/usr/bin/env python3
"""Run the brief's bounded measurements and independently check every output."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import time

ENGINE = Path(__file__).resolve().parent
ROOT = ENGINE.parents[2]
sys.dont_write_bytecode = True


def run_one(job, outdir):
    kind, dims, target, seed, seconds = job
    name = f"{kind}_{''.join(map(str, dims))}_s{seed}"
    output = outdir / f"{name}.json"
    if kind == "python":
        command = [sys.executable, str(ENGINE.parent / "scripts/flipgraph.py")]
        command += ["--max-steps", "1000000000", "--path-limit", "1000000"]
    else:
        command = [str(ENGINE / "fg"), "--max-flips", "10000000000"]
    command += ["--format", *map(str, dims), "--target", str(target), "--seed", str(seed),
                "--time-limit", str(seconds), "--plus-after", "5000", "--quiet", "--out", str(output)]
    start = time.monotonic()
    completed = subprocess.run(command, text=True, capture_output=True, timeout=seconds + 60,
                               env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    elapsed = time.monotonic() - start
    (outdir / f"{name}.log").write_text(completed.stdout + completed.stderr)
    if completed.returncode not in (0, 2):
        raise RuntimeError(f"{name}: exit {completed.returncode}: {completed.stderr}")
    check = subprocess.run([sys.executable, str(ENGINE / "check_output.py"), str(output)],
                           text=True, capture_output=True, check=True, timeout=30)
    (outdir / f"{name}.check").write_text(check.stdout + check.stderr)
    data = json.loads(output.read_text())
    meta = data["meta"]
    row = {"kind": kind, "format": dims, "target": target, "seed": seed,
           "limit": seconds, "rank": data["rank"], "reached": meta["success"],
           "flips": meta["flips"], "seconds": meta["seconds"], "process_seconds": elapsed,
           "flips_per_second": meta["flips"] / meta["seconds"],
           "brent_failures": 0, "command": command, "output": output.name,
           "sha256": hashlib.sha256(output.read_bytes()).hexdigest()}
    print(f"{name}: rank {row['rank']}, {row['seconds']:.6f}s, "
          f"{row['flips_per_second']:,.0f} flips/s; 0 failures", flush=True)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ENGINE / "measurements")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--only", choices=("raw", "native333", "native334", "native444", "python333"),
                        help="rerun one group and replace its rows in an existing summary")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    record = {"date_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
              "platform": platform.platform(), "python": platform.python_version(),
              "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
              "compiler": subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
              "binary_sha256": hashlib.sha256((ENGINE / "fg").read_bytes()).hexdigest(),
              "workers": args.workers, "plus_after": 5000, "runs": []}
    if args.only and (args.out / "summary.json").exists():
        record = json.loads((args.out / "summary.json").read_text())
    record["cpu"] = next((line.split(":", 1)[1].strip()
                          for line in Path("/proc/cpuinfo").read_text().splitlines()
                          if line.startswith("model name")), platform.processor())

    def store(row):
        record["runs"] = [r for r in record["runs"] if r["output"] != row["output"]]
        record["runs"].append(row)
        save()

    def save():
        (args.out / "summary.json").write_text(json.dumps(record, indent=2) + "\n")

    # Raw-throughput measurements run alone, for the full 20-second budget.
    if args.only in (None, "raw"):
        for dims in ((3, 3, 3), (4, 4, 4)):
            store(run_one(("raw", dims, 0, 1, 20), args.out))
    groups = {
        "native333": [("native", (3, 3, 3), 23, s, 30) for s in range(1, 21)],
        "native334": [("native", (3, 3, 4), 29, s, 60) for s in range(1, 11)],
        "native444": [("native", (4, 4, 4), 47, s, 120) for s in range(1, 4)],
        "python333": [("python", (3, 3, 3), 23, s, 30) for s in range(1, 21)],
    }
    for group, jobs in groups.items():
        if args.only not in (None, group):
            continue
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            for row in pool.map(lambda job: run_one(job, args.out), jobs):
                store(row)
    for kind, dims, target, _, _ in [jobs[0] for jobs in groups.values()]:
        rows = [r for r in record["runs"] if r["kind"] == kind and tuple(r["format"]) == dims]
        if not rows:
            continue
        successes = [r["seconds"] for r in rows if r["reached"]]
        print(f"{kind} {dims} -> {target}: {len(successes)}/{len(rows)}; "
              f"median success seconds {statistics.median(successes) if successes else 'N/A'}; "
              f"best rank {min(r['rank'] for r in rows)}; "
              f"median flips/s {statistics.median(r['flips_per_second'] for r in rows):,.0f}")


if __name__ == "__main__":
    main()
