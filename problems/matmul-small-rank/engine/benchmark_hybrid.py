#!/usr/bin/env python3
"""Requested hybrid trials, with a checked certificate and receipt for every seed."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import time

ENGINE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 9), default=4)
    parser.add_argument("--out", type=Path, default=ENGINE / "measurements/hybrid")
    args = parser.parse_args()
    folder = args.out.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    binary = ENGINE / "fg"
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ENGINE, text=True).strip()
    binary_hash = hashlib.sha256(binary.read_bytes()).hexdigest()

    def run(job):
        dims, target, seed, seconds, restart = job
        name = f"{'x'.join(map(str, dims))}_s{seed}"
        path = folder / f"{name}.json"
        command = [str(binary), "--format", *map(str, dims), "--target", str(target),
                   "--seed", str(seed), "--time-limit", str(seconds), "--max-flips", "0",
                   "--restart-after", str(restart), "--out", str(path), "--quiet"]
        start = time.monotonic()
        process = subprocess.run(command, cwd=ENGINE, text=True, capture_output=True, timeout=seconds + 30)
        elapsed = time.monotonic() - start
        (folder / f"{name}.log").write_text(process.stdout + process.stderr)
        if process.returncode:
            raise RuntimeError(f"{name}: exit {process.returncode}: {process.stderr}")
        check = subprocess.run([sys.executable, str(ENGINE / "check_output.py"), str(path)],
                               text=True, capture_output=True, timeout=30)
        (folder / f"{name}.check").write_text(check.stdout + check.stderr)
        if check.returncode:
            raise RuntimeError(f"{name}: certificate failed: {check.stdout} {check.stderr}")
        data = json.loads(path.read_text())
        assert data["meta"]["git_commit"] == commit[:len(data["meta"]["git_commit"]) ]
        receipt = {"name": name, "command": command, "format": dims, "target": target,
                   "seed": seed, "time_limit": seconds, "restart_after": restart,
                   "rank": data["rank"], "meta": data["meta"], "process_seconds": elapsed,
                   "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "brent_failures": 0}
        print(process.stdout.strip(), f"restarts={data['meta']['restarts']}; checked", flush=True)
        return receipt

    jobs = [((2, 5, 5), 40, seed, 60, 0) for seed in range(1, 4)]
    jobs += [((4, 4, 4), 47, seed, 120, 20000000) for seed in range(1, 5)]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        rows = list(pool.map(run, jobs))
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == binary_hash, "binary changed during trials"
    summary = {"engine_commit": commit, "binary_sha256": binary_hash, "workers": args.workers,
               "platform": platform.platform(), "runs": rows}
    (folder / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
