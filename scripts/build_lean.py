#!/usr/bin/env python3
"""Build local Lean modules in import order, with at most four compiler processes.

Lake 4.19 has no process-count flag. Each invocation here builds exactly one
module whose imports have already finished. Optional --profile records GNU
time -v results; use `lake clean` first for cold module profiles.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]


def local_modules():
    files = [ROOT / "SchneewolfMath.lean", *sorted((ROOT / "SchneewolfMath").rglob("*.lean"))]
    sources = {str(f.relative_to(ROOT).with_suffix("")).replace(os.sep, "."): f for f in files}
    deps = {}
    for name, file in sources.items():
        # All repository imports are ordinary single-line Lean 4.19 imports.
        imports = re.findall(r"^import\s+([^\n]+)", file.read_text(), re.MULTILINE)
        deps[name] = {m for line in imports for m in line.split("--", 1)[0].split() if m in sources}
    return deps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", type=Path, help="record GNU-time data in a new directory")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--max-rss-mib", type=int, default=None,
                        help="fail if any module exceeds this peak RSS (requires --profile)")
    args = parser.parse_args()
    out = args.profile.resolve() if args.profile else None
    if args.max_rss_mib is not None and out is None:
        parser.error("--max-rss-mib requires --profile")
    if out is not None:
        out.mkdir(parents=True, exist_ok=False)
    os.chdir(ROOT)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    os.environ["LEAN_NUM_THREADS"] = "1"
    pending = local_modules()
    done = set()
    results = []
    start = time.monotonic()

    def build(module):
        tick = time.monotonic()
        # The + forces a module target, including for the library root name.
        command = ["lake", "build", "+" + module]
        if out is not None:
            command = ["/usr/bin/time", "-v", "-o", str(out / module) + ".time", *command]
            # Preserve diagnostics even if the supervisor is interrupted.
            log_path = Path(str(out / module) + ".log")
            with log_path.open("w") as log:
                proc = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
            output = log_path.read_text()
        else:
            proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            output = proc.stdout
        rss = None
        if out is not None:
            timing = Path(str(out / module) + ".time").read_text()
            rss = re.search(r"Maximum resident set size \(kbytes\): (\d+)", timing)
        return dict(module=module, rc=proc.returncode, rss_kib=int(rss[1]) if rss else None,
                    wall_s=round(time.monotonic() - tick, 2), output=output)

    failed = False
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while pending or running:
            ready = sorted(m for m, deps in pending.items() if deps <= done)
            if not failed:
                for module in ready[:args.jobs - len(running)]:
                    del pending[module]
                    running[pool.submit(build, module)] = module
            if not running:
                if pending and not failed:
                    raise RuntimeError(f"Unresolved import dependencies: {pending}")
                break
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                module = running.pop(future)
                result = future.result()
                output = result.pop("output")
                results.append(result)
                if out is not None:
                    print(json.dumps(result), flush=True)
                if out is None or result["rc"]:
                    print(output, end="", flush=True)
                if result["rc"]:
                    failed = True
                else:
                    done.add(module)
            if out is not None:
                (out / "results.json").write_text(json.dumps(
                    dict(wall_s=round(time.monotonic() - start, 2), jobs=args.jobs,
                         complete=not pending and not running and not failed,
                         results=sorted(results, key=lambda r: r["module"])), indent=2) + "\n")
    over = [r for r in results if args.max_rss_mib is not None and
            (r["rss_kib"] is None or r["rss_kib"] > args.max_rss_mib * 1024)]
    if over:
        print("RSS limit exceeded: " + ", ".join(r["module"] for r in over), flush=True)
    print(f"Total module build wall time: {time.monotonic() - start:.2f} s", flush=True)
    raise SystemExit(int(failed or bool(over)))


if __name__ == "__main__":
    main()
