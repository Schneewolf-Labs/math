#!/usr/bin/env python3
"""Build local Lean modules in import order, with at most four compiler processes.

Lake 4.19 has no process-count flag. Each invocation here builds exactly one
module whose imports have already finished. Optional --profile records GNU
time -v results; use `lake clean` first for cold module profiles.
"""

import argparse
import hashlib
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import re
import signal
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


def process_tree_rss(pid):
    """Read per-process RSS for a build and descendants; disappearing PIDs are normal."""
    result = []
    todo = [pid]
    seen = set()
    while todo:
        child = todo.pop()
        if child in seen:
            continue
        seen.add(child)
        try:
            status = Path(f"/proc/{child}/status").read_text()
            match = re.search(r"^VmRSS:\s+(\d+) kB", status, re.MULTILINE)
            if match:
                result.append((child, int(match[1])))
            for task in Path(f"/proc/{child}/task").iterdir():
                todo.extend(map(int, (task / "children").read_text().split()))
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return result


def run_with_rss_guard(command, log, limit_kib):
    """Terminate an oversized compiler while allowing GNU time to write its report."""
    proc = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT)
    killed = set()
    while proc.poll() is None:
        for pid, rss in process_tree_rss(proc.pid):
            if rss > limit_kib and pid not in killed:
                log.write(f"\nRSS guard: PID {pid} reached {rss} KiB (limit {limit_kib})\n")
                log.flush()
                try:
                    os.kill(pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                killed.add(pid)
        time.sleep(0.1)
    return proc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", type=Path, help="record GNU-time data in a new directory")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--max-rss-mib", type=int, default=None,
                        help="fail if any module exceeds this peak RSS (requires --profile)")
    parser.add_argument("--enforce-rss", action="store_true",
                        help="stop compiler processes exceeding --max-rss-mib (Linux /proc)")
    parser.add_argument("--target", action="append", help="build only this module and its local imports")
    args = parser.parse_args()
    out = args.profile.resolve() if args.profile else None
    if args.enforce_rss and (args.max_rss_mib is None or out is None):
        parser.error("--enforce-rss requires --profile and --max-rss-mib")
    if args.max_rss_mib is not None and out is None:
        parser.error("--max-rss-mib requires --profile")
    if out is not None:
        out.mkdir(parents=True, exist_ok=False)
    os.chdir(ROOT)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    os.environ["LEAN_NUM_THREADS"] = "1"
    pending = local_modules()
    if args.target:
        selected = set()
        todo = list(args.target)
        while todo:
            module = todo.pop()
            if module not in pending:
                parser.error(f"unknown module: {module}")
            if module not in selected:
                selected.add(module)
                todo.extend(pending[module])
        pending = {m: deps for m, deps in pending.items() if m in selected}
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
                if args.enforce_rss:
                    proc = run_with_rss_guard(command, log, args.max_rss_mib * 1024)
                else:
                    proc = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
            output = log_path.read_text()
        else:
            proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            output = proc.stdout
        rss = None
        if out is not None:
            timing = Path(str(out / module) + ".time").read_text()
            rss = re.search(r"Maximum resident set size \(kbytes\): (\d+)", timing)
        source = ROOT / (module.replace(".", "/") + ".lean")
        source_hash = hashlib.sha256(source.read_bytes()).hexdigest() if source.exists() else None
        compiled = bool(re.search(r"(?:Built|Building) " + re.escape(module) + r"(?:\s|$)", output))
        return dict(module=module, rc=proc.returncode, rss_kib=int(rss[1]) if rss else None,
                    compiled=compiled, source_sha256=source_hash,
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
