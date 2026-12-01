#!/usr/bin/env python3
"""CLI, deterministic-budget, rectangular-layout and independent-oracle checks."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import check_output

ENGINE = Path(__file__).resolve().parent
RESULT = re.compile(r"RESULT format=\d+x\d+x\d+ rank=\d+ target=\d+ reached=[01] "
                    r"flips=\d+ seconds=\d+\.\d+")


def main():
    binary = str(ENGINE / "fg")
    (ENGINE / "scratch").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ENGINE / "scratch") as directory:
        folder = Path(directory)

        def run(name, dims, target=0, seed=1, flips=10000, plus=5000, extra=()):
            path = folder / f"{name}.json"
            result = subprocess.run([binary, "--format", *map(str, dims), "--target", str(target),
                                     "--seed", str(seed), "--max-flips", str(flips),
                                     "--plus-after", str(plus), "--out", str(path), "--quiet", *extra],
                                    text=True, capture_output=True, timeout=20)
            data = json.loads(path.read_text())
            assert result.returncode == (0 if data["meta"]["reached"] else 2), result.stderr
            assert RESULT.fullmatch(result.stdout.strip()), result.stdout
            assert data["meta"]["flips"] <= flips
            assert check_output.check(path)
            return data

        first = run("repeat_a", (3, 3, 3), flips=100000)
        second = run("repeat_b", (3, 3, 3), flips=100000)
        first["meta"].pop("seconds")
        second["meta"].pop("seconds")
        assert first == second, "fixed-budget run is nondeterministic"
        assert first["meta"]["flips"] == 100000
        for dims in ((2, 2, 3), (2, 3, 3), (2, 3, 4), (3, 3, 4), (4, 4, 4), (1, 8, 8)):
            run("rect_" + "".join(map(str, dims)), dims)
        run("no_plus", (3, 3, 3), plus=0)
        run("frequent_plus", (3, 3, 4), plus=1)
        r7 = run("strassen", (2, 2, 2), target=7, flips=200000)
        assert r7["rank"] == 7
        for name, kwargs in (("zero_flips", {"flips": 0}),
                             ("zero_time", {"extra": ("--time-limit", "0")}),
                             ("already_reached", {"target": 27})):
            data = run(name, (3, 3, 3), **kwargs)
            assert data["rank"] == 27 and data["meta"]["flips"] == 0
        run("singleton", (1, 1, 1), target=1)
        data = run("max_seed", (2, 2, 2), seed=2**64 - 1, flips=0)
        assert data["meta"]["seed"] == 2**64 - 1
        for args in (("--format", "0", "2", "2"), ("--format", "9", "2", "2"),
                     ("--time-limit", "nan"), ("--time-limit", "-1"),
                     ("--max-flips", "18446744073709551616"), ("--seed", "-1"),
                     ("--target", "7junk"), ("--format", "2"), ("--unknown", "1")):
            result = subprocess.run([binary, *args], capture_output=True, timeout=5)
            assert result.returncode == 1, args
        bad = folder / "bad.json"
        r7["terms"][0]["W"][0][0] ^= 1
        bad.write_text(json.dumps(r7))
        result = subprocess.run([sys.executable, str(ENGINE / "check_output.py"), str(bad)],
                                capture_output=True, timeout=5)
        assert result.returncode == 1, "independent checker accepted corruption"
    print("CLI/oracle tests PASSED (determinism, limits, rectangular/bit-63 formats, invalid input)")


if __name__ == "__main__":
    main()
