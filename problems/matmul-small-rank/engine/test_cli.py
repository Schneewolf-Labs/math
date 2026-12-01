#!/usr/bin/env python3
"""CLI, deterministic-budget, rectangular-layout and independent-oracle checks."""
import copy
import json
import os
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
    binary = str(Path(os.environ.get("FG_BINARY", ENGINE / "fg")).resolve())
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
            assert result.returncode == 0, result.stderr
            assert RESULT.fullmatch(result.stdout.strip()), result.stdout
            assert not flips or data["meta"]["flips"] <= flips
            assert check_output.check(path) == 0
            return data

        first = run("repeat_a", (3, 3, 3), flips=100000)
        second = run("repeat_b", (3, 3, 3), flips=100000)
        for data in (first, second):
            data["meta"].pop("seconds")
            data["meta"].pop("argv")
            for item in data["meta"]["history"]:
                item.pop("seconds")
        assert first == second, "fixed-budget run is nondeterministic"
        assert first["meta"]["flips"] == 100000
        for dims in ((2, 2, 3), (2, 3, 3), (2, 3, 4), (3, 3, 4), (4, 4, 4), (1, 8, 8), (1, 1, 64), (9, 2, 2)):
            run("rect_" + "".join(map(str, dims)), dims)
        run("no_plus", (3, 3, 3), plus=0)
        run("frequent_plus", (3, 3, 4), plus=1)
        r7 = run("strassen", (2, 2, 2), target=7, flips=200000)
        assert r7["rank"] == 7
        for name, kwargs in (("zero_limits", {"flips": 0, "target": 27, "extra": ("--time-limit", "0")}),
                             ("tiny_time", {"extra": ("--time-limit", "0.000000001")}),
                             ("already_reached", {"target": 27})):
            data = run(name, (3, 3, 3), **kwargs)
            assert data["rank"] == 27 and data["meta"]["flips"] == 0
        run("singleton", (1, 1, 1), target=1)
        data = run("max_seed", (2, 2, 2), seed=2**64 - 1, target=8, flips=0)
        assert data["meta"]["seed"] == 2**64 - 1
        for args in (("--format", "0", "2", "2"), ("--format", "65", "2", "2"), ("--format", "9", "9", "1"),
                     ("--time-limit", "nan"), ("--time-limit", "-1"),
                     ("--max-flips", "18446744073709551616"), ("--seed", "-1"),
                     ("--target", "7junk"), ("--format", "2"), ("--unknown", "1")):
            result = subprocess.run([binary, *args], capture_output=True, timeout=5)
            assert result.returncode == 2, args
        # Main's metadata contract and configurable Codex search defaults.
        default = run("defaults", (2, 2, 2), target=8)
        meta = default["meta"]
        assert meta["restart_after"] == 0 and meta["plus_max"] == 1
        assert meta["path_limit"] == 1000000 and meta["check_every"] == 10000
        assert meta["success"] == meta["reached"] and meta["steps_total"] == meta["flips"]
        for key in ("history", "argv", "git_commit", "tool", "reductions", "restarts"):
            assert key in meta
        restarted = run("restart", (1, 2, 1), flips=35, plus=0,
                        extra=("--restart-after", "7", "--path-limit", "2"))
        assert restarted["meta"]["restarts"] == 4
        assert restarted["meta"]["path_resets"] > 0

        init = folder / "strassen.json"
        initialized = run("init", (2, 2, 2), target=7, extra=("--init", str(init)))
        assert initialized["terms"] == r7["terms"] and initialized["meta"]["flips"] == 0
        escaped = run("isolated", (2, 2, 2), flips=1000, extra=("--init", str(init)))
        assert escaped["meta"]["flips"] == 1000 and escaped["meta"]["isolated_escapes"] > 0
        restarted = run("restart_init", (2, 2, 2), flips=20, plus=0,
                        extra=("--init", str(init), "--restart-after", "1"))
        assert restarted["rank"] == 7 and restarted["meta"]["restarts"] == 19
        assert restarted["meta"]["isolated_escapes"] >= 1
        restarted = run("dead_end_no_plus", (2, 2, 2), flips=1000, plus=0)
        assert restarted["rank"] == 7 and restarted["meta"]["restarts"] > 0
        assert restarted["meta"]["flips"] == 1000

        # Invalid init must fail even when the target is already met, before --out is touched.
        bad = folder / "bad.json"
        sentinel = folder / "untouched.json"
        sentinel.write_text("unchanged")
        invalid = []
        for field, value in (("ring", "Z"), ("rank", 8), ("format", [2, 2, 3])):
            d = copy.deepcopy(r7); d[field] = value; invalid.append(json.dumps(d))
        for value in (2, -1, 0.5, True, "1"):
            d = copy.deepcopy(r7); d["terms"][0]["U"][0][0] = value
            invalid.append(json.dumps(d))
        d = copy.deepcopy(r7); d["terms"][0]["W"][0][0] ^= 1
        invalid.append(json.dumps(d))
        d = copy.deepcopy(r7); d["terms"][0]["W"] = [[0]]
        invalid.append(json.dumps(d))
        invalid.extend(("", "{", '{"format"', '{"format":', json.dumps(r7) + "trailing",
                        json.dumps(r7).replace('"rank": 7', '"rank": 7, "rank": 7'),
                        json.dumps(r7).replace('"rank": 7', '"rank": 07'),
                        json.dumps(r7) + "\x00", "[" * 70 + "]" * 70))
        for content in invalid:
            bad.write_text(content)
            result = subprocess.run([binary, "--format", "2", "2", "2", "--target", "8",
                                     "--seed", "1", "--init", str(bad), "--out", str(sentinel)],
                                    capture_output=True, timeout=5)
            assert result.returncode == 2, (content, result.stderr)
            assert sentinel.read_text() == "unchanged"
        # Reordered fields, escaped schema keys, and arbitrary metadata are valid JSON.
        d = {"meta": {"nested": [True, None, -1.5e-3, {"text": "quoted \" string"}]},
             **{key: r7[key] for key in ("terms", "ring", "rank", "format")}}
        bad.write_text(json.dumps(d).replace('"format"', '"\\u0066ormat"'))
        loaded = run("escaped_keys", (2, 2, 2), target=7, extra=("--init", str(bad)))
        assert loaded["terms"] == r7["terms"]
        d = copy.deepcopy(r7); d["terms"][0]["W"][0][0] ^= 1
        bad.write_text(json.dumps(d))
        result = subprocess.run([sys.executable, str(ENGINE / "check_output.py"), str(bad)],
                                capture_output=True, timeout=5)
        assert result.returncode == 1, "independent checker accepted corruption"
    print("CLI/oracle tests PASSED (determinism, limits, rectangular/bit-63 formats, init, restarts, dead ends)")


if __name__ == "__main__":
    main()
