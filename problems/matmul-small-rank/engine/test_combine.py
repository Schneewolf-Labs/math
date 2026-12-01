#!/usr/bin/env python3
"""Independent Brent checks for all direct-sum axes and rectangular tensors."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import combine
import check_output
import scheme_io

ENGINE = Path(__file__).resolve().parent


def standard(n, m, p):
    bits = [(1 << (i*m+k), 1 << (k*p+j), 1 << (i*p+j))
            for i in range(n) for k in range(m) for j in range(p)]
    return {"format": [n, m, p], "rank": n*m*p, "ring": "F2",
            "terms": scheme_io.bits_to_terms(bits, n, m, p)}


class CompositionTests(unittest.TestCase):
    def test_all_sum_axes(self):
        for axis, left, right, dims in (
            ("n", (2, 2, 3), (3, 2, 3), [5, 2, 3]),
            ("m", (2, 2, 5), (2, 3, 5), [2, 5, 5]),
            ("p", (2, 3, 2), (2, 3, 3), [2, 3, 5]),
        ):
            with self.subTest(axis=axis):
                a, b = standard(*left), standard(*right)
                before = copy.deepcopy((a, b))
                out = combine.direct_sum(a, b, axis)
                self.assertEqual(out["format"], dims)
                self.assertEqual(out["rank"], a["rank"] + b["rank"])
                self.assertEqual(scheme_io.brent_failures(out["terms"], *dims, modulus=2), [])
                self.assertEqual((a, b), before)

    def test_strassen_tensor_and_sums(self):
        a = scheme_io.load(ENGINE.parent / "runs/2x2x2_r7_f2.json")
        out = combine.tensor(a, a)
        self.assertEqual((out["format"], out["rank"]), ([4, 4, 4], 49))
        self.assertEqual(scheme_io.brent_failures(out["terms"], 4, 4, 4, modulus=2), [])
        for axis, dims in (("n", [4, 2, 2]), ("m", [2, 4, 2]), ("p", [2, 2, 4])):
            out = combine.direct_sum(a, a, axis)
            self.assertEqual((out["format"], out["rank"]), (dims, 14))

    def test_rectangular_tensor(self):
        a, b = standard(1, 2, 3), standard(2, 3, 1)
        out = combine.tensor(a, b)
        self.assertEqual((out["format"], out["rank"]), ([2, 6, 3], 36))
        self.assertEqual(scheme_io.brent_failures(out["terms"], 2, 6, 3, modulus=2), [])

    def test_rejection(self):
        with self.assertRaises(ValueError):
            combine.direct_sum(standard(2, 2, 2), standard(3, 2, 3), "n")
        bad = standard(2, 2, 2)
        bad["terms"][0]["U"][0][1] ^= 1
        for op in (combine.tensor, lambda a, b: combine.direct_sum(a, b, "m")):
            with self.assertRaises(ValueError):
                op(bad, standard(2, 2, 2))

    def test_cli_and_init(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            a, b, out, resumed = (directory / name for name in ("a.json", "b.json", "out.json", "resumed.json"))
            scheme_io.dump(standard(2, 2, 5), a)
            scheme_io.dump(standard(2, 3, 5), b)
            subprocess.run([sys.executable, str(ENGINE / "combine.py"), "direct-sum", "--axis", "m",
                            str(a), str(b), "--out", str(out)], check=True, timeout=10)
            self.assertEqual(check_output.check(out), 0)
            subprocess.run([str(ENGINE / "fg"), "--format", "2", "5", "5", "--target", "50",
                            "--seed", "1", "--init", str(out), "--out", str(resumed), "--quiet"],
                           check=True, timeout=10)
            self.assertEqual(json.loads(out.read_text())["terms"], json.loads(resumed.read_text())["terms"])
            self.assertEqual(check_output.check(resumed), 0)
            source = ENGINE.parent / "runs/2x2x2_r7_f2.json"
            subprocess.run([sys.executable, str(ENGINE / "combine.py"), "tensor", str(source), str(source),
                            "--out", str(out)], check=True, timeout=10)
            self.assertEqual(check_output.check(out), 0)


if __name__ == "__main__":
    unittest.main()
