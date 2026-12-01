#!/usr/bin/env python3
"""Offline tests for import_fmm.py (embedded Maple snippets, no network)."""
import bz2
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

import import_fmm
import scheme_io

# Strassen, verbatim from https://fmm.univ-lille.fr/2x2x2_tensor.mpl.bz2 (catalogue
# layout: Triad([X like A, Y like B, Z like C declared p x n, i.e. W^T])).
HEADER = """A:=Matrix(2, 2, [[A_1_1,A_1_2],[A_2_1,A_2_2]]):
B:=Matrix(2, 2, [[B_1_1,B_1_2],[B_2_1,B_2_2]]):
C:=Matrix(2, 2, [[C_1_1,C_1_2],[C_2_1,C_2_2]]):
"""
STRASSEN = [
    ([[1, 0], [0, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]]),
    ([[0, 1], [0, -1]], [[0, 0], [1, 1]], [[1, 0], [0, 0]]),
    ([[-1, 0], [1, 0]], [[1, 1], [0, 0]], [[0, 0], [0, 1]]),
    ([[1, 1], [0, 0]], [[0, 0], [0, 1]], [[-1, 0], [1, 0]]),
    ([[1, 0], [0, 0]], [[0, 1], [0, -1]], [[0, 0], [1, 1]]),
    ([[0, 0], [0, 1]], [[-1, 0], [1, 0]], [[1, 1], [0, 0]]),
    ([[0, 0], [1, 1]], [[1, 0], [0, 0]], [[0, 1], [0, -1]]),
]
TRAILER = ("map(expand,A.B-add(LinearAlgebra:-Trace(LinearAlgebra:-Transpose(op([1,i,1,1],"
           "Tensor)).A)*LinearAlgebra:-Trace(LinearAlgebra:-Transpose(op([1,i,1,2],Tensor)).B)"
           "*LinearAlgebra:-Transpose(op([1,i,1,3],Tensor)),i=1..7));\n")


def mat(M):
    return "Matrix(%d, %d, [%s])" % (len(M), len(M[0]),
                                    ",".join("[" + ",".join(map(str, r)) + "]" for r in M))


def maple(triads, header=HEADER):
    body = ", ".join("Triad([%s, %s, %s])" % tuple(map(mat, t)) for t in triads)
    return header + "Tensor:=TriadSet([" + body + "]):\n" + TRAILER


def T(M):
    return [list(r) for r in zip(*M)]


class ImportTests(unittest.TestCase):
    def run_main(self, text, *extra, compress=True):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / "in.mpl.bz2"
            src.write_bytes(bz2.compress(text.encode()) if compress else text.encode())
            out, out_int = Path(d) / "o.json", Path(d) / "oi.json"
            buf, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(err):
                rc = import_fmm.main(["2x2x2", "--file", str(src), "--out", str(out),
                                      "--out-int", str(out_int), *extra])
            res = json.loads(out.read_text()) if out.exists() else None
            ires = json.loads(out_int.read_text()) if out_int.exists() else None
            return rc, res, ires, buf.getvalue() + err.getvalue()

    def test_parse(self):
        decl, triads = import_fmm.parse_maple(maple(STRASSEN))
        self.assertEqual(decl, {"A": (2, 2), "B": (2, 2), "C": (2, 2)})
        self.assertEqual(len(triads), 7)
        self.assertEqual(triads[1][0][2], [[0, 1], [0, -1]])
        # rationals, parentheses and whitespace
        p = import_fmm.Parser(import_fmm.tokenize("[ -1/2, 3/(1+2), - -4, 2*3/9 ]"))
        self.assertEqual([str(x) for x in p.list_of(p.expr)], ["-1/2", "1", "4", "2/3"])

    def test_strassen_converts_with_transposed_C(self):
        rc, res, ires, log = self.run_main(maple(STRASSEN), compress=False)
        self.assertEqual(rc, 0, log)
        self.assertIn("C transposed", res["meta"]["convention"])
        self.assertEqual(res["ring"], "F2")
        self.assertEqual(res["meta"]["reduced_from"], "Z")
        self.assertEqual(res["rank"], 7)
        self.assertEqual(len(res["meta"]["sha256"]), 64)
        self.assertEqual(scheme_io.brent_failures(res["terms"], 2, 2, 2, modulus=2), [])
        self.assertEqual(ires["ring"], "Z")
        self.assertEqual(scheme_io.brent_failures(ires["terms"], 2, 2, 2), [])
        self.assertEqual(ires["terms"][1]["W"], T(STRASSEN[1][2]))

    def test_detects_C_as_given(self):
        given = [(U, V, T(Z)) for U, V, Z in STRASSEN]
        rc, res, _, log = self.run_main(maple(given))
        self.assertEqual(rc, 0, log)
        self.assertIn("C as given", res["meta"]["convention"])

    def test_cyclic_variants_square(self):
        # For square formats the cyclic variants also pass (cyclic symmetry of
        # <n,n,n>), but only tier 1 (as given / transposed) decides the convention.
        decl, triads = import_fmm.parse_maple(maple(STRASSEN))
        name, _, report = import_fmm.detect_convention(triads, 2, 2, 2)
        self.assertIn("C transposed", name)
        self.assertNotIn("cyclic-1: (U,V,W)=(Y,Z,X^T)", report)   # tier 2 not needed
        rot = [(V, Z, U) for U, V, Z in STRASSEN]   # file stored rotated
        _, triads = import_fmm.parse_maple(maple(rot))
        name, _, _ = import_fmm.detect_convention(triads, 2, 2, 2)
        self.assertIn("C transposed", name)          # still a valid scheme

    def test_ambiguous_fails(self):
        # Identity-like fake where both tier-1 candidates pass (symmetric Z) is
        # impossible for a genuine 2x2x2 rank-r scheme, so monkeypatch the check.
        orig = import_fmm.scheme_io.brent_failures
        import_fmm.scheme_io.brent_failures = lambda *a, **k: []
        try:
            _, triads = import_fmm.parse_maple(maple(STRASSEN))
            with self.assertRaisesRegex(import_fmm.ImportError_, "ambiguous"):
                import_fmm.detect_convention(triads, 2, 2, 2)
        finally:
            import_fmm.scheme_io.brent_failures = orig

    def test_refuses_half(self):
        t = [list(x) for x in STRASSEN]
        t[0] = ([[2, 0], [0, 2]], t[0][1], [["1/2", 0], [0, "1/2"]])
        rc, res, ires, log = self.run_main(maple(t))
        self.assertIn("PASS", log)                  # exact over Q is fine
        self.assertEqual(rc, import_fmm.EXIT_NOT_MOD2)
        self.assertIn("not reducible mod 2", log)
        self.assertIsNone(res)
        self.assertIsNone(ires)

    def test_odd_denominator_reduces_from_Q(self):
        t = [list(x) for x in STRASSEN]
        t[0] = ([[3, 0], [0, 3]], t[0][1], [["1/3", 0], [0, "1/3"]])
        rc, res, ires, log = self.run_main(maple(t))
        self.assertEqual(rc, 0, log)
        self.assertEqual(res["meta"]["reduced_from"], "Q")
        self.assertIsNone(ires)                     # not integral: no Int output
        self.assertEqual(scheme_io.brent_failures(res["terms"], 2, 2, 2, modulus=2), [])

    def test_rejects_corrupted_coefficient(self):
        # -1 -> 1 still passes mod 2 but must fail the exact check over Q.
        t = [list(x) for x in STRASSEN]
        t[1] = ([[0, 1], [0, 1]], t[1][1], t[1][2])
        rc, res, _, log = self.run_main(maple(t))
        self.assertEqual(rc, import_fmm.EXIT_FAIL)
        self.assertIn("no convention", log)
        self.assertIsNone(res)

    def test_rejects_malformed(self):
        cases = {
            "symbol": maple(STRASSEN).replace("[[0,1],[0,-1]]", "[[0,1],[0,-l]]", 1),
            "ragged": maple(STRASSEN).replace("[[0,1],[0,-1]]", "[[0,1],[0]]", 1),
            "garbage": maple(STRASSEN).replace("[[0,1],[0,-1]]", "[[0,1],[0,-1$]]", 1),
            "shape": maple(STRASSEN).replace("C:=Matrix(2, 2", "C:=Matrix(2, 3", 1),
            "no tensor": HEADER,
        }
        for name, text in cases.items():
            with self.subTest(name):
                rc, res, _, log = self.run_main(text)
                self.assertEqual(rc, import_fmm.EXIT_FAIL, log)
                self.assertIsNone(res)

    def test_param_substitution(self):
        text = maple(STRASSEN).replace("[[0,1],[0,-1]]", "[[0,1],[0,-l]]", 1)
        rc, res, _, log = self.run_main(text, "--param", "l=1")
        self.assertEqual(rc, 0, log)
        self.assertEqual(res["meta"]["params"], {"l": "1"})


if __name__ == "__main__":
    unittest.main()
