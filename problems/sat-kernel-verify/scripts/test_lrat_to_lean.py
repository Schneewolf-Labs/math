"""Emitter boundary tests; Lean independently validates every emitted proof."""
from pathlib import Path
from itertools import combinations
import tempfile
import unittest

from lrat_to_lean import emit, read_cnf, read_lrat
from generate_vdw import vdw23, vdw24


class EmitterTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.cnf = Path(self.temp.name) / "test.cnf"
        self.lrat = Path(self.temp.name) / "test.lrat"
        self.cnf.write_text("p cnf 1 2\n1 0\n-1 0\n")

    def parse(self, text):
        self.lrat.write_text(text)
        variables, clauses = read_cnf(self.cnf)
        return read_lrat(self.lrat, variables, clauses)

    def test_index_translation(self):
        self.assertEqual(self.parse("3 1 0 1 0\n4 0 3 2 0\n"),
                         [([1], [0]), ([], [0, 2])])

    def test_reject_unsupported_or_broken_proofs(self):
        for text in ["3 0 -1 0\n", "3 0 4 0\n", "3 0 0 0\n",
                     "3 1 0 1 0\n", "3 0 1 2 0\n4 0 1 2 0\n",
                     "2 d 1 0\n3 0 1 2 0\n", "3 2 0 1 0\n",
                     "2 0 1 2 0\n", "3 0 1 2\n"]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.parse(text)

    def test_deletion_preserves_retained_indices(self):
        self.assertEqual(self.parse("3 1 0 1 0\n3 d 1 0\n4 0 3 2 0\n"),
                         [([1], [0]), ([], [0, 2])])

    def test_dimacs_validation(self):
        for text in ["p cnf 1 1\n2 0\n", "p cnf 1 1\n1\n",
                     "p cnf 1 2\n1 0\n", "1 0\n", "p cnf -1 0\n"]:
            self.cnf.write_text(text)
            with self.subTest(text=text), self.assertRaises(ValueError):
                read_cnf(self.cnf)

    def test_embedded_php_is_reproducible(self):
        problem = Path(__file__).resolve().parents[1]
        root = problem.parents[1]
        actual = emit(problem / "certificates/php43.cnf",
                      problem / "certificates/php43.lrat", "php")
        self.assertEqual(actual, (root / "SchneewolfMath/Sat/Certificates/Php43.lean").read_text())

    def test_embedded_vdw_is_reproducible(self):
        problem = Path(__file__).resolve().parents[1]
        root = problem.parents[1]
        actual = emit(problem / "certificates/vdw9.cnf",
                      problem / "certificates/vdw9.lrat", "vdw9")
        self.assertEqual(actual, (root / "SchneewolfMath/Sat/Certificates/VdW9.lean").read_text())

    def test_vdw_generator_matches_all_increasing_triples(self):
        for n in range(10):
            expected = set()
            for a, b, c in combinations(range(1, n + 1), 3):
                if a + c == 2 * b:
                    expected.update([(a, b, c), (-a, -b, -c)])
            actual = vdw23(n)
            with self.subTest(n=n):
                self.assertEqual(set(map(tuple, actual)), expected)
                self.assertEqual(len(actual), len(expected))

    def test_vdw4_generator_matches_all_increasing_quadruples(self):
        for n in [*range(12), 34, 35]:
            expected = set()
            for a, b, c, d in combinations(range(1, n + 1), 4):
                if b - a == c - b == d - c:
                    expected.update([(a, b, c, d), (-a, -b, -c, -d)])
            actual = vdw24(n)
            with self.subTest(n=n):
                self.assertEqual(set(map(tuple, actual)), expected)
                self.assertEqual(len(actual), len(expected))

    def test_embedded_vdw35_is_reproducible(self):
        problem = Path(__file__).resolve().parents[1]
        root = problem.parents[1]
        cnf = problem / "certificates/vdw_35_4.cnf"
        lrat = problem / "certificates/vdw_35_4.lrat"
        variables, clauses = read_cnf(cnf)
        self.assertEqual((variables, clauses), (35, vdw24(35)))
        self.assertEqual(len(read_lrat(lrat, variables, clauses)), 477)
        actual = emit(cnf, lrat, "vdw35")
        self.assertEqual(actual, (root / "SchneewolfMath/Sat/Certificates/VdW35.lean").read_text())

    def test_lower_witness_satisfies_vdw34(self):
        problem = Path(__file__).resolve().parents[1]
        variables, clauses = read_cnf(problem / "certificates/vdw_34_4.cnf")
        self.assertEqual((variables, clauses), (34, vdw24(34)))
        bits = "1010001110100100011101101000111011"
        self.assertEqual(len(bits), variables)
        for clause in clauses:
            self.assertTrue(any((bits[abs(lit) - 1] == "1") == (lit > 0)
                                for lit in clause))


if __name__ == "__main__":
    unittest.main()
