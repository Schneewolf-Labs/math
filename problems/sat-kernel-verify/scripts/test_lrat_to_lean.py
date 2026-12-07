"""Emitter boundary tests; Lean independently validates every emitted proof."""
from pathlib import Path
import tempfile
import unittest

from lrat_to_lean import emit, read_cnf, read_lrat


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


if __name__ == "__main__":
    unittest.main()
