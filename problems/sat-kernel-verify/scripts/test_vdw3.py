"""Independent CNF/witness checks and exact certificate regeneration."""
from itertools import combinations
from pathlib import Path
import unittest

from generate_vdw3 import vdw33
from lrat_to_lean import emit, emit_cnf, read_cnf, read_lrat

PROBLEM = Path(__file__).resolve().parents[1]
ROOT = PROBLEM.parents[1]
WITNESS = [3, 2, 3, 2, 2, 3, 3, 1, 2, 2, 1, 2, 1,
           3, 3, 1, 1, 3, 3, 1, 2, 1, 2, 2, 1, 2]


class ThreeColorTests(unittest.TestCase):
    def test_generator_against_increasing_triples(self):
        for n in [*range(10), 26, 27]:
            expected = {tuple(3 * i + c + 1 for c in range(3)) for i in range(n)}
            for a, b, d in combinations(range(n), 3):
                if a + d == 2 * b:
                    for c in range(3):
                        expected.add(tuple(-(3 * i + c + 1) for i in (a, b, d)))
            actual = vdw33(n)
            with self.subTest(n=n):
                self.assertEqual(set(map(tuple, actual)), expected)
                self.assertEqual(len(actual), len(expected))

    def test_witness_and_lower_cnf(self):
        self.assertEqual(len(WITNESS), 26)
        self.assertTrue(all(c in (1, 2, 3) for c in WITNESS))
        for a, b, c in combinations(range(26), 3):
            if a + c == 2 * b:
                self.assertFalse(WITNESS[a] == WITNESS[b] == WITNESS[c])
        variables, clauses = read_cnf(PROBLEM / 'certificates/w33_26.cnf')
        self.assertEqual((variables, clauses), (78, vdw33(26)))
        for clause in clauses:
            self.assertTrue(any((WITNESS[(abs(lit) - 1) // 3] ==
                                 (abs(lit) - 1) % 3 + 1) == (lit > 0) for lit in clause))

    def test_exact_upper_and_reproducible_literal(self):
        cnf = PROBLEM / 'certificates/w33_27.cnf'
        lrat = PROBLEM / 'certificates/w33_27.lrat'
        variables, clauses = read_cnf(cnf)
        self.assertEqual((variables, clauses), (81, vdw33(27)))
        self.assertEqual(len(clauses), 534)
        self.assertEqual(len(read_lrat(lrat, variables, clauses)), 7634)
        self.assertEqual(emit_cnf(cnf, 'w33'),
                         (ROOT / 'SchneewolfMath/Sat/Certificates/W33Input.lean').read_text())
        self.assertEqual(emit(cnf, lrat, 'w33', 'SchneewolfMath.Sat.Certificates.W33Input'),
                         (ROOT / 'SchneewolfMath/Sat/Certificates/W33.lean').read_text())


if __name__ == '__main__':
    unittest.main()
