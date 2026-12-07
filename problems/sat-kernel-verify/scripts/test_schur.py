"""Offline Schur encoder/witness cross-checks; no upper-bound solver run."""
from itertools import combinations_with_replacement
import json
from pathlib import Path
import re
import unittest

from generate_schur import schur
from lrat_to_lean import emit_cnf, read_cnf

PROBLEM = Path(__file__).resolve().parents[1]
ROOT = PROBLEM.parents[1]


class SchurTests(unittest.TestCase):
    def test_encoder_matches_sums_with_repeated_summands(self):
        for n in [0, 1, 2, 3, 7, 44, 45]:
            expected = [[4 * (i - 1) + c for c in range(1, 5)] for i in range(1, n + 1)]
            for a, b in combinations_with_replacement(range(1, n + 1), 2):
                if a + b <= n:
                    for c in range(1, 5):
                        points = sorted({a, b, a + b})
                        expected.append([-((i - 1) * 4 + c) for i in points])
            with self.subTest(n=n):
                self.assertEqual(schur(n), expected)
                self.assertEqual(len(schur(n)), n + 4 * (n * n // 4))
        with self.assertRaises(ValueError):
            schur(-1)

    def test_committed_inputs(self):
        for n in [44, 45]:
            self.assertEqual(read_cnf(PROBLEM / f"certificates/schur{n}.cnf"), (4 * n, schur(n)))
        self.assertEqual(emit_cnf(PROBLEM / "certificates/schur45.cnf", "schur45"),
                         (ROOT / "SchneewolfMath/Sat/Certificates/Schur45Input.lean").read_text())

    def test_lower_witness_direct_and_cnf(self):
        colors = json.loads((PROBLEM / "certificates/schur44-colors.json").read_text())
        self.assertEqual(len(colors), 44)
        self.assertTrue(all(c in range(4) for c in colors))
        for a in range(1, 45):
            for b in range(1, 45 - a):
                self.assertFalse(colors[a - 1] == colors[b - 1] == colors[a + b - 1])
        for clause in schur(44):
            self.assertTrue(any((colors[(abs(lit) - 1) // 4] == (abs(lit) - 1) % 4)
                                == (lit > 0) for lit in clause))

    def test_lean_witness_matches_committed_colors(self):
        source = (ROOT / "SchneewolfMath/Sat/SchurLower.lean").read_text()
        colors = [3] * 44
        for positions, color in re.findall(r"^  \| ([\d |]+) => (\d)$", source, re.M):
            for position in positions.split(" | "):
                colors[int(position)] = int(color)
        self.assertEqual(colors, json.loads((PROBLEM / "certificates/schur44-colors.json").read_text()))


if __name__ == "__main__":
    unittest.main()
