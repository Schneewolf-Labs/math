"""Checkpoint emission regression tests; Lean supplies the trusted validation."""
from contextlib import redirect_stdout
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import chunk_w33


class ChunkTests(unittest.TestCase):
    def generate_in(self, root, cnf, lrat, budget=400000):
        problem = root / 'problem'
        (problem / 'certificates').mkdir(parents=True)
        (problem / 'receipts').mkdir()
        (problem / 'certificates/w33_27.cnf').write_text(cnf)
        (problem / 'certificates/w33_27.lrat').write_text(lrat)
        with patch.object(chunk_w33, 'ROOT', root), \
                patch.object(chunk_w33, 'PROBLEM', problem), redirect_stdout(io.StringIO()):
            return chunk_w33.generate(budget)

    def test_deleted_clause_is_removed_at_checkpoint_and_hints_reindexed(self):
        with tempfile.TemporaryDirectory() as directory:
            files = self.generate_in(Path(directory), 'p cnf 1 2\n1 0\n-1 0\n',
                                     '3 1 0 1 0\n3 d 1 0\n4 0 3 2 0\n', budget=1)
        self.assertIn('[true, false, true]', files['Chunk000.lean'])
        self.assertIn('([], [0, 1])', files['Chunk001.lean'])
        self.assertIn('Cnf := [\n  []\n]', files['Db002.lean'])
        self.assertEqual(len(files), 6)

    def test_all_committed_checkpoints_are_reproducible(self):
        problem = chunk_w33.PROBLEM
        committed = chunk_w33.ROOT / 'SchneewolfMath/Sat/W33Chunks'
        with tempfile.TemporaryDirectory() as directory:
            files = self.generate_in(Path(directory),
                                     (problem / 'certificates/w33_27.cnf').read_text(),
                                     (problem / 'certificates/w33_27.lrat').read_text())
        self.assertEqual(set(files), {p.name for p in committed.glob('*.lean')})
        for name, source in files.items():
            self.assertEqual(source, (committed / name).read_text(), name)


if __name__ == '__main__':
    unittest.main()
