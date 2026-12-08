"""Regression checks for the CI boundary and the full-source proof policy."""

from contextlib import redirect_stdout
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_lean_sources as audit
import lean_modules as inventory


class GateScopeTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        for module in (audit, inventory):
            mocked = patch.object(module, 'ROOT', self.root)
            mocked.start()
            self.addCleanup(mocked.stop)
        self.write('SchneewolfMath.lean', 'import SchneewolfMath.BusyBeaver.BB4Hard\n')
        self.write('SchneewolfMathBB4.lean',
                   'import SchneewolfMath\nimport SchneewolfMath.BusyBeaver.BB4\n')
        self.write('SchneewolfMath/BusyBeaver/BB4Hard.lean', 'theorem m1_nonhalting := True.intro\n')
        self.write('SchneewolfMath/BusyBeaver/BB4.lean',
                   'import SchneewolfMath.BusyBeaver.BB4.Part000\ntheorem bb4 := True.intro\n')
        self.leaf = 'SchneewolfMath/BusyBeaver/BB4/Part000.lean'
        self.write(self.leaf, 'theorem bound := True.intro\n')
        self.full_names = [audit.BB4_HEADLINE, 'SchneewolfMath.BusyBeaver.BB4Hard.m1_nonhalting']
        self.write('scripts/axiom_headlines.txt', '\n'.join(self.full_names))
        self.write('scripts/axiom_headlines_ci.txt', self.full_names[1])
        self.write('problems/busy-beaver/claims/c4.md', '`bb4` and `m1_nonhalting` are verified.')

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def emit(self, ci=False):
        output = self.root / 'AxiomCheck.lean'
        argv = ['check_lean_sources.py', '--emit', str(output), *(['--ci'] if ci else [])]
        with patch('sys.argv', argv), redirect_stdout(io.StringIO()):
            audit.main()
        return output.read_text()

    def test_default_audits_full_root_leaves_and_bb4(self):
        check = self.emit()
        self.assertIn('import SchneewolfMathBB4\n', check)
        self.assertIn('import SchneewolfMath.BusyBeaver.BB4.Part000\n', check)
        self.assertIn('``' + audit.BB4_HEADLINE, check)
        self.assertIn('#print axioms ' + audit.BB4_HEADLINE, check)
        self.assertEqual(len(inventory.local_modules()), 5)

    def test_ci_excludes_only_full_build_and_bb4_audit(self):
        check = self.emit(ci=True)
        self.assertNotIn('import SchneewolfMathBB4\n', check)
        self.assertNotIn('import SchneewolfMath.BusyBeaver.BB4\n', check)
        self.assertNotIn('import SchneewolfMath.BusyBeaver.BB4.', check)
        self.assertNotIn(audit.BB4_HEADLINE, check)
        self.assertIn('``' + self.full_names[1], check)
        self.assertEqual(set(inventory.local_modules(ci=True)),
                         {'SchneewolfMath', 'SchneewolfMath.BusyBeaver.BB4Hard'})

    def test_ci_still_rejects_forbidden_tokens_in_excluded_sources(self):
        for filename in (self.leaf, 'SchneewolfMathBB4.lean'):
            original = (self.root / filename).read_text()
            for token in ('sorry', 'admit', 'axiom', 'native_decide', 'ofReduceBool', 'extern'):
                with self.subTest(filename=filename, token=token):
                    self.write(filename, original + '\n' + token + '\n')
                    with self.assertRaisesRegex(SystemExit, 'forbidden Lean source token'):
                        self.emit(ci=True)
            self.write(filename, original)

    def test_headline_lists_cannot_drift(self):
        for names in ('', '\n'.join(self.full_names), self.full_names[1] + '\nMissing.theorem'):
            with self.subTest(names=names):
                self.write('scripts/axiom_headlines_ci.txt', names)
                with self.assertRaisesRegex(SystemExit, 'exactly the full list minus bb4'):
                    self.emit(ci=True)

    def test_bb4_must_stay_in_full_list(self):
        self.write('scripts/axiom_headlines.txt', self.full_names[1])
        with self.assertRaisesRegex(SystemExit, 'full headline list must include bb4'):
            self.emit(ci=True)

    def test_ci_still_checks_claim_coverage(self):
        self.write('problems/busy-beaver/claims/c4.md', '`bb4` and `bound` are verified.')
        with self.assertRaisesRegex(SystemExit, 'unaudited theorems.*bound'):
            self.emit(ci=True)

    def test_w33_offline_boundary_and_headline_allowlist(self):
        self.write('SchneewolfMath/Sat/VdW3Encoding.lean',
                   'theorem encodeVdW3_3_sound := True.intro\n')
        self.write('SchneewolfMath/Sat/Certificates/W33.lean', 'def proofData := 0\n')
        self.write('SchneewolfMath/Sat/VdW3Upper.lean',
                   'import SchneewolfMath.Sat.Certificates.W33\ntheorem w33_27_unsat := True.intro\n')
        self.write('SchneewolfMath/Sat/VdW3.lean',
                   'import SchneewolfMath.Sat.VdW3Upper\ntheorem vdw3_3 := True.intro\n')
        self.write('SchneewolfMath/Sat/W33Chunks/Chunk000.lean',
                   'theorem chunk_sound := True.intro\n')
        new_names = ['SchneewolfMath.Sat.' + n for n in
                     ('encodeVdW3_3_sound', 'w33_27_unsat', 'vdw3_3')]
        self.write('scripts/axiom_headlines.txt', '\n'.join(self.full_names + new_names))
        self.write('scripts/axiom_headlines_ci.txt', '\n'.join([self.full_names[1], new_names[0]]))
        check = self.emit(ci=True)
        self.assertIn('import SchneewolfMath.Sat.VdW3Encoding\n', check)
        self.assertNotIn('import SchneewolfMath.Sat.VdW3Upper\n', check)
        self.assertNotIn('import SchneewolfMath.Sat.Certificates.W33\n', check)
        self.assertNotIn('``SchneewolfMath.Sat.vdw3_3', check)
        self.assertNotIn('import SchneewolfMath.Sat.W33Chunks.', check)
        full = self.emit()
        self.assertIn('``SchneewolfMath.Sat.vdw3_3', full)
        self.write('SchneewolfMath/Sat/VdW3Encoding.lean',
                   'import SchneewolfMath.Sat.VdW3Upper\n')
        with self.assertRaisesRegex(ValueError, 'imports full-only modules'):
            inventory.local_modules(ci=True)

    def test_ci_rejects_imports_that_would_pull_in_leaves(self):
        self.write('SchneewolfMath/BusyBeaver/BB4Hard.lean',
                   'import SchneewolfMath.BusyBeaver.BB4.Part000\n')
        with self.assertRaisesRegex(ValueError, 'imports full-only modules'):
            inventory.local_modules(ci=True)

    def test_graceful_nine_is_offline_but_eight_and_statement_stay_in_ci(self):
        self.write('SchneewolfMath/Graceful/Small8.lean',
                   'theorem every_tree_graceful_le_8 := True.intro\n')
        self.write('SchneewolfMath/Graceful/Statement.lean',
                   'def CurrentGracefulBound : Prop := True\n')
        self.write('SchneewolfMath/Graceful/Chunks8/Chunk000.lean', 'def cert8 := 0\n')
        self.write('SchneewolfMath/Graceful/Chunks9/Chunk000.lean', 'def cert9 := 0\n')
        self.write('SchneewolfMath/Graceful/Certificates9.lean',
                   'import SchneewolfMath.Graceful.Chunks9.Chunk000\n')
        self.write('SchneewolfMath/Graceful/Small.lean',
                   'import SchneewolfMath.Graceful.Certificates9\n'
                   'theorem every_tree_graceful_le_N := True.intro\n')
        lower = 'SchneewolfMath.Graceful.every_tree_graceful_le_8'
        upper = 'SchneewolfMath.Graceful.every_tree_graceful_le_N'
        self.write('scripts/axiom_headlines.txt', '\n'.join(self.full_names + [lower, upper]))
        self.write('scripts/axiom_headlines_ci.txt', '\n'.join([self.full_names[1], lower]))
        check = self.emit(ci=True)
        for name in ('Small8', 'Statement', 'Chunks8.Chunk000'):
            self.assertIn('import SchneewolfMath.Graceful.' + name + '\n', check)
        for name in ('Small', 'Certificates9', 'Chunks9.Chunk000'):
            self.assertNotIn('import SchneewolfMath.Graceful.' + name + '\n', check)
        self.assertNotIn('``' + upper, check)
        self.assertIn('``' + upper, self.emit())
        self.write('SchneewolfMath/Graceful/Chunks9/Chunk000.lean', 'axiom bad : False\n')
        with self.assertRaisesRegex(SystemExit, 'forbidden Lean source token'):
            self.emit(ci=True)
        self.write('SchneewolfMath/Graceful/Statement.lean',
                   'import SchneewolfMath.Graceful.Small\n')
        with self.assertRaisesRegex(ValueError, 'imports full-only modules'):
            inventory.local_modules(ci=True)


if __name__ == '__main__':
    unittest.main()
