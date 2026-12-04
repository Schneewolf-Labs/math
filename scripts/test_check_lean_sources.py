#!/usr/bin/env python3
import unittest
from check_lean_sources import violations, strip_comments


class SourcePolicyTests(unittest.TestCase):
    def test_rejects_shortcuts_and_direct_references(self):
        for source in [
            'private\naxiom bad : False', '@[simp] axiom bad : False',
            'theorem bad : False := by sorry', 'by admit',
            'by native_decide', 'exact Lean.ofReduceBool _ _',
            'exact Lean.ofReduceNat _ _', 'exact sorryAx _ true',
            '@[implemented_by compiled] def proof := True.intro',
            '@[extern "foo"] opaque foreign : Nat', 'Lean.«ofReduceBool»',
            '/- outer /- inner -/ -/ axiom bad : False',
            '/- "unterminated quote -/ axiom bad : False',
        ]:
            with self.subTest(source=source):
                self.assertIsNotNone(violations(source))

    def test_comments_and_identifier_boundaries(self):
        for source in [
            '/- no native_decide; /- or axiom -/ -/ theorem ok : True := True.intro',
            '-- axiom x : False\ntheorem ok : True := True.intro',
            'def externalName := 0', 'def my_axiom_name := 0',
        ]:
            with self.subTest(source=source):
                self.assertIsNone(violations(source))

    def test_strings_do_not_start_comments(self):
        self.assertIsNotNone(violations('def s := "--"\naxiom bad : False'))
        self.assertEqual(strip_comments('def s := "/-" -- gone\n0'), 'def s := "/-"  \n0')

    def test_historical_admission_scan_in_comments(self):
        self.assertIsNotNone(violations('-- sorry'))
        self.assertIsNotNone(violations('/- admit -/'))


if __name__ == '__main__':
    unittest.main()
