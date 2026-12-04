#!/usr/bin/env python3
"""Regression checks for lossless grouping and safe resource-driven splitting."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from merge_bb4_modules import body, PREFIX

SCRIPT = Path(__file__).with_name('merge_bb4_modules.py')


class MergeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.original = self.root/'original'
        self.original.mkdir()
        self.sources = {}
        for part in ['Part000', 'Part001']:
            for suffix, dependency in [('DB', 'SchneewolfMath.BusyBeaver.BB4Check'),
                                       ('Tree000', PREFIX+part+'DB'), ('', PREFIX+part+'Tree000')]:
                name = part+suffix
                text = f'import {dependency}\nnamespace Test\ntheorem {name} : True := True.intro\nend Test\n'
                (self.original/(name+'.lean')).write_text(text)
                self.sources[PREFIX+name] = text
        self.assembly = self.root/'original.lean'
        self.assembly.write_text('import '+PREFIX+'Part000\nimport '+PREFIX+'Part001\n'
                                 'theorem finalResult : True := Test.Part001\n')
        self.profile = self.root/'profile.json'
        self.profile.write_text(json.dumps(dict(results=[dict(module=n, compiled=True, rc=0,
            source_sha256=hashlib.sha256(s.encode()).hexdigest(), wall_s=80)
            for n, s in self.sources.items()])))
        self.output = self.root/'merged'/'BB4'

    def run_merge(self, *extra):
        return subprocess.run([sys.executable, str(SCRIPT), '--input', str(self.original),
            '--assembly', str(self.assembly), '--profile', str(self.profile),
            '--output', str(self.output), *extra], capture_output=True, text=True)

    def assert_preserved(self):
        manifest = json.loads((self.output/'merged-manifest.json').read_text())
        members = [n for g in manifest['groups'] for n in g['members']]
        self.assertCountEqual(members, self.sources)
        for g in manifest['groups']:
            payload = ''.join(body(self.sources[n]) for n in g['members'])
            self.assertEqual(body((self.output/(g['name']+'.lean')).read_text()),
                             '\nset_option Elab.async false\n'+payload)
        self.assertEqual(body((self.output.parent/'BB4.lean').read_text()), body(self.assembly.read_text()))
        return manifest

    def test_merge_then_resource_split(self):
        result = self.run_merge()
        self.assertEqual(result.returncode, 0, result.stderr)
        before = self.assert_preserved()
        name = before['groups'][0]['name']
        result = self.run_merge('--split', name)
        self.assertEqual(result.returncode, 0, result.stderr)
        after = self.assert_preserved()
        self.assertEqual(len(after['groups']), len(before['groups'])+1)
        self.assertFalse((self.output/(name+'.lean')).exists())

    def test_stale_measurement_is_rejected(self):
        path = self.original/'Part000DB.lean'
        path.write_text(path.read_text()+'\n-- source differs from measured source\n')
        result = self.run_merge()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('Missing cold measurements', result.stderr)


if __name__ == '__main__':
    unittest.main()
