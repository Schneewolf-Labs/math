"""Offline boundary/regeneration tests; the Lean kernel checks soundness."""
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cube_and_conquer import generate, instances, lean_sources, read_cubes
from lrat_to_lean import read_cnf

PROBLEM = Path(__file__).resolve().parents[1]
FIXTURE = PROBLEM / "certificates/vdw35_cubes"
LEAN = PROBLEM.parents[1] / "SchneewolfMath/Sat/VdW35Cubes"


class CubeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.base = self.root / "base.cnf"
        self.cubes = self.root / "cubes.txt"
        self.base.write_text("p cnf 1 2\n1 0\n-1 0\n")
        self.cubes.write_text("1 0\n-1 0\n")

    def test_cube_boundary(self):
        self.cubes.write_text("c cubes\n\n0\n1 1 0\n1 -1 0\n")
        self.assertEqual(read_cubes(self.cubes, 1), [[], [1, 1], [1, -1]])
        for bad in ["1", "0 1 0", "1 0 0", "2 0", "-2 0", "p cnf 1 1"]:
            self.cubes.write_text(bad)
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                read_cubes(self.cubes, 1)

    def test_cover_and_units_are_exact(self):
        variables, base = read_cnf(FIXTURE / "base.cnf")
        cubes = read_cubes(FIXTURE / "cubes.txt", variables)
        for name, clauses in instances(base, cubes):
            self.assertEqual(read_cnf(FIXTURE / (name + ".cnf")), (variables, clauses))
        self.assertEqual(dict(instances(base, cubes))["cover"],
                         [[-1, -2], [-1, 2], [1, -2], [1, 2]])
        self.assertEqual(len(dict(instances(base, cubes))["cover"]), 4)
        self.assertEqual(read_cnf(FIXTURE / "base.cnf"),
                         read_cnf(PROBLEM / "certificates/vdw_35_4.cnf"))

    def test_cover_semantics_including_missing_and_empty_cubes(self):
        def holds(lit, assignment):
            return assignment[abs(lit) - 1] == (lit > 0)
        complete = [[1, 2], [1, -2], [-1, 2], [-1, -2]]
        for cubes in [complete, complete[:-1], [], [[]], [[1, -1]], [[1], [-1], [1]]]:
            negated = dict(instances([], cubes))["cover"]
            for assignment in product([False, True], repeat=2):
                covered = any(all(holds(l, assignment) for l in c) for c in cubes)
                satisfies = all(any(holds(l, assignment) for l in c) for c in negated)
                self.assertEqual(covered, not satisfies)
        missing_cover = dict(instances([], complete[:-1]))["cover"]
        self.assertTrue(all(any(holds(l, (False, False)) for l in c) for c in missing_cover))

    def test_all_lean_sources_reproduce_offline(self):
        cubes = read_cubes(FIXTURE / "cubes.txt", 35)
        sources = lean_sources(FIXTURE, cubes, "vdw35Cubes", "SchneewolfMath.Sat.VdW35Cubes")
        self.assertEqual(set(sources), {p.name for p in LEAN.glob("*.lean")})
        for name, source in sources.items():
            self.assertEqual(source, (LEAN / name).read_text(), name)

    def test_validation_is_independent_of_original_refutation(self):
        root = PROBLEM.parents[1]
        seen, todo = set(), ["SchneewolfMath.Sat.VdW4Cubes"]
        while todo:
            module = todo.pop()
            if module in seen:
                continue
            seen.add(module)
            source = root / (module.replace(".", "/") + ".lean")
            todo.extend(re.findall(r"^import (SchneewolfMath\S+)$", source.read_text(), re.M))
        self.assertFalse(seen & {"SchneewolfMath.Sat.VdW4Upper", "SchneewolfMath.Sat.VdW4",
                                 "SchneewolfMath.Sat.Certificates.VdW35"})
        self.assertIn("SchneewolfMath.Sat.CubeAndConquer", seen)

    def test_reuse_pipeline_and_manifest(self):
        output = self.root / "out"
        output.mkdir()
        for lrat in FIXTURE.glob("*.lrat"):
            (output / lrat.name).write_bytes(lrat.read_bytes())
        result = generate(FIXTURE / "base.cnf", FIXTURE / "cubes.txt", output,
                          self.root / "lean", "vdw35Cubes", "SchneewolfMath.Sat.VdW35Cubes", reuse=True)
        self.assertEqual(result, json.loads((FIXTURE / "manifest.json").read_text()))
        for artifact in output.iterdir():
            self.assertEqual(artifact.read_bytes(), (FIXTURE / artifact.name).read_bytes())

    def test_solver_failure_never_publishes_partial_assembly(self):
        for code in [10, 0, 1, -9]:
            with self.subTest(code=code), patch("cube_and_conquer.subprocess.run",
                                                  return_value=subprocess.CompletedProcess([], code)):
                with self.assertRaisesRegex(ValueError, "expected 20"):
                    generate(self.base, self.cubes, self.root / "out", self.root / "lean", "test", "Test")
                self.assertFalse((self.root / "lean/Assembly.lean").exists())
                self.assertFalse((self.root / "out").exists())

    def test_solver_command_and_successful_pipeline(self):
        def solver(command, **kwargs):
            self.assertEqual(command[1:3], ["--lrat", "--no-binary"])
            variables, clauses = read_cnf(Path(command[-2]))
            self.assertEqual(variables, 1)
            Path(command[-1]).write_text(f"{len(clauses) + 1} 0 1 2 0\n")
            return subprocess.CompletedProcess(command, 20)
        with patch("cube_and_conquer.subprocess.run", side_effect=solver) as run:
            result = generate(self.base, self.cubes, self.root / "out", self.root / "lean", "test", "Test")
        self.assertEqual(run.call_count, 3)
        self.assertEqual([s["additions"] for s in result["instances"]], [1, 1, 1])
        self.assertTrue((self.root / "lean/Assembly.lean").exists())

    def test_solver_success_without_valid_proof_rejected(self):
        def solver(command, **kwargs):
            Path(command[-1]).write_text("3 0 -1 0\n")
            return subprocess.CompletedProcess(command, 20)
        with patch("cube_and_conquer.subprocess.run", side_effect=solver):
            with self.assertRaisesRegex(ValueError, "RAT/negative"):
                generate(self.base, self.cubes, self.root / "out", self.root / "lean", "test", "Test")
        self.assertFalse((self.root / "lean").exists())


if __name__ == "__main__":
    unittest.main()
