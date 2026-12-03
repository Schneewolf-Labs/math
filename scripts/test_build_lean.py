#!/usr/bin/env python3
"""Exercise the bounded build scheduler without running Lean computations."""

from contextlib import redirect_stdout
import io
import tempfile
import threading
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import build_lean


class SchedulerTest(unittest.TestCase):
    def run_graph(self, graph, failing=None, extra_args=()):
        lock = threading.Lock()
        done = set()
        launched = []
        active = peak = 0

        def fake_build(command, **_kwargs):
            nonlocal active, peak
            self.assertEqual(command[:2], ["lake", "build"])
            self.assertTrue(command[2].startswith("+"))
            module = command[2][1:]
            with lock:
                self.assertTrue(graph[module] <= done)
                launched.append(module)
                active += 1
                peak = max(peak, active)
            time.sleep(0.02)
            with lock:
                active -= 1
                if module != failing:
                    done.add(module)
            return SimpleNamespace(returncode=int(module == failing), stdout="")

        with patch.object(build_lean, "local_modules", return_value=graph.copy()), \
                patch.object(build_lean.subprocess, "run", side_effect=fake_build), \
                patch("sys.argv", ["build_lean.py", "--jobs", "4", *extra_args]), \
                redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as result:
            build_lean.main()
        return result.exception.code, launched, peak

    def test_rss_guard_success_and_limit(self):
        with tempfile.TemporaryFile(mode="w+") as log:
            proc = build_lean.run_with_rss_guard(
                ["python3", "-c", "pass"], log, 1024 * 1024)
            self.assertEqual(proc.returncode, 0)
        with tempfile.TemporaryFile(mode="w+") as log:
            proc = build_lean.run_with_rss_guard(
                ["python3", "-c", "import time; x=bytearray(64*1024*1024); time.sleep(10)"],
                log, 32 * 1024)
            self.assertNotEqual(proc.returncode, 0)
            log.seek(0)
            self.assertIn("RSS guard:", log.read())

    def test_four_workers_and_completed_imports(self):
        graph = {f"Leaf{i}": set() for i in range(8)}
        graph["Left"] = {f"Leaf{i}" for i in range(4)}
        graph["Right"] = {f"Leaf{i}" for i in range(4, 8)}
        graph["SchneewolfMath"] = {"Left", "Right"}
        rc, launched, peak = self.run_graph(graph)
        self.assertEqual(rc, 0)
        self.assertCountEqual(launched, graph)
        self.assertEqual(peak, 4)

    def test_target_builds_only_import_closure(self):
        graph = {"Leaf": set(), "Wanted": {"Leaf"}, "Unrelated": set()}
        rc, launched, peak = self.run_graph(graph, extra_args=("--target", "Wanted"))
        self.assertEqual(rc, 0)
        self.assertCountEqual(launched, ["Leaf", "Wanted"])

    def test_failed_import_never_builds_dependents(self):
        graph = {"Bad": set(), "Good": set(), "Dependent": {"Bad"}, "Root": {"Dependent", "Good"}}
        rc, launched, peak = self.run_graph(graph, failing="Bad")
        self.assertEqual(rc, 1)
        self.assertNotIn("Dependent", launched)
        self.assertNotIn("Root", launched)
        self.assertLessEqual(peak, 4)


if __name__ == "__main__":
    unittest.main()
