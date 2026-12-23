"""Unit tests for process states that are awkward to stage inside a Lean run."""
from pathlib import Path
from unittest.mock import patch
import subprocess
import unittest

import verdict


class ChildExits(unittest.TestCase):
    def predict(self, *, code=None, exc=None, groups=None):
        child = subprocess.CompletedProcess([], code)
        with patch.object(Path, "is_file", return_value=True), \
                patch.object(Path, "read_bytes", return_value=b"test"), \
                patch.object(verdict.hashlib, "sha256") as digest, \
                patch.object(subprocess, "run", return_value=child, side_effect=exc):
            digest.return_value.hexdigest.return_value = verdict.DRIVER
            return verdict.run(Path("."), "test", groups or [])

    def test_nonzero(self):
        result = self.predict(code=7)
        self.assertEqual((result["status"], result["exit_code"]), ("failed", 7))
        self.assertEqual(result["project_coverage"], "not_confirmed")

    def test_signal(self):
        result = self.predict(code=-15)
        self.assertEqual((result["status"], result["exit_code"]), ("terminated", 143))
        self.assertEqual(result["project_coverage"], "not_confirmed")

    def test_interrupted(self):
        result = self.predict(exc=KeyboardInterrupt)
        self.assertEqual((result["status"], result["exit_code"]), ("interrupted", 130))
        self.assertEqual(result["project_coverage"], "not_confirmed")

    def test_all_explicit(self):
        names = ["main", "general", "quantum", "kinder"]
        result = self.predict(code=0, groups=names)
        self.assertEqual(result["groups"], names)
        self.assertEqual((result["scope"], result["project_coverage"]), ("selected", "not_requested"))


if __name__ == "__main__":
    unittest.main()
