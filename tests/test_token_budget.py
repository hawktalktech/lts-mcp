import subprocess
import sys
import unittest
from pathlib import Path


class TestTokenBudget(unittest.TestCase):
    def test_measure_script_core_budget(self):
        root = Path(__file__).resolve().parents[1]
        proc = subprocess.run(
            [sys.executable, "scripts/measure_mcp_tokens.py"],
            cwd=root, capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("| `core` | 6 |", proc.stdout)
        self.assertIn("| `full` | 29 |", proc.stdout)


if __name__ == "__main__":
    unittest.main()
