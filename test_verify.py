"""Unit and synthetic-archive tests for verify.py and independent.py."""

import hashlib
import os
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction as Q

import independent
import verify


class VerifyUnitTests(unittest.TestCase):
    def test_scalar_rows_exceed_target(self):
        self.assertGreater(1 - (Q(1, 50) / Q(1, 2)) ** 2, verify.DERIVATIVE ** 2)
        for radius, surplus, slope in verify.ROWS:
            bound = verify.check_row(radius, surplus, slope)
            self.assertGreater(bound, verify.TARGET)

    def test_taylor_enclosure_brackets_independent_exp(self):
        for x in (Q(0), Q(1, 9), Q(2, 9), Q(7, 3), Q(14, 3)):
            t_lo, t_hi = verify.exp_minus(x)
            i_lo, i_hi = independent.exp_bounds(-x)
            self.assertLessEqual(t_lo, t_hi)
            self.assertLessEqual(max(t_lo, i_lo), min(t_hi, i_hi))

    def test_binary64_endpoints_strictly_inside_annulus(self):
        lo = Q.from_float(0.1)
        hi = Q.from_float(0.7)
        self.assertGreater(lo, Q(1, 10))
        self.assertLess(hi, Q(7, 10))
        verify.check_grid([lo, hi])

    def test_negative_controls_pass(self):
        self.assertEqual(verify.negative_controls(), 9)

    def test_verify_cli_exits_zero(self):
        proc = subprocess.run(
            [sys.executable, "verify.py"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Row 1: shifted radius > 510347120851/10^12", proc.stdout)
        self.assertIn("Row 2: shifted radius > 510250608418/10^12", proc.stdout)
        self.assertIn("9 negative controls passed.", proc.stdout)

    def test_independent_self_test_exits_zero(self):
        proc = subprocess.run(
            [sys.executable, "-I", "independent.py", "--self-test"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("RESULT: PASS (self-test only; no archive checked)", proc.stdout)

    def test_independent_synthetic_archive_roundtrip(self):
        with tempfile.TemporaryDirectory() as tmp:
            archive = os.path.join(tmp, "synthetic.zip")
            sha = independent.write_synthetic(independent.base_synthetic(), archive)
            with open(archive, "rb") as fh:
                self.assertEqual(hashlib.file_digest(fh, "sha256").hexdigest(), sha)
            proc = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "independent.py",
                    "--archive",
                    archive,
                    "--expected-sha256",
                    sha,
                    "--no-controls",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("RESULT: PASS (pinned archive)", proc.stdout)


if __name__ == "__main__":
    unittest.main()
