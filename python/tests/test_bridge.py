"""Tests of ``python -m englib``, the bridge for MATLAB, Octave and Mathematica. They need the
checker, and are left out where Englib is not built."""

import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NATIVE = ROOT / ".lake" / "build" / "bin" / "englib-check"
CHECKER = os.environ.get("ENGLIB_CHECKER") or (str(NATIVE) if NATIVE.exists() else None)


def ask(check: str, checker=CHECKER, **args) -> dict:
    env = {**os.environ, "PYTHONPATH": str(ROOT / "python"), "ENGLIB_CHECK": str(checker)}
    env.pop("ENGLIB_IMAGE", None)
    run = subprocess.run([sys.executable, "-m", "englib"], env=env, capture_output=True, text=True,
                         input=json.dumps({"check": check, "args": args}))
    return {**json.loads(run.stdout), "status": run.returncode}


class Bridge(unittest.TestCase):
    BEAM = {"formula": "w*L^2/8/557e-6", "ranges": {"w": [20e3, 25e3], "L": [5.8, 6.2]}}

    def test_no_checker(self):
        r = ask("within", checker="/nowhere/englib-check", **self.BEAM, high=235e6)
        self.assertEqual((r["failure"], r["status"]), ("CheckerMissing", 2))

    def test_wrong_request(self):
        self.assertEqual(ask("nothing", checker="/nowhere")["failure"], "Request")

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_within(self):
        r = ask("within", **self.BEAM, high=235e6)
        self.assertEqual((r["ok"], r["failure"], r["status"]), (True, None, 0))
        r = ask("within", **self.BEAM, low=0, high=200e6)
        self.assertEqual((r["ok"], r["failure"], r["status"]), (False, "Disproved", 1))
        self.assertEqual(r["counterexample"], {"w": 25e3, "L": 6.2})
        self.assertIn("at w = 25000, L = 6.2", r["error"])

    @unittest.skipUnless(CHECKER, "needs the checker")
    def test_a_true_claim_is_not_disproved(self):
        # the range of x ends where the limit is met: only a point past it breaks the claim
        r = ask("within", formula="x", ranges={"x": [0, 0.1]}, high=0.1)
        self.assertNotEqual(r["failure"], "Disproved")
        r = ask("within", formula="x - x", ranges={"x": [0, 1]}, high=0.0001, split=1)
        self.assertNotEqual(r["failure"], "Disproved")


if __name__ == "__main__":
    unittest.main()
