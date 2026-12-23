#!/usr/bin/env python3
"""Bound the error accumulated over the steps of a repeated computation.

Usage:
    python3 error_accumulation.py            # build, check, print a summary
    python3 error_accumulation.py --write    # also refresh examples/certificates/

Question: How much error can a loop, a recursion or a time-stepping scheme accumulate?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, error_accumulation_certificate

# A contracting iteration (a fixed-point solver, a stable filter): L = 0.9, 1e-6 per step, for
# ever.
CONTRACTING = error_accumulation_certificate("9/10", "1e-6")
# A time-stepping scheme whose step amplifies errors by 1.001 (a mildly unstable model):
# 1000 steps from an initial error of 1e-9.
GROWING = error_accumulation_certificate("1001/1000", "1e-8", initial="1e-9", steps=1000)

GOOD = {"error_accumulation": CONTRACTING, "error_accumulation_steps": GROWING}
BAD = {
    # half the bound that holds: not shown
    "error_accumulation_tight": {**CONTRACTING, "bound": "1/200000"},
    # L >= 1 without a number of steps: the error may grow without bound
    "error_accumulation_forever": {k: v for k, v in GROWING.items() if k != "steps"},
    "error_accumulation_negative": {**CONTRACTING, "perStep": "-1/1000000"},
}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for old in out.glob("*_error_accumulation*.json"):
            old.unlink()
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
