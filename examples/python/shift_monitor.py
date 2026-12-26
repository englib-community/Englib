#!/usr/bin/env python3
"""Watch the scores of a model in service and raise an alarm when they shift. Invented data.

Usage:
    python3 shift_monitor.py            # build, check, print a summary
    python3 shift_monitor.py --write    # also refresh examples/certificates/

Question: Has the data of my model in service changed since I validated it?
Topic: How wrong can a computer model be?

A model gives each input an uncertainty score. The monitor starts from the scores of reference
items, ranks each new score among all the earlier ones and bets on the rank by a fixed rule. When
its wealth reaches 1 / risk, it raises the alarm. If nothing has changed, that ever happens with
probability at most the risk, however long the monitor runs.
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, ShiftMonitor, check, shift_monitor_certificate

RISK = F(1, 100)
_rng = random.Random(20)


def score(shift: float = 0.0) -> F:
    """An invented uncertainty score, between 0 and 1, in thousandths."""
    return F(min(999, max(0, round(1000 * _rng.gauss(0.3 + shift, 0.1)))), 1000)


def coarse(s: F) -> F:
    """The score rounded to tenths: many are equal."""
    return F(round(10 * s), 10)


REFERENCE = [score() for _ in range(80)]
# --- 60 items as before: no alarm ---
QUIET = shift_monitor_certificate(reference=REFERENCE, scores=[score() for _ in range(60)],
                                  risk=RISK, ties=range(140))
# --- a lens gets dirty after 30 items: the scores rise by about one and a half deviations ---
LOG = [score() for _ in range(30)] + [score(0.15) for _ in range(60)]
SHIFT = shift_monitor_certificate(reference=REFERENCE, scores=LOG, risk=RISK, ties=range(170))
# --- the same in service, item by item, with coarse scores: ties are ordered at random ---
_draw = random.Random(3)  # in service: leave the numbers out, they are drawn by the system
_live = ShiftMonitor(reference=[coarse(s) for s in REFERENCE], risk=RISK,
                     reference_ties=[_draw.randrange(2 ** 62) for _ in REFERENCE])
for s in LOG:
    if _live.update(coarse(s), _draw.randrange(2 ** 62)):
        break
COARSE = _live.certificate()

GOOD = {"conformal_shift_monitor": SHIFT, "conformal_shift_monitor_quiet": QUIET,
        "conformal_shift_monitor_ties": COARSE}
BAD = {
    # the alarm was due, and the certificate does not say so
    "conformal_shift_monitor_hidden": {k: v for k, v in SHIFT.items() if k != "alarm"},
    # an alarm later than the item at which it was due
    "conformal_shift_monitor_late": {**SHIFT, "alarm": SHIFT["alarm"] + 1},
    # an alarm that the log does not support
    "conformal_shift_monitor_false": {**QUIET, "alarm": 59},
    # equal scores without the numbers that order them
    "conformal_shift_monitor_no_ties": {k: v for k, v in COARSE.items() if k != "ties"},
}


def main() -> int:
    print(f"shift after 30 items: alarm at item {SHIFT['alarm']} (from 0); coarse scores: "
          f"at item {COARSE['alarm']}")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = "alarm" not in QUIET
    for name, res in zip(names, results):
        print(f"{name:52s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
