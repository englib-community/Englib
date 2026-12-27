#!/usr/bin/env python3
"""Does a ductile part that yields once a cycle settle, or does it stretch a little more each time?
Two bars solved by hand and by certificate. All data are invented.

Ratcheting: two equal bars side by side carry 9 kN together, and each yields at 10 kN. Bar a is
heated and cooled again and again; if its ends were free it would grow by as much as 12 kN would
stretch it. Heating shares this between the bars: bar a goes to 4.5 - 6 = -1.5 kN and bar b to
4.5 + 6 = 10.5 kN, too much. Bar b yields a little when hot. When cold again the forces are not 4.5
each any more, and bar a may yield. By hand, a constant field of forces (+r in a, -r in b) must keep
both within 10 kN, hot and cold: 10.5 k - r <= 10 and 4.5 k + r <= 10 give k <= 20 / 15 = 4 / 3 for
the factor k of load and heating together. At the loads given (k = 1) the bars settle. At k = 1.5
they get longer in every cycle, although the load alone (13.5 kN) is far below collapse (20 kN).

Alternating plasticity: a stiff bar (three times as stiff) and a soft one, side by side, carry a
load that goes to and fro between +P and -P. The stiff bar takes 3/4 of it. No constant field helps
in both directions, so 0.75 P <= 10 gives P = 40 / 3 = 13.33 kN, again below the collapse load.

Usage:
    python3 shakedown_bars.py            # build, check, print a summary
    python3 shakedown_bars.py --write    # also refresh examples/certificates/

Needs NumPy and SciPy (the linear program).

Topic: Beams, columns, frames and trusses
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, ShakedownCorner, ShakedownPart, check, shakedown_certificate,
                         shakedown_factor)


def bar(name, flexibility, strength=10):
    """A bar that carries part of the one load (one equation: the forces add up to it)."""
    return ShakedownPart(name, equilibrium=[{0: 1}], flexibility=[[flexibility]],
                         limits=[([1], strength), ([-1], strength)])


HEATED = ([bar("a", 1), bar("b", 1)],
          [ShakedownCorner("cold", load=[9]),
           ShakedownCorner("hot", load=[9], imposed={"a": [12]})])
TO_AND_FRO = ([bar("stiff", F(1, 3)), bar("soft", 1)],
              [ShakedownCorner("pull", load=[12]), ShakedownCorner("push", load=[-12])])


def main() -> int:
    good = shakedown_certificate(*HEATED, required=1)
    drift = copy.deepcopy(good)
    drift["residual"] = [[4], [-3]]                         # not self-balanced
    much = copy.deepcopy(good)
    much["residual"] = [[5], [-5]]                          # balanced, but bar a yields when cold
    weak = shakedown_certificate(*HEATED, required=F(3, 2))
    weak["required"] = 1.3                                  # the mechanism says nothing below 4/3
    elastic = copy.deepcopy(good)
    elastic["corners"][1]["imposed"] = [[10], [0]]          # other heating than the answer's
    GOOD = {"shakedown_heated_bars": good,
            "shakedown_heated_bars_ratchet": shakedown_certificate(*HEATED, required=F(3, 2)),
            "shakedown_to_and_fro": shakedown_certificate(*TO_AND_FRO)}
    BAD = {"shakedown_unbalanced": drift, "shakedown_beyond_limit": much,
           "shakedown_mechanism_too_weak": weak, "shakedown_elastic_answer": elastic}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = [r.verdict for r in results[:3]] == ["shakes-down", "no-shakedown", "shakes-down"]
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    heated, loads = shakedown_factor(*HEATED), shakedown_factor(*TO_AND_FRO)
    print(f"\nheated bars: factor {heated[0]} (by hand 4/3)")
    print(f"to and fro: {loads[0] * 12} kN (by hand 40/3)")
    ok_all &= heated == (F(4, 3), F(4, 3)) and loads[0] * 12 == F(40, 3)
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
