#!/usr/bin/env python3
"""Does the chip stay cool enough while its heat sink warms up? A proved limit for a whole minute.

The heat sink of `heat_sink.py` starts at the temperature of the air, 25 °C. At time 0 the chip is
switched on, and its power goes from 0 to 5 W within 2 seconds. How warm is the metal next to the
chip during the first minute?

* Aluminium: it takes 0.0024 J to warm 1 mm³ by one degree (density times specific heat).
* The rest is as in `heat_sink.py`; the film coefficient, 50 W/(m² K), is an assumption.

Linear finite elements and the implicit Euler rule give the temperature at a list of times. The
number wanted is the average temperature of the lowest 2 mm of the base.

Results:
* proved: a range for that average at 60 s, for the true solution of the model, whatever it is.
* proved: the average stays below a limit at every time of the minute, not only at the times of the
  steps.
* refused: a limit one degree lower.

This says nothing about a real heat sink: the film coefficient must be measured.

Usage:
    python3 heat_sink_warmup.py            # build, check, print a summary
    python3 heat_sink_warmup.py --write    # also refresh examples/certificates/ (fewer steps)

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, read_fraction, tet_average, tet_film,
                         tet_heat_certificate, tet_heat_fem, tet_spread)
from heat_sink import AIR, CONDUCTIVITY, FILM, FINS, POWER, STEP, model

STORED = F(24, 10 ** 4)   # J/(mm³ K), density times specific heat
SWITCH = 2                # s, until the chip has its full power
END = 60                  # s


def solve(steps):
    """The certificate, with ``steps`` steps after the chip is switched on."""
    mesh, chip, air = model()
    times = [F(0), F(SWITCH, 2), F(SWITCH)]
    times += [SWITCH + F(END - SWITCH) * i / steps for i in range(1, steps + 1)]
    problem = dict(mesh, m=STORED, a=CONDUCTIVITY, f=0, fixed=[], initial=AIR, times=times,
                   inflow=tet_spread(faces=chip, total=F(POWER, 4 * FINS), **mesh),
                   exchange=tet_film(faces=air, film=FILM, outside=AIR, **mesh),
                   factor=[min(F(1), t / SWITCH) for t in times])
    low = [k for k, t in enumerate(mesh["tetrahedra"])
           if all(mesh["nodes"][nd][2] <= STEP for nd in t)]
    weight = tet_average(cells=low, **mesh)
    last = len(times) - 1
    return tet_heat_certificate(U=tet_heat_fem(**problem), goals=[
        {"weight": weight, "first": last, "last": last},
        {"weight": weight, "first": 0, "last": last}], **problem)


def report(cert):
    """Print what is proved; return whether all went as it should."""
    verdict = check([cert])[0]
    lo, hi = (float(read_fraction(cert["goals"][0][e])) for e in ("lo", "hi"))
    top = read_fraction(cert["goals"][1]["hi"])
    word = "proved" if verdict.ok else "REFUSED"
    print(f"{len(cert['tetrahedra'])} tetrahedra, {len(cert['times']) - 1} steps: at {END} s the "
          f"average next to the chip is in [{lo:.2f}, {hi:.2f}] °C, {word}")
    print(f"    and it is at most {float(top):.2f} °C at every time before, {word}")
    if not verdict.ok:
        print("   ", verdict.error)
    wrong = check([lower(cert)])[0]
    print(f"    a limit one degree lower: "
          f"{'accepted (wrong!)' if wrong.ok else 'refused, as it should be'}")
    return verdict.ok and not wrong.ok


def lower(cert):
    """The certificate with a limit one degree lower."""
    top = read_fraction(cert["goals"][1]["hi"]) - 1
    return dict(cert, goals=[cert["goals"][0], dict(cert["goals"][1], hi=str(top))])


def main() -> int:
    good = all([report(solve(steps)) for steps in (10, 40)])
    if "--write" in sys.argv:
        folder = ENGLIB_HOME / "examples" / "certificates"
        cert = solve(4)
        for name, c in (("valid_tet_heat_sink_warmup", cert),
                        ("invalid_tet_heat_sink_warmup_low_limit", lower(cert))):
            (folder / f"{name}.json").write_text(json.dumps(c) + "\n")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
