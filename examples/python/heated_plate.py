#!/usr/bin/env python3
"""From a solver's result file to one verdict: numerical error, inputs, model and requirement.

An aluminium plate, 100 × 60 mm and 2 mm thick, carries a heater of 20 × 20 mm and is held at the
temperature of its support along one short edge. The average temperature rise under the heater must
stay below 80 K, for every heater power from 15 to 22 W and every conductivity from 190 to 210
W/(m K).

1. A finite element program (scikit-fem, ``examples/data/heated_plate_solver.py``) solved the
   problem once, for
   20 W and 200 W/(m K), and wrote ``examples/data/heated_plate.vtu``.
2. Englib reads the file and proves a range for the exact solution of the equations (``tri-error``).
3. The equations are linear, so the same range gives the answer for every power and conductivity.
4. Four tests bound the error of the model itself: the equations leave out the heat lost to the air.
   The tests are INVENTED (a formula in this file plays the part of reality).
5. One ``prediction`` certificate holds all of it, and the checker gives one verdict on the real
   plate.

Usage:
    python3 heated_plate.py            # read, prove, check, print a summary
    python3 heated_plate.py --write    # also refresh examples/certificates/

Question: Is the real quantity within its limit, with the errors of the mesh, the inputs and the
    model all counted?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, prediction_certificate, prediction_model,
                         tri_error_certificate, tri_goal, vtu_triangles)
from englib_cert.tri import _jq, tri_boundary

POWER, CONDUCTIVITY, THICKNESS = 20, 2, F(1, 5)     # W, W/(cm K), cm: the values the solver used
HEATER = (6, 8, 2, 4)                               # cm: x from 6 to 8, y from 2 to 4
AREA = 4                                            # cm²
LIMIT = 80                                          # K

INPUTS = [
    {"name": "power", "units": "W", "role": "load", "reference": POWER, "low": 15, "high": 22,
     "minSlope": 0, "maxSlope": 0.25},
    {"name": "conductivity", "units": "W/(cm K)", "role": "coefficient", "reference": CONDUCTIVITY,
     "low": 1.9, "high": 2.1, "minSlope": -4, "maxSlope": 0},
]


def numerical() -> dict:
    """The ``tri-error`` certificate of the solver's result, with the average under the heater."""
    nodes, triangles, rise = vtu_triangles(ENGLIB_HOME / "examples/data/heated_plate.vtu", "rise")
    x0, x1, y0, y1 = HEATER
    heated = [all(x0 <= nodes[n][0] <= x1 and y0 <= nodes[n][1] <= y1 for n in t)
              for t in triangles]
    assert sum(F(_jq(*[nodes[n] for n in t]), 2) for t, h in zip(triangles, heated) if h) == AREA
    cooled, insulated = [], []
    for k, i in tri_boundary(triangles):
        side = (triangles[k][i], triangles[k][(i + 1) % 3])
        (cooled if all(nodes[n][0] == 0 for n in side) else insulated).append((k, i))
    cert = tri_error_certificate(
        nodes=nodes, triangles=triangles, a=CONDUCTIVITY * THICKNESS, f=0,
        f_cells=[F(POWER, AREA) if h else 0 for h in heated], U=rise,
        fixed=cooled, insulated=insulated)
    return tri_goal(cert, weight=[F(1, AREA) if h else 0 for h in heated])


NUMERICAL = numerical()


def reality(power, conductivity) -> float:
    """The invented reality: the plate also loses a little heat to the air."""
    low, high = prediction_model(NUMERICAL, INPUTS, [(power, power), (conductivity,) * 2])
    return float(low + high) / 2 * (1 - 0.07 * CONDUCTIVITY / conductivity)


#: Thermocouples good to 0.5 K. The conductivity of the test plates was measured.
TESTS = [{"at": [p, k], "measured": round(reality(p, k), 1), "uncertainty": 0.5}
         for p, k in ((15, 2.1), (22, 2.1), (15, 1.9), (22, 1.9))]


def prediction(max_error=6, **changes) -> dict:
    """The certificate, with some of its data changed."""
    data = dict(inputs=INPUTS, tests=TESTS, high=LIMIT, max_error=max_error,
                quantity="average temperature rise under the heater", units="K")
    return prediction_certificate(NUMERICAL, **{**data, **changes})


def edited(change) -> dict:
    """The certificate with something changed by hand, as a wrong or dishonest producer could."""
    c = copy.deepcopy(prediction())
    change(c)
    return c


def flatter(c):
    for t in c["modelForm"]["tests"]:
        t["predicted"] = str(F(t["predicted"]) - 1)


def narrower(c):
    c["numerical"]["goal"]["hi"] = c["numerical"]["goal"]["lo"]


def hotter(c):
    c["inputs"][0]["high"] = 25


GOOD = {"heated_plate": prediction()}
BAD = {
    # a limit that the model alone respects, but not reality with all errors counted
    "heated_plate_limit": prediction(high=70),
    # used at 25 W, beyond the tests
    "heated_plate_outside_tests": edited(hotter),
    # "predicted" values 1 K lower, closer to the tests: they are not those of this model
    "heated_plate_changed_prediction": edited(flatter),
    # a numerical error smaller than the one that can be proved
    "heated_plate_no_numerical_error": edited(narrower),
}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name}: {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
