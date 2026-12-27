#!/usr/bin/env python3
"""What a few tests show about every condition of use, and where to test next.

A test says something about one point. With an assumption about how the quantity changes between the
tests (it never falls when the power rises; its slope is at most so much), a few tests bound it on the
whole domain of use. Three cases, all with INVENTED data: a formula in this file plays the part of
reality, so that the bounds can be compared with it; the producer and the checker never see it.

1. **A trend, four inputs, one test.** The temperature inside an electronics cabinet never falls when
   the heat, the outside temperature or the altitude rises, nor when the fan slows down. One test at the
   worst corner is enough for every condition of use.
2. **The error of a model, two inputs, a greatest slope.** A model of the pressure drop of a filter is
   compared with a rig. The two tests of the plan are not enough, because the model is not perfect; the
   program says where the tests say the least, and the tests made there close the gap.
3. **Fewer inputs with dimensionless groups.** The friction factor of an oil pipeline depends on four
   quantities, but only through two groups. One test on a small pipe with water bounds it.

Usage:
    python3 few_tests.py            # test, prove, check, print a summary
    python3 few_tests.py --write    # also refresh examples/certificates/

Question: Do my few tests cover every condition of use, and where should the next one be?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import itertools
import json
import math
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, FewTestsNotShown, check, few_tests_bounds,
                         few_tests_certificate, few_tests_plan)


def grid(inputs, n=20):
    """Points of the domain, to compare a bound with the invented reality."""
    return itertools.product(*[[i["low"] + (i["high"] - i["low"]) * k / n for k in range(n + 1)]
                               for i in inputs])


# --- 1. a trend ----------------------------------------------------------------------------------

CABINET = [
    {"name": "heat", "units": "W", "low": 20, "high": 120, "minSlope": 0},
    {"name": "outside temperature", "units": "°C", "low": -10, "high": 40, "minSlope": 0},
    {"name": "altitude", "units": "m", "low": 0, "high": 2000, "minSlope": 0},
    {"name": "fan speed", "units": "rpm", "low": 1800, "high": 2400, "maxSlope": 0},
]


def cabinet_temperature(p, t, z, n):
    """The invented reality (°C): never shown to the producer."""
    return t + 0.27 * p * math.exp(z / 11000) * (1800 / n) ** 0.7


#: One test, a little beyond the worst corner, so that the corner is covered whatever the errors of the
#: settings. The thermometer read 79.9 °C and is good to 0.5 °C.
CABINET_TEST = {
    "name": "climate chamber, full heat, slow fan", "at": [121, 40.5, 2050, 1780],
    "from": [120, 40, 2000, 1760], "to": [122, 41, 2100, 1800],
    "measured": 79.9, "uncertainty": 0.5}
CABINET_CERT = few_tests_certificate(CABINET, [CABINET_TEST], high=85,
                                     quantity="temperature in the cabinet", units="°C")
CABINET_BOUND = few_tests_bounds(CABINET, [CABINET_TEST])[1]
CABINET_TRUE = max(cabinet_temperature(*x) for x in grid(CABINET, 6))


# --- 2. the error of a model -----------------------------------------------------------------------

FILTER = [
    {"name": "flow", "units": "L/s", "low": 2, "high": 10, "minSlope": -0.25, "maxSlope": 0.25},
    {"name": "water temperature", "units": "°C", "low": 20, "high": 60,
     "minSlope": -0.03, "maxSlope": 0.03},
]
#: The uncertainty of the rig (kPa), and the error of the model that is acceptable (kPa).
RIG, MAX_ERROR = 0.2, 1.5


def filter_model(q, t):
    """The model: pressure drop (kPa) of a clean filter."""
    return 0.4 * q + 0.09 * q ** 2 * (1 - 0.004 * (t - 20))


def filter_reality(q, t):
    """The invented reality: never shown to the producer."""
    return filter_model(q, t) - 0.45 * math.sin(0.5 * (q - 2)) - 0.012 * (t - 40)


def filter_test(x):
    """A test on the invented rig, read to 0.01 kPa."""
    x = [float(v) for v in x]
    return {"at": x, "measured": round(filter_reality(*x), 2), "uncertainty": RIG,
            "predicted": round(filter_model(*x), 3), "predictedUncertainty": 0.0005}


PLAN = few_tests_plan(FILTER, max_error=MAX_ERROR, uncertainty=RIG + 0.0005)
FILTER_TESTS = [filter_test(x) for x in PLAN.points]
STEPS = []  # what the program asked for, one test at a time
while True:
    try:
        FILTER_CERT = few_tests_certificate(FILTER, FILTER_TESTS, max_error=MAX_ERROR,
                                            quantity="pressure drop of the filter", units="kPa")
        break
    except FewTestsNotShown as e:
        STEPS.append(e)
        FILTER_TESTS.append(filter_test(e.point))
FILTER_BOUND = max(abs(b) for b in few_tests_bounds(FILTER, FILTER_TESTS, model=True))
FILTER_TRUE = max(abs(filter_model(*x) - filter_reality(*x)) for x in grid(FILTER))


# --- 3. dimensionless groups -----------------------------------------------------------------------

PIPELINE = [
    {"name": "speed", "units": "m/s", "low": 1, "high": 2},
    {"name": "diameter", "units": "mm", "low": 300, "high": 500},
    {"name": "viscosity", "units": "mm2/s", "low": 5, "high": 15},
    {"name": "roughness", "units": "µm", "low": 20, "high": 100},
]
GROUPS = [
    {"name": "Reynolds number", "exponents": {"speed": 1, "diameter": 1, "viscosity": -1},
     "maxSlope": 0},
    {"name": "relative roughness", "exponents": {"roughness": 1, "diameter": -1}, "minSlope": 0},
]


def friction(speed, diameter, viscosity, roughness):
    """The invented reality: Colebrook's formula for turbulent flow (never shown to the producer)."""
    re, rel = speed * diameter / viscosity * 1000, roughness / diameter / 1000
    f = 0.02
    for _ in range(50):
        f = (-2 * math.log10(rel / 3.7 + 2.51 / (re * math.sqrt(f)))) ** -2
    return f


#: A test on a pipe of 25 mm with water: other sizes, the same groups.
PIPE_TEST = {"name": "25 mm pipe, water", "at": [0.77, 25, 1, 10],
             "from": [0.76, 24.9, 0.99, 9], "to": [0.78, 25.1, 1.01, 11],
             "measured": 0.0274, "uncertainty": 0.0008}
PIPE_CERT = few_tests_certificate(PIPELINE, [PIPE_TEST], high=0.03, groups=GROUPS,
                                  quantity="friction factor of the pipeline")
PIPE_BOUND = few_tests_bounds(PIPELINE, [PIPE_TEST], groups=GROUPS)[1]
PIPE_TRUE = max(friction(*x) for x in grid(PIPELINE, 6))


# --- certificates ----------------------------------------------------------------------------------

def edited(cert, change):
    c = copy.deepcopy(cert)
    change(c)
    return c


GOOD = {"few_tests_validation_cabinet": CABINET_CERT, "few_tests_validation_filter": FILTER_CERT,
        "few_tests_validation_pipeline": PIPE_CERT}
BAD = {
    # the settings were not surely beyond the corner: a hotter condition may exist in the domain
    "few_tests_validation_corner": edited(
        CABINET_CERT, lambda c: c["tests"][0]["from"].__setitem__(0, 119)),
    # the tests without the last one: a hole is left
    "few_tests_validation_hole": edited(FILTER_CERT, lambda c: (
        c["tests"].pop(), [c.__setitem__(k, [n if isinstance(n, list) or n < len(c["tests"]) else 0
                                             for n in c[k]]) for k in ("lowProof", "highProof")])),
    # a greatest slope that two of the tests contradict
    "few_tests_validation_slope": edited(
        FILTER_CERT, lambda c: [i.update(minSlope=-0.001, maxSlope=0.001)
                                for i in c["inputs"]]),
    # a proof that skips part of the domain
    "few_tests_validation_cells": edited(
        FILTER_CERT, lambda c: c.__setitem__("highProof", c["highProof"][:-1])),
}


def main() -> int:
    print(f"cabinet: at most {CABINET_BOUND:.4g} °C everywhere, from one test "
          f"(the invented reality reaches {CABINET_TRUE:.4g})")
    print(f"\nfilter: the plan has {PLAN.count} tests if the model is perfect "
          f"(no plan can have fewer than {PLAN.at_least})")
    for e in STEPS:
        print(f"  not yet: {e}")
    print(f"  shown with {len(FILTER_TESTS)} tests: error at most {FILTER_BOUND:.4g} kPa "
          f"(the invented reality reaches {FILTER_TRUE:.4g})")
    print(f"\npipeline: friction factor at most {PIPE_BOUND:.4g}, from one test with water "
          f"(the invented reality reaches {PIPE_TRUE:.4g})\n")
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:50s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(
                    json.dumps(c, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
