#!/usr/bin/env python3
"""Are the units of a program right: dimensions consistent, conversion factors exact? The
program is invented.

The controller of a motor drive computes with plain numbers: speeds in km/h and m/s, the motor
speed in rpm, torques in N·m, powers in kW, angles in degrees, pressures in bar. Each equation
of the code is listed with the units of its numbers; the ``unit-consistency`` certificate
proves that each term has the dimension of its left side and that each coefficient is exactly
the one the units require (3.6 from m/s to km/h, π/30 from rpm to rad/s, π/180 from degrees to
radians), or within a stated relative error for a literal rounded in the code (0.10471976 for
π/30). The units are the SI ones (and the rpm, declared by the certificate).

Three drafts are refused: a power in kW computed as torque times angular speed without dividing
by 1000; an angle in degrees passed to a formula in radians; and a pressure computed as a force
over a length.

Usage:
    python3 units_motor_drive.py            # build, check, print a summary
    python3 units_motor_drive.py --write    # also refresh examples/certificates/

Question: Does a program mix up units: kilometres and metres, degrees and radians, kW and W?
Topic: Machines and mechanical parts
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, UnitMismatch, check, rat, unit_consistency_certificate,
                         unit_factor)

#: One revolution per minute, `2π rad / 60 s`, declared by the certificate.
RPM = {"symbol": "rpm", "value": rat("1/30"), "pi": 1, "unit": "rad/s"}

QUANTITIES = [
    {"name": "v", "unit": "m/s"}, {"name": "v_kmh", "unit": "km/h"},
    {"name": "n", "unit": "rpm"}, {"name": "omega", "unit": "rad/s"},
    {"name": "torque", "unit": "N m"}, {"name": "power", "unit": "kW"},
    {"name": "heading_deg", "unit": "°"}, {"name": "heading", "unit": "rad"},
    {"name": "force", "unit": "N"}, {"name": "piston", "unit": "cm2"},
    {"name": "stroke", "unit": "mm"}, {"name": "pressure", "unit": "bar"},
    {"name": "mass", "unit": "kg"}, {"name": "energy", "unit": "kJ"},
]


def term(coefficient, *factors, pi=0, constant=None, tolerance=None):
    """A term: ``coefficient · π^pi · Π factors`` (a factor is a name, or (name, power))."""
    t = {"coefficient": rat(coefficient),
         "factors": [{"quantity": f} if isinstance(f, str) else
                     {"quantity": f[0], "power": f[1]} for f in factors]}
    if pi:
        t["pi"] = pi
    if constant:
        t["constant"] = constant
    if tolerance is not None:
        t["tolerance"] = rat(tolerance)
    return t


def coefficient(src, dst):
    """The exact coefficient from ``src`` to ``dst`` (rational part, power of π)."""
    return unit_factor(src, dst, units=[RPM])


EQUATIONS = [
    {"name": "speed in km/h", "lhs": "v_kmh",
     "terms": [term(coefficient("m/s", "km/h")[0], "v")]},
    {"name": "angular speed", "lhs": "omega",
     "terms": [term(coefficient("rpm", "rad/s")[0], "n", pi=1)]},
    {"name": "angular speed, rounded literal", "lhs": "omega",
     "terms": [term("0.10471976", "n", tolerance="1/10000000")]},
    {"name": "power", "lhs": "power",
     "terms": [term("1/1000", "torque", "omega")]},
    {"name": "heading", "lhs": "heading",
     "terms": [term("1/180", "heading_deg", pi=1)]},
    {"name": "pressure", "lhs": "pressure",
     "terms": [term(coefficient("N/cm2", "bar")[0], "force", ("piston", -1))]},
    {"name": "kinetic energy", "lhs": "energy",
     "terms": [term("1/2000", "mass", ("v", 2), constant={"value": rat("1/2")})]},
]


def draft(i, t):
    """The equations with the terms of equation ``i`` replaced by ``[t]``."""
    eqs = copy.deepcopy(EQUATIONS)
    eqs[i]["terms"] = [t]
    return eqs


#: Power in kW from N·m and rad/s, without the 1/1000.
KW = draft(3, term(1, "torque", "omega"))
#: The heading in degrees used as radians.
DEGREES = draft(4, term(1, "heading_deg"))
#: A pressure from a force over a length.
LENGTH = draft(5, term(1, "force", ("stroke", -1)))

GOOD = {"units_motor_drive": unit_consistency_certificate(QUANTITIES, EQUATIONS, units=[RPM],
                                                          name="motor drive")}
BAD = {f"units_motor_drive_{k}": unit_consistency_certificate(
    QUANTITIES, eqs, units=[RPM], strict=False, name=f"motor drive, {k}")
    for k, eqs in (("kw", KW), ("degrees", DEGREES), ("length", LENGTH))}


def main() -> int:
    for eqs in (KW, DEGREES, LENGTH):
        try:
            unit_consistency_certificate(QUANTITIES, eqs, units=[RPM])
        except UnitMismatch as e:
            print(f"producer: {e}")
    print()
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:42s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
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
