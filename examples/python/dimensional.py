#!/usr/bin/env python3
"""Are these dimensionless groups complete, this scale model right, this equation well normalized?

Three checks of dimensional analysis, with invented but plausible data:

* **The drag of a sphere.** The drag force `F` on a sphere of diameter `D` moving at speed `v`
  in a fluid of density `rho` and viscosity `mu` depends on five quantities in three base
  dimensions, so on two dimensionless groups (Buckingham's Π theorem): the drag coefficient
  `F / (rho v² D²)` and the Reynolds number `rho v D / mu`. The checker proves the set
  complete and independent, and that the Reynolds number of a 5 cm ball at 2 m/s in water is
  between 10⁴ and 2·10⁵ (where a published drag curve may be read).
* **A ship model.** The resistance `R` of a hull at speed `v`, length `L`, in water of density
  `rho` under gravity `g`, with kinematic viscosity `nu`, depends on three groups: `R / (rho v²
  L²)`, the Froude number squared `v² / (g L)` and the Reynolds number `v L / nu`. A 1:25 model
  towed at the Froude-matched speed (2 m/s for a 10 m/s ship) cannot match the Reynolds number
  in the same water: that group is declared unmatched (a partial similarity, the classical
  practice of towing tanks, whose viscous correction is not part of this check). The checker
  computes the prototype's resistance from the model's 30 N: 468.75 kN.
* **A mass-spring-damper.** `m a + c v + k x − F = 0`, every quantity written as a scale times a
  dimensionless value (`x = X x̂`, `t = T t̂`, so `v = X/T v̂`, `a = X/T² â`, `F = k X F̂`), and
  divided by `k X`. The checker proves that the equation holds exactly when the normalized one
  does, and that each coefficient is a number times a dimensionless group: `m / (k T²)` in front
  of `â`, `c / (k T)` in front of `v̂`.

Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import copy
import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, normalized_equation_certificate, pi_groups,
                         pi_groups_certificate, similitude_certificate)

SPHERE = [{"name": "F", "unit": "N"}, {"name": "rho", "unit": "kg/m3"},
          {"name": "v", "unit": "m/s"}, {"name": "D", "unit": "m"},
          {"name": "mu", "unit": "Pa s"}]
SPHERE_GROUPS = [
    {"name": "drag coefficient", "exponents": {"F": 1, "rho": -1, "v": -2, "D": -2}},
    {"name": "Reynolds number", "exponents": {"rho": 1, "v": 1, "D": 1, "mu": -1}}]
# a 5 cm ball at 2 m/s in water at about 20 °C (invented reading of 0.12 N for the force)
SPHERE_VALUES = {"F": "0.12", "rho": 998, "v": 2, "D": "0.05", "mu": "0.001"}

SHIP = [{"name": "R", "unit": "N"}, {"name": "rho", "unit": "kg/m3"},
        {"name": "v", "unit": "m/s"}, {"name": "L", "unit": "m"},
        {"name": "g", "unit": "m/s2"}, {"name": "nu", "unit": "m2/s"}]
SHIP_GROUPS = [
    {"name": "resistance coefficient", "exponents": {"R": 1, "rho": -1, "v": -2, "L": -2}},
    {"name": "Froude number squared", "exponents": {"v": 2, "g": -1, "L": -1}},
    {"name": "Reynolds number", "exponents": {"v": 1, "L": 1, "nu": -1}}]
MODEL = {"R": 30, "rho": 1025, "v": 2, "L": 4, "g": "9.81", "nu": "0.00000119"}
PROTOTYPE = {"rho": 1025, "v": 10, "L": 100, "g": "9.81", "nu": "0.00000119"}

OSC = [{"name": "m", "unit": "kg"}, {"name": "c", "unit": "N s/m"},
       {"name": "k", "unit": "N/m"}, {"name": "a", "unit": "m/s2"},
       {"name": "v", "unit": "m/s"}, {"name": "x", "unit": "m"}, {"name": "F", "unit": "N"}]
OSC_REFS = [{"name": "M", "unit": "kg"}, {"name": "K", "unit": "N/m"},
            {"name": "X", "unit": "m"}, {"name": "T", "unit": "s"}]
OSC_SCALES = {"m": {"M": 1}, "c": {"M": 1, "T": -1}, "k": {"K": 1}, "a": {"X": 1, "T": -2},
              "v": {"X": 1, "T": -1}, "x": {"X": 1}, "F": {"K": 1, "X": 1}}
OSC_TERMS = [(1, {"m": 1, "a": 1}), (1, {"c": 1, "v": 1}), (1, {"k": 1, "x": 1}),
             (-1, {"F": 1})]


def main() -> int:
    rep, found = pi_groups(SPHERE)
    print(f"repeating quantities found: {rep}; groups: {[g['exponents'] for g in found]}")
    sphere = pi_groups_certificate(
        SPHERE, SPHERE_GROUPS, values=SPHERE_VALUES,
        bounds=[{"group": "Reynolds number", "lower": 10000, "upper": 200000}],
        name="drag of a sphere")
    sphere_found = pi_groups_certificate(SPHERE, name="drag of a sphere, groups found")
    ship = similitude_certificate(SHIP, SHIP_GROUPS, MODEL, PROTOTYPE, "R",
                                  unmatched=["Reynolds number"], name="1:25 ship model")
    osc = normalized_equation_certificate(OSC, OSC_REFS, OSC_SCALES, OSC_TERMS, (1, {"K": 1,
                                                                                     "X": 1}),
                                          name="mass-spring-damper")
    # failures: a Reynolds number written with the viscosity squared; the ball faster, out of
    # the range; the model towed too fast for Froude similarity; a normalized coefficient that
    # forgets the time scale
    wrong_group = copy.deepcopy(sphere)
    wrong_group["groups"][1]["exponents"]["mu"] = -2
    fast = pi_groups_certificate(
        SPHERE, SPHERE_GROUPS, values=dict(SPHERE_VALUES, v=8),
        bounds=[{"group": "Reynolds number", "lower": 10000, "upper": 200000}])
    too_fast = similitude_certificate(SHIP, SHIP_GROUPS, dict(MODEL, v=3), PROTOTYPE, "R",
                                      unmatched=["Reynolds number"])
    forgot = copy.deepcopy(osc)
    forgot["normalized"][0]["group"] = {"M": 1, "K": -1}
    GOOD = {"pi_groups_sphere": sphere, "pi_groups_sphere_found": sphere_found,
            "similitude_ship": ship, "normalized_oscillator": osc}
    BAD = {"pi_groups_not_dimensionless": wrong_group, "pi_groups_reynolds_range": fast,
           "similitude_froude_mismatch": too_fast, "normalized_oscillator_group": forgot}
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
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
