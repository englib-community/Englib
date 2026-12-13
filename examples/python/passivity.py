#!/usr/bin/env python3
"""Certify that a system cannot create energy: passivity.

Push on a mechanism with a force ``w`` and measure the velocity ``z`` at the same point: the
power put in is ``w · z``. A **passive** system never gives back more energy than it received,
so, from rest, ``∫ w · z ≥ 0``. This matters because any two passive systems connected
together stay passive: a robot touching an unknown (passive) environment, or a haptic device
held by a hand, cannot go unstable through that contact.

``passivity_certificate`` and ``ct_passivity_certificate`` (untrusted Python) find a storage
``V(x) = xᵀ P x`` with a floating-point Riccati solver, rounded to fractions; Lean checks the
certificate (``dlti-passivity``, ``ctlti-passivity``) and proves
``ν ∫|w|² + ρ ∫|z|² ≤ 2 ∫ w · z`` (the input and output excesses ``ν``, ``ρ`` are margins).

Systems:
* ``mechanism``: a mass ``m`` on a spring ``k`` with a damper ``c``, force in, velocity out.
  The producer recovers the physical energy ``k q² + m v²`` as ``V``; the output excess is
  ``ρ = 2c`` exactly (``mechanism_excess``).
* ``two_mass``: two masses joined by a spring, the damper on the second one, force and
  velocity sensor on the first (collocated: passive). This system has no margin to spare and
  the floating-point search does not settle, so the certificate supplies the physical energy
  as ``P``. With the sensor on the second mass (``noncollocated``) the same certificate is
  refused: the velocity there lags the force by more than a quarter period above the first
  mode, and the system is not passive.
* ``digital_damper``: a digital filter ``x[k+1] = a x + w``, ``z = d w + c x`` used as a
  virtual damper. Its largest input excess is ``2 (d − c/(1 + a))`` (twice the lowest real
  part of its frequency response); the certificate claims 99 % of it.

Usage:
    python3 passivity.py            # build, check, print a summary
    python3 passivity.py --write    # also refresh examples/certificates/

Question: Can a system give back more energy than it received (passivity)?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, ct_passivity_certificate, passivity_certificate

MASS, SPRING, DAMPER = F(1), F(4), F(1, 5)  # kg, N/m, N·s/m
GROUND_SPRING = F(1)                          # N/m, holds the first mass of the two-mass chain
FILTER_POLE, FILTER_GAIN, FILTER_DIRECT = F(1, 2), F(1, 4), F(1)  # a, c, d of the filter
CLAIM = F(99, 100)    # the digital damper claims this share of its exact input excess
TAMPER = F(11, 10)    # the tampered certificates claim excesses this much larger


def mechanism():
    """q̇ = v, m v̇ = −k q − c v + w, z = v."""
    A = [[F(0), F(1)], [-SPRING / MASS, -DAMPER / MASS]]
    return A, [[F(0)], [1 / MASS]], [[F(0), F(1)]], [[F(0)]]


def two_mass(sensor: int):
    """States (q1, q2, v1, v2); spring k0 to the ground on mass 1, spring k between the
    masses, damper c on mass 2; force on mass 1, velocity of mass ``sensor`` out."""
    k0, k, c = GROUND_SPRING, SPRING, DAMPER
    A = [[F(0), F(0), F(1), F(0)], [F(0), F(0), F(0), F(1)],
         [-(k0 + k), k, F(0), F(0)], [k, -k, F(0), -c]]
    C = [[F(0), F(0), F(int(sensor == 1)), F(int(sensor == 2))]]
    return A, [[F(0)], [F(0)], [F(1)], [F(0)]], C, [[F(0)]]


def two_mass_energy():
    """The physical energy k0 q1² + k (q1 − q2)² + m1 v1² + m2 v2² as a matrix (unit masses)."""
    k0, k = GROUND_SPRING, SPRING
    return [[k0 + k, -k, F(0), F(0)], [-k, k, F(0), F(0)], [F(0), F(0), F(1), F(0)],
            [F(0), F(0), F(0), F(1)]]


def digital_damper():
    """x[k+1] = a x + w, z = c x + d w."""
    return [[FILTER_POLE]], [[F(1)]], [[FILTER_GAIN]], [[FILTER_DIRECT]]


def exact_input_excess() -> F:
    """2 min Re G(e^{iθ}) = 2 (d − c/(1 + a)), reached at θ = π."""
    return 2 * (FILTER_DIRECT - FILTER_GAIN / (1 + FILTER_POLE))


def rat(x: F) -> dict:
    return {"num": x.numerator, "den": x.denominator}


def main() -> int:
    good = {}
    good["ct_mechanism"] = ct_passivity_certificate(*mechanism())
    good["ct_mechanism_excess"] = ct_passivity_certificate(*mechanism(), rho=2 * DAMPER)
    good["ct_two_mass"] = ct_passivity_certificate(*two_mass(sensor=1), P=two_mass_energy())
    nu = exact_input_excess() * CLAIM
    good["digital_damper"] = passivity_certificate(*digital_damper(), nu=nu)
    P = [[F(x["num"], x["den"]) for x in row] for row in good["ct_mechanism"]["P"]]
    print(f"mechanism: storage V = {P[0][0]} q² + {P[1][1]} v² (the physical energy k q² + "
          f"m v², counted twice); output excess rho = {2 * DAMPER} = 2c")
    print(f"digital damper: input excess nu = {nu} = {float(nu):.4f} certified "
          f"(exact limit {exact_input_excess()} = {float(exact_input_excess()):.4f})")
    bad = {}
    c = copy.deepcopy(good["ct_two_mass"])
    c["C"] = [[rat(x) for x in row] for row in two_mass(sensor=2)[2]]
    bad["ct_noncollocated"] = c  # sensor moved to the other mass
    c = copy.deepcopy(good["ct_mechanism_excess"])
    c["rho"] = rat(2 * DAMPER * TAMPER)
    bad["ct_excess_too_large"] = c  # claims more damping than there is
    c = copy.deepcopy(good["digital_damper"])
    c["nu"] = rat(exact_input_excess() * TAMPER)
    bad["nu_too_large"] = c  # claims more than the exact input excess
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(tampered) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_passivity_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_passivity_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
