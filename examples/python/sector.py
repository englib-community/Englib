#!/usr/bin/env python3
"""Certify a loop with a nonlinear part: stable for every nonlinearity in a sector.

Most loops are linear except for one part: an amplifier that saturates, a valve with a dead
zone, an actuator whose gain is only known within a range. Little is known about that part,
only a **sector**: its output ``φ`` lies between ``a·y`` and ``b·y`` for its input ``y``. A
saturation and a dead zone lie in the sector ``[0, 1]``; an actuator that gives between 50 %
and 100 % of the command lies in ``[1/2, 1]``.

``sector_certificate`` (untrusted Python, exact fractions) looks for a Lyapunov matrix ``P``
and multipliers ``τ`` (an LMI, solved in pure Python); Lean checks the certificate
(``dlti-sector``) and proves that ``V(x) = xᵀPx`` shrinks by ``ρ`` at every step **for every
nonlinearity in the sector**, even one that changes with time (the discrete-time circle
criterion). Nothing is claimed outside the sector, and no certificate does not prove that the
loop is unstable.

Systems (SI units, sampled every ``STEP`` seconds):
* ``damper_saturation``: a mass on a spring with little damping, plus a velocity feedback
  through an amplifier that saturates (sector ``[0, 1]``): stable whatever the saturation
  level, dead zone or other nonlinearity in the sector.
* ``cart_uncertain_actuator``: a cart (no spring, unstable without control) with the
  feedback ``u = −φ(K x)``, where the actuator gives between ``ACT_LOW`` and 100 % of the
  command. With ``[0, 1]`` (the actuator may give nothing) no certificate exists: indeed a
  cart without force drifts.
* ``ct_damper_saturation`` and ``ct_cart_uncertain_actuator``: the same two loops in
  continuous time, ``ẋ = A x + B φ(t)`` (``ctlti-sector``), certified with a decay rate ``α``
  (``V̇ ≤ −2αV``). Since the sector ``[0, 1]`` includes ``φ = 0``, the damper's ``α`` cannot
  exceed its own damping rate ``DAMPING / 2``; the cart's ``α`` is close to ``1``, the rate of
  the loop with the weakest actuator (poles of ``s² + 2s + 2``).
* ``popov_spring``: the lightly damped spring with an extra nonlinear stiffness ``f(x)``
  anywhere in ``[0, STIFF_K]`` (a spring that hardens, a contact). The circle criterion
  refuses it: a stiffness that may change with time can pump energy in (parametric
  resonance). A **fixed** nonlinear stiffness cannot, and the Popov criterion
  (``ctlti-popov``, ``popov_certificate``) proves it, with the Lur'e–Postnikov function
  ``V = xᵀPx + 2η ∫₀^{x} f``.

Usage:
    python3 sector.py            # build, check, print a summary
    python3 sector.py --write    # also refresh examples/certificates/

Question: Is a loop with a saturating or uncertain actuator stable, whatever its exact
    nonlinearity?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, popov_certificate, sector_certificate

STEP = F(1, 10)                  # sampling period h (s)
SPRING = F(4)                    # spring stiffness per unit mass (N/m/kg)
DAMPING = F(1, 5)                # damping per unit mass (N·s/m/kg)
DAMPER_GAIN = [F(0), F(2)]       # velocity feedback through the saturating amplifier
CART_GAIN = [F(4), F(4)]         # cart feedback u = −φ(4 x + 4 v)
ACT_LOW = F(1, 2)                # the actuator gives at least 50 % of the command
STIFF_K = F(2)                   # extra nonlinear stiffness in [0, STIFF_K] (N/m/kg)
SAT_LEVEL = F(1, 10)             # saturation level of the simulated amplifier (N)
SIM_STEPS = 400                  # simulated steps (40 s)
START = [F(1), F(0)]             # simulated start: 1 m, at rest


def rat(x: F) -> dict:
    return {"num": x.numerator, "den": x.denominator}


def damper():
    """Semi-implicit Euler of ``ẍ = −k x − c ẋ + u``: ``v⁺ = v + h(−k x − c v + u)``,
    ``x⁺ = x + h v⁺``; returns ``A`` and the input column."""
    h, k, c = STEP, SPRING, DAMPING
    return [[1 - h * h * k, h - h * h * c], [-h * k, 1 - h * c]], [[h * h], [h]]


def cart():
    """The sampled cart (zero-order hold), mass 1 kg."""
    return [[F(1), STEP], [F(0), F(1)]], [[STEP * STEP / 2], [STEP]]


def ct_damper():
    """``ẍ = −k x − c ẋ + u`` in continuous time; returns ``A`` and the input column."""
    return [[F(0), F(1)], [-SPRING, -DAMPING]], [[F(0)], [F(1)]]


def ct_cart():
    """The cart in continuous time, mass 1 kg."""
    return [[F(0), F(1)], [F(0), F(0)]], [[F(0)], [F(1)]]


def frac(r: dict) -> F:
    return F(r["num"], r["den"])


def simulate(A, Bu, K, phi, steps=SIM_STEPS):
    """Exact simulation of ``x⁺ = A x − Bu φ(K x)``; returns the final ``|x|²``."""
    x = list(START)
    for _ in range(steps):
        u = phi(sum(k * xi for k, xi in zip(K, x)))
        x = [sum(A[i][j] * x[j] for j in range(2)) - Bu[i][0] * u for i in range(2)]
    return float(sum(v * v for v in x))


def main() -> int:
    good = {}
    A, Bu = damper()
    good["damper_saturation"] = sector_certificate(A, [[-b[0]] for b in Bu], [DAMPER_GAIN],
                                                   [(0, 1)])
    sat = lambda y: max(-SAT_LEVEL, min(SAT_LEVEL, y))
    print(f"damper with a saturating amplifier, sector [0, 1]: certified; simulated with a "
          f"saturation at {float(SAT_LEVEL)} N, |x|² after {SIM_STEPS} steps = "
          f"{simulate(A, Bu, DAMPER_GAIN, sat):.2e}")
    A, Bu = cart()
    good["cart_uncertain_actuator"] = sector_certificate(A, [[-b[0]] for b in Bu],
                                                         [CART_GAIN], [(ACT_LOW, 1)])
    print(f"cart, actuator between {float(ACT_LOW) * 100:.0f} % and 100 %: certified")
    try:
        sector_certificate(A, [[-b[0]] for b in Bu], [CART_GAIN], [(0, 1)])
        print("cart, actuator between 0 % and 100 %: certified (UNEXPECTED)")
        return 1
    except ValueError as e:
        print(f"cart, actuator between 0 % and 100 %: refused ({e}); without force the cart "
              f"drifts")
    A, Bu = ct_damper()
    good["ct_damper_saturation"] = sector_certificate(A, [[-b[0]] for b in Bu], [DAMPER_GAIN],
                                                      [(0, 1)], continuous=True)
    alpha = frac(good["ct_damper_saturation"]["alpha"])
    print(f"damper in continuous time, sector [0, 1]: certified, alpha = {float(alpha):.4f} "
          f"(at most DAMPING / 2 = {float(DAMPING / 2)})")
    if alpha > DAMPING / 2:
        print("UNEXPECTED: alpha above the open-loop damping rate")
        return 1
    A, Bu = ct_cart()
    good["ct_cart_uncertain_actuator"] = sector_certificate(
        A, [[-b[0]] for b in Bu], [CART_GAIN], [(ACT_LOW, 1)], continuous=True)
    alpha = frac(good["ct_cart_uncertain_actuator"]["alpha"])
    print(f"cart in continuous time, actuator between {float(ACT_LOW) * 100:.0f} % and 100 %: "
          f"certified, alpha = {float(alpha):.4f}")
    A, Bu = ct_damper()
    stiff = [[F(1), F(0)]]  # the nonlinearity acts on the position
    try:
        sector_certificate(A, [[-b[0]] for b in Bu], stiff, [(0, STIFF_K)], continuous=True)
        print("spring, stiffness changing with time: certified (UNEXPECTED)")
        return 1
    except ValueError:
        print(f"spring with an extra stiffness in [0, {STIFF_K}] that may change with time: "
              f"refused by the circle criterion")
    good["popov_spring"] = popov_certificate(A, [[-b[0]] for b in Bu], stiff, [STIFF_K])
    alpha = frac(good["popov_spring"]["alpha"])
    print(f"the same with a fixed nonlinear stiffness: certified by the Popov criterion, "
          f"alpha = {float(alpha):.4f}")
    bad = {}
    c = copy.deepcopy(good["cart_uncertain_actuator"])
    c["a"] = [rat(ACT_LOW / 2)]
    bad["actuator_weaker"] = c  # claims the same proof for an actuator down to 25 %
    c = copy.deepcopy(good["damper_saturation"])
    c["rho"] = rat(F(c["rho"]["num"], c["rho"]["den"]) / 2)
    bad["decay_too_fast"] = c  # claims a decay the loop does not have
    c = copy.deepcopy(good["ct_damper_saturation"])
    c["alpha"] = rat(DAMPING)
    bad["ct_faster_than_damping"] = c  # claims twice the open-loop rate, impossible here
    c = copy.deepcopy(good["popov_spring"])
    c["k"] = [rat(10 * STIFF_K)]
    bad["popov_wider_sector"] = c  # the same proof claimed for a stiffness up to 20
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(tampered) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        print(f"{name:36s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_sector_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_sector_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
