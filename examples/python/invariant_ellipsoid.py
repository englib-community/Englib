#!/usr/bin/env python3
"""Certify a safe operating region: commands within the actuator limits, forever.

A controller ``u = K x`` is designed for a linear model, but a real motor gives at most its
rated force and a real valve opens at most fully. While the commands stay within these limits,
the linear model holds and its guarantees apply. This example certifies a region of starting
states, an **ellipsoid** ``xᵀ P x ≤ 1``, such that:

* a motion that starts in it **stays in it**, even when a disturbance ``w`` with
  ``|w|² ≤ μ`` pushes the system at every moment;
* everywhere in it, every **limit** holds: the motor command stays within its rating and the
  speed within its limit.

So from any starting state in the ellipsoid, the motor never saturates and the speed never
exceeds its limit, whatever the disturbance (within ``μ``). Nothing is claimed for a start
outside the ellipsoid.

``invariant_ellipsoid_certificate`` (untrusted Python, exact fractions) builds the largest
ellipsoid of a given shape that respects the limits; Lean checks the certificate
(``dlti-invariant-ellipsoid``, ``ctlti-invariant-ellipsoid``) and proves both claims.

Systems:
* ``cart``: a cart of mass 1 kg pushed by a motor, sampled every ``h`` seconds, with the
  feedback ``u = −K x`` (position and speed); the motor gives at most ``U_MAX``, the speed
  must stay below ``V_MAX``, and a disturbance force of at most ``W_MAX`` acts with the motor.
* ``positioner``: a motor turning an arm (continuous time), angle and angular speed, with a
  voltage limit and an angle limit, and a disturbance torque.
* ``cart_payload``: the cart picks up and drops a payload at any step, so its mass is 1 kg or
  2 kg, chosen by nobody (``dlti-switched-invariant-ellipsoid``): one ellipsoid works for both
  masses, whatever the sequence, with a smaller disturbance ``W_PAYLOAD``. The model is affine
  in ``1/m``, so the same certificate covers every mass between 1 and 2 kg, even one that
  changes at every step (Lean: ``VerifiedSwitchedEllipsoid.robust_limit_le``).
* ``cart_uncertain_mass``: the mass is known only to lie in ``UNCERTAIN_MASS``; the producer
  builds the models at the two ends of the range of ``1/m`` (``parameter_corners``), and one
  ellipsoid for both covers every mass in the range.
* ``cart_operating_box``: the cart must handle every start in a box of positions and speeds,
  ``|x| ≤ BOX_POSITION`` and ``|v| ≤ BOX_SPEED``. The ellipsoid of the default shape misses
  its corners; the producer then searches for another shape (an LMI, solved in pure Python)
  that contains the four corners. Lean proves the limits from every state in their convex
  hull, which is the whole box. ``cart_largest_box``: the largest box of the same proportions
  that the search can certify (``largest_operating_box``).
* ``positioner_operating_box``: the same in continuous time, for the box
  ``|θ| ≤ POS_BOX_ANGLE``, ``|ω| ≤ POS_BOX_SPEED``, which the default ellipsoid misses.

Usage:
    python3 invariant_ellipsoid.py            # build, check, print a summary
    python3 invariant_ellipsoid.py --write    # also refresh examples/certificates/

Question: From which starting states does a controller never saturate its motor, whatever the
    disturbance?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, check, ellipsoid_contains, inverse, largest_operating_box,
                         parameter_corners)
from englib_cert import invariant_ellipsoid_certificate as certificate
from englib_cert import switched_invariant_ellipsoid_certificate as switched_certificate

# cart (SI units: m, m/s, N, s)
STEP = F(1, 10)                  # sampling period h
GAIN = [F(4), F(4)]              # feedback K: u = −(4 x + 4 v)
U_MAX = F(10)                    # motor force limit
V_MAX = F(2)                     # speed limit
W_MAX = F(1)                     # disturbance force bound
MASSES = (F(1), F(2))            # cart without and with the payload
HEAVY = F(4)                     # a payload the certificate does not cover
W_PAYLOAD = F(1, 2)              # disturbance force bound with the payload
UNCERTAIN_MASS = (F(1, 2), F(4))  # a cart whose mass is only known to be in this range (kg)
# positioner (rad, rad/s, V, s): θ̇ = ω, ω̇ = −2 ω + 2 u + w, u = −(4 θ + 1 ω)
POS_A = [[F(0), F(1)], [F(-8), F(-4)]]   # closed loop
POS_GAIN = [F(4), F(1)]
VOLT_MAX = F(12)
ANGLE_MAX = F(1)
TORQUE_MAX = F(1, 4)              # disturbance bound (per unit inertia)
TAMPER = F(4, 5)                  # the tampered certificate claims a speed limit 20 % lower
BOX_POSITION = F(1)               # operating box of the cart: |x| ≤ 1 m ...
BOX_SPEED = F(1, 2)               # ... and |v| ≤ 0.5 m/s
OUTSIDE = [F(3, 2), F(0)]         # a start the tampered certificate adds: 1.5 m, at rest
POS_BOX_ANGLE = F(3, 10)          # operating box of the positioner: |θ| ≤ 0.3 rad ...
POS_BOX_SPEED = F(3)              # ... and |ω| ≤ 3 rad/s


def cart(mass=F(1)):
    """Closed loop x[k+1] = (A − B K) x[k] + B w[k] of the sampled cart (zero-order hold)."""
    A = [[F(1), STEP], [F(0), F(1)]]
    B = [STEP * STEP / (2 * mass), STEP / mass]
    Acl = [[A[i][j] - B[i] * GAIN[j] for j in range(2)] for i in range(2)]
    return Acl, [[B[0]], [B[1]]]


def rat(x: F) -> dict:
    return {"num": x.numerator, "den": x.denominator}


def reach(c: dict, i: int) -> float:
    """How far the ellipsoid reaches along state ``i``: ``√(P⁻¹)ᵢᵢ``."""
    P = [[F(v["num"], v["den"]) for v in row] for row in c["P"]]
    return math.sqrt(inverse(P)[i][i])


def main() -> int:
    good = {}
    A, B = cart()
    good["cart"] = certificate(A, B, [("motor force", GAIN, U_MAX), ("speed", [0, 1], V_MAX)],
                               mu=W_MAX * W_MAX)
    good["positioner"] = certificate(POS_A, [[0], [1]],
                                     [("motor voltage", POS_GAIN, VOLT_MAX),
                                      ("angle", [1, 0], ANGLE_MAX)],
                                     mu=TORQUE_MAX * TORQUE_MAX, continuous=True)
    c = good["cart"]
    print(f"cart: from any start in the ellipsoid, |u| ≤ {U_MAX} N and |v| ≤ {V_MAX} m/s "
          f"forever, for disturbances up to {W_MAX} N")
    print(f"  the ellipsoid reaches {reach(c, 0):.3f} m in position, {reach(c, 1):.3f} m/s "
          "in speed")
    for x in ([F(1, 2), 0], [F(-1, 2), F(1)], [F(1), 0]):
        print(f"  start at x = {float(x[0])} m, v = {float(x[1])} m/s: "
              f"{'covered' if ellipsoid_contains(c, x) else 'not covered'}")
    good["cart_payload"] = switched_certificate(
        [cart(m) for m in MASSES], [("motor force", GAIN, U_MAX), ("speed", [0, 1], V_MAX)],
        mu=W_PAYLOAD * W_PAYLOAD)
    c = good["cart_payload"]
    print(f"cart with a payload picked up and dropped at any step: |u| ≤ {U_MAX} N and "
          f"|v| ≤ {V_MAX} m/s for disturbances up to {W_PAYLOAD} N; the ellipsoid reaches "
          f"{reach(c, 0):.3f} m, {reach(c, 1):.3f} m/s; it also covers every mass between "
          f"{MASSES[0]} and {MASSES[1]} kg (the model is affine in 1/m)")
    lo, hi = UNCERTAIN_MASS
    good["cart_uncertain_mass"] = switched_certificate(
        parameter_corners(lambda inv_mass: cart(1 / inv_mass), inv_mass=(1 / hi, 1 / lo)),
        [("motor force", GAIN, U_MAX), ("speed", [0, 1], V_MAX)], mu=W_PAYLOAD * W_PAYLOAD)
    c = good["cart_uncertain_mass"]
    print(f"cart of unknown mass between {float(lo)} and {float(hi)} kg (even changing): the "
          f"limits hold for disturbances up to {W_PAYLOAD} N; the ellipsoid reaches "
          f"{reach(c, 0):.3f} m, {reach(c, 1):.3f} m/s")
    corners = [[sx * BOX_POSITION, sv * BOX_SPEED] for sx in (1, -1) for sv in (1, -1)]
    print(f"operating box |x| ≤ {float(BOX_POSITION)} m, |v| ≤ {float(BOX_SPEED)} m/s: "
          f"the default ellipsoid covers "
          f"{sum(ellipsoid_contains(good['cart'], x) for x in corners)} of its 4 corners")
    good["cart_operating_box"] = certificate(
        A, B, [("motor force", GAIN, U_MAX), ("speed", [0, 1], V_MAX)], mu=W_MAX * W_MAX,
        starts=corners)
    c = good["cart_operating_box"]
    print(f"  another ellipsoid, found by an LMI search, contains all 4 (it reaches "
          f"{reach(c, 0):.3f} m, {reach(c, 1):.3f} m/s): the limits hold from the whole box")
    t, good["cart_largest_box"] = largest_operating_box(
        A, B, [("motor force", GAIN, U_MAX), ("speed", [0, 1], V_MAX)], mu=W_MAX * W_MAX,
        corners=corners)
    print(f"  the largest box of these proportions the search certifies: "
          f"|x| ≤ {float(t * BOX_POSITION):.3f} m, |v| ≤ {float(t * BOX_SPEED):.3f} m/s")
    pos_limits = [("motor voltage", POS_GAIN, VOLT_MAX), ("angle", [1, 0], ANGLE_MAX)]
    pos_corners = [[sa * POS_BOX_ANGLE, sw * POS_BOX_SPEED] for sa in (1, -1) for sw in (1, -1)]
    print(f"positioner box |θ| ≤ {float(POS_BOX_ANGLE)} rad, |ω| ≤ {float(POS_BOX_SPEED)} "
          f"rad/s: the default ellipsoid covers "
          f"{sum(ellipsoid_contains(good['positioner'], x) for x in pos_corners)} of 4 corners")
    good["positioner_operating_box"] = certificate(
        POS_A, [[0], [1]], pos_limits, mu=TORQUE_MAX * TORQUE_MAX, continuous=True,
        starts=pos_corners)
    print("  an ellipsoid found by the search contains all 4")
    c = good["positioner"]
    print(f"positioner: |u| ≤ {VOLT_MAX} V and |θ| ≤ {ANGLE_MAX} rad for every t ≥ 0; the "
          f"ellipsoid reaches {reach(c, 0):.3f} rad, {reach(c, 1):.3f} rad/s")

    bad = {}
    c = copy.deepcopy(good["cart"])
    b2 = F(c["limits"][1]["b2"]["num"], c["limits"][1]["b2"]["den"])
    c["limits"][1]["b2"] = rat(b2 * TAMPER * TAMPER)
    bad["speed_limit_too_tight"] = c  # the ellipsoid reaches beyond the claimed limit
    c = copy.deepcopy(good["cart"])
    c["mu"] = rat(F(100))
    bad["disturbance_too_large"] = c  # a 10 N push could leave the ellipsoid
    c = copy.deepcopy(good["positioner"])
    c["alpha"] = rat(F(c["alpha"]["num"], c["alpha"]["den"]) * 2)
    bad["decay_too_fast"] = c  # claims a decay rate the loop does not have
    c = copy.deepcopy(good["cart_payload"])
    A, B = cart(HEAVY)
    c["modes"][1]["A"] = [[rat(x) for x in row] for row in A]
    c["modes"][1]["B"] = [[rat(x) for x in row] for row in B]
    bad["payload_too_heavy"] = c  # the certificate reused for a 4 kg cart
    c = copy.deepcopy(good["cart_operating_box"])
    c["starts"].append([rat(x) for x in OUTSIDE])
    bad["start_outside"] = c  # claims a start at 1.5 m too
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
            (out / f"valid_invariant_ellipsoid_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_invariant_ellipsoid_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
