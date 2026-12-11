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

Usage:
    python3 invariant_ellipsoid.py            # build, check, print a summary
    python3 invariant_ellipsoid.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, ellipsoid_contains, inverse
from englib_cert import invariant_ellipsoid_certificate as certificate

# cart (SI units: m, m/s, N, s)
STEP = F(1, 10)                  # sampling period h
GAIN = [F(4), F(4)]              # feedback K: u = −(4 x + 4 v)
U_MAX = F(10)                    # motor force limit
V_MAX = F(2)                     # speed limit
W_MAX = F(1)                     # disturbance force bound
# positioner (rad, rad/s, V, s): θ̇ = ω, ω̇ = −2 ω + 2 u + w, u = −(4 θ + 1 ω)
POS_A = [[F(0), F(1)], [F(-8), F(-4)]]   # closed loop
POS_GAIN = [F(4), F(1)]
VOLT_MAX = F(12)
ANGLE_MAX = F(1)
TORQUE_MAX = F(1, 4)              # disturbance bound (per unit inertia)
TAMPER = F(4, 5)                  # the tampered certificate claims a speed limit 20 % lower


def cart():
    """Closed loop x[k+1] = (A − B K) x[k] + B w[k] of the sampled cart (zero-order hold)."""
    A = [[F(1), STEP], [F(0), F(1)]]
    B = [STEP * STEP / 2, STEP]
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
