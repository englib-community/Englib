#!/usr/bin/env python3
"""Certify how much a system amplifies a disturbance: the H∞ (energy) gain.

A mass on a spring with a damper, pushed by a disturbance force ``w``; the output ``z`` is
the position. Sampled with period ``h`` (semi-implicit Euler), the system is
``x[k+1] = A x[k] + B w[k]``, ``z[k] = C x[k]``. Its energy gain ``γ`` bounds the position
energy by the force energy, ``Σ z² ≤ γ² Σ w²`` from rest, for **every** force history: the
worst case is a force at the resonance frequency.

``bounded_real_certificate`` (untrusted Python) finds ``γ`` and a storage matrix ``P`` with a
floating-point Riccati solver, rounds them to fractions and factorises the bounded-real
matrix exactly. Lean checks it (``dlti-bounded-real``); the solver is never trusted.

Systems:
* ``light``: light damping (ζ = 0.05), a sharp resonance and a large gain;
* ``damped``: more damping (ζ = 0.5), a much smaller gain.

The same oscillators in continuous time, ``ẋ = A x + B w`` before sampling, get
``ctlti-bounded-real`` certificates (``ct_bounded_real_certificate``), with the integral
bound ``∫ z² ≤ γ² ∫ w²``.

For comparison, the script also sweeps the frequency response (floating point, display
only): the certified ``γ`` sits just above its peak.

Usage:
    python3 hinf.py            # build, check, print a summary
    python3 hinf.py --write    # also refresh examples/certificates/

Question: How much can a disturbance shake a system (its H-infinity gain)?
Topic: Control
"""

from __future__ import annotations

import cmath
import copy
import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import (ENGLIB_HOME, bounded_real_certificate, check,
                         ct_bounded_real_certificate)

H = F(1, 10)       # sampling period (s)
OMEGA2 = F(4)      # ω₀² (rad²/s²): natural frequency 2 rad/s
SWEEP_POINTS = 20000  # frequencies in the display-only sweep
SWEEP_OMEGA_MAX = 20.0  # highest frequency (rad/s) of the continuous sweep
TAMPER = F(9, 10)  # the tampered certificate claims γ² this much smaller


def oscillator(two_zeta_omega: F):
    """Semi-implicit Euler: v ← v + h(−ω₀² x − 2ζω₀ v + w), then x ← x + h v."""
    a = 1 - two_zeta_omega * H
    A = [[1 - H * H * OMEGA2, H * a], [-H * OMEGA2, a]]
    B = [[H * H], [H]]
    return A, B, [[F(1), F(0)]], [[F(0)]]


def oscillator_ct(two_zeta_omega: F):
    """The unsampled oscillator: ẋ = v, v̇ = −ω₀² x − 2ζω₀ v + w."""
    return [[F(0), F(1)], [-OMEGA2, -two_zeta_omega]], [[F(0)], [F(1)]], [[F(1), F(0)]], [[F(0)]]


DAMPING = {"light": F(2, 10), "damped": F(2)}  # 2ζω₀ (1/s): ζ = 0.05 and ζ = 0.5
SYSTEMS = {name: oscillator(v) for name, v in DAMPING.items()}
SYSTEMS_CT = {name: oscillator_ct(v) for name, v in DAMPING.items()}


def sweep_peak(A, B, C, D, continuous: bool = False) -> float:
    """Largest |C (zI − A)⁻¹ B + D| on the unit circle, or on the imaginary axis up to
    ``SWEEP_OMEGA_MAX`` when ``continuous`` (2 × 2, one input, one output)."""
    (a, b), (c, d) = [[float(v) for v in row] for row in A]
    best = 0.0
    for k in range(SWEEP_POINTS + 1):
        if continuous:
            z = 1j * SWEEP_OMEGA_MAX * k / SWEEP_POINTS
        else:
            z = cmath.exp(1j * math.pi * k / SWEEP_POINTS)
        det = (z - a) * (z - d) - b * c
        inv = [[(z - d) / det, b / det], [c / det, (z - a) / det]]
        x = [inv[i][0] * float(B[0][0]) + inv[i][1] * float(B[1][0]) for i in range(2)]
        g = float(C[0][0]) * x[0] + float(C[0][1]) * x[1] + float(D[0][0])
        best = max(best, abs(g))
    return best


def main() -> int:
    certs = {name: bounded_real_certificate(*sys_) for name, sys_ in SYSTEMS.items()}
    certs_ct = {name: ct_bounded_real_certificate(*s) for name, s in SYSTEMS_CT.items()}
    for label, cs, systems, ct in (("sampled", certs, SYSTEMS, False),
                                   ("continuous", certs_ct, SYSTEMS_CT, True)):
        for name, c in cs.items():
            g2 = F(c["gamma2"]["num"], c["gamma2"]["den"])
            print(f"{name:8s} {label:10s} certified gain gamma ≈ {math.sqrt(g2):.4f}; "
                  f"frequency sweep peak {sweep_peak(*systems[name], continuous=ct):.4f}")
    bad = {}
    c = copy.deepcopy(certs["light"])
    g2 = F(c["gamma2"]["num"], c["gamma2"]["den"]) * TAMPER
    c["gamma2"] = {"num": g2.numerator, "den": g2.denominator}
    bad["gain_too_small"] = c  # claims a smaller gain with the same P: the identity fails
    c = copy.deepcopy(certs["damped"])
    c["A"] = certs["light"]["A"]
    bad["wrong_system"] = c  # the damped system's certificate reused for the light one
    c = copy.deepcopy(certs_ct["light"])
    g2 = F(c["gamma2"]["num"], c["gamma2"]["den"]) * TAMPER
    c["gamma2"] = {"num": g2.numerator, "den": g2.denominator}
    bad["ct_gain_too_small"] = c
    good = {**certs, **{f"ct_{k}": v for k, v in certs_ct.items()}}
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(tampered) {k}" for k in bad]
    ok_all = True
    print()
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        print(f"{name:28s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for name, c in good.items():
            (out / f"valid_bounded_real_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_bounded_real_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
