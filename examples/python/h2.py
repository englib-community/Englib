#!/usr/bin/env python3
"""Certify how strongly a system responds to random shaking: the H₂ norm.

A mass on a spring with a damper, shaken by a random force ``w`` (white noise of unit
intensity); the output ``z`` is the position. The squared ``H₂`` norm is the mean square
position in steady state, and also the total energy of the response to one sharp kick. Where
``H∞`` (``hinf.py``) bounds the worst force, ``H₂`` measures the typical one.

``h2_certificate`` and ``ct_h2_certificate`` (untrusted Python) solve a Lyapunov equation
exactly, with fractions; Lean checks the certificate (``dlti-h2``, ``ctlti-h2``) and proves
that the impulse responses have total energy at most ``ν``.

Systems (natural frequency ω₀ = 2 rad/s):
* ``light`` (ζ = 0.05) and ``damped`` (ζ = 0.5), in continuous time, where the exact value
  is ``1/(4 ζ ω₀³)``;
* the same, sampled with period ``h`` (semi-implicit Euler): ``ν/h`` is then close to the
  continuous value.

Usage:
    python3 h2.py            # build, check, print a summary
    python3 h2.py --write    # also refresh examples/certificates/

Question: How much does a system shake under random forces (its H2 norm)?
Topic: Control
"""

from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, ct_h2_certificate, h2_certificate

H = F(1, 10)       # sampling period (s)
OMEGA2 = F(4)      # ω₀² (rad²/s²)
DAMPING = {"light": F(2, 10), "damped": F(2)}  # 2ζω₀ (1/s): ζ = 0.05 and ζ = 0.5
TAMPER = F(9, 10)  # the tampered certificate claims ν this much smaller


def oscillator_ct(two_zeta_omega: F):
    """ẋ = v, v̇ = −ω₀² x − 2ζω₀ v + w, z = x."""
    return [[F(0), F(1)], [-OMEGA2, -two_zeta_omega]], [[F(0)], [F(1)]], [[F(1), F(0)]]


def oscillator(two_zeta_omega: F):
    """Semi-implicit Euler: v ← v + h(−ω₀² x − 2ζω₀ v + w), then x ← x + h v."""
    a = 1 - two_zeta_omega * H
    A = [[1 - H * H * OMEGA2, H * a], [-H * OMEGA2, a]]
    return A, [[H * H], [H]], [[F(1), F(0)]], [[F(0)]]


def exact_ct(two_zeta_omega: F) -> F:
    """Squared H₂ norm of the continuous oscillator: 1/(4 ζ ω₀³) = 1/(2 · 2ζω₀ · ω₀²)."""
    return 1 / (2 * two_zeta_omega * OMEGA2)


def nu(c: dict) -> F:
    return F(c["nu"]["num"], c["nu"]["den"])


def main() -> int:
    good = {}
    for name, d in DAMPING.items():
        good[f"ct_{name}"] = ct_h2_certificate(*oscillator_ct(d))
        good[name] = h2_certificate(*oscillator(d))
        print(f"{name:7s} continuous: nu = {float(nu(good[f'ct_{name}'])):.6f} "
              f"(exact {float(exact_ct(d)):.6f}); rms position ≈ "
              f"{math.sqrt(nu(good[f'ct_{name}'])):.4f} under unit white noise")
    for name in DAMPING:
        print(f"{name:7s} sampled:    nu = {float(nu(good[name])):.6f}; nu/h = "
              f"{float(nu(good[name]) / H):.4f}, close to the continuous value (unit noise held "
              f"for one step of h seconds carries h times the energy)")
    bad = {}
    c = copy.deepcopy(good["ct_light"])
    v = nu(c) * TAMPER
    c["nu"] = {"num": v.numerator, "den": v.denominator}
    bad["ct_nu_too_small"] = c  # claims a 10 % smaller bound
    c = copy.deepcopy(good["damped"])
    c["A"] = good["light"]["A"]
    bad["wrong_system"] = c  # the damped system's certificate reused for the light one
    c = copy.deepcopy(good["ct_damped"])
    c["D"] = [[{"num": 1, "den": 10}]]
    bad["ct_feedthrough"] = c  # continuous time with D ≠ 0: the H₂ norm is infinite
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
            (out / f"valid_h2_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_h2_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
