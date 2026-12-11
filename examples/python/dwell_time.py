#!/usr/bin/env python3
"""Certify that switching between controllers is safe when it is slow enough: dwell time.

A machine often switches between controllers or operating points: a fast mode and a precise
mode, two gears, a gain schedule. Each mode alone can be stable, and yet switching between
them at every step can make the state grow without bound. When no single Lyapunov function
covers every mode (``dlti-switched-lyapunov`` refuses), stability can still be proved for
switching that is **slow enough**: each mode keeps its own ``V_m(x) = xᵀ P_m x``, a switch
costs at most a factor ``jump``, every step in a mode wins back a factor ``λ``, and after
``τ`` steps the gain beats the cost (``jump · λ^τ < 1``).

``dwell_time_certificate`` (untrusted Python, exact fractions) picks the shapes ``P_m``, the
rates and the shortest dwell time ``τ``; Lean checks the certificate (``dlti-dwell-time``) and
proves that ``V(x[k]) ≤ jump · θ^{⌊k/τ⌋} V(x[0])`` (``θ = jump λ^τ < 1``) for every switching
sequence whose switches are at least ``τ`` steps apart.

System: two modes ``A₁ = [[1/2, 2], [0, 1/2]]`` and ``A₂ = A₁ᵀ``. Each is stable (both
eigenvalues are ``1/2``), but ``A₁ A₂`` has an eigenvalue above 4: alternating at every step,
the state grows. The certificate proves decay when each mode is kept at least 6 steps.

Usage:
    python3 dwell_time.py            # build, check, print a summary
    python3 dwell_time.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, dwell_time_certificate, switched_lyapunov_certificate

COUPLING = F(2)       # the off-diagonal entry that makes fast switching unstable
POLE = F(1, 2)        # both eigenvalues of each mode
STEPS = 60            # length of the simulations printed
START = [F(1), F(1)]  # starting state of the simulations


def modes():
    A1 = [[POLE, COUPLING], [F(0), POLE]]
    A2 = [[POLE, F(0)], [COUPLING, POLE]]
    return [A1, A2]


def simulate(As, period: int) -> float:
    """Largest |x| over the last 10 steps when the mode changes every ``period`` steps."""
    x = START[:]
    sizes = []
    for k in range(STEPS):
        A = As[(k // period) % 2]
        x = [sum(A[i][j] * x[j] for j in range(2)) for i in range(2)]
        sizes.append(max(abs(float(v)) for v in x))
    return max(sizes[-10:])


def rat(x: F) -> dict:
    return {"num": x.numerator, "den": x.denominator}


def frac(r: dict) -> F:
    return F(r["num"], r["den"])


def main() -> int:
    As = modes()
    try:
        switched_lyapunov_certificate(As)
        print("a common Lyapunov certificate exists (unexpected)")
    except ValueError as e:
        print(f"one certificate for every switching sequence: refused ({e})")
    good = {"two_modes": dwell_time_certificate(As)}
    c = good["two_modes"]
    tau = c["dwell"]
    print(f"dwell time certified: {tau} steps (lambda = {float(frac(c['lambda'])):.4f}, "
          f"jump = {float(frac(c['jump'])):.1f})")
    for period in (1, 2, tau):
        print(f"  switching every {period:2d} steps: |x| ≈ {simulate(As, period):.3g} "
              f"after {STEPS} steps")

    bad = {}
    b = copy.deepcopy(c)
    b["dwell"] = 3
    bad["dwell_too_short"] = b  # 3 steps do not win back what a switch costs
    b = copy.deepcopy(c)
    b["jump"] = rat(frac(c["jump"]) / 2)
    bad["switch_too_cheap"] = b  # claims a switch costs half as much
    b = copy.deepcopy(c)
    b["modes"][1]["A"] = [[rat(x) for x in row] for row in [[POLE, F(0)], [3 * COUPLING, POLE]]]
    bad["other_mode"] = b  # the certificate reused for a stronger coupling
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
            (out / f"valid_dwell_time_{name}.json").write_text(json.dumps(c) + "\n")
        for name, c in bad.items():
            (out / f"invalid_dwell_time_{name}.json").write_text(json.dumps(c) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
