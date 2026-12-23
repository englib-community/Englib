#!/usr/bin/env python3
"""Bound the rounding error of sums, dot products, polynomials, linear solves (triangular, LU,
L D Lᵀ) and loops (linear recurrences, filters, feedback) and formulas computed in floating
point.

Usage:
    python3 float_error_bound.py            # build, check, print a summary
    python3 float_error_bound.py --write    # also refresh examples/certificates/

Question: How far can a sum, dot product, polynomial, linear solve, loop or formula computed in
floating point be off?
Topic: How wrong can a computer model be?
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, float_error_bound_certificate

# exp(x) by its Taylor polynomial of degree 5 at x = 0.25, in binary64.
EXP5 = float_error_bound_certificate(
    "binary64", "horner", coefficients=[1, 1, 1 / 2, 1 / 6, 1 / 24, 1 / 120], x=0.25)
# (x - 1)^7 expanded, near its root: the classical ill-conditioned evaluation.
P7 = float_error_bound_certificate(
    "binary64", "horner", coefficients=[-1, 7, -21, 35, -35, 21, -7, 1], x=1.001)
# A dot product of 1000 terms in binary32 (a load combination, for example).
DOT = float_error_bound_certificate("binary32", "dot", a=[(i % 7) / 8 for i in range(1000)],
                                   b=[1 + i / 1024 for i in range(1000)])
# Ten times 0.1 (the double nearest 0.1), summed in any order.
TENTHS = float_error_bound_certificate("binary64", "sum", terms=[0.1] * 10)
# Forward substitution: x_i = b_i + 0.9 x_(i-1), a filter or a stock carried over 20 steps.
STEPS = 20
LOWER = [[1 if i == j else (-0.9 if j == i - 1 else 0) for j in range(STEPS)]
         for i in range(STEPS)]
FILTER = float_error_bound_certificate("binary64", "lower", matrix=LOWER, rhs=[1.0] * STEPS)
# Back substitution with an upper triangular factor (1/3 on the diagonal, 0.7 above).
UPPER = [[1 / 3 if i == j else (0.7 if j > i else 0) for j in range(6)] for i in range(6)]
BACK = float_error_bound_certificate("binary64", "upper", matrix=UPPER,
                                     rhs=[0.1 * (k + 1) for k in range(6)])
# LU: a bar of 8 elements fixed at both ends (stiffness 2, -1), a unit load at each node.
N = 8
BAR = [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(N)] for i in range(N)]
LU = float_error_bound_certificate("binary64", "lu", matrix=BAR, rhs=[1] * N)
# The same symmetric system by L D Lᵀ.
LDLT = float_error_bound_certificate("binary64", "ldlt", matrix=BAR, rhs=[1] * N)
# The same symmetric positive definite system by Cholesky's method, with square roots.
CHOL = float_error_bound_certificate("binary64", "cholesky", matrix=BAR, rhs=[1] * N)
# The same sum with every addition truncated (rounding toward zero): twice the bound.
TENTHS_RZ = float_error_bound_certificate("binary64", "sum", terms=TENTHS["terms"],
                                          rounding="towardZero")
# The dot product in binary64 on x87 registers (64-bit significands), stored or not: double
# rounding, covered by rounding in binary64Extended then possibly in binary64.
DOT_X87 = float_error_bound_certificate("binary64", "dot", a=DOT["a"], b=DOT["b"],
                                        intermediate="binary64Extended")
# Products of small signals in binary32 on hardware that flushes subnormal results to zero (a
# DSP, a GPU kernel compiled with fast math): 1e-20 squared is below the least normal number.
TINY = float_error_bound_certificate("binary32", "dot", a=[1e-20] * 16, b=[1e-20] * 16,
                                     subnormals="flush")
# The area of a needle-like triangle (Kahan, "Miscalculating area and angles of a needle-like
# triangle"): sides a >= b >= c as doubles. Heron's formula sqrt(s (s-a) (s-b) (s-c)) loses
# most digits in s - a; Kahan's arrangement sqrt((a+(b+c)) (c-(a-b)) (c+(a-b)) (a+(b-c))) / 4
# does not: a - b and c - (a - b) are exact (the checker sees it), so its bound is tiny.
NEEDLE = [100000.0, 99999.99979, 0.00029]
HERON_STEPS = [("add", [0, 1]), ("add", [4, 2]), ("div", [5, 3]), ("sub", [6, 0]),
               ("sub", [6, 1]), ("sub", [6, 2]), ("mul", [6, 7]), ("mul", [10, 8]),
               ("mul", [11, 9]), ("sqrt", [12])]
KAHAN_STEPS = [("sub", [1, 2]), ("add", [0, 4]), ("sub", [0, 1]), ("add", [2, 6]),
               ("sub", [2, 6]), ("add", [1, 2]), ("add", [0, 9]), ("mul", [10, 8]),
               ("mul", [11, 7]), ("mul", [12, 5]), ("sqrt", [13]), ("div", [14, 3])]
KAHAN = float_error_bound_certificate(
    "binary64", "formula", inputs=NEEDLE + [4],
    program=[{"op": o, "args": a} for o, a in KAHAN_STEPS])
HERON = float_error_bound_certificate(
    "binary64", "formula", inputs=NEEDLE + [2],
    program=[{"op": o, "args": a} for o, a in HERON_STEPS])
# A low-pass filter x' = 0.9 x + 0.1 u in binary32, inputs within [-1, 1]: at every step.
FILTER32 = float_error_bound_certificate("binary32", "recurrence", matrix=[["9/10"]],
                                         input_matrix=[["1/10"]], initial=[0], input_bound=1)
# An integrator x' = x + 0.001 u (no contraction): over 10000 steps only.
INTEGRATOR = float_error_bound_certificate("binary64", "recurrence", matrix=[[1]],
                                           input_matrix=[["1/1000"]], initial=[0],
                                           input_bound=1, steps=10000)
# A lightly damped oscillator x' = 0.99 R x + B u (R a rotation of about 0.1 rad): it does not
# contract in one step, only over several; contraction_steps gives their number.
C, S = Fraction(99, 100) * Fraction(995, 1000), Fraction(99, 100) * Fraction(998, 10000)
OSC = [[C, -S], [S, C]]
OSCILLATOR = float_error_bound_certificate("binary64", "recurrence", matrix=OSC,
                                           input_matrix=[["1/100"], [0]], initial=[1, 0],
                                           input_bound=1, contraction_steps=32)

GOOD = {"float_error_bound": EXP5, "float_error_bound_p7": P7,
        "float_error_bound_dot": DOT, "float_error_bound_sum": TENTHS,
        "float_error_bound_lower": FILTER, "float_error_bound_upper": BACK,
        "float_error_bound_lu": LU, "float_error_bound_ldlt": LDLT,
        "float_error_bound_cholesky": CHOL, "float_error_bound_sum_toward_zero": TENTHS_RZ,
        "float_error_bound_filter": FILTER32, "float_error_bound_integrator": INTEGRATOR,
        "float_error_bound_oscillator": OSCILLATOR, "float_error_bound_dot_x87": DOT_X87,
        "float_error_bound_dot_flush": TINY, "float_error_bound_kahan_triangle": KAHAN,
        "float_error_bound_heron_triangle": HERON}
BAD = {
    # a tenth of the proved bound: not shown
    "float_error_bound_tight": {**P7, "bound": 2e-14},
    # 60000 + 60000 overflows binary16 (largest finite 65504)
    "float_error_bound_overflow": float_error_bound_certificate(
        "binary16", "sum", terms=[60000, 60000], bound=1),
    "float_error_bound_length": {**DOT, "b": DOT["b"][:-1]},
    "float_error_bound_algorithm": {**TENTHS, "algorithm": "kahan"},
    # the matrix of back substitution given to forward substitution: not lower triangular
    "float_error_bound_triangle": {**BACK, "algorithm": "lower"},
    # a zero on the diagonal: no solution to bound
    # a zero first pivot: LU without pivoting cannot start (reorder the rows first)
    "float_error_bound_lu_pivot": {**LU, "matrix": [[0] + LU["matrix"][0][1:]]
                                   + LU["matrix"][1:]},
    # L D Lᵀ needs a symmetric matrix
    "float_error_bound_ldlt_symmetric": {**LDLT, "matrix": [LDLT["matrix"][0][:1] + ["-1/2"]
                                         + LDLT["matrix"][0][2:]] + LDLT["matrix"][1:]},
    # the bound of rounding to nearest does not hold for truncation
    "float_error_bound_sum_toward_zero_tight": {**TENTHS, "rounding": "towardZero"},
    # the bound that keeps subnormal numbers does not hold when they are flushed to zero
    "float_error_bound_dot_flush_tight": {**TINY, "bound": float_error_bound_certificate(
        "binary32", "dot", a=TINY["a"], b=TINY["b"])["bound"]},
    # Heron's formula on the needle-like triangle cannot claim the bound of Kahan's
    "float_error_bound_heron_triangle_tight": {**HERON, "bound": KAHAN["bound"]},
    # a step that reads a place not yet computed
    "float_error_bound_formula_order": {**KAHAN, "program": [{"op": "sqrt", "args": [20]}]},
    # symmetric but not positive definite: Cholesky's method has no real square root to take
    "float_error_bound_cholesky_indefinite": {**CHOL, "matrix": [["1", "2"], ["2", "1"]],
                                              "rhs": ["1", "1"]},
    # an integrator does not contract: no bound at every step
    "float_error_bound_integrator_forever": {**{k: v for k, v in INTEGRATOR.items()
                                                if k != "steps"}, "stateBound": 100},
    # over 4 steps the oscillator does not contract yet
    "float_error_bound_oscillator_short": {**OSCILLATOR, "contractionSteps": 4},
    "float_error_bound_pivot": {**BACK, "matrix": [[0] + r[1:] if i == 0 else r
                                                   for i, r in enumerate(BACK["matrix"])]},
}


def main() -> int:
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
