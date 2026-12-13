"""Producer of ``gas-heating`` certificates: the heat taken by a flow of an ideal gas mixture
warmed or cooled at constant pressure, and optionally its entropy change, with the NASA Glenn
coefficients (McBride, Zehe and Gordon, NASA TP-2002-211556, 2002)."""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["gas_heating_certificate", "gas_heat", "gas_entropy_change", "NASA_GASES"]

#: Molar gas constant used by the report, J/(mol·K).
R = 8.314510

#: NASA Glenn coefficients (NASA TP-2002-211556, Appendix D), the same as
#: ``Englib/Core/Gas/Nasa.lean``: for each gas, ranges ``(tlo, thi, (a1..a7, b1, b2))``.
NASA_GASES = {
    "Ar": (
        (200.000, 1000.000, (0.000000000e+00, 0.000000000e+00, 2.500000000e+00, 0.000000000e+00,
          0.000000000e+00, 0.000000000e+00, 0.000000000e+00,
          -7.453750000e+02, 4.379674910e+00)),
        (1000.000, 6000.000, (2.010538475e+01, -5.992661070e-02, 2.500069401e+00, -3.992141160e-08,
          1.205272140e-11, -1.819015576e-15, 1.078576636e-19,
          -7.449939610e+02, 4.379180110e+00)),
    ),
    "CH4": (
        (200.000, 1000.000, (-1.766850998e+05, 2.786181020e+03, -1.202577850e+01, 3.917619290e-02,
          -3.619054430e-05, 2.026853043e-08, -4.976705490e-12,
          -2.331314360e+04, 8.904322750e+01)),
        (1000.000, 6000.000, (3.730042760e+06, -1.383501485e+04, 2.049107091e+01, -1.961974759e-03,
          4.727313040e-07, -3.728814690e-11, 1.623737207e-15,
          7.532066910e+04, -1.219124889e+02)),
    ),
    "CO": (
        (200.000, 1000.000, (1.489045326e+04, -2.922285939e+02, 5.724527170e+00, -8.176235030e-03,
          1.456903469e-05, -1.087746302e-08, 3.027941827e-12,
          -1.303131878e+04, -7.859241350e+00)),
        (1000.000, 6000.000, (4.619197250e+05, -1.944704863e+03, 5.916714180e+00, -5.664282830e-04,
          1.398814540e-07, -1.787680361e-11, 9.620935570e-16,
          -2.466261084e+03, -1.387413108e+01)),
    ),
    "CO2": (
        (200.000, 1000.000, (4.943650540e+04, -6.264116010e+02, 5.301725240e+00, 2.503813816e-03,
          -2.127308728e-07, -7.689988780e-10, 2.849677801e-13,
          -4.528198460e+04, -7.048279440e+00)),
        (1000.000, 6000.000, (1.176962419e+05, -1.788791477e+03, 8.291523190e+00, -9.223156780e-05,
          4.863676880e-09, -1.891053312e-12, 6.330036590e-16,
          -3.908350590e+04, -2.652669281e+01)),
    ),
    "H2": (
        (200.000, 1000.000, (4.078323210e+04, -8.009186040e+02, 8.214702010e+00, -1.269714457e-02,
          1.753605076e-05, -1.202860270e-08, 3.368093490e-12,
          2.682484665e+03, -3.043788844e+01)),
        (1000.000, 6000.000, (5.608128010e+05, -8.371504740e+02, 2.975364532e+00, 1.252249124e-03,
          -3.740716190e-07, 5.936625200e-11, -3.606994100e-15,
          5.339824410e+03, -2.202774769e+00)),
    ),
    "H2O": (
        (200.000, 1000.000, (-3.947960830e+04, 5.755731020e+02, 9.317826530e-01, 7.222712860e-03,
          -7.342557370e-06, 4.955043490e-09, -1.336933246e-12,
          -3.303974310e+04, 1.724205775e+01)),
        (1000.000, 6000.000, (1.034972096e+06, -2.412698562e+03, 4.646110780e+00, 2.291998307e-03,
          -6.836830480e-07, 9.426468930e-11, -4.822380530e-15,
          -1.384286509e+04, -7.978148510e+00)),
    ),
    "N2": (
        (200.000, 1000.000, (2.210371497e+04, -3.818461820e+02, 6.082738360e+00, -8.530914410e-03,
          1.384646189e-05, -9.625793620e-09, 2.519705809e-12,
          7.108460860e+02, -1.076003744e+01)),
        (1000.000, 6000.000, (5.877124060e+05, -2.239249073e+03, 6.066949220e+00, -6.139685500e-04,
          1.491806679e-07, -1.923105485e-11, 1.061954386e-15,
          1.283210415e+04, -1.586640027e+01)),
    ),
    "O2": (
        (200.000, 1000.000, (-3.425563420e+04, 4.847000970e+02, 1.119010961e+00, 4.293889240e-03,
          -6.836300520e-07, -2.023372700e-09, 1.039040018e-12,
          -3.391454870e+03, 1.849699470e+01)),
        (1000.000, 6000.000, (-1.037939022e+06, 2.344830282e+03, 1.819732036e+00, 1.267847582e-03,
          -2.188067988e-07, 2.053719572e-11, -8.193467050e-16,
          -1.689010929e+04, 1.738716506e+01)),
    ),
}


def _piece(gas: str, t: float):
    for tlo, thi, a in NASA_GASES[gas]:
        if tlo <= t <= thi:
            return a
    raise ValueError(f"{gas}: {t} K is outside the ranges of its coefficients")


def _h_r(gas: str, t: float) -> float:
    a = _piece(gas, t)
    return (-a[0] / t + a[1] * math.log(t) + a[2] * t + a[3] * t ** 2 / 2 + a[4] * t ** 3 / 3
            + a[5] * t ** 4 / 4 + a[6] * t ** 5 / 5 + a[7])


def _s_r(gas: str, t: float) -> float:
    a = _piece(gas, t)
    return (-a[0] / (2 * t ** 2) - a[1] / t + a[2] * math.log(t) + a[3] * t + a[4] * t ** 2 / 2
            + a[5] * t ** 3 / 3 + a[6] * t ** 4 / 4 + a[8])


def gas_heat(composition, flow, t1, t2) -> float:
    """Heat (W) taken by ``flow`` mol/s of the mixture ``composition`` (``{gas: fraction}``)
    warmed at constant pressure from ``t1`` to ``t2`` (K); floating point."""
    return float(flow) * R * sum(float(Fraction(y)) * (_h_r(g, float(t2)) - _h_r(g, float(t1)))
                                 for g, y in composition.items())


def gas_entropy_change(composition, flow, t1, t2, p1, p2) -> float:
    """Entropy change (W/K) of ``flow`` mol/s of the mixture from ``(t1, p1)`` to ``(t2, p2)``,
    composition unchanged; floating point."""
    return float(flow) * R * (sum(float(Fraction(y)) * (_s_r(g, float(t2)) - _s_r(g, float(t1)))
                                  for g, y in composition.items())
                              - math.log(float(Fraction(p2)) / float(Fraction(p1))))


def gas_heating_certificate(*, composition, flow, t1, t2, heat, tolerance, p1=None, p2=None,
                            entropy=None, entropy_tolerance=None) -> dict:
    """A ``gas-heating`` certificate: ``composition`` maps gases (``"N2"``, ``"CO2"``, ...) to
    mole fractions adding up to 1; ``flow`` in mol/s, temperatures in K, ``heat`` in W (from any
    solver, or ``gas_heat``) within ``tolerance`` W. Give ``p1``, ``p2``, ``entropy`` (W/K) and
    ``entropy_tolerance`` together to claim the entropy change too."""
    q = lambda x: _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))  # noqa: E731
    cert = {"kind": "gas-heating",
            "composition": [{"gas": g, "fraction": q(y)} for g, y in composition.items()],
            "flow": q(flow), "t1": q(t1), "t2": q(t2), "heat": q(heat), "tolerance": q(tolerance)}
    extra = (p1, p2, entropy, entropy_tolerance)
    if any(x is not None for x in extra):
        if any(x is None for x in extra):
            raise ValueError("give p1, p2, entropy and entropy_tolerance together")
        cert.update({"p1": q(p1), "p2": q(p2), "entropy": q(entropy),
                     "entropyTolerance": q(entropy_tolerance)})
    return cert
