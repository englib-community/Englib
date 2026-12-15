"""Producers of cardiac electrophysiology certificates: convergence of a solver on the FDA test
problems with exact solutions (``cardiac-ep-convergence``; FDA/CDRH, *Verification Test Problems
Cardiac Electrophysiology Modeling Software*, 2023, after Pathmanathan and Gray 2014).

The exact transmembrane voltage of the monodomain and bidomain problems is
``V(t, x) = sqrt(1 + t) * prod_j cos((j + 1) * pi * x_j)`` on ``[0, 1]^d``; ``fda_exact_v``
evaluates it in floating point, for plots. The checker computes it itself, with proved bounds.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "FDA_CARDIAC_PROBLEMS",
    "cardiac_ep_certificate",
    "fda_exact_v",
]

#: The FDA test problems the checker knows, with their dimension (FDA 2023, Sections 3.1-3.2).
FDA_CARDIAC_PROBLEMS = {"monodomain-1d": 1, "monodomain-2d": 2, "monodomain-3d": 3,
                        "bidomain-1d": 1, "bidomain-2d": 2, "bidomain-3d": 3}


def _f(x) -> Fraction:
    return Fraction(str(x)) if isinstance(x, float) else Fraction(x)


def fda_exact_v(t: float, x: Sequence[float]) -> float:
    """The exact voltage of the FDA problems, ``sqrt(1 + t) * prod cos((j + 1) pi x_j)``."""
    v = math.sqrt(1 + t)
    for j, a in enumerate(x):
        v *= math.cos((j + 1) * math.pi * a)
    return v


def cardiac_ep_certificate(*, problem: str, time, levels: Sequence[tuple], formal_order,
                           tolerance, solver: str | None = None) -> dict:
    """A ``cardiac-ep-convergence`` certificate. ``levels``: ``(spacing, axes, values)`` from
    coarse to fine, with ``axes`` one list of coordinates per direction and ``values`` the
    computed ``V`` at the grid nodes, the last direction varying fastest."""
    if problem not in FDA_CARDIAC_PROBLEMS:
        raise ValueError(f"unknown problem {problem!r}; one of {sorted(FDA_CARDIAC_PROBLEMS)}")
    cert = {"kind": "cardiac-ep-convergence", "problem": problem, "time": _rat(_f(time)),
            "formalOrder": _rat(_f(formal_order)), "tolerance": _rat(_f(tolerance)),
            "levels": [{"spacing": _rat(_f(h)), "axes": [[_rat(_f(a)) for a in ax] for ax in axes],
                        "V": [_rat(_f(v)) for v in values]} for h, axes, values in levels]}
    if solver is not None:
        cert["solver"] = solver
    return cert
