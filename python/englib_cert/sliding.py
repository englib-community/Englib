"""Sliding-mode control: the ``sliding-mode`` certificate.

For a second-order plant ``ẍ = f + u`` tracked with the error ``e`` and the sliding variable
``s = ė + λ e``, a command that cancels the model's estimate of ``f`` and adds a switching term
``c`` with ``s c ≥ k |s|`` outside a boundary layer ``|s| ≤ φ`` gives ``ṡ = d − c``, where
``|d| ≤ F`` is the model error. If ``k ≥ F + η``, the Lean checker proves
(``Englib.Control.SlidingMode``): ``|s|`` is within ``φ`` from ``reach ≥ (s0 − φ)/η`` on, and
``|e(t)| ≤ peak`` for all ``t ≥ 0`` with ``peak ≥ max(e0, max(s0, φ)/λ)``, for every model
error within the bound.
"""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "sliding_mode_certificate",
]


def sliding_mode_certificate(F, eta, phi, lam, s0, e0, k=None) -> dict:
    """Build a ``sliding-mode`` certificate: model-error bound ``F``, margin ``eta > 0``,
    boundary layer ``phi ≥ 0``, surface slope ``lam > 0``, bounds ``s0`` and ``e0`` on the
    initial ``|s|`` and ``|e|``, and the switching gain ``k`` (default ``F + eta``). The
    reaching time and peak error are the tightest the theorem gives."""
    F, eta, phi, lam, s0, e0 = (Fraction(x) for x in (F, eta, phi, lam, s0, e0))
    k = F + eta if k is None else Fraction(k)
    reach = max(Fraction(0), (s0 - phi) / eta)
    peak = max(e0, max(s0, phi) / lam)
    return {"kind": "sliding-mode", "F": _rat(F), "eta": _rat(eta), "k": _rat(k),
            "phi": _rat(phi), "lambda": _rat(lam), "s0": _rat(s0), "e0": _rat(e0),
            "reach": _rat(reach), "peak": _rat(peak)}
