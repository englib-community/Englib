"""Proofs of mixed-integer linear programs in the VIPR format.

Exact mixed-integer solvers can write their reasoning to a ``.vipr`` file. The checker verifies
it with exact fractions (``Englib.Core.Optimization.Vipr``): the program is infeasible, or its
optimum lies within the claimed bounds.
"""

from __future__ import annotations

from pathlib import Path

__all__ = ["vipr_certificate"]


def vipr_certificate(proof) -> dict:
    """Build a ``vipr`` certificate from a VIPR file: ``proof`` is its path, or its text (which
    has several lines)."""
    if isinstance(proof, str) and "\n" in proof:
        return {"kind": "vipr", "proof": proof}
    return {"kind": "vipr", "proof": Path(proof).read_text()}
