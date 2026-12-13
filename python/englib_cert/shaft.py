"""Producer of ``shaft-strength`` certificates: the von Mises stress of a round shaft under
bending, torsion and axial force is within the allowed stress at every point of every section."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["shaft_strength_certificate"]


def shaft_strength_certificate(sections, *, allowed) -> dict:
    """A ``shaft-strength`` certificate.

    ``sections``: dicts with ``outer``, ``bending`` and ``torque``, and optionally ``inner``
    (``0`` for a solid shaft), ``axial`` (positive in tension) and ``name``; numbers as
    fractions, integers or decimal strings. ``allowed``: the allowed von Mises stress. Any
    consistent units (for example mm, N, N·mm and MPa). The checker proves the claim or names
    the section that fails and the outer diameter that would pass."""
    out = []
    for s in sections:
        e = {}
        if s.get("name"):
            e["name"] = s["name"]
        for key in ("outer", "inner", "axial", "bending", "torque"):
            if key in s:
                e[key] = _rat(Fraction(s[key]))
        out.append(e)
    return {"kind": "shaft-strength", "allowed": _rat(Fraction(allowed)), "sections": out}
