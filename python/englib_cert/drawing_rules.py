"""Rule data for drawings, with their sources. Nothing here is copied from a standard.

Each rule set says where it comes from and whether someone has checked it against the standard
(``"reviewed": False`` until then). The Lean checker proves that a drawing obeys the rule set it
is given; it never claims that the rule set matches the standard.
"""

from __future__ import annotations

from fractions import Fraction

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "GDT_DATUM_RULES",
    "feature_control_certificate",
]

# Which GD&T symbols take a datum. From a secondary source (a manufacturer's tutorial), not
# from ISO 1101 or ASME Y14.5. "stated": the source says so for that group of symbols;
# "inferred": it follows from the source's definition of the group, without being said for the
# symbol. Not checked against the standard: see references/HELP_NEEDED.md.
GDT_DATUM_RULES = {
    "name": "GD&T datum rules, from a secondary source (not checked against the standard)",
    "sources": [
        "KEYENCE, 'GD&T Drawings and Symbols', GD&T Fundamentals, "
        "https://www.keyence.com/ss/products/measure-sys/gd-and-t/basic/drawing-symbol.jsp "
        "(read 2026-12-07): single features 'do not require reference datum indication'; "
        "associated features are related to a datum",
        "To check against: ISO 1101 (geometrical tolerancing) and ISO 5459 (datums), as listed "
        "in PTC Creo help, 'ISO 1101 Rule Set', https://support.ptc.com/help/creo/creo_pma/r12/"
        "usascii/model-based_definition/rule_set_2.html",
    ],
    "reviewed": False,
    "symbols": [
        {"symbol": "straightness", "datum": "forbidden", "basis": "stated (single feature)"},
        {"symbol": "flatness", "datum": "forbidden", "basis": "stated (single feature)"},
        {"symbol": "circularity", "datum": "forbidden", "basis": "stated (single feature)"},
        {"symbol": "cylindricity", "datum": "forbidden", "basis": "stated (single feature)"},
        {"symbol": "line profile", "datum": "optional",
         "basis": "the source lists it both with and without a datum"},
        {"symbol": "surface profile", "datum": "optional",
         "basis": "the source lists it both with and without a datum"},
        {"symbol": "parallelism", "datum": "required", "basis": "stated (requires datum)"},
        {"symbol": "perpendicularity", "datum": "required", "basis": "stated (requires datum)"},
        {"symbol": "angularity", "datum": "required", "basis": "stated (requires datum)"},
        {"symbol": "position", "datum": "required", "basis": "inferred (location)"},
        {"symbol": "coaxiality", "datum": "required", "basis": "inferred (location)"},
        {"symbol": "concentricity", "datum": "required", "basis": "inferred (location)"},
        {"symbol": "symmetry", "datum": "required", "basis": "inferred (location)"},
        {"symbol": "circular runout", "datum": "required", "basis": "inferred (run-out)"},
        {"symbol": "total runout", "datum": "required", "basis": "inferred (run-out)"},
    ],
}


def _rat(x) -> dict:
    x = Fraction(repr(x)) if isinstance(x, float) else Fraction(x)
    return {"num": x.numerator, "den": x.denominator}


def feature_control_certificate(*, datums, frames, rules=None, source=None) -> dict:
    """A ``feature-control`` certificate: the GD&T frames of a drawing, checked against a rule
    set (``GDT_DATUM_RULES`` by default; any dict of the same shape can be given).

    ``datums``: the datum letters defined on the drawing. ``frames``: ``(id, feature, symbol,
    tolerance, [datums])`` tuples, or dicts with these keys."""
    cert = {"kind": "feature-control"}
    if source is not None:
        cert["source"] = source
    cert["rules"] = dict(rules if rules is not None else GDT_DATUM_RULES)
    cert["datums"] = list(datums)
    out = []
    for f in frames:
        d = dict(f) if isinstance(f, dict) else dict(zip(
            ("id", "feature", "symbol", "tolerance", "datums"), f))
        d["tolerance"] = _rat(d["tolerance"])
        d["datums"] = list(d.get("datums", []))
        out.append(d)
    cert["frames"] = out
    return cert
