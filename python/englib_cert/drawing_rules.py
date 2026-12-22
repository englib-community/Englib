"""Rule data for drawings, with their sources. Nothing here is copied from a standard: only facts
(which symbol takes a datum) are taken, cited by clause.

Each rule set says where it comes from and whether someone has checked it against the standard
(``"reviewed": False`` until then). The Lean checker proves that a drawing obeys the rule set it
is given; it never claims that the rule set matches the standard.
"""

from __future__ import annotations

from fractions import Fraction

from ._common import fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "GDT_DATUM_RULES",
    "feature_control_certificate",
]

# Which GD&T symbols take a datum, from ISO 1101:2017, Table 2 (column "datum needed"), and the
# most datums in one frame, from its 8.2 (the datum section has one to three compartments).
# Only these yes/no facts are taken, in our own words; nothing is copied from the standard.
# Two entries need one flag where the standard depends on the use: profiles take no datum as a
# form tolerance and need one for orientation or location ("optional"); position needs one
# except for patterns under ISO 5458 ("required" here, so such patterns are refused).
# Symbol names are those of ISO 1101 ("roundness", "circular run-out"). ASME Y14.5-2018 differs:
# it removed concentricity and symmetry (its A-8.4). Not reviewed by a GD&T expert.
GDT_DATUM_RULES = {
    "name": "GD&T datum rules, ISO 1101:2017 Table 2 and 8.2 (not reviewed by an expert)",
    "sources": [
        "ISO 1101:2017, 4th edition (2017-02), Geometrical product specifications (GPS) - "
        "Geometrical tolerancing - Tolerances of form, orientation, location and run-out, ISO, "
        "Table 2 (symbols for geometrical characteristics, column 'datum needed') and 8.2 "
        "(datum section of one to three compartments); read 2026-12-14",
        "Position without datum for patterns: ISO 1101:2017 Table 2, note b, refers to ISO 5458; "
        "not modelled here (position requires a datum)",
    ],
    "reviewed": False,
    "maxDatums": 3,
    "symbols": [
        {"symbol": "straightness", "datum": "forbidden", "basis": "ISO 1101:2017 Table 2, 17.2"},
        {"symbol": "flatness", "datum": "forbidden", "basis": "ISO 1101:2017 Table 2, 17.3"},
        {"symbol": "roundness", "datum": "forbidden", "basis": "ISO 1101:2017 Table 2, 17.4"},
        {"symbol": "cylindricity", "datum": "forbidden", "basis": "ISO 1101:2017 Table 2, 17.5"},
        {"symbol": "line profile", "datum": "optional",
         "basis": "ISO 1101:2017 Table 2: none as form (17.6), needed as orientation or "
                  "location (17.7)"},
        {"symbol": "surface profile", "datum": "optional",
         "basis": "ISO 1101:2017 Table 2: none as form (17.8), needed as orientation or "
                  "location (17.9)"},
        {"symbol": "parallelism", "datum": "required", "basis": "ISO 1101:2017 Table 2, 17.10"},
        {"symbol": "perpendicularity", "datum": "required",
         "basis": "ISO 1101:2017 Table 2, 17.11"},
        {"symbol": "angularity", "datum": "required", "basis": "ISO 1101:2017 Table 2, 17.12"},
        {"symbol": "position", "datum": "required",
         "basis": "ISO 1101:2017 Table 2, 17.13; patterns without datum (ISO 5458) refused here"},
        {"symbol": "concentricity", "datum": "required",
         "basis": "ISO 1101:2017 Table 2, 17.14 (centre points)"},
        {"symbol": "coaxiality", "datum": "required",
         "basis": "ISO 1101:2017 Table 2, 17.14 (median lines)"},
        {"symbol": "symmetry", "datum": "required", "basis": "ISO 1101:2017 Table 2, 17.15"},
        {"symbol": "circular run-out", "datum": "required",
         "basis": "ISO 1101:2017 Table 2, 17.16"},
        {"symbol": "total run-out", "datum": "required", "basis": "ISO 1101:2017 Table 2, 17.17"},
    ],
}


def _rat(x) -> dict:
    x = Fraction(repr(x)) if isinstance(x, float) else Fraction(x)
    return fraction_text(x)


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
