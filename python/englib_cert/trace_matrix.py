"""Producer of ``trace-matrix`` certificates: items of a life cycle and the links between them."""

from __future__ import annotations

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "mcdc_coverage_certificate",
    "trace_matrix_certificate",
]


def trace_matrix_certificate(levels, items, links) -> dict:
    """A ``trace-matrix`` certificate.

    ``levels`` are the names of the levels, from the top (system requirements) to the bottom
    (tests). ``items`` are dictionaries with ``id``, ``level`` (one of ``levels``) and, if any,
    ``text``, ``derived`` (True for a requirement that nothing above asks for), ``waiver`` (why an
    item is not traced down) and, for the last level, ``status`` (``passed``, ``failed`` or
    ``open``: when any item has one, all must be ``passed``). ``links`` are pairs ``(from, to)`` of
    identifiers, from an item to one of the next level that implements or verifies it.
    """
    out = []
    for x in items:
        d = {"id": x["id"], "level": x["level"]}
        for k in ("text", "derived", "waiver", "status"):
            if x.get(k) is not None:
                d[k] = x[k]
        out.append(d)
    return {"kind": "trace-matrix", "levels": list(levels), "items": out,
            "links": [{"from": a, "to": b} for a, b in links]}


def mcdc_coverage_certificate(conditions, decision, tests, pairs) -> dict:
    """An ``mcdc-coverage`` certificate.

    ``decision`` is a condition name, a bool, or a dict ``{"not": d}``, ``{"and": [d, ...]}``,
    ``{"or": [d, ...]}`` or ``{"xor": [a, b]}``. ``tests`` is a list of dicts giving every
    condition True or False. ``pairs`` maps each condition to the two test numbers (from 0)
    that show it independently affects the outcome.
    """
    return {"kind": "mcdc-coverage", "conditions": list(conditions), "decision": decision,
            "tests": [{k: bool(v) for k, v in t.items()} for t in tests],
            "pairs": {k: list(v) for k, v in pairs.items()}}
