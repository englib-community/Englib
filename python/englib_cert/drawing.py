"""Checks on data exported from drawings and models: ``dimension-chain`` and ``circuit-topology``.

The producer only collects the dimensions; the Lean checker decides. It proves that every feature
is placed exactly once from the datum (no missing and no redundant dimension), that reference
dimensions add up, and that the worst-case tolerance stack-up meets each limit.

Three ways in:

* ``dimension_chain_certificate``: from Python data;
* ``dimension_chain_from_csv``: from a table (one row per dimension);
* ``dimension_chain_from_dxf``: from the linear dimensions of a DXF drawing. It needs the
  optional package ``ezdxf``. Reading a drawing is the "extraction step": the checker cannot
  see the drawing, so it lists that step under "evidence still needed".

Numbers may be given as ints, Fractions, strings (``"0.1"``) or floats; a float is read through
its decimal text, so ``0.1`` becomes exactly ``1/10``.
"""

from __future__ import annotations

import csv
from fractions import Fraction

from ._common import fraction_text, read_fraction

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "cable_currents",
    "cables_from_topology",
    "circuit_topology_certificate",
    "dimension_chain_certificate",
    "dimension_chain_from_csv",
    "dimension_chain_from_dxf",
]


def _num(x) -> Fraction:
    """An exact number: floats through their shortest decimal text."""
    if isinstance(x, float):
        return Fraction(repr(x))
    return Fraction(x)


def _rat(x) -> dict:
    x = _num(x)
    return fraction_text(x)


def _row(r, names):
    """A dimension, reference or requirement as a dict, from a dict or a tuple."""
    if isinstance(r, dict):
        return r
    return dict(zip(names, r))


def dimension_chain_certificate(*, features, dimensions, references=(), requirements=(),
                                unit="mm", direction=None, source=None) -> dict:
    """A ``dimension-chain`` certificate.

    ``features``: names; the first one is the datum. ``dimensions``: ``(id, from, to, nominal,
    lower, upper)`` tuples or dicts with these keys, where the position of ``to`` minus that of
    ``from`` is ``nominal``, within ``nominal + lower`` and ``nominal + upper``.
    ``references``: ``(id, from, to, nominal)``, dimensions shown for information only.
    ``requirements``: ``(id, from, to, min, max)``, limits on the distance between two features
    to check in the worst case."""
    cert = {"kind": "dimension-chain", "unit": unit, "features": list(features)}
    if direction is not None:
        cert["direction"] = direction
    if source is not None:
        cert["source"] = source
    cert["dimensions"] = []
    for r in dimensions:
        d = _row(r, ("id", "from", "to", "nominal", "lower", "upper"))
        cert["dimensions"].append({"id": str(d["id"]), "from": d["from"], "to": d["to"],
                                   "nominal": _rat(d["nominal"]), "lower": _rat(d["lower"]),
                                   "upper": _rat(d["upper"])})
    if references:
        cert["references"] = []
        for r in references:
            d = _row(r, ("id", "from", "to", "nominal"))
            cert["references"].append({"id": str(d["id"]), "from": d["from"], "to": d["to"],
                                       "nominal": _rat(d["nominal"])})
    if requirements:
        cert["requirements"] = []
        for r in requirements:
            d = _row(r, ("id", "from", "to", "min", "max"))
            cert["requirements"].append({"id": str(d["id"]), "from": d["from"], "to": d["to"],
                                         "min": _rat(d["min"]), "max": _rat(d["max"])})
    return cert


def dimension_chain_from_csv(path, *, datum=None, unit="mm", direction=None) -> dict:
    """A ``dimension-chain`` certificate from a CSV table with the columns ``type`` (``dimension``,
    ``reference`` or ``requirement``), ``id``, ``from``, ``to``, ``nominal``, ``lower``,
    ``upper``, ``min``, ``max`` (unused columns may be empty). The features are taken in the
    order they first appear; ``datum`` (default: the first one) is put first."""
    dims, refs, reqs, features = [], [], [], []
    with open(path, newline="", encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            kind = (row.get("type") or "dimension").strip().lower()
            for f in (row["from"].strip(), row["to"].strip()):
                if f not in features:
                    features.append(f)
            base = (row["id"].strip(), row["from"].strip(), row["to"].strip())
            if kind == "dimension":
                dims.append(base + (row["nominal"], row["lower"], row["upper"]))
            elif kind == "reference":
                refs.append(base + (row["nominal"],))
            elif kind == "requirement":
                reqs.append(base + (row["min"], row["max"]))
            else:
                raise ValueError(f"row {row['id']}: unknown type {kind!r}")
    if datum is not None:
        features.remove(datum)
        features.insert(0, datum)
    return dimension_chain_certificate(features=features, dimensions=dims, references=refs,
                                       requirements=reqs, unit=unit, direction=direction,
                                       source=str(path))


def dimension_chain_from_dxf(path, *, axis="x", lower=None, upper=None, digits=6, names=None,
                             requirements=(), unit="mm") -> dict:
    """A ``dimension-chain`` certificate from the linear dimensions of a DXF drawing (needs the
    optional package ``ezdxf``).

    It takes the linear dimensions that measure along ``axis`` (``"x"``: horizontal ones,
    ``"y"``: vertical ones). Each one joins the points where its two extension lines start; a
    feature is a distinct coordinate along the axis (rounded to ``digits`` decimals), named
    ``"x=12.5"`` unless ``names`` maps the coordinate (a Fraction) to a name. The datum is the
    smallest coordinate. A dimension goes from the smaller coordinate to the larger one, and its
    nominal value is the value shown (the text, when it is a number, else the measurement).

    Tolerances: the dimension's own (``DIMTOL`` on, with ``DIMTP`` and ``DIMTM``), else
    ``lower`` and ``upper`` (for example the general tolerances from the title block); a
    dimension with no tolerance of its own needs them. A dimension whose text is in brackets,
    such as ``(120)``, is a reference dimension. ``requirements`` are added as given, with
    feature names."""
    try:
        import ezdxf
    except ImportError as err:          # optional dependency
        raise ImportError("dimension_chain_from_dxf needs the package ezdxf "
                          "(pip install ezdxf)") from err
    doc = ezdxf.readfile(str(path))
    k = 0 if axis == "x" else 1
    want = 0 if axis == "x" else 90
    found = []
    for dim in doc.modelspace().query("DIMENSION"):
        if dim.dimtype & 7 != 0:                        # linear (rotated) dimensions only
            continue
        if round(float(dim.dxf.get("angle", 0))) % 180 != want:
            continue
        p = (Fraction(str(round(dim.dxf.defpoint2[k], digits))),
             Fraction(str(round(dim.dxf.defpoint3[k], digits))))
        text = (dim.dxf.get("text", "") or "").strip()
        ref = text.startswith("(") and text.endswith(")")
        inner = text[1:-1].strip() if ref else text
        try:
            shown = Fraction(inner) if inner not in ("", "<>") else None
        except ValueError:
            shown = None
        value = shown if shown is not None else Fraction(str(round(dim.get_measurement(),
                                                                   digits)))
        ovr = dim.override()
        tol = None
        if ovr.get("dimtol", 0):
            tol = (-_num(ovr.get("dimtm", 0)), _num(ovr.get("dimtp", 0)))
        found.append((min(p), max(p), value, tol, ref, dim.dxf.handle))
    coords = sorted({c for a, b, *_ in found for c in (a, b)})

    def name(c):
        if names and c in names:
            return names[c]
        return f"{axis}={float(c):g}"
    dims, refs = [], []
    for n, (a, b, value, tol, ref, handle) in enumerate(found):
        did = f"{axis}{n + 1} (handle {handle})"
        if ref:
            refs.append((did, name(a), name(b), value))
            continue
        if tol is None:
            if lower is None or upper is None:
                raise ValueError(f"dimension {did}: no tolerance of its own; give lower and "
                                 "upper (for example the general tolerances of the drawing)")
            tol = (_num(lower), _num(upper))
        dims.append((did, name(a), name(b), value, tol[0], tol[1]))
    return dimension_chain_certificate(features=[name(c) for c in coords], dimensions=dims,
                                       references=refs, requirements=requirements, unit=unit,
                                       direction=axis, source=f"{path} (DXF, along {axis})")


def circuit_topology_certificate(*, nodes, cables, source=None) -> dict:
    """A ``circuit-topology`` certificate from a one-line diagram.

    ``nodes``: ``(id, type)`` or ``(id, type, value)`` tuples, or dicts. ``type`` is
    ``"source"``, ``"bus"``, ``"device"`` (a breaker or fuse; ``value`` is its rated current, A)
    or ``"load"`` (``value`` is its design current, A). ``cables``: ``(id, from, to, rating)``
    tuples, or dicts, with the current rating of the cable (A); add ``"open": True`` to a dict
    for a normally open tie. The checker proves that every load is fed and protected, that there
    is no loop, and that no cable or device carries more than its rating."""
    out_nodes = []
    for v in nodes:
        if isinstance(v, dict):
            d = dict(v)
        else:
            d = {"id": v[0], "type": v[1]}
            if len(v) > 2:
                d["rating" if v[1] == "device" else "current"] = v[2]
        for key in ("rating", "current"):
            if key in d:
                d[key] = _rat(d[key])
        out_nodes.append(d)
    out_cables = []
    for w in cables:
        d = dict(w) if isinstance(w, dict) else dict(zip(("id", "from", "to", "rating"), w))
        d["rating"] = _rat(d["rating"])
        out_cables.append(d)
    cert = {"kind": "circuit-topology", "nodes": out_nodes, "cables": out_cables}
    if source is not None:
        cert["source"] = source
    return cert


def cable_currents(cert) -> dict:
    """The largest current in each closed cable of a ``circuit-topology`` certificate: the sum of
    the design currents of every load it feeds (what the checker proves as an upper bound).
    Returns ``{cable id: Fraction}``. Raises ``ValueError`` on a loop or a node that is not
    fed (the checker gives the full reasons)."""
    kind = {v["id"]: v["type"] for v in cert["nodes"]}
    load = {v["id"]: read_fraction(v["current"])
            for v in cert["nodes"] if v["type"] == "load"}
    closed = [w for w in cert["cables"] if not w.get("open", False)]
    fed, order, via = set(), [], {}
    for v in cert["nodes"]:
        if v["type"] == "source":
            fed.add(v["id"])
            order.append(v["id"])
    used = set()
    for k in order:                                # breadth first; `order` grows as we go
        for w in closed:
            if w["id"] in used or k not in (w["from"], w["to"]):
                continue
            other = w["to"] if w["from"] == k else w["from"]
            if other in fed:
                raise ValueError(f"cable {w['id']} closes a loop")
            fed.add(other)
            order.append(other)
            via[other] = (w["id"], k)
            used.add(w["id"])
    if len(fed) != len(kind):
        raise ValueError(f"not fed: {sorted(set(kind) - fed)}")
    total = {k: load.get(k, Fraction(0)) for k in kind}
    for k in reversed(order):
        if k in via:
            total[via[k][1]] += total[k]
    return {via[k][0]: total[k] for k in via}


def cables_from_topology(cert, *, resistivity, length, area, max_drop, cables=None) -> dict:
    """A ``cables`` certificate (voltage drop) for cables of a ``circuit-topology`` certificate,
    with the currents from ``cable_currents``. ``cables`` lists the cable ids to include
    (default: every closed cable). ``resistivity``, ``length``, ``area`` and ``max_drop`` map
    each cable id to its value (Ω mm²/m, m, mm², V); a single number is used for every cable."""
    cur = cable_currents(cert)
    ids = list(cables) if cables is not None else list(cur)

    def per(v):
        return [_rat(v[i] if isinstance(v, dict) else v) for i in ids]
    return {"kind": "cables", "resistivity": per(resistivity), "length": per(length),
            "current": [_rat(cur[i]) for i in ids], "area": per(area),
            "maxDrop": per(max_drop)}
