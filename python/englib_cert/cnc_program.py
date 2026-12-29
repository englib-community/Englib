"""Producer of ``cnc-program`` certificates: a milling program stays within the machine and clear
of every obstacle, at every point of every move. The checker reads the G-code itself; this module
puts the program, the machine, the tools and the obstacles into the certificate, and turns boxes
and convex polygons into triangles."""

from __future__ import annotations

import hashlib
from fractions import Fraction

from ._common import exact_number, fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "box_obstacle",
    "cnc_program_certificate",
    "end_mill",
    "polygon_obstacle",
]


def _n(x):
    """A number of the certificate, exact (``"0.68"`` stays 0.68, a float is read as written)."""
    return fraction_text(exact_number(x))


def _point(p) -> list:
    return [_n(v) for v in p]


def _kd_order(items: list, key, axis: int = 0) -> list:
    """The items in the order of a tree of boxes: split at the middle along one axis, then along
    the other, again and again. The checker cuts its list in halves in the order given, so
    neighbours that are side by side make a fast tree; the order is not trusted, only its speed
    depends on it."""
    if len(items) <= 1:
        return list(items)
    s = sorted(items, key=lambda i: key(i)[axis])
    mid = len(s) // 2
    return _kd_order(s[:mid], key, 1 - axis) + _kd_order(s[mid:], key, 1 - axis)


def _centre(points) -> tuple:
    pts = [(float(x), float(y)) for p in points for x, y in p]
    return (sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts))


def _spatially(obstacles) -> list:
    """The obstacles, and the triangles of each, in the order of a tree of boxes."""
    out = []
    for o in obstacles:
        o = dict(o)
        o["triangles"] = _kd_order(o["triangles"], lambda t: _centre([t]))
        out.append(o)
    return _kd_order(out, lambda o: _centre(o["triangles"]))


def end_mill(number: int, radius, flute_length, holder_radius, holder_length,
             name: str | None = None) -> dict:
    """A tool: the cutting part (a cylinder from the tip up to ``flute_length``) and its holder
    (from there up by ``holder_length``). The heights are above the tip of the tool."""
    flute = exact_number(flute_length)
    tool = {"number": int(number), "cylinders": [
        {"radius": _n(radius), "bottom": 0, "top": _n(flute), "cutting": True},
        {"radius": _n(holder_radius), "bottom": _n(flute),
         "top": _n(flute + exact_number(holder_length))}]}
    if name:
        tool["name"] = name
    return tool


def box_obstacle(name: str, x, y, z, stock: bool = False) -> dict:
    """A box of the machine's coordinates: ``x``, ``y`` and ``z`` are (lowest, highest). With
    ``stock=True`` the cutting part of a tool may enter it when it cuts."""
    (x0, x1), (y0, y1), (z0, z1) = x, y, z
    a, b, c, d = [x0, y0], [x1, y0], [x1, y1], [x0, y1]
    return polygon_obstacle(name, [a, b, c, d], (z0, z1), stock)


def polygon_obstacle(name: str, corners, z, stock: bool = False) -> dict:
    """A convex polygon of the plane, its corners in order, between two heights ``z``. The checker
    reads it as the triangles of its fan from the first corner; a polygon that is not convex is
    refused here (give its convex pieces as several obstacles)."""
    pts = [(exact_number(x), exact_number(y)) for x, y in corners]
    if len(pts) < 3:
        raise ValueError(f"{name}: a polygon has at least three corners")
    signs = set()
    for i in range(len(pts)):
        (ax, ay), (bx, by), (cx, cy) = pts[i], pts[(i + 1) % len(pts)], pts[(i + 2) % len(pts)]
        cross = (bx - ax) * (cy - by) - (by - ay) * (cx - bx)
        if cross:
            signs.add(cross > 0)
    if len(signs) != 1:
        raise ValueError(f"{name}: the polygon is not convex, or its corners are not in order "
                         "(give convex pieces)")
    fan = [[_point(pts[0]), _point(pts[i]), _point(pts[i + 1])] for i in range(1, len(pts) - 1)]
    out = {"name": name, "z": [_n(z[0]), _n(z[1])], "triangles": fan}
    if stock:
        out["stock"] = True
    return out


def cnc_program_certificate(program: str, *, start, offsets: dict, travel, max_feed, spindle,
                            tools, obstacles, tie_to_file: bool = True, rapid=None, home=None,
                            home2=None, peck_clearance=None, arc_tolerance=None,
                            cutter_compensation_reach=None) -> dict:
    """A ``cnc-program`` certificate.

    ``program``: the text of the G-code. ``start``: where the tool tip is before the first line.
    ``offsets``: ``{"G54": (x, y, z)}``, the machine position of each work zero. ``travel``:
    ``(lowest, highest)`` corner of the machine. ``max_feed`` in mm/min, ``spindle`` the lowest
    and the highest speed. ``tools``: see ``end_mill``. ``obstacles``: see ``box_obstacle`` and
    ``polygon_obstacle``. All lengths are in mm and the machine's coordinates, with at most three
    decimals. With ``tie_to_file`` the certificate holds the SHA-256 of the program text.

    ``rapid`` says how the controller makes a rapid move (``G0``): ``None`` (not known: any path
    in the box of the two ends, the strictest), ``"straight"``, or three axes such as
    ``("z", "x", "y")``, one after the other. ``home`` and ``home2``: the machine positions of
    ``G28`` and ``G30``. ``peck_clearance``: how far above the depth reached a peck of ``G83``
    starts again (a parameter of the controller, in mm). ``arc_tolerance``: how much the radius of
    an arc may differ between its start and its end (a parameter of the controller, in mm);
    without it, arcs (``G2``, ``G3``) given by ``I`` and ``J`` are refused (an arc given by ``R``
    does not need it). ``cutter_compensation_reach``: with ``G41``/``G42`` on, the largest distance
    in the plane between the tool axis and the programmed point (the radius offset and what the
    controller adds at corners, in mm); without it they are refused. The
    obstacles and their triangles are put in the order of a tree of boxes: the checker is much
    faster with many obstacles."""
    cert = {"kind": "cnc-program", "unit": "mm", "program": program,
            "start": _point(start),
            "offsets": [{"code": code, "at": _point(at)} for code, at in offsets.items()],
            "machine": {"travel": {"min": _point(travel[0]), "max": _point(travel[1])},
                        "maxFeed": _n(max_feed),
                        "spindle": {"min": _n(spindle[0]), "max": _n(spindle[1])}},
            "tools": list(tools), "obstacles": _spatially(obstacles)}
    machine = cert["machine"]
    if rapid is not None:
        machine["rapid"] = rapid if isinstance(rapid, str) else list(rapid)
    if home is not None:
        machine["home"] = _point(home)
    if home2 is not None:
        machine["home2"] = _point(home2)
    if peck_clearance is not None:
        machine["peckClearance"] = _n(peck_clearance)
    if arc_tolerance is not None:
        machine["arcTolerance"] = _n(arc_tolerance)
    if cutter_compensation_reach is not None:
        machine["cutterCompensationReach"] = _n(cutter_compensation_reach)
    if tie_to_file:
        cert["programSha256"] = hashlib.sha256(program.encode("utf-8")).hexdigest()
    return cert
