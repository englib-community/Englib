"""Producer of ``robot-inertia`` certificates: can a real body have the mass, the centre of mass and
the inertia that a robot description gives to each link?"""

from __future__ import annotations

import math

from ._common import exact_number, fraction_text

__all__ = ["links_from_urdf", "robot_inertia_certificate"]


def _turn(rpy):
    """The rotation matrix of roll, pitch and yaw, as in URDF."""
    (cr, sr), (cp, sp), (cy, sy) = ((math.cos(a), math.sin(a)) for a in rpy)
    return [[cy * cp, cy * sp * sr - sy * cr, cy * sp * cr + sy * sr],
            [sy * cp, sy * sp * sr + cy * cr, sy * sp * cr - cy * sr],
            [-sp, cp * sr, cp * cr]]


def _origin(node):
    """The shift and the rotation of the ``origin`` of a node."""
    o = node.find("origin")
    read = lambda k: [float(v) for v in (o.get(k, "0 0 0") if o is not None      # noqa: E731
                                         else "0 0 0").split()]
    return read("xyz"), _turn(read("rpy"))


def _dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def links_from_urdf(source) -> list:
    """The links of a robot description (URDF: a path, or its text) that have an ``inertial`` part,
    for ``robot_inertia_certificate``. The box of a link holds its ``collision`` shapes, or its
    ``visual`` shapes if there are none; a link with a mesh gets no box: add one. Read only files
    that you trust: the XML reader of Python does not defend against a malicious one."""
    import xml.etree.ElementTree as ET

    text = str(source)
    root = ET.fromstring(text) if text.lstrip().startswith("<") else ET.parse(text).getroot()
    links = []
    for link in root.findall("link"):
        body = link.find("inertial")
        if body is None:
            continue
        shift, turn = _origin(body)
        axes = list(zip(*turn))      # the axes of the inertia, in the axes of the link
        matrix = body.find("inertia")
        out = {"name": link.get("name"), "mass": float(body.find("mass").get("value")),
               "centre": [_dot(a, shift) for a in axes],
               "inertia": {k[1:]: float(matrix.get(k, 0))
                           for k in ("ixx", "iyy", "izz", "ixy", "ixz", "iyz")}}
        low, high = [math.inf] * 3, [-math.inf] * 3
        for shape in link.findall("collision") or link.findall("visual"):
            at, by = _origin(shape)
            geometry = shape.find("geometry")[0]
            for i, a in enumerate(axes):
                own = [_dot(a, column) for column in zip(*by)]      # this axis, seen by the shape
                if geometry.tag == "box":
                    size = [float(v) / 2 for v in geometry.get("size").split()]
                    reach = _dot(map(abs, own), size)
                elif geometry.tag == "sphere":
                    reach = float(geometry.get("radius"))
                elif geometry.tag == "cylinder":
                    reach = (abs(own[2]) * float(geometry.get("length")) / 2
                             + math.hypot(own[0], own[1]) * float(geometry.get("radius")))
                else:
                    reach = math.inf
                low[i] = min(low[i], _dot(a, at) - reach)
                high[i] = max(high[i], _dot(a, at) + reach)
        if all(map(math.isfinite, low + high)):
            out["box"] = {"low": low, "high": high}
        links.append(out)
    return links


def robot_inertia_certificate(links) -> dict:
    """A ``robot-inertia`` certificate. ``links``: dicts with ``name``, ``mass``, ``centre`` (of
    mass), ``inertia`` (``xx``, ``yy``, ``zz`` and, if not 0, ``xy``, ``xz``, ``yz``: about the centre
    of mass, with the signs of URDF, where ``xy`` is minus the sum of ``m x y``) and, if known,
    ``box`` (``low`` and ``high`` corners of a box that holds the link, in the same axes). Use units
    that fit together, such as kg, m and kg m². ``links_from_urdf`` reads them from a file."""
    text = lambda x: fraction_text(exact_number(x))      # noqa: E731
    out = []
    for link in links:
        entry = {"name": link["name"], "mass": text(link["mass"]),
                 "centre": [text(v) for v in link["centre"]],
                 "inertia": {k: text(link["inertia"].get(k, 0))
                             for k in ("xx", "yy", "zz", "xy", "xz", "yz")}}
        if link.get("box"):
            entry["box"] = {k: [text(v) for v in link["box"][k]] for k in ("low", "high")}
        out.append(entry)
    return {"kind": "robot-inertia", "links": out}
