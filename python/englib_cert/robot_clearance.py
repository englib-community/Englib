"""Producer of ``robot-clearance`` certificates: the bodies of a robot keep their distance from each
other and from what is around them at every time of a motion, not only at the times looked at."""

from __future__ import annotations

from fractions import Fraction
from math import comb

from ._common import fraction_text

__all__ = ["RobotTooNear", "joint_path", "robot_clearance_certificate", "robot_from_urdf",
           "spline_path"]

#: The grid of the checker: lengths are whole numbers of 1 / GRID.
GRID = 2 ** 18
#: Room for the rounding of the search, which is in floating point (grid units).
ROOM = 40.0
#: Decimals of the coefficients of a spline.
PATH_DIGITS = 12
#: Size of the directions of the planes.
LONG = 1024


class RobotTooNear(ValueError):
    """Two bodies are nearer than the clearance: ``bodies``, ``piece``, ``time`` and
    ``distance``. With ``joint_errors``, the distance allows for them."""

    def __init__(self, bodies, piece, time, distance, clearance, unit, errors=False):
        self.bodies, self.piece, self.time, self.distance = bodies, piece, time, distance
        what = (("can overlap" if errors else "overlap") if distance <= 0 else
                f"{'can be' if errors else 'are'} {distance:.4g} {unit} apart, less than "
                f"{clearance:.4g} {unit}")
        super().__init__(f"{bodies[0]} and {bodies[1]} {what}, at time {time:.4g} of piece {piece}")


def _exact(x) -> Fraction:
    """A number as it is written: 0.1 is 1/10."""
    return Fraction(repr(float(x))) if hasattr(x, "dtype") or isinstance(x, float) else Fraction(x)


def joint_path(waypoints) -> list:
    """The pieces of a path that goes straight, in the joint values, from each waypoint to the
    next. Each waypoint has one value per joint (radians or lengths)."""
    points = [[_exact(v) for v in w] for w in waypoints]
    return [[[a, b - a] for a, b in zip(p, q)] for p, q in zip(points, points[1:])]


def spline_path(spline) -> list:
    """The pieces of a piecewise polynomial of ``scipy.interpolate`` (``CubicSpline``, ``PPoly``,
    …) with one column per joint. In each piece the time then runs from 0 to 1. The coefficients
    are rounded to ``PATH_DIGITS`` decimals, so that each piece starts where the last one ends."""
    def near(x):
        return Fraction(round(x * 10 ** PATH_DIGITS), 10 ** PATH_DIGITS)

    pieces = []
    for k in range(spline.c.shape[1]):
        length = _exact(spline.x[k + 1]) - _exact(spline.x[k])
        pieces.append([[near(_exact(c) * length ** i) for i, c in enumerate(spline.c[::-1, k, j])]
                       for j in range(spline.c.shape[2])])
    rounding = Fraction(4 * spline.c.shape[0], 10 ** PATH_DIGITS)
    for piece, after in zip(pieces, pieces[1:]):
        for p, q in zip(piece, after):
            if len(p) > 1 and abs(q[0] - sum(p)) <= rounding:      # else it is a real jump
                p[-1] += q[0] - sum(p)
    return pieces


def _moves(moves, joints):
    """The moves of a frame for the certificate: ``("shift", [x, y, z])``, ``("turn", axis,
    angle)``, ``("hinge", axis, joint)``, ``("slide", axis, joint)``."""
    out = []
    for move in moves:
        name, *rest = move
        if name == "shift":
            out.append({"shift": [fraction_text(_exact(v)) for v in rest[0]]})
        elif name == "turn":
            out.append({"turn": {"axis": rest[0], "angle": fraction_text(_exact(rest[1]))}})
        elif name in ("hinge", "slide"):
            out.append({name: {"axis": rest[0], "joint": joints.index(rest[1])}})
        else:
            raise ValueError(f"a move is shift, turn, hinge or slide, not {name!r}")
    return out


def _place(chain, points, mid, half):
    """Corners placed at the joint values ``mid`` (one row per part), in grid units, and how far
    they can be from it when the joints are within ``half``."""
    import numpy as np
    p = np.broadcast_to(points * GRID, (len(mid), *points.shape)).copy()
    e = np.full(p.shape[:2], 2.0)
    for name, *rest in reversed(chain):
        if name == "shift":
            p += np.array([float(_exact(v)) for v in rest[0]]) * GRID
            e += 2
            continue
        axis = "xyz".index(rest[0])
        value, width = ((np.full(len(mid), float(_exact(rest[1]))), np.zeros(len(mid)))
                        if name == "turn" else (mid[:, rest[1]], half[:, rest[1]]))
        if name == "slide":
            p[:, :, axis] += value[:, None] * GRID
            e += width[:, None] * GRID + 1
            continue
        i, j = (axis + 1) % 3, (axis + 2) % 3
        u, v = p[:, :, i].copy(), p[:, :, j].copy()
        c, s = np.cos(value)[:, None], np.sin(value)[:, None]
        p[:, :, i], p[:, :, j] = c * u - s * v, s * u + c * v
        e += width[:, None] * np.hypot(u, v) + 3
    return p, e


def _nearest(a, b):
    """The shortest vector from the hull of ``b`` to the hull of ``a``."""
    import numpy as np
    from scipy.optimize import nnls
    d = (a[:, None, :] - b[None, :, :]).reshape(-1, 3)
    size = np.abs(d).max() or 1.0
    # the weights w ≥ 0 that minimise |Σ w d|² + (1 - Σ w)² are those of the nearest point, scaled
    w, _ = nnls(np.vstack([d.T / size, np.ones(len(d))]), np.array([0.0, 0, 0, 1]))
    return w @ d / w.sum()


def robot_clearance_certificate(*, joints, frames, bodies, pieces, clearance, may_touch=(),
                                limits=None, joint_errors=None, unit="m", max_depth=16) -> dict:
    """A ``robot-clearance`` certificate.

    ``joints``: their names. ``frames``: dicts with ``name``, ``on`` (the frame it starts from, one
    of those before it; the base if absent) and ``moves``: ``("shift", [x, y, z])``, ``("turn",
    axis, angle)``, ``("hinge", axis, joint)`` and ``("slide", axis, joint)``, with angles in
    radians. ``bodies``: dicts with ``name``, ``frame`` (the base if absent), ``points`` and
    ``radius``: every point within ``radius`` of the convex hull of ``points``. ``pieces``: the
    motion, from ``joint_path`` or ``spline_path``. ``may_touch``: pairs of names that are not
    checked. ``limits``: the least and greatest value of each joint. ``joint_errors``: how far each
    joint can be from its path at any time, for the real robot; the clearance then holds for every
    motion that stays this near (``delay_errors`` computes it for a delay). ``robot_from_urdf``
    gives ``joints``, ``frames``, ``bodies`` and ``limits`` from a robot description.

    Raises ``RobotTooNear`` when two bodies are nearer than ``clearance``. This needs numpy and
    scipy."""
    import numpy as np

    joints = list(joints)
    clearance = _exact(clearance)
    off = [_exact(v) for v in joint_errors or [0] * len(joints)]
    if len(off) != len(joints) or min(off, default=0) < 0:
        raise ValueError("joint_errors: give one for each joint, not negative")
    chains = {None: []}
    for f in frames:
        chains[f["name"]] = chains[f.get("on")] + [
            (m[0], m[1], joints.index(m[2])) if m[0] in ("hinge", "slide") else tuple(m)
            for m in f["moves"]]
    chain = [chains[b.get("frame")] for b in bodies]
    corners = [np.array([[float(_exact(v)) for v in p] for p in b["points"]]) for b in bodies]
    free = {frozenset(p) for p in may_touch}
    moving = [any(m[0] in ("hinge", "slide") for m in c) for c in chain]
    pairs = [(i, j) for i in range(len(bodies)) for j in range(i + 1, len(bodies))
             if (moving[i] or moving[j]) and chain[i] != chain[j]
             and frozenset((bodies[i]["name"], bodies[j]["name"])) not in free]
    if not pairs:
        raise ValueError("no pair of bodies to check")
    gap = np.array([float((_exact(bodies[i]["radius"]) + _exact(bodies[j]["radius"]) + clearance)
                          * GRID) for i, j in pairs]) + ROOM
    first, second = np.array(pairs).T
    axes = np.vstack([np.eye(3), -np.eye(3)]) * LONG
    most = max(len(c) for c in corners)

    def worst(k, poly, pair):
        """The moment of the piece at which two bodies are nearest, among 400, for the refusal."""
        times = np.linspace(0, 1, 401)
        mid = np.array([[sum(c * t ** i for i, c in enumerate(p)) for p in poly] for t in times])
        a, b = (_place(chain[i], corners[i], mid, 0 * mid)[0] for i in pair)
        far = [np.linalg.norm(_nearest(x, y)) for x, y in zip(a, b)]
        t = int(np.argmin(far))
        radii = sum(float(_exact(bodies[i]["radius"])) for i in pair)
        return RobotTooNear(tuple(bodies[i]["name"] for i in pair), k, float(times[t]),
                            far[t] / GRID - radii, float(clearance), unit)

    def cut(k, piece):
        """The cuts of a piece: halve the parts that are not proved, level by level."""
        poly = [[float(c) for c in p] for p in piece]
        todo, done = [(Fraction(1, 2), Fraction(1, 2))], {}
        for depth in range(max_depth + 1):
            m = np.array([float(t[0]) for t in todo])
            h = np.array([float(t[1]) for t in todo])
            mid, half = np.zeros((len(m), len(poly))), np.zeros((len(m), len(poly)))
            half += np.array([float(v) for v in off])
            for j, p in enumerate(poly):
                for i in range(len(p)):
                    c = sum(p[n] * comb(n, i) * m ** (n - i) for n in range(i, len(p))) * h ** i
                    if i:
                        half[:, j] += np.abs(c)
                    else:
                        mid[:, j] = c
            # every body has `most` corners here: the last one is repeated
            p, e = np.zeros((len(m), len(bodies), most, 3)), np.zeros((len(m), len(bodies), most))
            for b, (ch, pts) in enumerate(zip(chain, corners)):
                at, err = _place(ch, pts, mid, half)
                fill = [min(i, len(pts) - 1) for i in range(most)]
                p[:, b], e[:, b] = at[:, fill], err[:, fill]
            # the same guesses as the checker
            size = np.array([len(c) for c in corners])
            mean = np.stack([p[:, b, :size[b]].mean(axis=1) for b in range(len(bodies))], axis=1)
            way = mean[:, first] - mean[:, second]
            n = np.concatenate([way[:, :, None], np.broadcast_to(
                axes, (*way.shape[:2], 6, 3))], axis=2)
            n = n / np.maximum(np.linalg.norm(n, axis=3, keepdims=True), 1e-9)
            low = (np.einsum("tpdx,tpcx->tpdc", n, p[:, first])
                   - e[:, first][:, :, None]).min(axis=3)
            high = (np.einsum("tpdx,tpcx->tpdc", n, p[:, second])
                    + e[:, second][:, :, None]).max(axis=3)
            clear = ((low - high) * (1 - 2 / LONG) >= gap[None, :, None]).any(axis=2)
            again = []
            for t, (tm, th) in enumerate(todo):
                planes, fine = [], True
                for q in np.nonzero(~clear[t])[0]:
                    i, j = pairs[q]
                    a, b = p[t, i, :size[i]], p[t, j, :size[j]]
                    v = _nearest(a, b)
                    far = np.linalg.norm(v)
                    if far < gap[q] - ROOM:
                        raise worst(k, poly, pairs[q])
                    if any(off):        # no shorter part helps against the errors of the joints
                        alone = [_place(chain[x], corners[x], mid[t:t + 1],
                                        np.array([[float(y) for y in off]]))[1].max()
                                 for x in (i, j)]
                        if far - sum(alone) < gap[q] - ROOM:
                            radii = sum(float(_exact(bodies[x]["radius"])) for x in (i, j))
                            raise RobotTooNear(
                                (bodies[i]["name"], bodies[j]["name"]), k, float(tm),
                                (far - sum(alone)) / GRID - radii, float(clearance), unit, True)
                    whole = np.rint(v / max(far, 1e-9) * LONG)
                    u = whole / max(np.linalg.norm(whole), 1e-9)
                    room = ((a @ u - e[t, i, :size[i]]).min() - (b @ u + e[t, j, :size[j]]).max())
                    if room * (1 - 2 / LONG) < gap[q]:
                        fine = False
                        break
                    planes.append({"a": i, "b": j, "n": [int(x) for x in whole]})
                if fine and limits is not None:
                    own = half[t] - np.array([float(v) for v in off])      # the path itself
                    fine = all(float(_exact(lo)) <= mid[t, j] - own[j] and
                               mid[t, j] + own[j] <= float(_exact(hi))
                               for j, (lo, hi) in enumerate(limits)) or depth == max_depth
                if fine:
                    done[tm] = {"depth": depth, **({"planes": planes} if planes else {})}
                else:
                    again += [(tm - th / 2, th / 2), (tm + th / 2, th / 2)]
            todo = again
            if not todo:
                return [done[t] for t in sorted(done)]
        raise ValueError(f"piece {k}: the clearance is met too closely near time "
                         f"{float(todo[0][0]):.4g}: ask for a little less, or raise max_depth")

    pieces = [[[_exact(c) for c in p] for p in piece] for piece in pieces]
    jump = max([abs(sum(p) - (q[0] if q else 0)) for x, y in zip(pieces, pieces[1:])
                for p, q in zip(x, y)], default=Fraction(0))
    cert = {"kind": "robot-clearance", "unit": unit, "joints": joints,
            "frames": [{"name": f["name"], **({"on": f["on"]} if f.get("on") else {}),
                        "moves": _moves(f["moves"], joints)} for f in frames],
            "bodies": [{"name": b["name"], **({"frame": b["frame"]} if b.get("frame") else {}),
                        "points": [[fraction_text(_exact(v)) for v in p] for p in b["points"]],
                        "radius": fraction_text(_exact(b["radius"]))} for b in bodies],
            "pieces": [{"joints": [[fraction_text(c) for c in p] for p in piece],
                        "cuts": cut(k, piece)} for k, piece in enumerate(pieces)],
            "clearance": fraction_text(clearance)}
    if may_touch:
        cert["mayTouch"] = [list(p) for p in may_touch]
    if limits is not None:
        cert["limits"] = [[fraction_text(_exact(v)) for v in p] for p in limits]
    if jump:
        cert["jump"] = fraction_text(jump)
    if any(off):
        cert["jointErrors"] = [fraction_text(v) for v in off]
    return cert


def robot_from_urdf(source) -> dict:
    """``joints``, ``frames``, ``bodies`` and ``limits`` from a robot description (URDF): a path,
    or its text. Fixed, revolute, continuous and prismatic joints are read. The bodies are the
    ``collision`` shapes: boxes, spheres, and cylinders as capsules, which hold them. A mesh raises
    ``ValueError``: give capsules around it instead. Joints without limits (``continuous``) get
    four turns each way. Read only files that you trust: the XML reader of Python does not defend
    against a malicious one."""
    import math
    import xml.etree.ElementTree as ET

    text = str(source)
    root = ET.fromstring(text) if text.lstrip().startswith("<") else ET.parse(text).getroot()
    numbers = lambda s: [float(v) for v in s.split()]      # noqa: E731

    def origin(node):
        """The moves of an ``origin``: shift, then yaw, pitch and roll."""
        o = node.find("origin")
        if o is None:
            return []
        shift, (roll, pitch, yaw) = numbers(o.get("xyz", "0 0 0")), numbers(o.get("rpy", "0 0 0"))
        return (([("shift", shift)] if any(shift) else [])
                + [("turn", a, v) for a, v in (("z", yaw), ("y", pitch), ("x", roll)) if v])

    links = {link.get("name"): link for link in root.findall("link")}
    below = {}
    for joint in root.findall("joint"):
        below.setdefault(joint.find("parent").get("link"), []).append(joint)
    children = {j.find("child").get("link") for js in below.values() for j in js}
    base = next(name for name in links if name not in children)
    out = {"joints": [], "frames": [], "bodies": [], "limits": []}
    todo = [base]
    out["frames"].append({"name": base, "moves": []})
    while todo:
        name = todo.pop(0)
        shapes = links[name].findall("collision")
        for i, shape in enumerate(shapes):
            geometry = shape.find("geometry")[0]
            if geometry.tag == "sphere":
                points, radius = [[0, 0, 0]], float(geometry.get("radius"))
            elif geometry.tag == "cylinder":
                half = float(geometry.get("length")) / 2
                points, radius = [[0, 0, -half], [0, 0, half]], float(geometry.get("radius"))
            elif geometry.tag == "box":
                x, y, z = (v / 2 for v in numbers(geometry.get("size")))
                points = [[a * x, b * y, c * z] for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
                radius = 0
            else:
                raise ValueError(f"link {name}: a {geometry.tag} is not read; give capsules")
            body, frame = (name if len(shapes) == 1 else f"{name}#{i + 1}"), name
            moves = origin(shape)
            if moves:
                frame = f"{body} shape"
                out["frames"].append({"name": frame, "on": name, "moves": moves})
            out["bodies"].append({"name": body, "frame": frame, "points": points,
                                  "radius": radius})
        for joint in below.get(name, []):
            kind, moves = joint.get("type"), origin(joint)
            if kind in ("revolute", "continuous", "prismatic"):
                if joint.find("mimic") is not None:
                    raise ValueError(f"joint {joint.get('name')}: mimic joints are not read")
                node = joint.find("axis")
                axis = numbers(node.get("xyz")) if node is not None else [1.0, 0.0, 0.0]
                x, y, z = (v / math.hypot(*axis) for v in axis)
                move = "slide" if kind == "prismatic" else "hinge"
                if max(x, y, z) == 1:
                    moves.append((move, "xyz"[[x, y, z].index(1)], joint.get("name")))
                else:           # bring the third axis onto the axis of the joint, and back
                    yaw, pitch = math.atan2(y, x), math.acos(z)
                    there = [("turn", "z", yaw), ("turn", "y", pitch)]
                    moves += [m for m in there if m[2]] + [(move, "z", joint.get("name"))] + [
                        ("turn", a, -v) for _, a, v in reversed(there) if v]
                limit = joint.find("limit")
                turns = 8 * math.pi
                out["joints"].append(joint.get("name"))
                out["limits"].append([float(limit.get("lower", 0)), float(limit.get("upper", 0))]
                                     if kind != "continuous" else [-turns, turns])
            elif kind != "fixed":
                raise ValueError(f"joint {joint.get('name')}: type {kind} is not read")
            child = joint.find("child").get("link")
            out["frames"].append({"name": child, "on": name, "moves": moves})
            todo.append(child)
    return out
