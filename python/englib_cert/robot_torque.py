"""Producer of ``robot-torque`` certificates: the torques that the joints of a robot need for a
motion stay within their limits at every time, not only at the times looked at."""

from __future__ import annotations

from fractions import Fraction
from math import isqrt

from ._common import fraction_text
from .robot_clearance import GRID, _exact, _moves, robot_from_urdf
from .robot_inertia import links_from_urdf
from .robot_pose import _chains
from .robot_speed import _around, _diff

__all__ = ["RobotTooWeak", "joint_torques", "masses_from_urdf", "robot_torque_certificate"]

#: standard gravity, m/s², along the axes of a base that stands upright
GRAVITY = (0, 0, "-9.80665")
#: how finely the checker takes square roots
ROOT = 2 ** 30


class RobotTooWeak(ValueError):
    """A joint needs more than its largest torque: ``joint``, ``piece``, ``time`` (from the start of
    the motion), ``value`` and ``limit``."""

    def __init__(self, joint, piece, time, value, limit, unit):
        self.joint, self.piece, self.time, self.value, self.limit = joint, piece, time, value, limit
        super().__init__(f"joint {joint} needs {value:.4g} {unit}, more than {limit:.4g}, at time "
                         f"{time:.4g} (piece {piece})")


def masses_from_urdf(source) -> dict:
    """``joints``, ``frames`` and ``links`` for ``robot_torque_certificate`` from a robot
    description (URDF: a path, or its text). The shapes are not read, so meshes are no problem.
    Read only files that you trust: the XML reader of Python does not defend against a malicious
    one."""
    import xml.etree.ElementTree as ET

    text = str(source)
    root = ET.fromstring(text) if text.lstrip().startswith("<") else ET.parse(text).getroot()
    turns = {}
    for link in root.findall("link"):
        for shape in link.findall("collision") + link.findall("visual"):
            link.remove(shape)
        origin = link.find("inertial/origin")
        turns[link.get("name")] = [float(v) for v in (
            origin.get("rpy", "0 0 0") if origin is not None else "0 0 0").split()]
    text = ET.tostring(root, encoding="unicode")
    robot = robot_from_urdf(text)
    links, frames = [], list(robot["frames"])
    for link in links_from_urdf(text):
        name = frame = link["name"]
        if any(turns[name]):        # the axes of the inertia are turned
            frame = f"{name} mass"
            roll, pitch, yaw = turns[name]
            frames.append({"name": frame, "on": name, "moves": [
                ("turn", a, v) for a, v in (("z", yaw), ("y", pitch), ("x", roll)) if v]})
        links.append({**link, "frame": frame})
    return {"joints": robot["joints"], "frames": frames, "links": links}


def _points(link):
    """The masses at points with the mass, the centre and the inertia of a link, as the checker
    computes them."""
    m, c = _exact(link["mass"]), [_exact(v) for v in link["centre"]]
    i = {k: _exact(link["inertia"].get(k, 0)) for k in ("xx", "yy", "zz", "xy", "xz", "yz")}
    xx, yy, zz = ((i["yy"] + i["zz"] - i["xx"]) / 2, (i["xx"] + i["zz"] - i["yy"]) / 2,
                  (i["xx"] + i["yy"] - i["zz"]) / 2)
    xy, xz, yz = -i["xy"], -i["xz"], -i["yz"]
    a, b = (xy / xx, xz / xx) if xx else (Fraction(0), Fraction(0))
    left, mixed = yy - a * xy, yz - a * xz
    d = mixed / left if left else Fraction(0)
    last = zz - b * xz - d * mixed
    if m <= 0 or min(xx, left, last) < 0:
        raise ValueError(f"link {link['name']}: no body has this inertia, see "
                         "robot_inertia_certificate")
    out, rest = [], m
    for size, axis in ((xx, (1, a, b)), (left, (0, 1, d)), (last, (0, 0, 1))):
        reach = Fraction(isqrt(int(3 * size / m * ROOT ** 2)) + 1, ROOT)
        part = size / (2 * reach ** 2)
        out += [(part, [x + sign * reach * v for x, v in zip(c, axis)]) for sign in (1, -1)]
        rest -= 2 * part
    out = [(rest, c), *out]
    return [float(p) for p, _ in out], [[float(v) for v in x] for _, x in out]


def _down(x):
    """Rounded down to the grid, as the checker does."""
    import numpy as np
    return np.floor(x * GRID) / GRID


def _turn(p, e, i, k, angle, width, cut):
    """A turn of points over parts, with what it adds to their error."""
    import numpy as np
    e = e + width * np.hypot(p[..., i], p[..., k]) + 3 / GRID
    c, s = np.cos(angle), np.sin(angle)
    out = p.copy()
    out[..., i] = cut(c * p[..., i] - s * p[..., k])
    out[..., k] = cut(s * p[..., i] + c * p[..., k])
    return out, e


def _spin(v, d, i, k, rate, spread, p, e, cut):
    """What a joint that turns adds to a velocity ``v`` at the points ``p``."""
    import numpy as np
    d = d + (np.abs(rate) + spread) * e + spread * np.hypot(p[..., i], p[..., k]) + 3 / GRID
    out = v.copy()
    out[..., i] += cut(-rate * p[..., k])
    out[..., k] += cut(rate * p[..., i])
    return out, d


def _run(chain, points, n, cut, q, w, u=None):
    """The velocity of points (and with ``u`` the acceleration) over ``n`` parts, and how far the
    true one can be from it. ``cut`` rounds to the grid; ``q``, ``w``, ``u`` give the middle and
    the half width of the value, the speed and the acceleration of a joint."""
    import numpy as np
    p = np.tile(cut(np.array(points, float)), (n, 1, 1))
    e = np.full(p.shape[:2], 2 / GRID)
    v, d, a, b = 0 * p, 0 * e, 0 * p, 0 * e
    for name, *rest in reversed(chain):
        if name == "shift":
            p = p + cut(np.array([float(_exact(x)) for x in rest[0]]))
            e = e + 2 / GRID
            continue
        i = "xyz".index(rest[0])
        if name == "slide":
            for x, y, f in ((p, e, q), (v, d, w), (a, b, u)):
                if f:
                    mid, half = f(rest[1])
                    x[..., i] += cut(mid)
                    y += half + 3 / GRID
            continue
        i, k = (i + 1) % 3, (i + 2) % 3
        angle, width = (float(_exact(rest[1])), 0.0) if name == "turn" else q(rest[1])
        p, e = _turn(p, e, i, k, angle, width, cut)
        v, d = _turn(v, d, i, k, angle, width, cut)
        if u:
            a, b = _turn(a, b, i, k, angle, width, cut)
        if name == "hinge":
            rate = w(rest[1])
            if u:
                a, b = _spin(a, b, i, k, *rate, v, d, cut)
                a, b = _spin(a, b, i, k, *u(rest[1]), p, e, cut)
            v, d = _spin(v, d, i, k, *rate, p, e, cut)
            if u:
                a, b = _spin(a, b, i, k, *rate, v, d, cut)
    return (a, b) if u else (v, d)


def _torques(chains, links, gravity, joints, q, w, u, cut=_down):
    """The torques over parts, and how far they can be from it: one column per joint. ``q``, ``w``,
    ``u``: middle and half width of the values, speeds and accelerations, one column per joint."""
    import numpy as np
    n = len(q[0])
    value, room = np.zeros((n, joints)), np.zeros((n, joints))
    column = lambda f: lambda j: (f[0][:, j, None], f[1][:, j, None])      # noqa: E731
    for frame, mass, points in links:
        chain = chains[frame]
        a, b = _run(chain, points, n, cut, column(q), column(w), column(u))
        a, b = a - cut(gravity), b + 2 / GRID
        size = np.linalg.norm(a, axis=-1) + 1 / GRID
        for j in {m[2] for m in chain if m[0] in ("hinge", "slide")}:
            x, y = _run(chain, points, n, cut, column(q),
                        lambda i, j=j: (np.full((n, 1), float(i == j)), np.zeros((n, 1))))
            far = np.linalg.norm(x, axis=-1) + 1 / GRID
            value[:, j] += ((a * x).sum(axis=-1) * mass).sum(axis=-1)
            room[:, j] += ((size * y + far * b + b * y) * np.abs(mass)).sum(axis=-1)
    return value, room * (1 + 1e-9) + 1e-9


def _ready(links):
    import numpy as np
    return [(x.get("frame"), *map(np.array, _points(x))) for x in links]


def _ranges(piece, T, m, h):
    """Values, speeds and accelerations of the joints over parts of a piece that takes ``T``."""
    import numpy as np
    rows = [[float(c) for c in p] for p in piece]
    out = []
    for _ in range(3):
        out.append([np.stack(x, axis=1) for x in zip(*(_around(p, m, h) for p in rows))])
        rows = [[c / T for c in _diff(p)] for p in rows]
    return out


def joint_torques(*, joints, frames, links, pieces, times, at, gravity=GRAVITY) -> list:
    """The torque of each joint at the times ``at`` (from the start of the motion), in floating
    point: one row per time. The other arguments are those of ``robot_torque_certificate``."""
    import numpy as np
    joints = list(joints)
    chains, masses = _chains(joints, frames), _ready(links)
    ends = np.cumsum([float(_exact(t)) for t in times])
    out = []
    for t in at:
        k = min(int(np.searchsorted(ends, t)), len(ends) - 1)
        T = float(_exact(times[k]))
        s = np.array([(t - ends[k]) / T + 1])
        piece = [[_exact(c) for c in p] for p in pieces[k]]
        g = np.array([float(_exact(v)) for v in gravity])
        value, _ = _torques(chains, masses, g, len(joints), *_ranges(piece, T, s, 0 * s),
                            cut=lambda x: x)
        out.append(value[0].tolist())
    return out


def robot_torque_certificate(*, joints, frames, links, pieces, times, torques, gravity=GRAVITY,
                             unit="N m", time_unit="s", max_depth=12) -> dict:
    """A ``robot-torque`` certificate.

    ``joints``, ``frames``, ``pieces`` and ``times`` are as in ``robot_speed_certificate``.
    ``links``: dicts with ``name``, ``frame``, ``mass``, ``centre`` (of mass, in the frame) and
    ``inertia`` (``xx``, ``yy``, ``zz``, and if not 0 ``xy``, ``xz``, ``yz``, signs as in URDF:
    about the centre of mass, along the axes of the frame). Add the load as a link.
    ``masses_from_urdf`` reads joints, frames and links from a file. ``torques``: the largest of
    each joint, lowered by what friction and the motors take. ``gravity``: along the axes of the
    base. Use units that fit together, such as kg, m, s and N m.

    Raises ``RobotTooWeak`` when a limit is passed. This needs numpy."""
    import numpy as np

    joints, torques = list(joints), [_exact(v) for v in torques]
    chains, masses = _chains(joints, frames), _ready(links)
    pieces = [[[_exact(c) for c in p] for p in piece] for piece in pieces]
    times, pull = [_exact(t) for t in times], [_exact(v) for v in gravity]
    if len(times) != len(pieces) or min(times, default=0) <= 0:
        raise ValueError("give a positive time for each piece")
    if len(torques) != len(joints):
        raise ValueError("give a largest torque for each joint")

    def cuts(k, piece, T, start):
        """The depth of each part of a piece: halve the parts that are not proved."""
        g, top = np.array([float(v) for v in pull]), np.array([float(v) for v in torques])
        todo, done = [(Fraction(1, 2), Fraction(1, 2))], {}
        for depth in range(max_depth + 1):
            m = np.array([float(t[0]) for t in todo])
            h = np.array([float(t[1]) for t in todo])
            value, room = _torques(chains, masses, g, len(joints), *_ranges(piece, T, m, h))
            if (np.abs(value) > top * (1 + 1e-9)).any():
                t, j = np.unravel_index(np.argmax(np.abs(value) - top), value.shape)
                raise RobotTooWeak(joints[j], k, start + T * m[t], abs(value[t, j]), top[j], unit)
            fine = (np.abs(value) + room <= top).all(axis=1)
            again = []
            for t, (tm, th) in enumerate(todo):
                if fine[t]:
                    done[tm] = depth
                else:
                    again += [(tm - th / 2, th / 2), (tm + th / 2, th / 2)]
            todo = again
            if not todo:
                return [done[t] for t in sorted(done)]
        raise ValueError(f"piece {k}: a limit is met too closely near time "
                         f"{start + T * float(todo[0][0]):.4g}: allow a little more, or raise "
                         "max_depth")

    pairs = list(zip(zip(pieces, times), zip(pieces[1:], times[1:])))
    jump = max([abs(sum(p) - (q[0] if q else 0)) for (x, _), (y, _) in pairs
                for p, q in zip(x, y)], default=Fraction(0))
    speed_jump = max([abs(sum(_diff(p)) / s - (q[1] if len(q) > 1 else 0) / t)
                      for (x, s), (y, t) in pairs for p, q in zip(x, y)], default=Fraction(0))
    text = lambda row: [fraction_text(_exact(v)) for v in row]      # noqa: E731
    starts = [float(sum(times[:k])) for k in range(len(times))]
    cert = {"kind": "robot-torque", "unit": unit, "timeUnit": time_unit, "joints": joints,
            "frames": [{"name": f["name"], **({"on": f["on"]} if f.get("on") else {}),
                        "moves": _moves(f["moves"], joints)} for f in frames],
            "links": [{"name": x["name"], **({"frame": x["frame"]} if x.get("frame") else {}),
                       "mass": fraction_text(_exact(x["mass"])), "centre": text(x["centre"]),
                       "inertia": {k: fraction_text(_exact(x["inertia"].get(k, 0)))
                                   for k in ("xx", "yy", "zz", "xy", "xz", "yz")}} for x in links],
            "gravity": text(pull), "torques": text(torques),
            "pieces": [{"joints": [text(p) for p in piece], "time": fraction_text(t),
                        "cuts": cuts(k, piece, float(t), start)}
                       for k, (piece, t, start) in enumerate(zip(pieces, times, starts))]}
    if jump:
        cert["jump"] = fraction_text(jump)
    if speed_jump:      # rounded up to a short number
        cert["speedJump"] = fraction_text(Fraction(-(-speed_jump * 10 ** 15 // 1), 10 ** 15))
    return cert
