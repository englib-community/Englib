"""Producer of ``robot-speed`` certificates: the points of a robot and its joints stay within their
speeds at every time of a motion, not only at the times looked at."""

from __future__ import annotations

from fractions import Fraction
from math import comb

from ._common import fraction_text
from .robot_clearance import GRID, _exact, _moves
from .robot_pose import _chains

__all__ = ["RobotTooFast", "robot_speed_certificate"]


class RobotTooFast(ValueError):
    """A point or a joint is faster than its limit: ``name``, ``piece``, ``time`` (from the start
    of the motion), ``value`` and ``limit``."""

    def __init__(self, what, name, piece, time, value, limit, unit):
        self.name, self.piece, self.time = name, piece, time
        self.value, self.limit = value, limit
        super().__init__(f"{what} {name} reaches {value:.4g} {unit}, more than {limit:.4g}, "
                         f"at time {time:.4g} (piece {piece})")


def _around(p, m, h):
    """The middle value and the half width of a polynomial over parts: ``m``, ``h`` arrays."""
    import numpy as np
    terms = [sum(p[n] * comb(n, i) * m ** (n - i) for n in range(i, len(p))) * h ** i
             for i in range(len(p))] or [np.zeros(len(m))]
    return terms[0] + 0 * m, sum((np.abs(c) for c in terms[1:]), 0 * m)


def _diff(p):
    return [i * c for i, c in enumerate(p)][1:]


def _velocity(chain, point, q, w):
    """The velocity of a point over parts, and how far it can be from it. ``q``, ``w``: the middle
    and the half width of the values and of the speeds of the joints, one column per joint."""
    import numpy as np
    n = len(q[0])
    p, v = np.tile(np.array(point, float), (n, 1)), np.zeros((n, 3))
    e, d = np.zeros(n), np.zeros(n)
    room = 1e-9
    for name, *rest in reversed(chain):
        if name == "shift":
            p += np.array([float(_exact(x)) for x in rest[0]])
            e += 2 / GRID
            continue
        axis = "xyz".index(rest[0])
        if name == "slide":
            j = rest[1]
            p[:, axis] += q[0][:, j]
            e += q[1][:, j] + 1 / GRID
            v[:, axis] += w[0][:, j]
            d += w[1][:, j] + 3 / GRID
            continue
        i, k = (axis + 1) % 3, (axis + 2) % 3
        turn, width = ((np.full(n, float(_exact(rest[1]))), np.zeros(n)) if name == "turn"
                       else (q[0][:, rest[1]], q[1][:, rest[1]]))
        c, s = np.cos(turn), np.sin(turn)
        e += width * np.hypot(p[:, i], p[:, k]) + 3 / GRID
        d += width * np.hypot(v[:, i], v[:, k]) + 3 / GRID
        p[:, i], p[:, k] = c * p[:, i] - s * p[:, k], s * p[:, i] + c * p[:, k]
        v[:, i], v[:, k] = c * v[:, i] - s * v[:, k], s * v[:, i] + c * v[:, k]
        if name == "hinge":
            rate, spread = w[0][:, rest[1]], w[1][:, rest[1]]
            d += (np.abs(rate) + spread) * e + spread * np.hypot(p[:, i], p[:, k]) + 3 / GRID
            v[:, i] -= rate * p[:, k]
            v[:, k] += rate * p[:, i]
    return v, d * (1 + room) + 2 / GRID


def robot_speed_certificate(*, joints, frames, pieces, times, points=(), joint_speeds=None,
                            joint_accelerations=None, unit="m", time_unit="s",
                            max_depth=14) -> dict:
    """A ``robot-speed`` certificate.

    ``joints``, ``frames`` and ``pieces`` are as in ``robot_clearance_certificate`` (angles in
    radians; ``joint_path`` and ``spline_path`` make the pieces). ``times``: how long each piece
    takes. ``points``: dicts with ``name``, ``frame``, ``at`` (in the frame) and ``speed`` (the
    largest speed allowed). ``joint_speeds``, ``joint_accelerations``: the largest of each
    joint. Give the corners of a tool: no point between them is faster than all of them.

    Raises ``RobotTooFast`` when a limit is passed. This needs numpy."""
    import numpy as np

    joints = list(joints)
    chains = _chains(joints, frames)
    pieces = [[[_exact(c) for c in p] for p in piece] for piece in pieces]
    times = [_exact(t) for t in times]
    if len(times) != len(pieces) or min(times, default=0) <= 0:
        raise ValueError("give a positive time for each piece")
    speeds = None if joint_speeds is None else [_exact(v) for v in joint_speeds]
    accelerations = None if joint_accelerations is None else [_exact(v)
                                                              for v in joint_accelerations]

    def cuts(k, piece, length, start):
        """The depth of each part of a piece: halve the parts that are not proved."""
        T = float(length)
        poly = [[float(c) for c in p] for p in piece]
        slopes = [_diff(p) for p in poly]
        todo, done = [(Fraction(1, 2), Fraction(1, 2))], {}
        for depth in range(max_depth + 1):
            m = np.array([float(t[0]) for t in todo])
            h = np.array([float(t[1]) for t in todo])
            q, w, a = ([np.stack(x, axis=1) for x in zip(*(_around(p, m, h) for p in rows))]
                       for rows in (poly, slopes, [_diff(p) for p in slopes]))
            fine = np.ones(len(todo), bool)
            checks = [(x, w, 1, "joint", f"/{time_unit}") for x in [speeds] if x]
            checks += [(x, a, 2, "the acceleration of joint", f"/{time_unit}²")
                       for x in [accelerations] if x]
            for limits, (mid, half), power, what, per in checks:
                top = np.array([float(x) for x in limits]) * T ** power
                if (np.abs(mid) > top * (1 + 1e-12)).any():
                    t, j = np.unravel_index(np.argmax(np.abs(mid) / np.maximum(top, 1e-300)),
                                            mid.shape)
                    raise RobotTooFast(what, joints[j], k, start + T * m[t],
                                       abs(mid[t, j]) / T ** power, float(limits[j]), per)
                fine &= (np.abs(mid) + half <= top).all(axis=1)
            for x in points:
                v, d = _velocity(chains[x.get("frame")], [float(_exact(c)) for c in x["at"]], q, w)
                size, top = np.linalg.norm(v, axis=1), float(_exact(x["speed"])) * T
                if (size > top).any():
                    t = int(np.argmax(size))
                    raise RobotTooFast("point", x["name"], k, start + T * m[t], size[t] / T,
                                       top / T, f"{unit}/{time_unit}")
                fine &= size + d <= top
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

    starts = [float(sum(times[:k])) for k in range(len(times))]
    pairs = list(zip(zip(pieces, times), zip(pieces[1:], times[1:])))
    jump = max([abs(sum(p) - (q[0] if q else 0)) for (x, _), (y, _) in pairs
                for p, q in zip(x, y)], default=Fraction(0))
    speed_jump = max([abs(sum(_diff(p)) / s - (q[1] if len(q) > 1 else 0) / t)
                      for (x, s), (y, t) in pairs for p, q in zip(x, y)], default=Fraction(0))
    text = lambda row: [fraction_text(_exact(v)) for v in row]      # noqa: E731
    cert = {"kind": "robot-speed", "unit": unit, "timeUnit": time_unit, "joints": joints,
            "frames": [{"name": f["name"], **({"on": f["on"]} if f.get("on") else {}),
                        "moves": _moves(f["moves"], joints)} for f in frames],
            "points": [{"name": x["name"], **({"frame": x["frame"]} if x.get("frame") else {}),
                        "at": text(x["at"]), "speed": fraction_text(_exact(x["speed"]))}
                       for x in points],
            "pieces": [{"joints": [text(p) for p in piece], "time": fraction_text(t),
                        "cuts": cuts(k, piece, t, start)}
                       for k, (piece, t, start) in enumerate(zip(pieces, times, starts))]}
    if speeds:
        cert["jointSpeeds"] = text(speeds)
    if accelerations:
        cert["jointAccelerations"] = text(accelerations)
        if speed_jump:
            # rounded up to a short number
            cert["speedJump"] = fraction_text(Fraction(-(-speed_jump * 10 ** 15 // 1), 10 ** 15))
    if jump:
        cert["jump"] = fraction_text(jump)
    return cert
