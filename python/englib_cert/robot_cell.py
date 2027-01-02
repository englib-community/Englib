"""Several robots and moving things in one place, for ``robot_clearance_certificate``: the same
robot at two places, plans with different timings on one clock, and how far a delay moves each
joint."""

from __future__ import annotations

from fractions import Fraction
from math import comb

from .robot_clearance import _exact

__all__ = ["delay_errors", "robot_at", "same_clock"]

#: how many parts of a piece ``delay_errors`` looks at for the largest speed
SPEED_PARTS = 16


def robot_at(robot, name, moves=()) -> dict:
    """A copy of a robot (from ``robot_from_urdf`` or ``masses_from_urdf``, or written by hand) at
    another place: ``moves`` lead from the base of the cell to the base of the robot. Every joint,
    frame, body and link gets ``name`` and a space before its own name."""
    call = lambda s: f"{name} {s}"      # noqa: E731
    out = {**robot, "joints": [call(j) for j in robot["joints"]],
           "frames": [{"name": name, "moves": list(moves)}]}
    for f in robot["frames"]:
        out["frames"].append({
            "name": call(f["name"]), "on": call(f["on"]) if f.get("on") else name,
            "moves": [(m[0], m[1], call(m[2])) if m[0] in ("hinge", "slide") else tuple(m)
                      for m in f["moves"]]})
    for key in ("bodies", "links"):
        if key in robot:
            out[key] = [{**b, "name": call(b["name"]),
                         "frame": call(b["frame"]) if b.get("frame") else name}
                        for b in robot[key]]
    return out


def _part(p, start, length):
    """The polynomial ``p(start + length s)`` in ``s``."""
    return [sum(p[n] * comb(n, i) * start ** (n - i) for n in range(i, len(p))) * length ** i
            for i in range(len(p))]


def same_clock(*motions) -> dict:
    """``pieces`` and ``times`` of several motions that start together, as one motion: the joints of
    the first, then those of the second, and so on. Each motion is a dict with ``pieces`` and
    ``times`` (how long each piece takes). A motion that ends first stays where it is. The result is exact."""
    plans = []
    for m in motions:
        ends, now = [], Fraction(0)
        for t in m["times"]:
            now += _exact(t)
            ends.append(now)
        if len(ends) != len(m["pieces"]) or min(map(_exact, m["times"]), default=0) <= 0:
            raise ValueError("give a positive time for each piece")
        plans.append(([[[_exact(c) for c in p] for p in piece] for piece in m["pieces"]], ends))
    clock = sorted({Fraction(0)}.union(*(ends for _, ends in plans)))
    at = [0] * len(plans)
    pieces = []
    for a, b in zip(clock, clock[1:]):
        row = []
        for k, (path, ends) in enumerate(plans):
            while at[k] < len(ends) and ends[at[k]] <= a:
                at[k] += 1
            if at[k] == len(ends):
                row += [[sum(p)] for p in path[-1]]
                continue
            start = ends[at[k] - 1] if at[k] else Fraction(0)
            whole = ends[at[k]] - start
            row += [_part(p, (a - start) / whole, (b - a) / whole) for p in path[at[k]]]
        pieces.append(row)
    return {"pieces": pieces, "times": [b - a for a, b in zip(clock, clock[1:])]}


def delay_errors(motion, delay) -> list:
    """How far each joint can be from its path when it runs at most ``delay`` early or late (in the
    unit of ``times``): its largest speed times ``delay``, rounded up. For ``joint_errors`` of
    ``robot_clearance_certificate``. ``delay``: one number, or one for each joint. Outside its time
    the motion stands still. A path that jumps has no such bound: ``ValueError``."""
    pieces = [[[_exact(c) for c in p] for p in piece] for piece in motion["pieces"]]
    times = [_exact(t) for t in motion["times"]]
    joints = len(pieces[0])
    delays = [_exact(d) for d in delay] if hasattr(delay, "__len__") else [_exact(delay)] * joints
    for x, y in zip(pieces, pieces[1:]):
        if any(sum(p) != (q[0] if q else 0) for p, q in zip(x, y)):
            raise ValueError("a joint jumps from one piece to the next")
    out = []
    for j, late in enumerate(delays):
        top = Fraction(0)
        for piece, time in zip(pieces, times):
            slope = [i * c for i, c in enumerate(piece[j])][1:]
            for k in range(SPEED_PARTS):
                # a polynomial is never above its largest Bernstein coefficient
                p = _part(slope, Fraction(k, SPEED_PARTS), Fraction(1, SPEED_PARTS))
                n = len(p) - 1
                top = max([top, *(abs(sum(Fraction(comb(i, m), comb(n, m)) * p[m]
                                          for m in range(i + 1))) / time for i in range(n + 1))])
        out.append(Fraction(-(-top * late * 10 ** 6 // 1), 10 ** 6))
    return out
