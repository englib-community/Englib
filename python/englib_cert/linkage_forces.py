"""Producer of `linkage-forces` certificates: pin forces, guide forces and motor torque of a planar
mechanism at every angle of its crank. The checker proves the limits; this module writes the
question, and computes the forces at sampled angles for a drawing."""

from __future__ import annotations

import math

from .linkage import _exact, _joints, _number, _places, _solve, linkage_certificate

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "linkage_forces",
    "linkage_forces_certificate",
]

#: rad/s in one unit of speed.
_RAD = {"rad/s": 1.0, "Hz": 2 * math.pi, "rpm": 2 * math.pi / 60}

#: The step (radians) of the differences that give velocities and accelerations.
_STEP = 1e-3


def _factor(load: dict, angle: float) -> float:
    """The factor of a load at an angle of the crank (degrees)."""
    if "table" not in load:
        return 1.0
    t = [(float(_number(a)), float(_number(v))) for a, v in load["table"]]
    angle %= 360
    for (a, u), (b, v) in zip(t, t[1:]):
        if a <= angle <= b and a < b:
            return u + (v - u) * (angle - a) / (b - a)
    raise ValueError("the angles of a table must grow from 0 to 360")


class _Machine:
    """The bodies and their joints, from a certificate."""

    def __init__(self, cert: dict):
        self.cert = cert
        self.fixed = {p["name"] for p in cert["points"] if "fixed" in p}
        self.around = {p["name"]: p["around"] for p in cert["points"] if "around" in p}
        self.bodies = cert["bodies"]
        self.names = [b["name"] for b in self.bodies]
        self.pins = []                                   # body, other body or None, point
        for p in cert["points"]:
            here = [i for i, b in enumerate(self.bodies)
                    if p["name"] in b.get("points", []) or p["name"] == b.get("slides")]
            if p["name"] in self.fixed:
                self.pins += [(i, None, p["name"]) for i in here]
            else:
                self.pins += [(i, here[0], p["name"]) for i in here[1:]]
        self.guides = []                                 # body, point, direction across the guide
        for i, b in enumerate(self.bodies):
            if "slides" in b:
                g = next(g for g in cert.get("guides", []) if g["point"] == b["slides"])
                u, v = map(_number, g["direction"])
                self.guides.append((i, b["slides"], (-v, u)))
        self.crank = next(i for i, b in enumerate(self.bodies) if "points" in b and all(
            p in self.fixed or p in self.around for p in b["points"]))

    def centre(self, i: int, places, angle: float) -> tuple[float, float]:
        """The centre of mass of a body."""
        b = self.bodies[i]
        a, c = map(_number, b.get("centre", [0, 0]))
        if "slides" in b:
            x, y = places[b["slides"]]
            return x + a, y + c
        if i == self.crank:
            x, y = places[next(p for p in b["points"] if p in self.fixed)]
            s, t = math.sin(angle), math.cos(angle)
            return x + a * t - c * s, y + a * s + c * t
        (px, py), (qx, qy) = (places[p] for p in b["points"][:2])
        return (px + a * (qx - px) - c * (qy - py), py + a * (qy - py) + c * (qx - px))

    def turned(self, i: int, places) -> float:
        """The angle of a rod."""
        (px, py), (qx, qy) = (places[p] for p in self.bodies[i]["points"][:2])
        return math.atan2(qy - py, qx - px)


def linkage_forces(cert: dict, steps: int = 72, speed=None) -> list[tuple[float, dict]]:
    """The forces at ``steps + 1`` angles of the crank over a turn, in floating point, for a
    drawing: pairs of an angle in degrees and a dictionary with

    * ``"torque"``: the torque of the motor (N m);
    * ``"pins"``: from ``(body, point)`` to the force ``(x, y)`` that the pin puts on the body (N);
    * ``"guides"``: from the name of a sliding body to the push ``(x, y)`` of its guide and the
      couple;
    * ``"limits"``: from the name of each force limit to its quantity.

    ``speed`` is in the certificate's unit (its highest speed when not given). Velocities and
    accelerations come from differences of positions: this is an independent calculation, not the
    checker's."""
    M = _Machine(cert)
    omega = _number(cert["speed"][1] if speed is None else speed) * _RAD[cert["unit"]]
    gx, gy = map(_number, cert.get("gravity", [0, 0]))
    start = _number(cert["turn"]["from"])
    x = [v for p in cert["points"] if "start" in p for v in map(_number, p["start"])]
    n = 3 * len(M.bodies)
    out = []
    for k in range(steps + 1):
        degrees = start + 360 * k / steps
        angle = math.radians(degrees)
        x = _joints(cert, angle, x, tight=True)
        near = []
        for d in (-2, -1, 0, 1, 2):
            a = angle + d * _STEP
            near.append((a, _places(cert, a, _joints(cert, a, x, tight=True))))
        def first(f, near=near):
            v = [f(p, a) for a, p in near]
            return (v[0] - 8 * v[1] + 8 * v[3] - v[4]) / (12 * _STEP) * omega
        def second(f, near=near):
            v = [f(p, a) for a, p in near]
            return ((-v[0] + 16 * v[1] - 30 * v[2] + 16 * v[3] - v[4])
                    / (12 * _STEP ** 2) * omega ** 2)
        places = near[2][1]
        centres = [M.centre(i, places, angle) for i in range(len(M.bodies))]
        cols, rhs = [], [0.0] * n
        def column(i, j, px, py, fx, fy, q, centres=centres):
            col = [0.0] * n
            for b, s in ((i, 1), (j, -1)):
                if b is not None:
                    cx, cy = centres[b]
                    col[3 * b] += s * fx
                    col[3 * b + 1] += s * fy
                    col[3 * b + 2] += s * ((px - cx) * fy - (py - cy) * fx + q)
            return col
        for i, j, p in M.pins:
            cols += [column(i, j, *places[p], 1, 0, 0), column(i, j, *places[p], 0, 1, 0)]
        for i, p, (u, v) in M.guides:
            cols += [column(i, None, *places[p], u, v, 0), column(i, None, 0, 0, 0, 0, 1)]
        cols.append(column(M.crank, None, 0, 0, 0, 0, 1))
        for i, b in enumerate(M.bodies):
            m = _number(b.get("mass", 0))
            rhs[3 * i] = m * (second(lambda p, a: M.centre(i, p, a)[0]) - gx)
            rhs[3 * i + 1] = m * (second(lambda p, a: M.centre(i, p, a)[1]) - gy)
            if "points" in b and i != M.crank and "inertia" in b:
                base = M.turned(i, places)
                turn = lambda p, a: math.remainder(M.turned(i, p) - base, 2 * math.pi)
                rhs[3 * i + 2] = _number(b["inertia"]) * second(turn)
        for load in cert.get("loads", []):
            i = M.names.index(load["body"])
            f = _factor(load, degrees)
            fx, fy = (f * _number(v) for v in load.get("force", [0, 0]))
            px, py = places[load["at"]] if "at" in load else centres[i]
            c = column(i, None, px, py, fx, fy, f * _number(load.get("moment", 0)))
            rhs = [a - b for a, b in zip(rhs, c)]
        if len(cols) != n:
            raise ValueError(f"{len(cols)} unknown forces and couples for {n} equations")
        u = _solve([list(r) for r in zip(*cols)], rhs)
        pins: dict = {}
        for k2, (i, j, p) in enumerate(M.pins):
            fx, fy = u[2 * k2], u[2 * k2 + 1]
            for b, s in ((i, 1), (j, -1)):
                if b is not None:
                    a = pins.get((M.names[b], p), (0.0, 0.0))
                    pins[M.names[b], p] = (a[0] + s * fx, a[1] + s * fy)
        at = 2 * len(M.pins)
        guides = {M.names[i]: (u[at + 2 * g] * d[0], u[at + 2 * g] * d[1], u[at + 2 * g + 1])
                  for g, (i, _, d) in enumerate(M.guides)}
        res = {"torque": u[-1], "pins": pins, "guides": guides, "limits": {}}
        for lim in cert.get("forceLimits", []):
            t = lim["type"]
            if t == "pin-force":
                v = math.hypot(*pins[lim["body"], lim["point"]])
            elif t == "guide-force":
                v = math.hypot(*guides[lim["body"]][:2])
            elif t == "guide-moment":
                v = guides[lim["body"]][2]
            elif t == "torque":
                v = u[-1]
            elif t in ("speed", "acceleration"):
                d = first if t == "speed" else second
                v = math.hypot(*(d(lambda p, a, c=c: p[lim["point"]][c]) for c in (0, 1)))
            else:
                i = M.names.index(lim["body"])
                base = M.turned(i, places)
                turn = lambda p, a: math.remainder(M.turned(i, p) - base, 2 * math.pi)
                v = abs((first if t == "turning-speed" else second)(turn))
            res["limits"][lim["name"]] = v
        out.append((degrees, res))
    return out


def linkage_forces_certificate(points, links, bodies, speed, force_limits, guides=(), loads=(),
                               gravity=None, unit: str = "rpm", start=0, start_within=None,
                               limits=(), steps: int = 72) -> dict:
    """A ``linkage-forces`` certificate: at every angle of the crank, and at every constant speed
    from ``speed[0]`` to ``speed[1]`` (one number for a single speed), the pin forces, the guide
    forces and the torque of the motor exist, are unique, and keep ``force_limits``.

    ``points``, ``links``, ``guides`` and ``limits`` are those of ``linkage_certificate``;
    ``bodies``, ``loads`` and ``force_limits`` are lists of dictionaries, written as in the
    certificate (`docs/kinds/linkage-forces.md`). Use metres, kilograms, seconds and newtons.
    ``start`` is the angle of the crank (degrees) of the ``start`` positions.

    Raises ``ValueError`` when a limit is broken at one of ``steps`` angles. Passing them proves
    nothing: only the checker's answer covers every angle."""
    if unit not in _RAD:
        raise ValueError(f"unit: expected one of {sorted(_RAD)}, got {unit!r}")
    if not hasattr(speed, "__len__"):
        speed = (speed, speed)
    turn = (start, _number(start) + 360)
    cert = linkage_certificate(points, links, turn, start_within, guides, limits, steps=0)
    cert["kind"] = "linkage-forces"
    cert |= _exact({"speed": list(speed)})
    cert["unit"] = unit
    if gravity is not None:
        cert |= _exact({"gravity": gravity})
    cert["bodies"] = [_exact(b) for b in bodies]
    if loads:
        cert["loads"] = [_exact(x) for x in loads]
    cert["forceLimits"] = [_exact(x) for x in force_limits]
    if steps:
        for end in {_number(v) for v in cert["speed"]}:
            for angle, r in linkage_forces(cert, steps, end):
                for lim in cert["forceLimits"]:
                    v = r["limits"][lim["name"]]
                    if ("min" in lim and v < _number(lim["min"])) or \
                            ("max" in lim and v > _number(lim["max"])):
                        raise ValueError(f"force limit {lim['name']!r} is broken: {v:.6g} at "
                                         f"{angle:g} degrees and {end:g} {unit}")
    return cert
