"""Producer of ``robot-separation`` certificates: a robot slows down in steps, and stands still,
before a person who comes nearer is too near."""

from __future__ import annotations

from fractions import Fraction

from ._common import exact_number, fraction_text

__all__ = ["robot_separation_certificate"]


def robot_separation_certificate(*, person_speed, speeds, error, clearance, reaction=None,
                                 deceleration=None, distances=None, measured=None, step="1/100",
                                 unit="m") -> dict:
    """A ``robot-separation`` certificate.

    ``speeds``: the largest speed of any point of the robot in each field, from the widest to the
    nearest (``robot_speed_certificate`` proves it for a path). ``distances``: the measured distance
    at which each field begins; if absent, the smallest that are enough, rounded up to ``step``.
    ``person_speed``: the largest speed of a person. ``reaction``: from the moment the person is
    near until the robot starts to brake, with the time of the sensor and of the controller.
    ``deceleration``: the least of any point of the robot, in every position and with every load.
    ``measured``: instead of these two, for each field the largest time (reaction included) and
    travel to slow to the next speed, as pairs. ``error``: the largest error of the measured distance.
    ``clearance``: the distance to keep until the robot stands still."""
    speeds = [exact_number(v) for v in speeds]
    person, error_, keep = (exact_number(v) for v in (person_speed, error, clearance))
    if measured is None:
        if reaction is None or deceleration is None:
            raise ValueError("give reaction and deceleration, or measured")
        r, a = exact_number(reaction), exact_number(deceleration)
        slowing = [(r + (v - w) / a, v * r + (v * v - w * w) / (2 * a))
                   for v, w in zip(speeds, [*speeds[1:], Fraction(0)])]
    else:
        slowing = [tuple(exact_number(x) for x in m) for m in measured]
    if distances is None:
        grid, distances, need = exact_number(step), [], keep + error_
        for time, travel in reversed(slowing):
            need += person * time + travel
            distances.insert(0, -(-need // grid) * grid)
            need = distances[0] + 2 * error_
    cert = {"kind": "robot-separation", "unit": unit, "personSpeed": fraction_text(person),
            "error": fraction_text(error_), "clearance": fraction_text(keep),
            "fields": [{"distance": fraction_text(exact_number(d)), "speed": fraction_text(v)}
                       for d, v in zip(distances, speeds, strict=True)]}
    if measured is None:
        cert.update(reaction=fraction_text(r), deceleration=fraction_text(a))
    else:
        for field, (time, travel) in zip(cert["fields"], slowing, strict=True):
            field["measured"] = {"time": fraction_text(time), "travel": fraction_text(travel)}
    return cert
