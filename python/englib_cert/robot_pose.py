"""Producer of ``robot-pose`` certificates: how far the tool of a robot can be from where it should
be, for every combination of the errors of its joints, its lengths and its mounting."""

from __future__ import annotations

from ._common import fraction_text
from .robot_clearance import GRID, _exact, _moves, _place

__all__ = ["robot_pose_certificate", "tool_points"]

#: Decimals of the targets that are computed from the joints.
TARGET_DIGITS = 6


def _chains(joints, frames):
    """The moves of each frame from the base, with the joints by number."""
    chains = {None: []}
    for f in frames:
        chains[f["name"]] = chains[f.get("on")] + [
            (m[0], m[1], joints.index(m[2])) if m[0] in ("hinge", "slide") else tuple(m)
            for m in f["moves"]]
    return chains


def tool_points(*, joints, frames, points, poses) -> list:
    """Where the ``points`` are in each pose, without errors, in floating point.
    ``poses``: one value per joint for each pose. For the other arguments see
    ``robot_pose_certificate``."""
    import numpy as np
    chains = _chains(list(joints), frames)
    mid = np.array([[float(_exact(v)) for v in p] for p in poses])
    placed = [_place(chains[p.get("frame")], np.array([[float(_exact(v)) for v in p["at"]]]),
                     mid, 0 * mid)[0][:, 0] / GRID for p in points]
    return [[[float(v) for v in at[k]] for at in placed] for k in range(len(mid))]


def robot_pose_certificate(*, joints, errors, frames, points, poses, tolerance, targets=None,
                           unit="mm") -> dict:
    """A ``robot-pose`` certificate.

    ``joints`` and ``frames`` are as in ``robot_clearance_certificate`` (angles in radians). A
    length or a mounting angle with an error is a joint too: a ``slide`` or a ``hinge`` with the value 0
    in every pose. ``errors``: the largest error of each joint. ``points``: dicts with ``name``,
    ``frame`` and ``at`` (coordinates in the frame); three points, not on a line, also fix the
    direction of the tool. ``poses``: the values of the joints in each pose. ``targets``: where
    the points should be in each pose, from the base; if absent, where they are without errors.
    ``tolerance``: the largest distance from the target. The checker works on a grid of 1/262144 of
    the unit, so millimetres are better than metres here. This needs numpy."""
    joints = list(joints)
    text = lambda row: [fraction_text(_exact(v)) for v in row]      # noqa: E731
    if targets is None:
        targets = [[[round(v, TARGET_DIGITS) for v in at] for at in pose] for pose in
                   tool_points(joints=joints, frames=frames, points=points, poses=poses)]
    return {"kind": "robot-pose", "unit": unit, "joints": joints, "errors": text(errors),
            "frames": [{"name": f["name"], **({"on": f["on"]} if f.get("on") else {}),
                        "moves": _moves(f["moves"], joints)} for f in frames],
            "points": [{"name": p["name"], **({"frame": p["frame"]} if p.get("frame") else {}),
                        "at": text(p["at"])} for p in points],
            "poses": [{"joints": text(q), "targets": [text(at) for at in t]}
                      for q, t in zip(poses, targets)],
            "tolerance": fraction_text(_exact(tolerance))}
