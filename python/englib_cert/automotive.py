"""Producers of the certificates of the automotive field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _rat,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "braking_certificate",
    "following_certificate",
    "grade_certificate",
]


def following_certificate(*, speed, reaction, leader_braking, follower_braking, gap) -> dict:
    """A ``following`` certificate (m/s, s, m/s², m/s², m)."""
    return {"kind": "following", "speed": _rat(Fraction(speed)), "reaction": _rat(Fraction(reaction)), "leaderBraking": _rat(Fraction(leader_braking)), "followerBraking": _rat(Fraction(follower_braking)), "gap": _rat(Fraction(gap))}


def grade_certificate(*, mass, gravity, rolling, grade, force) -> dict:
    """A ``grade`` certificate (kg, m/s², no unit, rise over run, N)."""
    return {"kind": "grade", "mass": _rat(Fraction(mass)), "gravity": _rat(Fraction(gravity)), "rolling": _rat(Fraction(rolling)), "grade": _rat(Fraction(grade)), "force": _rat(Fraction(force))}


def braking_certificate(*, speed, reaction, slowing, distance) -> dict:
    """A ``braking`` certificate, in consistent units (for example m and s)."""
    data = {"speed": speed, "reaction": reaction, "slowing": slowing, "distance": distance}
    return {"kind": "braking", **{k: _rat(Fraction(x)) for k, x in data.items()}}
