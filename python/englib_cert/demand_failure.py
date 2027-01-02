"""Producer of ``demand-failure-probability`` certificates: how often a safety function built from
redundant channels, tested at intervals, is down on average."""

from __future__ import annotations

from fractions import Fraction
from math import comb

from ._common import fraction_text

__all__ = ["channel_group", "demand_failure_certificate"]

_FIELDS = ("undetected", "detected", "beta", "betaDetected", "testInterval", "repair", "restore")


def channel_group(name, channels, needed, *, undetected, test_interval, detected=0, beta=0,
                  beta_detected=0, repair=0, restore=0) -> dict:
    """A group of ``channels`` equal channels of which ``needed`` must work.

    Rates are dangerous failures per hour: ``undetected`` ones show only at the proof test,
    ``detected`` ones are reported at once. ``beta`` and ``beta_detected``: the fractions that
    strike all channels together. ``test_interval``, ``repair``, ``restore``: hours."""
    values = (undetected, detected, beta, beta_detected, test_interval, repair, restore)
    return {"name": name, "channels": channels, "needed": needed,
            **{key: Fraction(str(v)) for key, v in zip(_FIELDS, values)}}


def _bounds(g):
    """The bounds from above and below of the checker, for one group."""
    n, r = g["channels"], g["channels"] - g["needed"] + 1
    own = (1 - g["beta"]) * g["undetected"]
    wait = own * g["repair"] + (1 - g["betaDetected"]) * g["detected"] * g["restore"]
    x = own * g["testInterval"]
    mean = sum(comb(r, k) * x**k * wait ** (r - k) / (k + 1) for k in range(r + 1))
    common = g["beta"] * g["undetected"]
    restored = g["betaDetected"] * g["detected"] * g["restore"]
    upper = comb(n, r) * mean + common * (g["testInterval"] / 2 + g["repair"]) + restored
    low = Fraction(0)
    most = common * (g["testInterval"] + g["repair"]) + restored
    if x + wait <= 1 and most <= 1:
        low = (comb(n, r) * (1 - x - wait) ** (n - r) * (x * (1 - x / 2)) ** r / (r + 1)
               * (1 - most))
    y = common * g["testInterval"]
    if y <= 1:
        low += y / 2 - y**2 / 6
    return upper, low


def demand_failure_certificate(groups, *, at_most=None, more_than=None) -> dict:
    """A ``demand-failure-probability`` certificate for a function that needs all ``groups``
    (each from :func:`channel_group`).

    With ``more_than`` the certificate claims the probability is above that value; otherwise it
    claims it is at most ``at_most`` (default: the bound found)."""
    if at_most is not None and more_than is not None:
        raise ValueError("give at most one of at_most and more_than")
    cert = {"kind": "demand-failure-probability",
            "groups": [{key: fraction_text(v) if key in _FIELDS else v for key, v in g.items()}
                       for g in groups]}
    if more_than is not None:
        cert["moreThan"] = fraction_text(Fraction(str(more_than)))
    else:
        found = sum((_bounds(g)[0] for g in groups), Fraction(0))
        cert["atMost"] = fraction_text(found if at_most is None else Fraction(str(at_most)))
    return cert
