"""Producers of finance certificates: savings goal (``savings-goal``), forward exchange rate
(``forward-rate``), carbon abatement (``carbon-abatement``) and insurance pools
(``insurance-pool``). Not financial advice."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "savings_goal_certificate",
    "forward_rate_certificate",
    "carbon_abatement_certificate",
    "insurance_pool_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def savings_goal_certificate(*, principal, rate, periods, goal) -> dict:
    """A ``savings-goal`` certificate: currency, rate per period, periods, currency."""
    return {"kind": "savings-goal", "principal": _q(principal), "rate": _q(rate),
            "periods": int(periods), "goal": _q(goal)}


def forward_rate_certificate(*, spot, home_rate, foreign_rate, low, high) -> dict:
    """A ``forward-rate`` certificate: rates of exchange and of interest for the period."""
    return {"kind": "forward-rate", "spot": _q(spot), "homeRate": _q(home_rate),
            "foreignRate": _q(foreign_rate), "low": _q(low), "high": _q(high)}


def carbon_abatement_certificate(*, cost, tonnes, price) -> dict:
    """A ``carbon-abatement`` certificate: currency, t CO₂, currency per tonne."""
    return {"kind": "carbon-abatement", "cost": _q(cost), "tonnes": _q(tonnes), "price": _q(price)}


def insurance_pool_certificate(*, variance, policies, max_variance) -> dict:
    """An ``insurance-pool`` certificate: variances in currency², a number of policies."""
    return {"kind": "insurance-pool", "variance": _q(variance), "policies": int(policies),
            "maxVariance": _q(max_variance)}
