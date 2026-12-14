"""Producers of finance certificates: real rates (``real-rate``), portfolio risk
(``portfolio-risk``), expected credit loss (``expected-loss``) and compounding
(``compound-return``)."""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "real_rate_certificate",
    "portfolio_risk_certificate",
    "expected_loss_certificate",
    "compound_return_certificate",
]


def _q(x) -> dict:
    return _rat(Fraction(str(x)) if isinstance(x, float) else Fraction(x))


def real_rate_certificate(*, nominal, inflation, min_real) -> dict:
    """A ``real-rate`` certificate: rates as fractions."""
    return {"kind": "real-rate", "nominal": _q(nominal), "inflation": _q(inflation),
            "minReal": _q(min_real)}


def portfolio_risk_certificate(*, weight, vol1, vol2, correlation, max_vol) -> dict:
    """A ``portfolio-risk`` certificate: a share, volatilities, a correlation."""
    return {"kind": "portfolio-risk", "weight": _q(weight), "vol1": _q(vol1), "vol2": _q(vol2),
            "correlation": _q(correlation), "maxVol": _q(max_vol)}


def expected_loss_certificate(*, probability, loss_given_default, exposure, max_loss) -> dict:
    """An ``expected-loss`` certificate: fractions, one currency."""
    return {"kind": "expected-loss", "probability": _q(probability),
            "lossGivenDefault": _q(loss_given_default), "exposure": _q(exposure),
            "maxLoss": _q(max_loss)}


def compound_return_certificate(*, first, second, min_return) -> dict:
    """A ``compound-return`` certificate: returns as fractions."""
    return {"kind": "compound-return", "first": _q(first), "second": _q(second),
            "minReturn": _q(min_return)}
