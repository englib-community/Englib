"""Which inputs of a polynomial model matter: Sobol' indices, computed exactly.

The inputs are independent and uniform on given ranges. The checker computes the share of the
variance that each input explains and checks the claimed bounds
(``Englib.Core.Probability.Sobol``).
"""

from __future__ import annotations

from ._common import exact_number, fraction_text

__all__ = ["sobol_certificate"]


def _text(v):
    return fraction_text(exact_number(v))


def sobol_certificate(inputs, model, indices) -> dict:
    """Build a ``sobol-indices`` certificate.

    ``inputs`` is a list of ``(name, lower, upper)``; ``model`` a list of
    ``(coefficient, exponents)`` with one exponent per input; ``indices`` a list of
    ``(name, first_at_least, total_at_most)``, where either bound may be ``None``: alone, the
    input explains at least the first share of the variance; with everything it does together
    with others, at most the second.
    """
    names = [name for name, _, _ in inputs]
    claims = []
    for name, first, total in indices:
        claim = {"input": names.index(name)}
        if first is not None:
            claim["firstAtLeast"] = _text(first)
        if total is not None:
            claim["totalAtMost"] = _text(total)
        claims.append(claim)
    return {
        "kind": "sobol-indices",
        "inputs": [{"name": n, "lower": _text(a), "upper": _text(b)} for n, a, b in inputs],
        "model": [{"c": _text(c), "e": list(e)} for c, e in model],
        "indices": claims,
    }
