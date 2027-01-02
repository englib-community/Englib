"""Producer of ``least-squares`` certificates: the weighted least-squares adjustment of redundant
linear measures, with a bound on the error of the answer and the variances of derived
quantities."""

from __future__ import annotations

from fractions import Fraction
from math import gcd, isqrt

from ._common import fraction_text
from .sparse import solve_spd, sparse_system_certificate

#: Largest weight kept exact; beyond it the weights are rounded.
_LARGEST_WEIGHT = 10 ** 6
#: Binary digits kept after the point in the answers written.
_ANSWER_BITS = 40
#: Claimed bounds are rounded up to this many decimals.
_DECIMALS = 9

__all__ = ["least_squares_certificate"]


def _sqrt_up(q: Fraction) -> Fraction:
    """``leastSquaresSqrt`` of the checker."""
    if q <= 0:
        return Fraction(0)
    return Fraction(isqrt(q.numerator * q.denominator * 2 ** 64) + 1, q.denominator * 2 ** 32)


def _round_up(q: Fraction) -> Fraction:
    scale = 10 ** _DECIMALS
    return Fraction(-(-q.numerator * scale // q.denominator), scale)


def _weights(sigmas):
    """Whole weights and the unit variance, with ``sigma² = unit / weight``."""
    inverse = [1 / (s * s) for s in sigmas]
    scale = 1
    for w in inverse:
        scale = scale * w.denominator // gcd(scale, w.denominator)
    whole = [int(w * scale) for w in inverse]
    common = gcd(*whole)
    whole = [w // common for w in whole]
    unit = Fraction(scale, common)
    if max(whole) <= _LARGEST_WEIGHT:
        return whole, unit
    largest = max(sigmas)
    unit = largest * largest * 10 ** 4
    return [round(unit / (s * s)) for s in sigmas], unit


def _left(columns, f, v):
    """``f - N v``, exactly."""
    left = list(f)
    for (i, j), a in columns.items():
        left[i] -= a * v[j]
    return left


def _answer(columns, entries, f):
    """A rounded floating-point answer of ``N u = f``, corrected once from its exact residual."""
    def rounded(values):
        return [Fraction(round(v * 2 ** _ANSWER_BITS), 2 ** _ANSWER_BITS) for v in values]

    u = rounded(solve_spd(entries, [float(v) for v in f]))
    correction = solve_spd(entries, [float(v) for v in _left(columns, f, u)])
    return [a + b for a, b in zip(u, rounded(correction))]


def _residual(columns, f, v):
    """``Σ (f - N v)²``."""
    return sum(r * r for r in _left(columns, f, v))


def least_squares_certificate(*, unknowns, rows, variances=(), tolerance=None, fit=None) -> dict:
    """A ``least-squares`` certificate.

    ``unknowns``: their names. ``rows``: a list of ``(name, terms, value, sigma)``, with ``terms`` a
    dictionary from unknown to a whole coefficient and ``sigma`` the standard uncertainty of the
    measure. ``variances``: derived quantities, each a dictionary from unknown to coefficient; the
    certificate claims their variance. ``tolerance``: how far the exact adjusted values may be
    from those written (default: what the answer reaches). ``fit``: claim that every residual is
    at most this many standard deviations.

    Raises ``ValueError`` when the measures do not fix every unknown."""
    unknowns = list(unknowns)
    place = {u: j for j, u in enumerate(unknowns)}
    n = len(unknowns)
    sigmas = [Fraction(str(s)) for *_, s in rows]
    if not rows or min(sigmas) <= 0:
        raise ValueError("needs measures with uncertainties above 0")
    weights, unit = _weights(sigmas)
    matrix: dict[tuple[int, int], int] = {}
    f = [Fraction(0)] * n
    out_rows, used = [], set()
    for (name, terms, value, _), weight in zip(rows, weights):
        value = Fraction(str(value))
        indexed = []
        for u, q in terms.items():
            if Fraction(str(q)).denominator != 1:
                raise ValueError(f"{name}: coefficients are whole numbers: scale the measure")
            indexed.append((place[u], int(Fraction(str(q)))))
        for i, a in indexed:
            used.add(i)
            f[i] += weight * a * value
            for j, b in indexed:
                matrix[i, j] = matrix.get((i, j), 0) + weight * a * b
        out_rows.append({"name": name, "terms": [list(t) for t in indexed],
                         "value": fraction_text(value), "weight": weight})
    missing = [unknowns[j] for j in range(n) if j not in used]
    if missing:
        raise ValueError(f"no measure involves {', '.join(missing[:5])}")
    entries = [(i, j, a) for (i, j), a in matrix.items() if a]
    try:
        x = _answer(matrix, entries, f)
        proof = sparse_system_certificate(entries, f, x)
    except ValueError:
        raise ValueError("the measures do not fix every unknown: a common shift (an origin, a "
                         "reference level) or a measure between two groups is missing") from None
    mu = Fraction(proof["mu"])
    error = _sqrt_up(_residual(matrix, f, x)) / mu
    cert = {"kind": "least-squares", "unknowns": unknowns, "rows": out_rows,
            "unit": fraction_text(unit), "x": [fraction_text(v) for v in x],
            "mu": proof["mu"], "factor": proof["factor"],
            "tolerance": fraction_text(_round_up(error) if tolerance is None
                                       else Fraction(str(tolerance)))}
    claims = []
    for terms in variances:
        c = [Fraction(0)] * n
        of = []
        for u, q in terms.items():
            c[place[u]] += Fraction(str(q))
            of.append([place[u], fraction_text(Fraction(str(q)))])
        z = _answer(matrix, entries, c)
        ez = _sqrt_up(_residual(matrix, c, z)) / mu
        value = unit * (sum(a * b for a, b in zip(z, c)) + ez * sum(abs(a) for a in c))
        den = 2 ** _ANSWER_BITS
        claims.append({"of": of, "z": {"den": den, "num": [int(v * den) for v in z]},
                       "atMost": fraction_text(_round_up(value))})
    if claims:
        cert["variances"] = claims
    if fit is not None:
        cert["fit"] = fraction_text(Fraction(str(fit)))
    return cert
