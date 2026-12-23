"""Producer of ``float-error-bound`` certificates: a proved bound on the rounding error of a sum,
a dot product or Horner's rule run in an IEEE 754 binary format, rounding to nearest.

The bound is computed exactly as the checker computes it (``Englib.Float.sumErrUp``,
``dotErrUp``, ``hornerErrUp``, ``triErrUp``), so that the least claim the checker accepts can be written."""

from __future__ import annotations

from fractions import Fraction

from ._common import fraction_text

__all__ = ["FORMATS", "float_error_bound", "float_error_bound_certificate"]

# (precision p, greatest exponent emax) of the binary formats, IEEE 754-2019 clause 3.6.
FORMATS = {"binary16": (11, 15), "binary32": (24, 127), "binary64": (53, 1023)}


def _fmt(name):
    p, emax = FORMATS[name]
    u = Fraction(1, 2 ** p)
    eta = Fraction(1, 2 ** (p + emax - 1))
    mx = (2 - Fraction(2, 2 ** p)) * 2 ** emax
    return u, eta, mx


def _log2(n: int) -> int:
    return n.bit_length() - 1 if n > 0 else 0


def _up(x: Fraction) -> Fraction:
    """``upQ``: ``x`` rounded up, about 64 significant bits."""
    x = Fraction(x)
    k = max(0, 64 + _log2(x.denominator) - _log2(abs(x.numerator)))
    s = 2 ** k
    return Fraction(-((-(x * s).numerator) // (x * s).denominator), s)


def _abs_sum_up(ts):
    s = Fraction(0)
    for t in ts:
        s = _up(s + abs(t))
    return s


def _pow_up(u, k):
    return _up(1 / (1 - k * u))


def _sum_err(fmt, ts):
    u, eta, mx = _fmt(fmt)
    n = len(ts)
    a = _abs_sum_up(ts)
    p = _pow_up(u, n - 1)
    if n == 0 or (n - 1) * u >= 1 or p * (a + (n - 1) * eta) > mx:
        return None
    return (p - 1) * a + (n - 1) * p * eta


def _dot_err(fmt, a, b):
    u, eta, mx = _fmt(fmt)
    ts = [x * y for x, y in zip(a, b)]
    n = len(ts)
    s = _abs_sum_up(ts)
    p = _pow_up(u, n - 1)
    if (len(a) != len(b) or n == 0 or (n - 1) * u >= 1 or any(abs(t) > mx for t in ts)
            or p * ((1 + u) * s + n * eta + (n - 1) * eta) > mx):
        return None
    return (p - 1) * ((1 + u) * s + n * eta) + (n - 1) * p * eta + u * s + n * eta


def _horner_err(fmt, coefficients, x):
    u, eta, mx = _fmt(fmt)
    cs = list(coefficients)
    if not cs or abs(cs[-1]) > mx:
        return None
    q, e = abs(cs[-1]), Fraction(0)
    for j, a in enumerate(reversed(cs[:-1]), start=1):
        q = _up(abs(a) + abs(x) * q)
        e = _up((1 + u) ** 2 * abs(x) * e + (2 + u) * eta)
        if 2 * j * u >= 1 or _pow_up(u, 2 * j) * q + e > mx:
            return None
    return (_pow_up(u, 2 * (len(cs) - 1)) - 1) * q + e


def _tri_step(fmt, row, d, b, ps):
    """``triStep``: the bounds ``(X, e)`` of one unknown from those already computed."""
    u, eta, mx = _fmt(fmt)
    n = len(row)
    prods = [l * X for l, (X, _) in zip(row, ps)]
    a = _up(abs(b) + _abs_sum_up(prods))
    p = _pow_up(u, n)
    e = (p - 1) * ((1 + u) * a + (n + 1) * eta) + n * p * eta + u * a + (n + 1) * eta
    r = e + u * (a + e) + eta * abs(d)
    if (len(row) != len(ps) or d == 0 or n * u >= 1 or abs(b) > mx
            or any(abs(t) > mx for t in prods)
            or p * ((1 + u) * a + (n + 1) * eta + n * eta) > mx
            or (a + e) / abs(d) > mx):
        return None
    errs = [l * err for l, (_, err) in zip(row, ps)]
    return _up((1 + u) * (a + e) / abs(d) + eta), _up((r + _abs_sum_up(errs)) / abs(d))


def _tri_rows(matrix, rhs, lower):
    """``lowerRows`` / ``upperRows``: the rows in the order they are solved, each with the
    coefficients of the unknowns already computed, newest first."""
    n = len(matrix)
    if lower:
        return [(list(reversed(matrix[i][:i])), matrix[i][i], rhs[i]) for i in range(n)]
    return [(matrix[i][i + 1:], matrix[i][i], rhs[i]) for i in reversed(range(n))]


def _tri_err(fmt, matrix, rhs, lower):
    n = len(matrix)
    if len(rhs) != n or any(len(r) != n for r in matrix):
        return None
    for i in range(n):
        if matrix[i][i] == 0:
            return None
        if any(matrix[i][j] != 0 for j in range(n) if (j > i if lower else j < i)):
            return None
    ps = []
    for row, d, b in _tri_rows(matrix, rhs, lower):
        q = _tri_step(fmt, row, d, b, ps)
        if q is None:
            return None
        ps.insert(0, q)
    return max([Fraction(0)] + [e for _, e in ps])


def _round_up(x: Fraction, digits: int) -> Fraction:
    """``x > 0`` rounded up to ``digits`` significant decimal digits."""
    if x <= 0:
        return Fraction(0)
    k = 0
    while x * 10 ** k < 10 ** (digits - 1):
        k += 1
    while x * 10 ** k >= 10 ** digits:
        k -= 1
    scaled = x * Fraction(10) ** k
    return Fraction(-((-scaled.numerator) // scaled.denominator)) / Fraction(10) ** k


def float_error_bound(fmt: str, algorithm: str, *, terms=None, a=None, b=None,
                      coefficients=None, x=None, matrix=None, rhs=None, digits=None):
    """The checker's bound on the rounding error, as a ``Fraction`` (``None`` if a condition
    fails: overflow, no term, too many terms). With ``digits``, rounded up to that many
    significant digits. For ``"lower"`` and ``"upper"`` (``matrix``, ``rhs``): the bound on
    every unknown of the triangular solve."""
    if fmt not in FORMATS:
        raise ValueError(f"format must be one of {sorted(FORMATS)}")
    fr = lambda v: [Fraction(t) for t in v]  # noqa: E731
    if algorithm == "sum":
        e = _sum_err(fmt, fr(terms))
    elif algorithm == "dot":
        e = _dot_err(fmt, fr(a), fr(b))
    elif algorithm == "horner":
        e = _horner_err(fmt, fr(coefficients), Fraction(x))
    elif algorithm in ("lower", "upper"):
        e = _tri_err(fmt, [fr(r) for r in matrix], fr(rhs), algorithm == "lower")
    else:
        raise ValueError('algorithm must be "sum", "dot", "horner", "lower" or "upper"')
    return e if e is None or digits is None else _round_up(e, digits)


def float_error_bound_certificate(fmt: str, algorithm: str, *, terms=None, a=None, b=None,
                                  coefficients=None, x=None, matrix=None, rhs=None,
                                  bound=None, digits=3) -> dict:
    """A ``float-error-bound`` certificate. The inputs are written exactly (give a float to get
    the double it holds). Without ``bound``, the checker's bound rounded up to ``digits``
    significant digits."""
    if bound is None:
        bound = float_error_bound(fmt, algorithm, terms=terms, a=a, b=b,
                                  coefficients=coefficients, x=x, matrix=matrix, rhs=rhs,
                                  digits=digits)
        if bound is None:
            raise ValueError("no bound: an intermediate result may overflow, or too many terms")
    txt = lambda v: [fraction_text(Fraction(t)) for t in v]  # noqa: E731
    c = {"kind": "float-error-bound", "format": fmt, "algorithm": algorithm}
    if algorithm == "sum":
        c["terms"] = txt(terms)
    elif algorithm == "dot":
        c["a"], c["b"] = txt(a), txt(b)
    elif algorithm in ("lower", "upper"):
        c["matrix"], c["rhs"] = [txt(r) for r in matrix], txt(rhs)
    else:
        c["coefficients"], c["x"] = txt(coefficients), fraction_text(Fraction(x))
    c["bound"] = fraction_text(Fraction(bound))
    return c
