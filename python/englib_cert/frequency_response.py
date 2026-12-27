"""Producer of `frequency-response` certificates: vibrations within limits at every frequency of a
band. The checker searches the proof; this module writes the question and looks for a frequency that
already breaks a limit."""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _rat
from ._common import read_fraction as _read_fraction

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "frequency_response_certificate",
    "response_amplitude",
]

#: rad/s in one unit of frequency.
_RAD = {"rad/s": 1.0, "Hz": 2 * math.pi, "rpm": 2 * math.pi / 60}

#: The parts of a load, and those of an output, by the derivative they multiply.
_LOAD = ("force", "velocity", "acceleration")
_OUTPUT = ("displacement", "velocity", "acceleration")


def read_fraction(v) -> Fraction:
    """An exact fraction from a number, also from one of a numpy array."""
    return _read_fraction(v.item() if hasattr(v, "item") else v)


def _complex_solve(A: list[list[complex]], b: list[complex]) -> list[complex]:
    """Solve ``A x = b`` by elimination with row exchanges."""
    n = len(b)
    rows = [list(r) + [x] for r, x in zip(A, b)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(rows[r][c]))
        if rows[p][c] == 0:
            raise ValueError("no steady motion at this frequency: a resonance without damping")
        rows[c], rows[p] = rows[p], rows[c]
        for r in range(c + 1, n):
            f = rows[r][c] / rows[c][c]
            if f:
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[c])]
    x = [0j] * n
    for i in reversed(range(n)):
        x[i] = (rows[i][n] - sum(rows[i][j] * x[j] for j in range(i + 1, n))) / rows[i][i]
    return x


def _at(item: dict, keys, n: int, omega: float) -> list[complex]:
    """The complex amplitude of a load or an output at ``omega``."""
    parts = [[float(read_fraction(v)) for v in item[k]] if k in item else [0.0] * n for k in keys]
    return [a + 1j * omega * b - omega * omega * c for a, b, c in zip(*parts)]


def response_amplitude(M, C, K, load: dict, output: dict, frequency, unit: str = "Hz") -> float:
    """The amplitude of ``output`` under ``load`` at one frequency (floating point, for a drawing).

    ``load`` and ``output`` are written as in the certificate."""
    w = float(frequency) * _RAD[unit]
    n = len(M)
    f = lambda X, i, j: float(read_fraction(X[i][j]))
    D = [[f(K, i, j) - w * w * f(M, i, j) + 1j * w * f(C, i, j) for j in range(n)]
         for i in range(n)]
    z = _complex_solve(D, _at(load, _LOAD, n, w))
    return abs(sum(c * x for c, x in zip(_at(output, _OUTPUT, n, w), z)))


def _matrix(X) -> list[list]:
    """A matrix as the certificate writes it."""
    return [[_rat(read_fraction(x)) for x in row] for row in X]


def _item(item: dict, keys) -> dict:
    """A load or an output as the certificate writes it."""
    out = {"name": item["name"]}
    for k in keys:
        if k in item:
            out[k] = [_rat(read_fraction(x)) for x in item[k]]
    if "limit" in item:
        out["limit"] = _rat(read_fraction(item["limit"]))
    unknown = set(item) - set(out)
    if unknown:
        raise ValueError(f"{item['name']}: unknown fields {sorted(unknown)}")
    return out


def frequency_response_certificate(M, C, K, band, loads, outputs, unit: str = "Hz", uncertain=(),
                                   samples: int = 200, pieces: int | None = None) -> dict:
    """A ``frequency-response`` certificate: every output stays within its limit at every
    frequency of ``band``, under each load.

    ``loads`` is a list of ``{"name", "force", "velocity", "acceleration"}`` and ``outputs`` a list
    of ``{"name", "displacement", "velocity", "acceleration", "limit"}`` (lists of ``n`` numbers,
    each optional). ``uncertain`` is a list of ``{"name", "lo", "hi", "M", "C", "K"}``: a value
    ``p`` adds ``p`` times these matrices.

    Raises ``ValueError`` when a limit is already broken at one of ``samples`` frequencies, with the
    frequency and the amplitude (uncertain values in the middle of their ranges). Passing the
    samples proves nothing: only the checker's answer covers the whole band."""
    if unit not in _RAD:
        raise ValueError(f"unit: expected one of {sorted(_RAD)}, got {unit!r}")
    lo, hi = (read_fraction(x) for x in band)
    if not 0 <= lo <= hi:
        raise ValueError("band: need 0 <= low <= high")
    n = len(M)
    parts = []
    mid = {k: [[read_fraction(x) for x in row] for row in X]
           for k, X in (("M", M), ("C", C), ("K", K))}
    for u in uncertain:
        a, b = read_fraction(u["lo"]), read_fraction(u["hi"])
        part = {"name": u["name"], "lo": _rat(a), "hi": _rat(b)}
        for k in "MCK":
            if k in u:
                part[k] = _matrix(u[k])
                for i in range(n):
                    for j in range(n):
                        mid[k][i][j] += (a + b) / 2 * read_fraction(u[k][i][j])
        parts.append(part)
    cert = {"kind": "frequency-response", "M": _matrix(M), "C": _matrix(C), "K": _matrix(K)}
    if parts:
        cert["uncertain"] = parts
    cert |= {"band": [_rat(lo), _rat(hi)], "unit": unit,
             "loads": [_item(x, _LOAD) for x in loads],
             "outputs": [_item(x, _OUTPUT) for x in outputs]}
    if pieces is not None:
        cert["pieces"] = pieces
    for k in range(samples):
        f = lo + (hi - lo) * Fraction(k, max(samples - 1, 1))
        for x in loads:
            for y in outputs:
                a = response_amplitude(mid["M"], mid["C"], mid["K"], x, y, f, unit)
                limit = float(read_fraction(y["limit"]))
                if a > limit:
                    raise ValueError(f"output {y['name']!r} under load {x['name']!r} reaches "
                                     f"{a:.6g} at {float(f):.6g} {unit}, above its limit "
                                     f"{limit:g}")
    return cert
