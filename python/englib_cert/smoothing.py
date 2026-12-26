"""Producer of ``smoothing-radius`` certificates: randomized smoothing (arXiv:1902.02918), a radius
within which a classifier of any size keeps its answer, from its answers to noisy copies of an input.
"""

from __future__ import annotations

from fractions import Fraction
from math import ceil, floor
from statistics import NormalDist
from typing import Callable

from ._common import fraction_text
from .failure_probability_bound import failure_probability_bound
from .neural_net import _exp_up

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["normal_cdf_upper", "smoothing_counts", "smoothing_radius_certificate"]

#: A fraction above ``1 / sqrt(2 pi)`` (``Smoothing.invSqrtTwoPi``).
_INV_SQRT_TWO_PI = Fraction(3989422804014327, 10 ** 16)


def normal_cdf_upper(c, cells: int = 200) -> Fraction:
    """A fraction above the distribution function of the standard normal variable at ``c >= 0``, as
    the checker computes it (``Smoothing.PhiUp``)."""
    c = Fraction(c)
    if not (c >= 0 and cells > 0 and c * c <= 2 * cells):
        raise ValueError("c must be at least 0, and cells at least c² / 2")
    h, total = c / cells, 0
    for i in range(cells):
        m = (2 * i + 1) * h / 2
        total += ceil(_exp_up(-m * m / 2) * (h + m * m * h ** 3 / 12) * 2 ** 80)
    return Fraction(1, 2) + _INV_SQRT_TWO_PI * Fraction(total, 2 ** 80)


def smoothing_counts(classify: Callable, x, sigma: float, samples: int, *, seed: int,
                     batch: int = 1000) -> dict:
    """How often ``classify`` gives each answer to noisy copies of ``x``: it takes an array of inputs,
    one per row, and returns their classes. Needs numpy. Choose the class from one call, and count its
    hits in **another** one, with another ``seed``."""
    import numpy as np

    rng, x = np.random.default_rng(seed), np.asarray(x, float)
    counts: dict = {}
    for start in range(0, samples, batch):
        n = min(batch, samples - start)
        noise = sigma * rng.standard_normal((n, *x.shape))
        for a in np.asarray(classify(x + noise)).tolist():
            counts[a] = counts.get(a, 0) + 1
    return counts


def smoothing_radius_certificate(*, samples: int, hits: int, sigma, risk, radius=None, bound=None,
                                 cells: int = 200, name: str | None = None) -> dict:
    """A ``smoothing-radius`` certificate: ``hits`` of ``samples`` noisy copies of an input (Gaussian
    noise of standard deviation ``sigma`` on each coordinate) got a class. At confidence
    ``1 - risk``, it stays the most frequent answer for every input within ``radius``.

    Without ``bound``, the least bound of the other answers on a grid of 1/100000; without
    ``radius``, the largest one that this bound gives, to 4 digits. Raises ``ValueError`` when the
    samples show no radius."""
    sigma, risk = Fraction(sigma), Fraction(risk)
    if bound is None:
        bound = failure_probability_bound(samples, samples - hits, risk, Fraction(1, 10 ** 5),
                                          fast=True)
    bound = Fraction(bound)
    if radius is None:
        if bound >= Fraction(1, 2):
            raise ValueError(f"the class may come less than half of the time (other answers: up to "
                             f"{float(bound):.4f}): no radius")
        r = float(sigma) * NormalDist().inv_cdf(1 - max(float(bound), 1e-12))
        scale = 1
        while r * scale < 1000:
            scale *= 10
        k = floor(r * scale)
        while k > 0 and normal_cdf_upper(Fraction(k, scale) / sigma, cells) > 1 - bound:
            k -= 1
        if k == 0:
            raise ValueError("no radius: the class wins by too little")
        radius = Fraction(k, scale)
    cert = {"kind": "smoothing-radius", "samples": samples, "hits": hits,
            "sigma": fraction_text(sigma), "radius": fraction_text(Fraction(radius)),
            "bound": fraction_text(bound), "risk": fraction_text(risk)}
    if cells != 200:
        cert["cells"] = cells
    if name is not None:
        cert["name"] = name
    return cert
