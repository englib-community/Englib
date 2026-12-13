"""Reinforced concrete sections: axial force and moment for planes of strain, exactly, and the
``rc-interaction`` certificate.

A section is a list of concrete layers ``(top, bottom, width)`` (depths from the top; T- and
I-shapes are several layers) and of bars ``(depth, area)``. The concrete follows the
parabola-rectangle law ``σ = f_c (1 − (1 − ε/ε_c)ⁿ)`` up to ``ε_c``, then ``f_c``, with no
tension; the steel is elastic, then plastic at ``± f_y``. A plane of strain is
``ε(d) = strain_top + slope · d`` (shortening positive). The axial force ``N`` (compression
positive) and the moment ``M`` about the depth ``reference`` (positive when the top is
compressed more) are computed here exactly, with the same closed forms as the Lean checker,
which proves that they are the integrals of the stresses over the section
(``Englib.Civil.Concrete.Interaction``).

The numbers of the laws are parameters: a code or tests give them. No code rule is applied.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "ConcreteLaw",
    "SteelLaw",
    "rc_interaction_certificate",
    "rc_section_forces",
    "rc_ultimate_planes",
]


@dataclass
class ConcreteLaw:
    """Parabola-rectangle law: largest stress ``fc``, reached at ``strain_peak``; largest strain
    allowed ``strain_ultimate``; ``exponent`` of the parabola (at least 1)."""

    fc: Fraction
    strain_peak: Fraction
    strain_ultimate: Fraction
    exponent: int = 2


@dataclass
class SteelLaw:
    """Elastic, then plastic steel: yield stress ``fy``, ``modulus``, largest strain allowed
    ``strain_ultimate`` (tension and compression)."""

    fy: Fraction
    modulus: Fraction
    strain_ultimate: Fraction


def _f(x) -> Fraction:
    return Fraction(str(x)) if isinstance(x, float) else Fraction(x)


def _w(c: ConcreteLaw, s: Fraction) -> Fraction:
    e = _f(c.strain_peak)
    return 1 - min(max(s, Fraction(0)), e) / e


def _stress(c: ConcreteLaw, s: Fraction) -> Fraction:
    return _f(c.fc) * (1 - _w(c, s) ** c.exponent)


def _G(c: ConcreteLaw, s: Fraction) -> Fraction:
    n, e = c.exponent, _f(c.strain_peak)
    return _f(c.fc) * (max(s, Fraction(0)) - e * (1 - _w(c, s) ** (n + 1)) / (n + 1))


def _H(c: ConcreteLaw, s: Fraction) -> Fraction:
    n, e, w = c.exponent, _f(c.strain_peak), _w(c, s)
    return _f(c.fc) * (max(s, Fraction(0)) ** 2 / 2
                       - e * e * ((1 - w ** (n + 1)) / (n + 1) - (1 - w ** (n + 2)) / (n + 2)))


def _steel(st: SteelLaw, s: Fraction) -> Fraction:
    fy = _f(st.fy)
    return max(-fy, min(fy, _f(st.modulus) * s))


def rc_section_forces(layers: Sequence, bars: Sequence, concrete: ConcreteLaw, steel: SteelLaw,
                      reference, strain_top, slope) -> tuple[Fraction, Fraction]:
    """Exact ``(N, M)`` for the plane of strain ``strain_top + slope · depth``."""
    e0, k, ref = _f(strain_top), _f(slope), _f(reference)
    N = S = Fraction(0)
    for top, bottom, width in layers:
        t, b, w = _f(top), _f(bottom), _f(width)
        if k == 0:
            n_l = _stress(concrete, e0) * (b - t)
            s_l = _stress(concrete, e0) * (b * b - t * t) / 2
        else:
            gb, gt = _G(concrete, e0 + k * b), _G(concrete, e0 + k * t)
            n_l = (gb - gt) / k
            s_l = ((_H(concrete, e0 + k * b) - _H(concrete, e0 + k * t)) - e0 * (gb - gt)) / k ** 2
        N += w * n_l
        S += w * s_l
    for depth, area in bars:
        d, a = _f(depth), _f(area)
        f = a * _steel(steel, e0 + k * d)
        N += f
        S += f * d
    return N, ref * N - S


def rc_ultimate_planes(height, deepest_bar, concrete: ConcreteLaw, steel: SteelLaw,
                       count: int = 8) -> list[tuple[Fraction, Fraction]]:
    """Planes of strain at the limits, as ``(strain_top, slope)``: the deepest bar at its
    largest tension with the top strain rising to the concrete's limit, then the top at the
    concrete's limit with the neutral axis going down to the bottom and beyond (the last
    plane is uniform shortening at the concrete's limit). Top compressed more; for the
    opposite sign, mirror the section. No code rule on the planes is applied."""
    h, dmax = _f(height), _f(deepest_bar)
    ecu, esu = _f(concrete.strain_ultimate), _f(steel.strain_ultimate)
    planes = []
    for i in range(count + 1):                 # steel at −εsu, top from −εsu to εcu
        top = -esu + (ecu + esu) * Fraction(i, count)
        planes.append((top, (-esu - top) / dmax))
    for i in range(1, count + 1):              # top at εcu, neutral axis from dmax·εcu/(εcu+εsu)
        x = dmax * ecu / (ecu + esu) + (2 * h) * Fraction(i, count)
        planes.append((ecu, -ecu / x))
    planes.append((ecu, Fraction(0)))
    return planes


def rc_interaction_certificate(layers: Sequence, bars: Sequence, concrete: ConcreteLaw,
                               steel: SteelLaw, reference, planes: Sequence) -> dict:
    """An ``rc-interaction`` certificate: each plane ``(strain_top, slope)`` with its exact
    ``N`` and ``M``."""
    points = []
    for e0, k in planes:
        N, M = rc_section_forces(layers, bars, concrete, steel, reference, e0, k)
        points.append({"strainTop": _rat(_f(e0)), "slope": _rat(_f(k)), "N": _rat(N),
                       "M": _rat(M)})
    return {"kind": "rc-interaction",
            "concrete": {"fc": _rat(_f(concrete.fc)), "strainPeak": _rat(_f(concrete.strain_peak)),
                         "strainUltimate": _rat(_f(concrete.strain_ultimate)),
                         "exponent": concrete.exponent},
            "steel": {"fy": _rat(_f(steel.fy)), "modulus": _rat(_f(steel.modulus)),
                      "strainUltimate": _rat(_f(steel.strain_ultimate))},
            "layers": [{"top": _rat(_f(t)), "bottom": _rat(_f(b)), "width": _rat(_f(w))}
                       for t, b, w in layers],
            "bars": [{"depth": _rat(_f(d)), "area": _rat(_f(a))} for d, a in bars],
            "reference": _rat(_f(reference)), "points": points}
