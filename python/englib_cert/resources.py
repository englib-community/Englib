"""Producers of the certificates of the resources field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction

from ._common import (  # noqa: F401
    _parameters,
    _rat,
    _solve_float,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "containment_certificate",
    "core_cooling_certificate",
    "k_eff_certificate",
    "k_eff_validation_certificate",
    "main_circuit_certificate",
    "nuclear_steel_certificate",
    "radioactive_decay_certificate",
    "steam_generator_certificate",
    "worker_dose_certificate",
]


def k_eff_certificate(loss, production, iterations: int = 300,
                      step=Fraction(1, 10**6), digits: int = 10**9) -> dict:
    """A ``k-eff-bounds`` certificate for ``F φ = k M φ`` with loss matrix ``M`` and
    production matrix ``F`` (fractions). The importance comes from a floating-point
    power iteration on the transposed problem; the bracket is then computed exactly
    from it and rounded outwards to ``step``."""
    n = len(loss)
    M = [[Fraction(x) for x in row] for row in loss]
    F = [[Fraction(x) for x in row] for row in production]
    Mt = [[M[i][j] for i in range(n)] for j in range(n)]
    w = [1.0] * n
    for _ in range(iterations):
        w = _solve_float(Mt, [sum(float(F[i][j]) * w[i] for i in range(n)) for j in range(n)])
        top = max(abs(x) for x in w)
        w = [x / top for x in w]
    v = [Fraction(round(x * digits), digits) for x in w]
    wm = [sum(v[i] * M[i][j] for i in range(n)) for j in range(n)]
    wf = [sum(v[i] * F[i][j] for i in range(n)) for j in range(n)]
    if min(wm) <= 0:
        raise ValueError("the weighted losses are not all positive: no bracket found")
    ratios = [f / m for f, m in zip(wf, wm)]
    mat = lambda A: [[_rat(x) for x in row] for row in A]
    return {"kind": "k-eff-bounds", "loss": mat(M), "production": mat(F),
            "importance": [_rat(x) for x in v],
            "lower": _rat(min(ratios) // step * step),
            "upper": _rat(-(-max(ratios) // step) * step)}


def k_eff_validation_certificate(code, benchmarks, application) -> dict:
    """A ``k-eff-validation`` certificate. ``code`` is ``(program, library)``;
    ``benchmarks`` are ``(measured, uncertainty, calculated, parameters)``;
    ``application`` is ``(code, parameters, calculated, uncertainty, margin)``;
    parameters are dictionaries. The checker refuses an application whose
    parameters are outside the benchmarks: nothing is checked here."""
    q = lambda x: _rat(Fraction(x))
    par = lambda d: [{"name": n, "value": q(v)} for n, v in d.items()]
    used, params, calc, unc, margin = application
    return {"kind": "k-eff-validation", "program": code[0], "library": code[1],
            "benchmarks": [{"measured": q(m), "uncertainty": q(u), "calculated": q(c),
                            "parameters": par(d)} for m, u, c, d in benchmarks],
            "application": {"program": used[0], "library": used[1], "parameters": par(params),
                            "calculated": q(calc), "uncertainty": q(unc), "margin": q(margin)}}


def core_cooling_certificate(cladding, oxidation, hydrogen, *, country: str, law: str) -> dict:
    """A ``core-cooling`` certificate: peak cladding temperature in °C, oxidation
    and hydrogen as fractions, against a regulation of a country (ISO 3166-1)."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "core-cooling", "country": country, "law": law, "cladding": q(cladding),
            "oxidation": q(oxidation), "hydrogen": q(hydrogen)}


def steam_generator_certificate(*, flow, conductance, hot, saturation, needed, tests,
                                conditions=None) -> dict:
    """A ``steam-generator`` certificate. ``tests`` is a list of dictionaries of
    parameters; each gives at least ``flow``, ``conductance``, ``hot`` and
    ``saturation``. The checker refuses a use outside the tests."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "steam-generator", "flow": q(flow), "conductance": q(conductance),
            "hot": q(hot), "saturation": q(saturation), "needed": q(needed),
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def containment_certificate(*, volume, air_pressure, air_temperature, steam_constant, steam,
                            temperature, design, tests, conditions=None) -> dict:
    """A ``containment`` certificate, in SI units. ``tests`` is a list of dictionaries
    of parameters; each gives at least ``volume`` and ``steam``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "containment", "volume": q(volume), "airPressure": q(air_pressure),
            "airTemperature": q(air_temperature), "steamConstant": q(steam_constant),
            "steam": q(steam), "temperature": q(temperature), "design": q(design),
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def nuclear_steel_certificate(elongation, impact, strength, *, country: str, law: str) -> dict:
    """A ``nuclear-steel`` certificate: elongation (fraction), impact energy (J) and
    tensile strength (MPa) against a rule of a country."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "nuclear-steel", "country": country, "law": law,
            "elongation": q(elongation), "impact": q(impact), "strength": q(strength)}


def main_circuit_certificate(*, country: str, law: str, design, allowed, reached2, reached3,
                             reached3_degraded, test, years, flaws) -> dict:
    """A ``main-circuit`` certificate. ``flaws`` maps ``tearing2``, ``tearing3``,
    ``unstable2``, ``unstable3`` and ``unstable4`` to load factors."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "main-circuit", "country": country, "law": law, "design": q(design),
            "allowed": q(allowed), "reached2": q(reached2), "reached3": q(reached3),
            "reached3Degraded": q(reached3_degraded), "test": q(test), "years": q(years),
            "flaws": {n: q(v) for n, v in flaws.items()}}


def radioactive_decay_certificate(substances, *, unit, time_unit, wait, limit) -> dict:
    """A ``radioactive-decay`` certificate. ``substances``: dicts with ``name``, ``amount`` (at
    the start, in ``unit``) and ``half_life`` (in ``time_unit``)."""
    return {"kind": "radioactive-decay", "unit": unit, "timeUnit": time_unit,
            "wait": _rat(Fraction(wait)), "limit": _rat(Fraction(limit)),
            "substances": [{"name": s["name"], "amount": _rat(Fraction(s["amount"])),
                            "halfLife": _rat(Fraction(s["half_life"]))} for s in substances]}


def worker_dose_certificate(whole_body, skin, extremities, lens, *, country: str, law: str,
                            reading: str, group: str = "adult", unborn=None) -> dict:
    """A ``worker-dose`` certificate: monthly doses in mSv, oldest first.
    ``skin`` is for the most exposed 1 cm². ``country`` is an ISO 3166-1 two-letter
    code and ``law`` a regulation of that country. ``reading`` says what
    "consecutive months" means (``"calendar-months"`` or ``"any-day"``); it has no
    default, because the law does not say. ``group`` is ``"adult"`` or ``"young"``."""
    cert = {"kind": "worker-dose", "country": country, "law": law, "reading": reading, "group": group}
    for name, doses in (("wholeBody", whole_body), ("skin", skin),
                        ("extremities", extremities), ("lens", lens)):
        cert[name] = [_rat(Fraction(x)) for x in doses]
    if unborn is not None:
        cert["unborn"] = _rat(Fraction(unborn))
    return cert
