"""Producers of the certificates of the mechanical field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


from fractions import Fraction
from typing import Sequence

from ._common import (  # noqa: F401
    Mat,
    _frac_matrix,
    _matmul,
    _positive_definite,
    _rat,
    ct_lyapunov_certificate,
    gauss_solve,
    inverse,
    ldl,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "_cross",
    "_round_up",
    "bearing_certificate",
    "bolts_certificate",
    "equilibrium_residuals",
    "first_order_matrix",
    "fit_certificate",
    "forced_response",
    "forced_vibration_certificate",
    "frequency_certificate",
    "joint_group_certificate",
    "spring_certificate",
    "static_equilibrium_certificate",
    "tools_certificate",
    "vessel_certificate",
    "vibration_decay_certificate",
]


def frequency_certificate(M: Sequence[Sequence[Fraction | int | str]],
                          K: Sequence[Sequence[Fraction | int | str]],
                          lam: Fraction | None = None, digits: int = 4,
                          trial_iterations: int = 0) -> dict:
    """A ``vibration-frequency`` certificate: every ``ω²`` of ``M ẍ + K x = 0``
    is at least ``λ``.

    By default ``λ`` is found by bisection: ``K − λ M`` is positive definite
    exactly when its ``LDLᵀ`` pivots are positive (Sylvester's law of
    inertia), so no eigenvalue solver is needed. The result is rounded down
    to ``digits`` significant digits. ``ε = 1/(2·trace M⁻¹)``. With
    ``trial_iterations > 0`` it adds a trial vector from inverse iteration, whose
    Rayleigh quotient bounds the smallest ``ω²`` from above (two-sided bound on
    the fundamental period)."""
    M, K = _frac_matrix(M), _frac_matrix(K)
    n = len(M)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    shifted = lambda l: [[K[i][j] - l * M[i][j] for j in range(n)] for i in range(n)]
    if lam is None:
        if not _positive_definite(M) or not _positive_definite(K):
            raise ValueError("M and K must be positive definite")
        lo, hi = Fraction(0), min(K[i][i] / M[i][i] for i in range(n))  # Rayleigh quotient of e_i
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if _positive_definite(shifted(mid)) else (lo, mid)
        scale = 10 ** (digits - 1 - len(str(int(lo))) + 1) if lo >= 1 else 10 ** digits
        lam = Fraction(int(lo * scale), scale)
    Minv = inverse(M)
    eps = 1 / (2 * sum(Minv[i][i] for i in range(n)))
    try:
        L0, D0 = ldl([[M[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)])
        L, D = ldl(shifted(Fraction(lam)))
    except ValueError as e:
        raise ValueError(f"no certificate for lambda = {lam}: {e}") from None
    m = lambda X: [[_rat(x) for x in row] for row in X]
    cert = {"kind": "vibration-frequency", "M": m(M), "K": m(K), "lambda": _rat(Fraction(lam)),
            "epsilon": _rat(eps), "L0": m(L0), "D0": [_rat(x) for x in D0],
            "L": m(L), "D": [_rat(x) for x in D]}
    if trial_iterations:
        # inverse iteration φ ← K⁻¹ M φ, rationalised: R(φ) bounds ω₁² from above
        Kinv = inverse(K)
        phi = [Fraction(1)] * n
        for _ in range(trial_iterations):
            phi = [sum(Kinv[i][k] * sum(M[k][j] * phi[j] for j in range(n)) for k in range(n))
                   for i in range(n)]
            top = max(abs(x) for x in phi)
            phi = [Fraction(x / top).limit_denominator(10**6) for x in phi]
        cert["trialVector"] = [_rat(x) for x in phi]
    return cert


def forced_response(M, C, K, F, omega) -> tuple[list[Fraction], list[Fraction]]:
    """Exact steady-state amplitudes ``a``, ``b`` of ``M ẍ + C ẋ + K x = F cos(Ω t)``,
    ``x(t) = a cos(Ω t) + b sin(Ω t)``: solves the ``2n × 2n`` real system
    ``[[K − Ω²M, ΩC], [−ΩC, K − Ω²M]] [a; b] = [F; 0]``."""
    M, C, K = _frac_matrix(M), _frac_matrix(C), _frac_matrix(K)
    F, w = [Fraction(f) for f in F], Fraction(omega)
    n = len(M)
    D = [[K[i][j] - w * w * M[i][j] for j in range(n)] for i in range(n)]
    big = [D[i] + [w * C[i][j] for j in range(n)] for i in range(n)] + \
          [[-w * C[i][j] for j in range(n)] + D[i] for i in range(n)]
    sol = gauss_solve(big, F + [Fraction(0)] * n)
    return sol[:n], sol[n:]


def forced_vibration_certificate(M, C, K, F, omega, limits) -> dict:
    """A ``forced-vibration`` certificate: exact steady-state amplitudes and the
    required bound ``limits[i]`` on every displacement amplitude. Raises
    ``ValueError`` if a limit is exceeded."""
    a, b = forced_response(M, C, K, F, omega)
    limits = [Fraction(x) for x in limits]
    for i, (ai, bi, li) in enumerate(zip(a, b, limits)):
        if ai * ai + bi * bi > li * li:
            raise ValueError(f"degree of freedom {i}: amplitude {float((ai*ai + bi*bi) ** 0.5):.3e} "
                             f"exceeds the limit {float(li):.3e}")
    m = lambda X: [[_rat(x) for x in row] for row in _frac_matrix(X)]
    v = lambda xs: [_rat(Fraction(x)) for x in xs]
    return {"kind": "forced-vibration", "M": m(M), "C": m(C), "K": m(K), "F": v(F),
            "omega": _rat(Fraction(omega)), "a": v(a), "b": v(b), "amplitudeLimits": v(limits)}


def first_order_matrix(M, C, K) -> tuple[Mat, Mat]:
    """``M⁻¹`` (exact) and ``A = [[0, I], [−M⁻¹K, −M⁻¹C]]`` for the state ``(x, ẋ)``."""
    M, C, K = _frac_matrix(M), _frac_matrix(C), _frac_matrix(K)
    n = len(M)
    Minv = inverse(M)
    MK, MC = _matmul(Minv, K), _matmul(Minv, C)
    A = [[Fraction(0)] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        A[i][n + i] = Fraction(1)
        for j in range(n):
            A[n + i][j] = -MK[i][j]
            A[n + i][n + j] = -MC[i][j]
    return Minv, A


def vibration_decay_certificate(M, C, K) -> dict:
    """A ``vibration-decay`` certificate: a continuous-time Lyapunov certificate
    (``ct_lyapunov_certificate``) for the first-order form of
    ``M ẍ + C ẋ + K x = 0``, with the energy weighting ``Q = blockdiag(K, M)`` and
    the largest certifiable ``α`` for that ``P``. Raises ``ValueError`` without
    damping (no decay)."""
    Minv, A = first_order_matrix(M, C, K)
    Kf, Mf = _frac_matrix(K), _frac_matrix(M)
    n = len(Mf)
    Q = [[(Kf[i][j] if i < n and j < n else Mf[i - n][j - n] if i >= n and j >= n else Fraction(0))
          for j in range(2 * n)] for i in range(2 * n)]          # energy weighting
    ct = ct_lyapunov_certificate(A, Q=Q, maximize_alpha=True)
    m = lambda X: [[_rat(x) for x in row] for row in _frac_matrix(X)]
    return {"kind": "vibration-decay", "M": m(M), "C": m(C), "K": m(K), "Minv": m(Minv),
            **{k: ct[k] for k in ("P", "epsilon", "alpha", "L1", "D1", "L2", "D2")}}


def _cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def equilibrium_residuals(wrenches) -> tuple[list[Fraction], list[Fraction]]:
    """Exact ``Σ F`` and ``Σ (p × F + M)`` about the origin of
    ``(point, force, moment)`` triples."""
    F = [Fraction(0)] * 3
    M = [Fraction(0)] * 3
    for p, f, m in wrenches:
        p, f, m = ([Fraction(x) for x in v] for v in (p, f, m))
        c = _cross(p, f)
        F = [F[k] + f[k] for k in range(3)]
        M = [M[k] + c[k] + m[k] for k in range(3)]
    return F, M


def _round_up(x: Fraction, step: Fraction) -> Fraction:
    return -((-x) // step) * step if x > 0 else Fraction(0)


def static_equilibrium_certificate(applied, reactions, force_tolerance=None,
                                   moment_tolerance=None, step=Fraction(1, 10**9)) -> dict:
    """A ``static-equilibrium`` certificate for applied wrenches and reactions,
    each ``(point, force, moment)`` with floats or fractions (floats are
    converted **exactly**). Tolerances default to the actual residuals rounded
    up to ``step``; given tolerances are checked here first."""
    ws = list(applied) + list(reactions)
    F, M = equilibrium_residuals(ws)
    rf, rm = max(abs(x) for x in F), max(abs(x) for x in M)
    tf = Fraction(force_tolerance) if force_tolerance is not None else _round_up(rf, step)
    tm = Fraction(moment_tolerance) if moment_tolerance is not None else _round_up(rm, step)
    if rf > tf or rm > tm:
        raise ValueError(f"not in equilibrium: |ΣF| = {float(rf):.3e} (tolerance {float(tf):.3e}), "
                         f"|ΣM| = {float(rm):.3e} (tolerance {float(tm):.3e})")
    w = lambda p, f, m: {"point": [_rat(Fraction(x)) for x in p], "force": [_rat(Fraction(x)) for x in f],
                         "moment": [_rat(Fraction(x)) for x in m]}
    return {"kind": "static-equilibrium", "applied": [w(*a) for a in applied],
            "reactions": [w(*r) for r in reactions],
            "forceTolerance": _rat(tf), "momentTolerance": _rat(tm)}


def spring_certificate(*, force, coil, wire, turns, modulus, correction, allowed, room) -> dict:
    """A ``spring`` certificate, in consistent units."""
    data = {"force": force, "coil": coil, "wire": wire, "turns": turns, "modulus": modulus,
            "correction": correction, "allowed": allowed, "room": room}
    return {"kind": "spring", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def joint_group_certificate(pieces, *, fx, fy, moment, allowed) -> dict:
    """A ``joint-group`` certificate. ``pieces`` is a list of ``(area, x, y)`` in any axes: positions
    are moved to the centre, where the load acts. No standard is checked."""
    p = [tuple(Fraction(v) for v in piece) for piece in pieces]
    total = sum(a for a, _, _ in p)
    cx, cy = sum(a * x for a, x, _ in p) / total, sum(a * y for a, _, y in p) / total
    q = lambda x: _rat(Fraction(x))
    return {"kind": "joint-group", "pieces": [{"area": q(a), "x": q(x - cx), "y": q(y - cy)}
                                              for a, x, y in p],
            "fx": q(fx), "fy": q(fy), "moment": q(moment), "allowed": q(allowed)}


def vessel_certificate(*, pressure, radius, thickness, ratio, allowable) -> dict:
    """A ``vessel`` certificate (consistent units, e.g. MPa, mm, mm, ratio, MPa)."""
    return {"kind": "vessel", "pressure": _rat(Fraction(pressure)), "radius": _rat(Fraction(radius)), "thickness": _rat(Fraction(thickness)), "ratio": _rat(Fraction(ratio)), "allowable": _rat(Fraction(allowable))}


def bearing_certificate(*, rating, exponent, turns, load, max_damage) -> dict:
    """A ``bearing`` certificate (kN, whole exponent, millions of turns, kN, share)."""
    return {"kind": "bearing", "rating": _rat(Fraction(rating)), "exponent": int(exponent), "turns": [_rat(Fraction(x)) for x in turns], "load": [_rat(Fraction(x)) for x in load], "maxDamage": _rat(Fraction(max_damage))}


def bolts_certificate(*, thread, cls, count, load, safety_factor, rule=None) -> dict:
    """A ``bolts`` certificate: ``thread`` as sold (``"M12"``), property class ``cls``
    (``"8.8"``), ``count`` bolts, ``load`` (N) and ``safety_factor``."""
    c = {"kind": "bolts", "thread": thread, "class": cls, "count": count,
         "load": _rat(Fraction(load)), "safetyFactor": _rat(Fraction(safety_factor))}
    if rule is not None:
        c["rule"] = rule
    return c


def fit_certificate(diameter, fit, *, min_clearance=None, max_clearance=None) -> dict:
    """A ``fit`` certificate: ``diameter`` in mm, ``fit`` like ``"H7/g6"``, clearances in µm
    (negative: overlap)."""
    out = {"kind": "fit", "diameter": _rat(Fraction(diameter)), "fit": fit}
    if min_clearance is not None:
        out["minClearance"] = _rat(Fraction(min_clearance))
    if max_clearance is not None:
        out["maxClearance"] = _rat(Fraction(max_clearance))
    return out


def tools_certificate(fasteners, *, kit=None, max_tools=None) -> dict:
    """A ``tools`` certificate. ``fasteners``: dicts with ``name``, ``thread`` (such as
    ``"M10"``) and ``head`` (``hex``, ``hex-din``, ``socket``, ``button``, ``grub``)."""
    out = {"kind": "tools", "fasteners": [{"name": f["name"], "thread": f["thread"],
                                            "head": f["head"]} for f in fasteners]}
    if kit is not None:
        out["kit"] = list(kit)
    if max_tools is not None:
        out["maxTools"] = int(max_tools)
    return out
