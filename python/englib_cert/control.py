"""Producers of the certificates of the control field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


import math
from fractions import Fraction

from ._common import (  # noqa: F401
    BR_GAMMA_MARGIN,
    COMMON_BOX,
    COMMON_ENOUGH,
    COMMON_RHO_STEPS,
    COMMON_ROUND_DENOMINATORS,
    CT_DELTAS,
    CT_SECTOR_ALPHA_DOUBLINGS,
    DWELL_MAX,
    SWITCHED_BISECTION_STEPS,
    _br_riccati,
    _cayley,
    _ceil_sig,
    _dwell_design,
    _dwell_eps,
    _dwell_shapes,
    _dwell_switches,
    _ellipsoid_core,
    _ellipsoid_lmi,
    _frac_matrix,
    _inside,
    _ldl_psd,
    _lmi_margin,
    _matmul,
    _positive_definite,
    _psd_ok,
    _psd_ok_semi,
    _rat,
    _rounded_symmetric,
    _sym_basis,
    _sym_of,
    _then_search,
    _transpose,
    dlyap_exact,
    dlyap_switched_exact,
    hinf_norm_estimate,
    inverse,
    ldl,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "BR_ROUND_DENOMINATOR",
    "CT_ROUND_DENOMINATOR",
    "CT_SECTOR_ALPHA_START",
    "DWELL_RATE_FRACTIONS",
    "SECTOR_TAU_BOX",
    "_ct_br_matrix",
    "_popov_matrix",
    "_popov_search",
    "_sector_matrix",
    "_sector_search",
    "bounded_real_certificate",
    "ct_bounded_real_certificate",
    "disturbed_dwell_certificate",
    "drift_certificate",
    "motion_profile_certificate",
    "pid_certificate",
    "popov_certificate",
    "sector_certificate",
    "switched_invariant_ellipsoid_certificate",
]


#: upper bound on each multiplier ``τᵢ`` in the float search of ``sector_certificate``, as a
#: multiple of ``COMMON_BOX`` (``P`` is searched in ``I ≼ P ≼ COMMON_BOX · I``)
SECTOR_TAU_BOX = 10.0


#: the first trial rate ``α`` of the continuous-time search (``V̇ ≤ −2αV``)
CT_SECTOR_ALPHA_START = 1 / 64


def _sector_matrix(A, B, C, a, b, P, rho, tau, continuous=False):
    """``[[ρP − AᵀPA + Cᵀ T_ab C, −AᵀPB − Cᵀ T_s / 2], [·, T − BᵀPB]]`` (exact or float)
    with ``T = diag(τ)``, ``T_ab = diag(τᵢaᵢbᵢ)``, ``T_s = diag(τᵢ(aᵢ + bᵢ))``; states
    first, as ``Lure.sectorMatrix`` in Lean. With ``continuous``, ``rho`` is the rate ``α``
    and the matrix is ``[[−(AᵀP + PA) − 2αP + Cᵀ T_ab C, −PB − Cᵀ T_s / 2], [·, T]]``
    (``Lure.ctSectorMatrix``)."""
    n, m = len(A), len(a)
    if continuous:
        PA = [[sum(P[i][k] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        PB = [[sum(P[i][k] * B[k][j] for k in range(n)) for j in range(m)] for i in range(n)]
        tl = [[-(PA[j][i] + PA[i][j]) - 2 * rho * P[i][j] +
               sum(C[k][i] * tau[k] * a[k] * b[k] * C[k][j] for k in range(m))
               for j in range(n)] for i in range(n)]
        tr = [[-PB[i][j] - C[j][i] * tau[j] * (a[j] + b[j]) / 2 for j in range(m)]
              for i in range(n)]
        br = [[(tau[i] if i == j else 0 * tau[i]) for j in range(m)] for i in range(m)]
        return ([tl[i] + tr[i] for i in range(n)] +
                [[tr[j][i] for j in range(n)] + br[i] for i in range(m)])
    At = [list(r) for r in zip(*A)]
    PA = [[sum(P[i][k] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    PB = [[sum(P[i][k] * B[k][j] for k in range(n)) for j in range(m)] for i in range(n)]
    AtPA = [[sum(At[i][k] * PA[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    AtPB = [[sum(At[i][k] * PB[k][j] for k in range(n)) for j in range(m)] for i in range(n)]
    BtPB = [[sum(B[k][i] * PB[k][j] for k in range(n)) for j in range(m)] for i in range(m)]
    tl = [[rho * P[i][j] - AtPA[i][j] + sum(C[k][i] * tau[k] * a[k] * b[k] * C[k][j]
                                            for k in range(m)) for j in range(n)]
          for i in range(n)]
    tr = [[-AtPB[i][j] - C[j][i] * tau[j] * (a[j] + b[j]) / 2 for j in range(m)]
          for i in range(n)]
    br = [[(tau[i] if i == j else 0 * tau[i]) - BtPB[i][j] for j in range(m)] for i in range(m)]
    return ([tl[i] + tr[i] for i in range(n)] +
            [[tr[j][i] for j in range(n)] + br[i] for i in range(m)])


def _sector_search(A, B, C, a, b, continuous=False):
    """Float proposal ``(P, τ)`` for ``sector_certificate``: the smallest ``ρ`` (bisection,
    ``COMMON_RHO_STEPS``) for which the ellipsoid method finds ``I ≼ P ≼ COMMON_BOX · I``,
    ``0 ≤ τᵢ ≤ SECTOR_TAU_BOX · COMMON_BOX`` and a positive margin of the sector matrix.
    Returns ``None`` when none is found with ``ρ < 1``. With ``continuous``, the largest
    rate ``α`` instead (doubling from ``CT_SECTOR_ALPHA_START``, then bisection), and
    ``None`` when not even ``α = 0`` works. Untrusted."""
    n, m = len(A), len(a)
    f = lambda X: [[float(x) for x in row] for row in X]
    Af, Bf, Cf = f(A), f(B), f(C)
    af, bf = [float(x) for x in a], [float(x) for x in b]
    basis = _sym_basis(n)
    d = len(basis) + m
    R, T = COMMON_BOX, SECTOR_TAU_BOX * COMMON_BOX
    Id = [[float(i == j) for j in range(n)] for i in range(n)]
    zn = [[0.0] * n for _ in range(n)]
    zm = [[0.0]]
    lmis = [([[-x for x in row] for row in Id], basis + [zn] * m, False),
            ([[R * x for x in row] for row in Id],
             [[[-x for x in row] for row in E] for E in basis] + [zn] * m, False)]
    for i in range(m):
        unit = [[[float(t == i)]] for t in range(m)]
        lmis.append((zm, [zm] * len(basis) + unit, False))
        lmis.append(([[T]], [zm] * len(basis) + [[[-u[0][0]]] for u in unit], False))
    zero_tau, zero_P = [0.0] * m, [[0.0] * n for _ in range(n)]

    def margin(rho):
        Fs = [_sector_matrix(Af, Bf, Cf, af, bf, E, rho, zero_tau, continuous) for E in basis]
        Fs += [_sector_matrix(Af, Bf, Cf, af, bf, zero_P, rho,
                              [float(t == i) for t in range(m)], continuous)
               for i in range(m)]
        F0 = [[0.0] * (n + m) for _ in range(n + m)]
        center = [((R + 1) / 2 if i == j else 0.0) for i in range(n) for j in range(i, n)]
        r = _lmi_margin(d, lmis + [(F0, Fs, True)], center + [T / 2] * m,
                        2 * max(R, T) * math.sqrt(d + 1), COMMON_ENOUGH)
        if r is None or r[0] <= 0:
            return None
        z = r[1]
        return _sym_of(z[:len(basis)], n), [max(0.0, t) for t in z[len(basis):]]

    if continuous:
        best = margin(0.0)
        if best is None:
            return None
        lo, hi = 0.0, None
        alpha = CT_SECTOR_ALPHA_START
        for _ in range(CT_SECTOR_ALPHA_DOUBLINGS):
            r = margin(alpha)
            if r is None:
                hi = alpha
                break
            best, lo, alpha = r, alpha, 2 * alpha
        if hi is not None:
            for _ in range(COMMON_RHO_STEPS):
                mid = (lo + hi) / 2
                r = margin(mid)
                if r is not None:
                    best, lo = r, mid
                else:
                    hi = mid
        return best

    lo, hi, best = 0.0, 1.0, None
    for _ in range(COMMON_RHO_STEPS):
        mid = (lo + hi) / 2 if best is not None else 1.0
        r = margin(mid)
        if r is not None:
            best, hi = r, mid
        elif best is None:
            return None
        else:
            lo = mid
    return best


def sector_certificate(A, B, C, sectors, P=None, tau=None, continuous=False) -> dict:
    """Build a ``dlti-sector`` certificate: ``x[k+1] = A x + B φ`` with ``y = C x`` is
    exponentially stable **for every nonlinearity** whose channels stay in their sectors,
    ``(φᵢ − aᵢyᵢ)(φᵢ − bᵢyᵢ) ≤ 0`` (discrete-time circle criterion, ``Englib.Control.Sector``).
    With ``continuous``, a ``ctlti-sector`` certificate for ``ẋ = A x + B φ(t)`` instead
    (``Englib.Control.Sector.Continuous``), with the largest rate ``α`` (``V̇ ≤ −2αV``) that
    works for the rounded ``P`` and ``tau``.

    ``sectors`` lists ``(aᵢ, bᵢ)`` per channel; a saturation or a dead zone is ``(0, 1)``.
    For a loop ``u = −sat(K x)`` on ``x[k+1] = A x + B_u u``, take ``B = −B_u`` and ``C = K``.
    ``P`` and ``tau`` are found by an LMI search in pure Python (``_sector_search``) unless
    given; they are rounded to fractions, and the smallest ``ρ`` that works for them is
    chosen exactly. Raises ``ValueError`` when no certificate is found: this does not prove
    instability (the criterion is only sufficient)."""
    A, B, C = _frac_matrix(A), _frac_matrix(B), _frac_matrix(C)
    a = [Fraction(lo) for lo, _ in sectors]
    b = [Fraction(hi) for _, hi in sectors]
    n, m = len(A), len(a)
    if len(B) != n or any(len(r) != m for r in B) or len(C) != m:
        raise ValueError(f"B must be {n} × {m} and C {m} × {n} for {m} sectors")
    if P is not None and tau is not None:
        proposals = [(_frac_matrix(P), [Fraction(t) for t in tau])]
    else:
        found = _sector_search(A, B, C, a, b, continuous)
        if found is None:
            raise ValueError("no sector certificate found: the circle criterion may fail for "
                             "these sectors (narrow a sector, or soften the gain)")
        Pf, tf = found
        proposals = [(Pq, [max(Fraction(0), Fraction(t).limit_denominator(den)) for t in tf])
                     for Pq, den in zip(_rounded_symmetric(Pf), COMMON_ROUND_DENOMINATORS)]
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    top = Fraction(1) - Fraction(1, 2 ** SWITCHED_BISECTION_STEPS)
    for Pq, tq in proposals:
        ok = lambda r: _psd_ok_semi(_sector_matrix(A, B, C, a, b, Pq, r, tq, continuous))
        if continuous:
            if not _psd_ok(Pq) or not ok(Fraction(0)):
                continue
            lo, hi = Fraction(0), Fraction(1)
            for _ in range(CT_SECTOR_ALPHA_DOUBLINGS):  # a rate that fails
                if not ok(hi):
                    break
                lo, hi = hi, 2 * hi
            for _ in range(SWITCHED_BISECTION_STEPS):  # largest alpha that works
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if ok(mid) else (lo, mid)
            rho = lo
            if rho <= 0:
                continue
        else:
            if not _psd_ok(Pq) or not ok(top):
                continue
            lo, hi = Fraction(0), top
            for _ in range(SWITCHED_BISECTION_STEPS):  # smallest rho that works
                mid = (lo + hi) / 2
                lo, hi = (lo, mid) if ok(mid) else (mid, hi)
            rho = hi
        lo, hi = Fraction(0), min(Pq[i][i] for i in range(n))
        for _ in range(SWITCHED_BISECTION_STEPS):  # largest eps that works
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if _psd_ok([[Pq[i][j] - mid * I[i][j] for j in range(n)]
                                           for i in range(n)]) else (lo, mid)
        eps = lo
        if eps <= 0:
            continue
        L1, D1 = ldl([[Pq[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)])
        L2, D2 = _ldl_psd(_sector_matrix(A, B, C, a, b, Pq, rho, tq, continuous))
        mj = lambda X: [[_rat(x) for x in row] for row in X]
        vj = lambda v: [_rat(x) for x in v]
        if continuous:
            return {"kind": "ctlti-sector", "A": mj(A), "B": mj(B), "C": mj(C), "a": vj(a),
                    "b": vj(b), "P": mj(Pq), "epsilon": _rat(eps), "alpha": _rat(rho),
                    "tau": vj(tq), "L1": mj(L1), "D1": vj(D1), "L2": mj(L2), "D2": vj(D2)}
        return {"kind": "dlti-sector", "A": mj(A), "B": mj(B), "C": mj(C), "a": vj(a),
                "b": vj(b), "P": mj(Pq), "epsilon": _rat(eps), "rho": _rat(rho),
                "tau": vj(tq), "L1": mj(L1), "D1": vj(D1), "L2": mj(L2), "D2": vj(D2)}
    raise ValueError("no exact sector certificate from the rounded proposals (supply P and "
                     "tau, for instance from an LMI solver)")


def _popov_matrix(A, B, C, k, P, alpha, eta, tau):
    """The Popov matrix ``[[−(AᵀP + PA) − 2αQ, −PB − AᵀCᵀN − Cᵀ T_k / 2],
    [·, T − NCB − BᵀCᵀN]]`` (exact or float), ``N = diag(η)``, ``T = diag(τ)``,
    ``T_k = diag(τᵢkᵢ)``, ``Q = P + Cᵀ diag(ηᵢkᵢ) C``; states first, as
    ``Lure.popovMatrix`` in Lean."""
    n, m = len(A), len(k)
    PA = [[sum(P[i][r] * A[r][j] for r in range(n)) for j in range(n)] for i in range(n)]
    PB = [[sum(P[i][r] * B[r][j] for r in range(n)) for j in range(m)] for i in range(n)]
    CA = [[sum(C[i][r] * A[r][j] for r in range(n)) for j in range(n)] for i in range(m)]
    CB = [[sum(C[i][r] * B[r][j] for r in range(n)) for j in range(m)] for i in range(m)]
    Q = [[P[i][j] + sum(C[r][i] * eta[r] * k[r] * C[r][j] for r in range(m))
          for j in range(n)] for i in range(n)]
    tl = [[-(PA[j][i] + PA[i][j]) - 2 * alpha * Q[i][j] for j in range(n)] for i in range(n)]
    tr = [[-PB[i][j] - CA[j][i] * eta[j] - C[j][i] * tau[j] * k[j] / 2 for j in range(m)]
          for i in range(n)]
    br = [[(tau[i] if i == j else 0 * tau[i]) - eta[i] * CB[i][j] - CB[j][i] * eta[j]
           for j in range(m)] for i in range(m)]
    return ([tl[i] + tr[i] for i in range(n)] +
            [[tr[j][i] for j in range(n)] + br[i] for i in range(m)])


def _popov_search(A, B, C, k):
    """Float proposal ``(P, η, τ)`` for ``popov_certificate``: the largest rate ``α``
    (doubling from ``CT_SECTOR_ALPHA_START``, then bisection) for which the ellipsoid method
    finds ``I ≼ P ≼ COMMON_BOX · I``, ``0 ≤ ηᵢ, τᵢ ≤ SECTOR_TAU_BOX · COMMON_BOX`` and a
    positive margin of the Popov matrix. ``None`` when not even ``α = 0`` works. Untrusted."""
    n, m = len(A), len(k)
    f = lambda X: [[float(x) for x in row] for row in X]
    Af, Bf, Cf, kf = f(A), f(B), f(C), [float(x) for x in k]
    basis = _sym_basis(n)
    nb = len(basis)
    d = nb + 2 * m
    R, T = COMMON_BOX, SECTOR_TAU_BOX * COMMON_BOX
    Id = [[float(i == j) for j in range(n)] for i in range(n)]
    zn, zm = [[0.0] * n for _ in range(n)], [[0.0]]
    lmis = [([[-x for x in row] for row in Id], basis + [zn] * (2 * m), False),
            ([[R * x for x in row] for row in Id],
             [[[-x for x in row] for row in E] for E in basis] + [zn] * (2 * m), False)]
    for v in range(2 * m):
        unit = [[[float(t == v)]] for t in range(2 * m)]
        lmis.append((zm, [zm] * nb + unit, False))
        lmis.append(([[T]], [zm] * nb + [[[-u[0][0]]] for u in unit], False))
    zero_m, zero_P = [0.0] * m, [[0.0] * n for _ in range(n)]
    e = lambda i: [float(t == i) for t in range(m)]

    def margin(alpha):
        Fs = [_popov_matrix(Af, Bf, Cf, kf, E, alpha, zero_m, zero_m) for E in basis]
        Fs += [_popov_matrix(Af, Bf, Cf, kf, zero_P, alpha, e(i), zero_m) for i in range(m)]
        Fs += [_popov_matrix(Af, Bf, Cf, kf, zero_P, alpha, zero_m, e(i)) for i in range(m)]
        F0 = [[0.0] * (n + m) for _ in range(n + m)]
        center = [((R + 1) / 2 if i == j else 0.0) for i in range(n) for j in range(i, n)]
        r = _lmi_margin(d, lmis + [(F0, Fs, True)], center + [T / 2] * (2 * m),
                        2 * max(R, T) * math.sqrt(d + 1), COMMON_ENOUGH)
        if r is None or r[0] <= 0:
            return None
        z = r[1]
        return (_sym_of(z[:nb], n), [max(0.0, t) for t in z[nb:nb + m]],
                [max(0.0, t) for t in z[nb + m:]])

    best = margin(0.0)
    if best is None:
        return None
    lo, hi, alpha = 0.0, None, CT_SECTOR_ALPHA_START
    for _ in range(CT_SECTOR_ALPHA_DOUBLINGS):
        r = margin(alpha)
        if r is None:
            hi = alpha
            break
        best, lo, alpha = r, alpha, 2 * alpha
    if hi is not None:
        for _ in range(COMMON_RHO_STEPS):
            mid = (lo + hi) / 2
            r = margin(mid)
            if r is not None:
                best, lo = r, mid
            else:
                hi = mid
    return best


def popov_certificate(A, B, C, slopes, P=None, eta=None, tau=None) -> dict:
    """Build a ``ctlti-popov`` certificate: ``ẋ = A x + B f(C x)`` is exponentially stable
    for **every continuous, memoryless, time-invariant** nonlinearity with each ``fᵢ`` in the
    sector ``[0, kᵢ]`` (Popov criterion with the Lur'e–Postnikov function
    ``V = xᵀPx + 2 Σᵢ ηᵢ ∫₀^{yᵢ} fᵢ``, ``Englib.Control.Sector.Popov``). Less conservative than
    the circle criterion (``sector_certificate(..., continuous=True)``), which also covers
    nonlinearities that change with time.

    ``slopes`` lists ``kᵢ ≥ 0``. For a feedback ``u = −f(K x)`` on ``ẋ = A x + B_u u``, take
    ``B = −B_u`` and ``C = K``. ``P``, ``eta`` and ``tau`` are searched by an LMI in pure Python
    unless given; they are rounded to fractions, and the largest exact rate ``α``
    (``V̇ ≤ −2α V``) that works for them is chosen. Raises ``ValueError`` when none is found:
    this does not prove instability (the criterion is only sufficient)."""
    A, B, C = _frac_matrix(A), _frac_matrix(B), _frac_matrix(C)
    k = [Fraction(x) for x in slopes]
    n, m = len(A), len(k)
    if len(B) != n or any(len(r) != m for r in B) or len(C) != m:
        raise ValueError(f"B must be {n} × {m} and C {m} × {n} for {m} slopes")
    if any(x < 0 for x in k):
        raise ValueError("every slope k_i must be ≥ 0 (the sector is [0, k_i])")
    if P is not None and eta is not None and tau is not None:
        proposals = [(_frac_matrix(P), [Fraction(t) for t in eta], [Fraction(t) for t in tau])]
    else:
        found = _popov_search(A, B, C, k)
        if found is None:
            raise ValueError("no Popov certificate found: the Popov criterion may fail for "
                             "these sectors (narrow a sector, or soften the gain)")
        Pf, ef, tf = found
        rd = lambda v, den: [max(Fraction(0), Fraction(t).limit_denominator(den)) for t in v]
        proposals = [(Pq, rd(ef, den), rd(tf, den))
                     for Pq, den in zip(_rounded_symmetric(Pf), COMMON_ROUND_DENOMINATORS)]
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for Pq, eq, tq in proposals:
        ok = lambda a: _psd_ok_semi(_popov_matrix(A, B, C, k, Pq, a, eq, tq))
        if not _psd_ok(Pq) or not ok(Fraction(0)):
            continue
        lo, hi = Fraction(0), Fraction(1)
        for _ in range(CT_SECTOR_ALPHA_DOUBLINGS):  # a rate that fails
            if not ok(hi):
                break
            lo, hi = hi, 2 * hi
        for _ in range(SWITCHED_BISECTION_STEPS):  # largest alpha that works
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if ok(mid) else (lo, mid)
        alpha = lo
        if alpha <= 0:
            continue
        lo, hi = Fraction(0), min(Pq[i][i] for i in range(n))
        for _ in range(SWITCHED_BISECTION_STEPS):  # largest eps that works
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if _psd_ok([[Pq[i][j] - mid * I[i][j] for j in range(n)]
                                           for i in range(n)]) else (lo, mid)
        eps = lo
        if eps <= 0:
            continue
        L1, D1 = ldl([[Pq[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)])
        L2, D2 = _ldl_psd(_popov_matrix(A, B, C, k, Pq, alpha, eq, tq))
        mj = lambda X: [[_rat(x) for x in row] for row in X]
        vj = lambda v: [_rat(x) for x in v]
        return {"kind": "ctlti-popov", "A": mj(A), "B": mj(B), "C": mj(C), "k": vj(k),
                "P": mj(Pq), "epsilon": _rat(eps), "alpha": _rat(alpha), "eta": vj(eq),
                "tau": vj(tq), "L1": mj(L1), "D1": vj(D1), "L2": mj(L2), "D2": vj(D2)}
    raise ValueError("no exact Popov certificate from the rounded proposals (supply P, eta "
                     "and tau, for instance from an LMI solver)")


#: fractions ``t`` of the room between the fastest common decay ``λ₀`` and 1 tried for
#: ``λ = λ₀ + t (1 − λ₀)``: near ``λ₀`` the disturbance weight ``κ`` grows without bound,
#: near 1 a switch is won back slowly; the ``t`` with the smallest bound on the states wins
DWELL_RATE_FRACTIONS = (Fraction(1, 16), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2),
                        Fraction(3, 4))


def disturbed_dwell_certificate(modes, mu, dwell: int, Ps=None) -> dict:
    """Build a ``dlti-dwell-time-disturbance`` certificate: ``x[k+1] = A_{s(k)} x[k] +
    B_{s(k)} w[k]`` stays bounded, ``V(x[k]) ≤ jump · level``, for every switching sequence
    whose switches are at least ``dwell`` steps apart and every disturbance with
    ``|w[k]|² ≤ mu``, from any start with ``V(x[0]) ≤ level``.

    ``modes`` is a list of ``(A_m, B_m)`` (closed loops, the same number of disturbance
    inputs in each); ``dwell`` is the shortest time the machine keeps a mode, in steps (a
    specification, not a design choice). The shapes ``P_m`` are those of
    ``dwell_time_certificate`` (or ``Ps``); for each, ``λ`` is tried at
    ``DWELL_RATE_FRACTIONS`` of the room above the fastest decay, ``κ`` is the trace of the
    Schur complement rounded up, and ``level`` the smallest that the rule
    ``κ μ ≤ (1 − λ)(1 − jump λ^dwell) level`` allows, rounded up (``1`` when ``mu = 0``). The
    choice with the smallest bound on a state wins. Raises ``ValueError`` when ``dwell`` is
    too short for every shape (with the shortest found) or a mode is unstable.
    """
    modes = [(_frac_matrix(A), _frac_matrix(B)) for A, B in modes]
    if len(modes) < 2:
        raise ValueError("a dwell time needs at least two modes")
    if len({len(B[0]) for _, B in modes}) != 1:
        raise ValueError("every mode needs the same number of disturbance inputs")
    if dwell < 1:
        raise ValueError("dwell must be at least 1 step")
    mu = Fraction(mu)
    As = [A for A, _ in modes]
    n, m = len(As[0]), len(modes[0][1][0])
    T = _transpose
    given = Ps is not None
    shapes = [[_frac_matrix(P) for P in Ps]] if given else _dwell_shapes(As)
    best, shortest = None, None
    for Ps_r in shapes:
        d = _dwell_design(As, Ps_r)
        if d is None:
            continue
        lam0, jump = d
        Pinv = [inverse(P) for P in Ps_r]
        worst = max(Q[i][i] for Q in Pinv for i in range(n))
        for t in DWELL_RATE_FRACTIONS:
            lam = _ceil_sig(lam0 + t * (1 - lam0))
            if lam >= 1:
                continue
            tau = 1
            while jump * lam ** tau >= 1 and tau <= DWELL_MAX:
                tau += 1
            shortest = tau if shortest is None else min(shortest, tau)
            theta = jump * lam ** dwell
            if theta >= 1:
                continue
            kappa, blocks = Fraction(0), []
            for (A, B), P in zip(modes, Ps_r):
                AtPA = _matmul(_matmul(T(A), P), A)
                TL = [[lam * P[i][j] - AtPA[i][j] for j in range(n)] for i in range(n)]
                if not _positive_definite(TL):
                    break
                X = _matmul(_matmul(T(A), P), B)
                Y = _matmul(_matmul(T(B), P), B)
                S = _matmul(_matmul(T(X), inverse(TL)), X)
                tr = sum((S[i][i] + Y[i][i] for i in range(m)), Fraction(0))
                if tr > 0:
                    kappa = max(kappa, _ceil_sig(tr))
                blocks.append((TL, X, Y))
            else:
                need = kappa * mu / ((1 - lam) * (1 - theta))
                level = _ceil_sig(need) if need > 0 else Fraction(1)
                score = worst * jump * level
                if best is None or score < best[0]:
                    best = (score, Ps_r, lam, jump, kappa, level, blocks)
    if best is None:
        if shortest is not None:
            raise ValueError(f"dwell time {dwell} is too short: the shortest certified is "
                             f"{shortest} steps")
        raise ValueError("no dwell-time certificate found (is a mode unstable?)")
    _, Ps, lam, jump, kappa, level, blocks = best
    eps = _dwell_eps(Ps, given)
    q = lambda X: [[_rat(x) for x in row] for row in X]
    out = []
    for (A, B), P, (TL, X, Y) in zip(modes, Ps, blocks):
        L1, D1 = _ldl_psd([[P[i][j] - eps * (i == j) for j in range(n)] for i in range(n)])
        BR = [[kappa * (i == j) - Y[i][j] for j in range(m)] for i in range(m)]
        M = [TL[i] + [-x for x in X[i]] for i in range(n)] + \
            [[-X[j][i] for j in range(n)] + BR[i] for i in range(m)]
        LM, DM = _ldl_psd(M)
        out.append({"A": q(A), "B": q(B), "P": q(P), "L1": q(L1),
                    "D1": [_rat(x) for x in D1], "LM": q(LM), "DM": [_rat(x) for x in DM]})
    return {"kind": "dlti-dwell-time-disturbance", "epsilon": _rat(eps), "lambda": _rat(lam),
            "kappa": _rat(kappa), "mu": _rat(mu), "jump": _rat(jump), "level": _rat(level),
            "dwell": dwell, "modes": out, "switches": _dwell_switches(Ps, jump)}


#: denominators used to round the floating-point P and γ² to fractions
BR_ROUND_DENOMINATOR = 10**6


def bounded_real_certificate(A, B, C, D, gamma: float | Fraction | None = None) -> dict:
    """Build a ``dlti-bounded-real`` certificate: the energy gain from ``w`` to ``z`` of
    ``x[k+1] = A x[k] + B w[k]``, ``z[k] = C x[k] + D w[k]`` is at most ``γ``.

    Without ``gamma``, ``γ`` is the floating-point estimate ``hinf_norm_estimate`` plus a
    relative margin ``BR_GAMMA_MARGIN``. ``P`` comes from a floating-point Riccati iteration
    with a strict margin ``BR_DELTA``; ``P`` and ``γ²`` are rounded to fractions and the two
    ``LDLᵀ`` factorisations are computed exactly, so the checker never trusts the floats.
    Raises ``ValueError`` when no certificate is found for that ``γ``."""
    A, B, C, D = (_frac_matrix(X) for X in (A, B, C, D))
    n, m = len(A), len(B[0])
    if gamma is None:
        gamma = hinf_norm_estimate(A, B, C, D) * (1 + BR_GAMMA_MARGIN)
    g2 = Fraction(float(gamma) ** 2).limit_denominator(BR_ROUND_DENOMINATOR)
    Pf = _br_riccati(A, B, C, D, float(g2))
    if Pf is None:
        raise ValueError(f"no bounded-real certificate for gamma = {float(gamma):.6g}")
    P = [[Fraction(Pf[i][j]).limit_denominator(BR_ROUND_DENOMINATOR) for j in range(n)]
         for i in range(n)]
    P = [[(P[i][j] + P[j][i]) / 2 for j in range(n)] for i in range(n)]
    At, Bt, Ct, Dt = _transpose(A), _transpose(B), _transpose(C), _transpose(D)
    TL = [[P[i][j] - a - c for j, (a, c) in enumerate(zip(ra, rc))]
          for i, (ra, rc) in enumerate(zip(_matmul(_matmul(At, P), A), _matmul(Ct, C)))]
    TR = [[-(a + c) for a, c in zip(ra, rc)]
          for ra, rc in zip(_matmul(_matmul(At, P), B), _matmul(Ct, D))]
    BR = [[g2 * (i == j) - a - c for j, (a, c) in enumerate(zip(ra, rc))]
          for i, (ra, rc) in enumerate(zip(_matmul(_matmul(Bt, P), B), _matmul(Dt, D)))]
    M = [TL[i] + TR[i] for i in range(n)] + [_transpose(TR)[i] + BR[i] for i in range(m)]
    try:
        L0, D0 = ldl(P)
        LM, DM = ldl(M)
    except ValueError as e:
        raise ValueError(f"rounding broke the certificate ({e}); try a larger gamma") from None
    q = lambda X: [[_rat(x) for x in row] for row in X]
    return {"kind": "dlti-bounded-real", "A": q(A), "B": q(B), "C": q(C), "D": q(D),
            "P": q(P), "gamma2": _rat(g2), "L0": q(L0), "D0": [_rat(x) for x in D0],
            "LM": q(LM), "DM": [_rat(x) for x in DM]}


#: denominators used to round the continuous-time ``P`` (finer: its margins are thinner)
CT_ROUND_DENOMINATOR = 10**9


def _ct_br_matrix(A, B, C, D, P, g2):
    """Exact continuous bounded-real matrix
    ``[[−(AᵀP + PA) − CᵀC, −(PB + CᵀD)], [−(BᵀP + DᵀC), γ² I − DᵀD]]``."""
    n, m = len(A), len(B[0])
    At, Ct, Dt = _transpose(A), _transpose(C), _transpose(D)
    AtP, PA, CtC = _matmul(At, P), _matmul(P, A), _matmul(Ct, C)
    TL = [[-(AtP[i][j] + PA[i][j]) - CtC[i][j] for j in range(n)] for i in range(n)]
    PB, CtD = _matmul(P, B), _matmul(Ct, D)
    TR = [[-(PB[i][j] + CtD[i][j]) for j in range(m)] for i in range(n)]
    DtD = _matmul(Dt, D)
    BR = [[g2 * (i == j) - DtD[i][j] for j in range(m)] for i in range(m)]
    return [TL[i] + TR[i] for i in range(n)] + [_transpose(TR)[i] + BR[i] for i in range(m)]


def ct_bounded_real_certificate(A, B, C, D, gamma: float | Fraction | None = None) -> dict:
    """Build a ``ctlti-bounded-real`` certificate: the energy gain from ``w`` to ``z`` of
    ``ẋ = A x + B w``, ``z = C x + D w`` is at most ``γ``.

    Without ``gamma``, ``γ`` is ``ct_hinf_norm_estimate`` plus the relative margin
    ``BR_GAMMA_MARGIN``. ``P`` is the discrete storage matrix of the Cayley transform
    (``_cayley``), rounded to fractions; the strict margins ``CT_DELTAS`` are tried in turn
    until the exact continuous bounded-real matrix factorises. Raises ``ValueError`` when
    none does."""
    A, B, C, D = (_frac_matrix(X) for X in (A, B, C, D))
    n = len(A)
    disc = _cayley(A, B, C, D)
    if gamma is None:
        gamma = hinf_norm_estimate(*disc) * (1 + BR_GAMMA_MARGIN)
    g2 = Fraction(float(gamma) ** 2).limit_denominator(BR_ROUND_DENOMINATOR)
    for delta in CT_DELTAS:
        Pf = _br_riccati(*disc, float(g2), delta)
        if Pf is None:
            continue
        P = [[Fraction(Pf[i][j]).limit_denominator(CT_ROUND_DENOMINATOR) for j in range(n)]
             for i in range(n)]
        P = [[(P[i][j] + P[j][i]) / 2 for j in range(n)] for i in range(n)]
        try:
            L0, D0 = ldl(P)
            LM, DM = ldl(_ct_br_matrix(A, B, C, D, P, g2))
        except ValueError:
            continue
        q = lambda X: [[_rat(x) for x in row] for row in X]
        return {"kind": "ctlti-bounded-real", "A": q(A), "B": q(B), "C": q(C), "D": q(D),
                "P": q(P), "gamma2": _rat(g2), "L0": q(L0), "D0": [_rat(x) for x in D0],
                "LM": q(LM), "DM": [_rat(x) for x in DM]}
    raise ValueError(f"no continuous bounded-real certificate for gamma = {float(gamma):.6g}")


def switched_invariant_ellipsoid_certificate(modes, limits=(), mu=0, P=None,
                                             starts=()) -> dict:
    """Build a ``dlti-switched-invariant-ellipsoid`` certificate: one ellipsoid ``xᵀPx ≤ 1``
    that ``x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]`` never leaves, **whatever the mode at each
    step** and every disturbance with ``|w|² ≤ mu``, with every limit holding in it.

    ``modes`` is a list of ``(A_m, B_m)`` (closed loops, the same number of disturbance
    inputs in each); ``limits`` as for ``invariant_ellipsoid_certificate``. The shape is
    ``P`` when given, else the first of the exact solution of ``Σ_m A_mᵀ P A_m − P = −I``,
    each mode's own Lyapunov matrix, and the rounded result of ``common_lyapunov_search``
    that works. ``starts`` as for ``invariant_ellipsoid_certificate``: when no such shape
    contains them, an LMI search (``_ellipsoid_lmi``) looks for one that does. Raises
    ``ValueError`` when none does (then supply ``P``, for instance from an LMI solver, rounded
    to fractions).

    For a model affine in parameters known within bounds, give the corner models
    (``parameter_corners``): the certificate then covers every closed loop in their convex
    hull, even with parameters changing at every step (Lean:
    ``VerifiedSwitchedEllipsoid.robust_limit_le``).
    """
    modes = [(_frac_matrix(A), _frac_matrix(B) if B is not None
              else [[] for _ in range(len(A))]) for A, B in modes]
    if not modes:
        raise ValueError("at least one mode is needed")
    if len({len(B[0]) if B and B[0] is not None else 0 for _, B in modes}) != 1:
        raise ValueError("every mode needs the same number of disturbance inputs")
    As = [A for A, _ in modes]
    if P is not None:
        shapes = [_frac_matrix(P)]
    else:
        shapes = []
        for f in [lambda: dlyap_switched_exact(As)] + [lambda A=A: dlyap_exact(A) for A in As]:
            try:
                shapes.append(f())
            except (ZeroDivisionError, ValueError, StopIteration):
                pass
    starts = [[Fraction(v) for v in s0] for s0 in starts]
    q = lambda X: [[_rat(x) for x in row] for row in X]

    def done(core):
        P, lam, kappa, mu_, facts, out_limits = core
        cert = {"kind": "dlti-switched-invariant-ellipsoid", "P": q(P), "lambda": _rat(lam),
                "kappa": _rat(kappa), "mu": _rat(mu_),
                "modes": [{"A": q(A), "B": q(B), "LM": q(L), "DM": [_rat(x) for x in D]}
                          for (A, B), (L, D) in zip(modes, facts)],
                "limits": out_limits}
        if starts:
            cert["starts"] = q(starts)
        return cert

    err = None
    for P0 in _then_search(shapes, As, P is None and not starts):
        try:
            core = _ellipsoid_core(modes, limits, mu, P0, False)
        except ValueError as e:
            err = err or e
            continue
        if all(_inside(core[0], s0) for s0 in starts):
            return done(core)
        err = err or ValueError("a start lies outside the ellipsoid of this shape")
    if starts:
        return done(_ellipsoid_lmi(modes, limits, mu, starts))
    raise ValueError(f"no common ellipsoid found ({err}); supply a shape P")


def pid_certificate(*, mass, damping, stiffness, kp, ki, kd) -> dict:
    """A ``pid`` certificate; ``mass`` is ``(smallest, largest)``."""
    data = {"massLow": mass[0], "massHigh": mass[1], "damping": damping, "stiffness": stiffness,
            "kp": kp, "ki": ki, "kd": kd}
    return {"kind": "pid", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def motion_profile_certificate(*, distance, speed, acceleration, time) -> dict:
    """A ``motion-profile`` certificate (m, m/s, m/s², s)."""
    return {"kind": "motion-profile", "distance": _rat(Fraction(distance)), "speed": _rat(Fraction(speed)), "acceleration": _rat(Fraction(acceleration)), "time": _rat(Fraction(time))}


def drift_certificate(A, *, disturbance, start, box, limit, spread=None) -> dict:
    """A ``drift`` certificate for ``x[k+1] = A x[k] + w[k]``: no step goes beyond ``limit``.
    ``spread`` is the tolerance of each entry of ``A`` (none by default)."""
    vec = lambda v: [_rat(Fraction(x)) for x in v]
    spread = spread or [[0] * len(row) for row in A]
    return {"kind": "drift", "A": [vec(r) for r in A], "spread": [vec(r) for r in spread],
            "disturbance": vec(disturbance), "start": vec(start), "box": vec(box),
            "limit": vec(limit)}
