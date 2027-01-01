"""Producers of the certificates of the core field (split out of the former single __init__.py;
the public names are re-exported by englib_cert). New producers go in a file of their own."""

from __future__ import annotations


import json
import itertools
import math
import os
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Sequence

from ._common import (read_fraction,   # noqa: F401
    COMMON_BOX,
    COMMON_ENOUGH,
    COMMON_ROUND_DENOMINATORS,
    CT_SECTOR_ALPHA_DOUBLINGS,
    DWELL_MAX,
    Formula,
    Mat,
    SWITCHED_BISECTION_STEPS,
    _dwell_design,
    _dwell_eps,
    _dwell_shapes,
    _dwell_switches,
    _frac,
    _frac_matrix,
    _inverse_float,
    _ldl_psd,
    _lmi_margin,
    _matmul,
    _psd_ok,
    _psd_ok_semi,
    _rat,
    _solve_float,
    _then_search,
    _transpose,
    dlyap_exact,
    dlyap_switched_exact,
    inverse,
    ldl,
)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "CONTAINER_TOOL",
    "CheckResult",
    "ENGLIB_HOME",
    "ENGLIB_IMAGE",
    "SOS_ALPHA_STEPS",
    "SOS_DROP_TOL",
    "SOS_LEVEL_DOUBLINGS",
    "SOS_LEVEL_FRACTION",
    "SOS_LEVEL_STEPS",
    "_branches",
    "_drop_monos",
    "_embed",
    "_equations_box",
    "_gram_poly",
    "_gram_search",
    "_hermite",
    "_inputs",
    "_largest_eps",
    "_largest_shift",
    "_ldl_json",
    "_ldl_signed",
    "_linear",
    "_linear_part",
    "_lyapunov_quadratic",
    "_monomials",
    "_nullspace",
    "_padd",
    "_pcomp",
    "_pd",
    "_pmul",
    "_ppow",
    "_q",
    "_quad_poly",
    "_region_search",
    "_solve_newton",
    "_sos_json",
    "_sos_reduce",
    "_sos_setup",
    "_sym_from",
    "_sym_index",
    "_tree",
    "_unit_sym",
    "bar_error_certificate",
    "boiler_certificate",
    "buckling_certificate",
    "check",
    "combinations_certificate",
    "controllability_certificate",
    "design_code_certificate",
    "dt_sos_lyapunov_certificate",
    "dwell_time_certificate",
    "equations_certificate",
    "fault_tree_certificate",
    "formula_value",
    "frequency_bands_certificate",
    "linear_system_certificate",
    "lp_optimal_certificate",
    "lyapunov_certificate",
    "mode_frequencies_certificate",
    "plastic_collapse_certificate",
    "potential_network_certificate",
    "robust_certificate",
    "root_certificate",
    "sos_lyapunov_certificate",
    "sos_region_certificate",
    "switched_lyapunov_certificate",
    "tolerance_certificate",
    "trajectory_certificate",
    "turbine_certificate",
    "ultimate_bound",
    "ultimate_bounds",
    "water_certificate",
    "wet_steam_certificate",
    "wet_turbine_certificate",
]


#: Englib checkout used by ``check`` (default: the repository containing this
#: package; set the ENGLIB_HOME environment variable for an installed package).
ENGLIB_HOME = Path(os.environ.get("ENGLIB_HOME", Path(__file__).resolve().parents[2]))


#: Container image of the checker used by ``check`` when set (no Lean installation needed).
ENGLIB_IMAGE = os.environ.get("ENGLIB_IMAGE")


#: Program that runs the container image (``docker`` or ``podman``).
CONTAINER_TOOL = os.environ.get("ENGLIB_CONTAINER_TOOL", "docker")


def lyapunov_certificate(A: Sequence[Sequence[Fraction | int | str]],
                         P: Sequence[Sequence[Fraction]] | None = None,
                         eps: Fraction | None = None, rho: Fraction | None = None,
                         disturbance: Sequence[Fraction | int | str] | None = None,
                         eta: Fraction | int | str | None = None) -> dict:
    """Build a ``dlti-lyapunov`` certificate for ``x[k+1] = A x[k]``.

    With ``disturbance`` (componentwise bounds ``δ``, ``|w[k]ᵢ| ≤ δᵢ``), the
    certificate also covers ``x[k+1] = A x[k] + w[k]`` (fixed-point rounding,
    quantisation): the checker then proves an explicit ultimate bound on every
    state (``ultimate_bound``) and a tighter one per state (``ultimate_bounds``).
    ``eta`` (default: halfway to the limit
    ``(1 + η) ρ < 1``) trades the decay rate for the size of the bound.

    By default ``P`` solves ``AᵀPA − P = −I`` exactly, so ``P ≽ I``; then
    ``ε = 1/2`` and ``ρ = 1 − 1/(2·trace P)`` always work. ``P``, ``ε`` and ``ρ``
    can be supplied instead (e.g. a rationalised floating-point ``P``).
    Raises ``ValueError`` when no certificate is found (e.g. ``A`` unstable).
    """
    A = _frac_matrix(A)
    n = len(A)
    P = _frac_matrix(P) if P is not None else dlyap_exact(A)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    if eps is None:
        eps = Fraction(1, 2)
    if rho is None:
        tr = sum((P[i][i] for i in range(n)), Fraction(0))
        if tr <= 0:
            raise ValueError("P is not positive definite: no certificate (is A unstable?)")
        rho = 1 - 1 / (2 * tr)
    eps, rho = Fraction(eps), Fraction(rho)
    M1 = [[P[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)]
    AtPA = _matmul(_matmul(_transpose(A), P), A)
    M2 = [[rho * P[i][j] - AtPA[i][j] for j in range(n)] for i in range(n)]
    try:
        L1, D1 = ldl(M1)
        L2, D2 = ldl(M2)
    except ValueError as e:
        raise ValueError(f"no Lyapunov certificate with these parameters: {e}") from None
    m = lambda X: [[_rat(x) for x in row] for row in X]
    cert = {
        "kind": "dlti-lyapunov",
        "A": m(A), "P": m(P), "epsilon": _rat(eps), "rho": _rat(rho),
        "L1": m(L1), "D1": [_rat(x) for x in D1],
        "L2": m(L2), "D2": [_rat(x) for x in D2],
    }
    if disturbance is not None:
        delta = [Fraction(d) for d in disturbance]
        if len(delta) != n:
            raise ValueError(f"disturbance needs {n} bounds")
        eta = Fraction(eta) if eta is not None else (1 / rho - 1) / 2
        cert["disturbance"] = {"bound": [_rat(d) for d in delta], "eta": _rat(eta)}
    return cert


def _ldl_signed(M: Mat) -> tuple[Mat, list[Fraction]]:
    """Exact ``M = L·diag(D)·Lᵀ`` with pivots of any sign, for a certificate that claims a
    rate as given: the checker then refuses a negative pivot with its own message. Raises
    ``ValueError`` on a zero pivot whose column is not zero."""
    n = len(M)
    L = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        D[j] = M[j][j] - sum((L[j][k] ** 2 * D[k] for k in range(j)), Fraction(0))
        for i in range(j + 1, n):
            r = M[i][j] - sum((L[i][k] * L[j][k] * D[k] for k in range(j)), Fraction(0))
            if D[j] == 0:
                if r != 0:
                    raise ValueError(f"no LDLᵀ factorisation (zero pivot {j})")
            else:
                L[i][j] = r / D[j]
    return L, D


def switched_lyapunov_certificate(As: Sequence[Sequence[Sequence[Fraction | int | str]]],
                                  P: Sequence[Sequence[Fraction]] | None = None,
                                  rho: Fraction | None = None) -> dict:
    """Build a ``dlti-switched-lyapunov`` certificate: one ``P`` for every mode ``A_m`` of
    ``x[k+1] = A_{s(k)} x[k]``, so the system is stable for every switching sequence.

    Without ``P``, it tries, in order, the exact solution of ``Σ A_mᵀ P A_m − P = −I``
    (``dlyap_switched_exact``) and each mode's own ``AᵀPA − P = −I``, and keeps the first
    that works for every mode; when none does, it searches for one
    (``common_lyapunov_search``) and rounds it to fractions. ``ε`` and ``ρ`` are then chosen
    by exact bisection (``SWITCHED_BISECTION_STEPS``). You may supply ``P`` instead (for
    example from an LMI solver, rationalised): the checker arbitrates. With ``P`` and
    ``rho``, exactly that rate is claimed, without a margin, and the certificate is written
    even when it does not hold, so that the checker says why (``D2[i] is negative``).
    Raises ``ValueError`` when no common certificate is found."""
    As = [_frac_matrix(A) for A in As]
    if not As:
        raise ValueError("at least one mode is needed")
    n = len(As[0])
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    if P is not None:
        candidates = [_frac_matrix(P)]
    else:
        candidates = []
        for make in [lambda: dlyap_switched_exact(As)] + [lambda A=A: dlyap_exact(A) for A in As]:
            try:
                candidates.append(make())
            except (ValueError, ZeroDivisionError):
                pass
    AtPA = lambda A, P: _matmul(_matmul(_transpose(A), P), A)
    claimed = rho is not None and P is not None
    given_rho = Fraction(rho) if rho is not None else None
    for P in _then_search(candidates, As, P is None):
        if not _psd_ok(P):
            continue
        sym = [[(P[i][j] + P[j][i]) / 2 for j in range(n)] for i in range(n)]
        if sym != P:
            continue
        rho_ok = lambda r: all(_psd_ok([[r * P[i][j] - X[i][j] for j in range(n)]
                                        for i in range(n)]) for X in [AtPA(A, P) for A in As])
        if claimed:
            rho = given_rho
        else:
            if not rho_ok(Fraction(1) - Fraction(1, 2 ** SWITCHED_BISECTION_STEPS)):
                continue
            lo, hi = Fraction(0), Fraction(1) - Fraction(1, 2 ** SWITCHED_BISECTION_STEPS)
            for _ in range(SWITCHED_BISECTION_STEPS):  # smallest rho that works
                mid = (lo + hi) / 2
                lo, hi = (lo, mid) if rho_ok(mid) else (mid, hi)
            rho = hi
        eps_ok = lambda e: _psd_ok([[P[i][j] - e * I[i][j] for j in range(n)] for i in range(n)])
        lo, hi = Fraction(0), min(P[i][i] for i in range(n))
        for _ in range(SWITCHED_BISECTION_STEPS):  # largest eps that works
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if eps_ok(mid) else (lo, mid)
        eps = lo
        if eps <= 0:
            continue
        L1, D1 = ldl([[P[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)])
        m = lambda X: [[_rat(x) for x in row] for row in X]
        modes = []
        for A in As:
            X = AtPA(A, P)
            M2 = [[rho * P[i][j] - X[i][j] for j in range(n)] for i in range(n)]
            L2, D2 = _ldl_signed(M2) if claimed else ldl(M2)
            modes.append({"A": m(A), "L2": m(L2), "D2": [_rat(x) for x in D2]})
        return {"kind": "dlti-switched-lyapunov", "P": m(P), "epsilon": _rat(eps),
                "rho": _rat(rho), "L1": m(L1), "D1": [_rat(x) for x in D1], "modes": modes}
    raise ValueError("no common Lyapunov certificate found (try supplying P)")


#: bisection steps on the decay rate ``α`` in ``sos_lyapunov_certificate`` (exact LDLᵀ
#: checks of ``Q2 − 2αP``, no new search)
SOS_ALPHA_STEPS = 30


#: a Gram monomial whose diagonal entry is below this fraction of the largest one at the best
#: point found is dropped, and the search is repeated without it (facial reduction)
SOS_DROP_TOL = 1e-3


def _monomials(n: int, lo: int, hi: int) -> list[tuple[int, ...]]:
    """Every exponent tuple in ``n`` variables with total degree in ``[lo, hi]``, by degree."""
    every = itertools.product(range(hi + 1), repeat=n)
    keep = (m for m in every if lo <= sum(m) <= hi)
    return sorted(keep, key=lambda m: (sum(m), [-a for a in m]))


def _padd(p: dict, q: dict, c=1) -> dict:
    """``p + c·q`` for polynomials as ``{exponents: coefficient}``."""
    r = dict(p)
    for m, v in q.items():
        r[m] = r.get(m, 0) + c * v
    return {m: v for m, v in r.items() if v != 0}


def _pmul(p: dict, q: dict) -> dict:
    r: dict = {}
    for a, u in p.items():
        for b, v in q.items():
            m = tuple(x + y for x, y in zip(a, b))
            r[m] = r.get(m, 0) + u * v
    return {m: v for m, v in r.items() if v != 0}


def _pd(p: dict, i: int) -> dict:
    r: dict = {}
    for m, v in p.items():
        if m[i]:
            e = list(m)
            e[i] -= 1
            r[tuple(e)] = r.get(tuple(e), 0) + v * m[i]
    return r


def _gram_poly(z, Q) -> dict:
    r: dict = {}
    for a in range(len(z)):
        for b in range(len(z)):
            if Q[a][b]:
                m = tuple(x + y for x, y in zip(z[a], z[b]))
                r[m] = r.get(m, 0) + Q[a][b]
    return {m: v for m, v in r.items() if v != 0}


def _nullspace(rows: list[list[Fraction]], ncols: int) -> list[list[Fraction]]:
    """An exact basis of ``{y : rows · y = 0}`` (Gaussian elimination over fractions)."""
    R = [list(r) for r in rows]
    pivots, r = [], 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(R)) if R[i][c] != 0), None)
        if piv is None:
            continue
        R[r], R[piv] = R[piv], R[r]
        inv = 1 / R[r][c]
        R[r] = [x * inv for x in R[r]]
        for i in range(len(R)):
            if i != r and R[i][c] != 0:
                f = R[i][c]
                R[i] = [x - f * y for x, y in zip(R[i], R[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fc in free:
        y = [Fraction(0)] * ncols
        y[fc] = Fraction(1)
        for i, pc in enumerate(pivots):
            y[pc] = -R[i][fc]
        basis.append(y)
    return basis


def _sos_reduce(z2: list, support: set) -> list:
    """Drop monomials ``m`` of the Gram basis that cannot carry a positive diagonal entry:
    ``x^{2m}`` never appears on the left (not in ``support``) and no other pair of the basis
    sums to ``2m``. Repeats until nothing changes (a simple Newton-polytope reduction; sound,
    since a positive semidefinite matrix with a zero diagonal entry has a zero row)."""
    z = list(z2)
    while True:
        keep = []
        for m in z:
            two = tuple(2 * a for a in m)
            other = any(a != b and tuple(x + y for x, y in zip(a, b)) == two
                        for a in z for b in z)
            if two in support or other:
                keep.append(m)
        if len(keep) == len(z):
            return z
        z = keep


def _sym_index(m: int) -> list[tuple[int, int]]:
    return [(i, j) for i in range(m) for j in range(i, m)]


def _sym_from(vals, m: int):
    S = [[0 * vals[0] if vals else 0] * m for _ in range(m)]
    for (i, j), v in zip(_sym_index(m), vals):
        S[i][j] = S[j][i] = v
    return S


def _sos_setup(f: list[dict], n: int, zV, z2, alpha: Fraction):
    """The exact affine parametrisation of ``(P, Q2)`` with ``V = zVᵀPzV`` and
    ``−∇V·f − 2αV = z2ᵀQ2z2`` (coefficient matching): a basis of the solutions."""
    iP, iQ = _sym_index(len(zV)), _sym_index(len(z2))
    one = Fraction(1)
    cols = []
    for (i, j) in iP:
        E = [[Fraction(0)] * len(zV) for _ in zV]
        E[i][j] = E[j][i] = one
        V = _gram_poly(zV, E)
        lie: dict = {}
        for k in range(n):
            lie = _padd(lie, _pmul(_pd(V, k), f[k]))
        cols.append(_padd(_padd({}, lie, -1), V, -2 * alpha))
    for (i, j) in iQ:
        E = [[Fraction(0)] * len(z2) for _ in z2]
        E[i][j] = E[j][i] = one
        cols.append(_padd({}, _gram_poly(z2, E), -1))
    monos = sorted({m for c in cols for m in c})
    rows = [[c.get(m, Fraction(0)) for c in cols] for m in monos]
    return _nullspace(rows, len(cols)), len(iP), len(iQ)


def sos_lyapunov_certificate(f, degree: int = 4, alpha=None) -> dict:
    """Build a ``sos-lyapunov`` certificate for the polynomial system ``ẋ = f(x)``: a
    polynomial Lyapunov function ``V`` of the given even ``degree`` with
    ``V(x) ≥ ε|x|²`` and ``−∇V·f − 2αV`` a sum of squares (Gram forms), so that every state
    obeys ``x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε`` (``Englib.Core.Dynamics.Lyapunov.SOS``).

    ``f`` lists one polynomial per state, each a dict ``{exponents: coefficient}`` with
    exponent tuples of length ``n`` (for instance ``{(1, 0): -1, (0, 3): 1}`` for
    ``−x₀ + x₁³``); ``f(0) = 0`` is required. The search is untrusted and pure Python: the
    coefficient identities of ``−∇V·f = z2ᵀ Q2 z2`` are solved exactly (a rational basis of
    their solutions), and the ellipsoid method looks for ``P ≽ I`` on the linear monomials and
    ``Q2 ≻ 0`` in that basis. Since ``V = z2ᵀ P̃ z2`` (``P`` padded with zeros), the rate is
    then exact: the largest ``α`` with ``Q2 − 2αP̃ ≽ 0`` (bisection, ``SOS_ALPHA_STEPS``),
    or ``alpha`` if given. The search grows quickly with the number of states and the
    degree: beyond small systems, use an SDP solver for ``P`` and ``Q2``. Raises
    ``ValueError`` when nothing is found: this does not prove instability (a higher
    ``degree`` may work)."""
    n = len(f)
    fs = [{tuple(m): Fraction(c) for m, c in p.items() if Fraction(c) != 0} for p in f]
    if any(len(m) != n for p in fs for m in p):
        raise ValueError(f"every exponent tuple must have length n = {n}")
    if any(sum(m) == 0 for p in fs for m in p):
        raise ValueError("f(0) must be 0: the origin must be an equilibrium")
    if degree < 2 or degree % 2:
        raise ValueError("degree must be even and at least 2")
    zV = _monomials(n, 1, degree // 2)
    df = max(sum(m) for p in fs for m in p)
    z2 = _monomials(n, 1, max(degree // 2, (degree + df) // 2))
    R = COMMON_BOX
    while True:  # exact structural reduction of both bases
        support = set()  # monomials that −∇V·f − 2αV can contain, for some V on zV
        for a in range(len(zV)):
            for b in range(a, len(zV)):
                V = {tuple(x + y for x, y in zip(zV[a], zV[b])): Fraction(1)}
                for k in range(n):
                    support |= set(_pmul(_pd(V, k), fs[k]))
                support |= set(V)
        z2 = _sos_reduce(z2, support)
        zV = [m for m in zV if m in z2 or sum(m) == 1]
        if any(m not in z2 for m in zV):
            raise ValueError(f"no SOS Lyapunov function of degree {degree}: a linear monomial "
                             "cannot appear in the decay")
        basis, nP, _ = _sos_setup(fs, n, zV, z2, Fraction(0))
        if not basis:
            raise ValueError("no polynomial V of this degree matches a Gram form (try a "
                             "higher degree)")
        iP, iQ = _sym_index(len(zV)), _sym_index(len(z2))
        zeroP = [m for a, m in enumerate(zV) if sum(m) > 1 and
                 all(b[iP.index((a, a))] == 0 for b in basis)]
        zeroQ = [m for a, m in enumerate(z2) if m not in zV and
                 all(b[nP + iQ.index((a, a))] == 0 for b in basis)]
        if not zeroP and not zeroQ:
            break
        zV = [m for m in zV if m not in zeroP]
        z2 = [m for m in z2 if m not in zeroQ]
    lin = [i for i, m in enumerate(zV) if sum(m) == 1]
    IV = [[float(i == j) for j in range(len(zV))] for i in range(len(zV))]
    Elin = [[float(i == j and i in lin) for j in range(len(zV))] for i in range(len(zV))]
    neg = lambda M: [[-x for x in row] for row in M]
    while True:
        basis, nP, _ = _sos_setup(fs, n, zV, z2, Fraction(0))
        if not basis:
            raise ValueError("no polynomial V of this degree matches a Gram form (try a "
                             "higher degree)")
        d = len(basis)
        Bf = [[float(x) for x in b] for b in basis]
        PF = [_sym_from(b[:nP], len(zV)) for b in Bf]
        QF = [_sym_from(b[nP:], len(z2)) for b in Bf]
        I2 = [[float(i == j) for j in range(len(z2))] for i in range(len(z2))]
        lmis = [(neg(Elin), PF, False),
                ([[R * x for x in row] for row in IV], [neg(M) for M in PF], False),
                ([[R * x for x in row] for row in I2], [neg(M) for M in QF], False),
                ([[0.0] * len(z2) for _ in z2], QF, True)]
        found = _lmi_margin(d, lmis, [0.0] * d, 2 * R * math.sqrt(d + 1), COMMON_ENOUGH)
        if found is None:
            raise ValueError(f"no SOS Lyapunov function of degree {degree} found (try a "
                             "higher degree; no certificate does not prove instability)")
        if found[0] > 0:
            break
        diag = [sum(w * Q[i][i] for w, Q in zip(found[1], QF)) for i in range(len(z2))]
        top = max(diag)
        drop = [m for m, v in zip(z2, diag) if m not in zV and v <= SOS_DROP_TOL * top]
        if not drop:
            raise ValueError(f"no SOS Lyapunov function of degree {degree} found (try a "
                             "higher degree; no certificate does not prove instability)")
        z2 = [m for m in z2 if m not in drop]
    pos = [z2.index(m) for m in zV]  # zV ⊆ z2
    E = [[Fraction(int(i == j and i in lin)) for j in range(len(zV))] for i in range(len(zV))]
    for den in COMMON_ROUND_DENOMINATORS:
        wq = [Fraction(x).limit_denominator(den) for x in found[1]]
        y = [sum(wk * b[i] for wk, b in zip(wq, basis)) for i in range(len(basis[0]))]
        P, Q0 = _sym_from(y[:nP], len(zV)), _sym_from(y[nP:], len(z2))
        Pt = [[Fraction(0)] * len(z2) for _ in z2]
        for a, pa in enumerate(pos):
            for b, pb in enumerate(pos):
                Pt[pa][pb] = P[a][b]
        Q = lambda a: [[Q0[i][j] - 2 * a * Pt[i][j] for j in range(len(z2))]
                       for i in range(len(z2))]
        if alpha is not None:
            a = Fraction(alpha)
            if not _psd_ok_semi(Q(a)):
                continue
        else:
            if not _psd_ok_semi(Q(Fraction(0))):
                continue
            lo, hi = Fraction(0), Fraction(1)
            while _psd_ok_semi(Q(hi)) and hi < 2 ** CT_SECTOR_ALPHA_DOUBLINGS:
                lo, hi = hi, 2 * hi
            for _ in range(SOS_ALPHA_STEPS):  # largest alpha that works
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if _psd_ok_semi(Q(mid)) else (lo, mid)
            a = lo
        sub = lambda e: [[P[i][j] - e * E[i][j] for j in range(len(zV))]
                         for i in range(len(zV))]
        lo, hi = Fraction(0), min(P[i][i] for i in lin)
        for _ in range(SWITCHED_BISECTION_STEPS):  # largest eps that works
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if _psd_ok_semi(sub(mid)) else (lo, mid)
        if lo <= 0:
            continue
        L1, D1 = _ldl_psd(sub(lo))
        L2, D2 = _ldl_psd(Q(a))
        V = _gram_poly(zV, P)
        mj = lambda X: [[_rat(x) for x in row] for row in X]
        pj = lambda p: [{"c": _rat(c), "e": list(m)} for m, c in sorted(p.items())]
        return {"kind": "sos-lyapunov", "f": [pj(p) for p in fs], "V": pj(V),
                "epsilon": _rat(lo), "alpha": _rat(a), "z1": [list(m) for m in zV],
                "L1": mj(L1), "D1": [_rat(x) for x in D1], "z2": [list(m) for m in z2],
                "L2": mj(L2), "D2": [_rat(x) for x in D2]}
    raise ValueError("no exact SOS certificate from the rounded proposals (supply a "
                     "certificate from an SDP solver)")


#: doublings (and halvings) of the level ``c`` when looking for the largest region
SOS_LEVEL_DOUBLINGS = 20


#: bisection steps on the level ``c`` (one ellipsoid search each)
SOS_LEVEL_STEPS = 12


#: the region is certified at this fraction of the largest level found, which leaves a
#: positive decay rate (at the largest level the rate is about 0)
SOS_LEVEL_FRACTION = Fraction(9, 10)


def _ppow(p: dict, k: int, n: int) -> dict:
    r = {(0,) * n: Fraction(1)}
    for _ in range(k):
        r = _pmul(r, p)
    return r


def _pcomp(p: dict, fs: list[dict]) -> dict:
    """``p`` with each variable ``xᵢ`` replaced by the polynomial ``fs[i]`` (exact)."""
    n = len(fs)
    r: dict = {}
    for m, c in p.items():
        t = {(0,) * n: Fraction(c)}
        for i, k in enumerate(m):
            if k:
                t = _pmul(t, _ppow(fs[i], k, n))
        r = _padd(r, t)
    return r


def _unit_sym(m: int, i: int, j: int) -> list[list[Fraction]]:
    E = [[Fraction(0)] * m for _ in range(m)]
    E[i][j] = E[j][i] = Fraction(1)
    return E


def _drop_monos(blocks: list[dict], drop: list) -> bool:
    """Drop the monomials ``(block, monomial)`` of ``drop``, and from the ``follow`` blocks;
    ``False`` if a monomial that must be kept would go."""
    todo = list(drop)
    while todo:
        bi, mono = todo.pop()
        if mono not in blocks[bi]["z"]:
            continue
        if mono in blocks[bi]["keep"]:
            return False
        blocks[bi]["z"] = [m for m in blocks[bi]["z"] if m != mono]
        if blocks[bi].get("follow") is not None:
            todo.append((blocks[bi]["follow"], mono))
    return True


def _gram_search(blocks: list[dict], const: dict, R: float = COMMON_BOX):
    """Find symmetric matrices ``G_b``, one per block, with
    ``Σ_b img_b(z_b, G_b) + const = 0`` coefficient by coefficient (exact), ``G_b ≽ low_b``,
    and ``G_b ≻ 0`` for the blocks with ``margin``. Each block is a dict with ``z`` (its
    monomials), ``img`` (a linear map from a Gram matrix to a polynomial), ``low`` (``None`` or
    a function of ``z`` giving a Fraction matrix), ``margin`` (bool) and ``keep`` (monomials
    that may not be dropped; the others are dropped when their diagonal entry is forced to 0,
    exactly or at the best point of the search) and optionally ``follow``, the index of a
    block whose monomials must stay among this block's (a monomial dropped here is dropped
    there too). Untrusted: the exact identity is built in, the
    signs are checked exactly. Returns the blocks' ``z`` and exact matrices, or ``None``."""
    blocks = [dict(b) for b in blocks]
    while True:
        cols = []
        for b in blocks:
            m = len(b["z"])
            cols += [b["img"](b["z"], _unit_sym(m, i, j)) for i, j in _sym_index(m)]
        cols.append(const)
        monos = sorted({m for c in cols for m in c})
        null = _nullspace([[c.get(m, Fraction(0)) for c in cols] for m in monos], len(cols))
        piv = next((v for v in null if v[-1] != 0), None)
        if piv is None:
            return None
        y0 = [x / piv[-1] for x in piv]
        basis = [[x - v[-1] * y for x, y in zip(v, y0)][:-1] for v in null if v is not piv]
        basis = [v for v in basis if any(v)]
        y0 = y0[:-1]
        offs, o = [], 0
        for b in blocks:
            offs.append(o)
            o += len(_sym_index(len(b["z"])))
        drop = []
        for bi, b in enumerate(blocks):
            idx = _sym_index(len(b["z"]))
            for a, mono in enumerate(b["z"]):
                k = offs[bi] + idx.index((a, a))
                if mono not in b["keep"] and y0[k] == 0 and all(v[k] == 0 for v in basis):
                    drop.append((bi, mono))
        if drop:
            if not _drop_monos(blocks, drop):
                return None
            continue
        d = len(basis)
        sym = lambda bi, y: _sym_from(y[offs[bi]:offs[bi] + len(_sym_index(len(
            blocks[bi]["z"])))], len(blocks[bi]["z"]))
        lmis = []
        for bi, b in enumerate(blocks):
            m = len(b["z"])
            if not m:       # every monomial dropped: the zero matrix, nothing to ask of it
                continue
            low = b["low"](b["z"]) if b["low"] else [[0] * m for _ in range(m)]
            G0 = sym(bi, [float(x) for x in y0])
            Gs = [sym(bi, [float(x) for x in v]) for v in basis]
            lmis.append(([[G0[i][j] - float(low[i][j]) for j in range(m)] for i in range(m)],
                         Gs, b["margin"]))
            lmis.append(([[R * (i == j) - G0[i][j] for j in range(m)] for i in range(m)],
                         [[[-x for x in row] for row in G] for G in Gs], False))
        found = (_lmi_margin(d, lmis, [0.0] * d, 2 * R * math.sqrt(d + 1), COMMON_ENOUGH)
                 if d else (1.0, []))  # no freedom: check the only solution exactly
        if found is None:
            return None
        if found[0] <= 0:
            for bi, b in enumerate(blocks):
                if not b["margin"]:
                    continue
                G = sym(bi, [float(x) + sum(w * float(v[i]) for w, v in zip(found[1], basis))
                             for i, x in enumerate(y0)])
                top = max(G[i][i] for i in range(len(G))) if G else 0
                drop += [(bi, mono) for a, mono in enumerate(b["z"])
                         if mono not in b["keep"] and G[a][a] <= SOS_DROP_TOL * top]
            if not drop:
                return None
            if not _drop_monos(blocks, drop):
                return None
            continue
        for den in COMMON_ROUND_DENOMINATORS:
            wq = [Fraction(x).limit_denominator(den) for x in found[1]]
            y = [x + sum(w * v[i] for w, v in zip(wq, basis)) for i, x in enumerate(y0)]
            Gs = [sym(bi, y) for bi in range(len(blocks))]
            ok = True
            for b, G in zip(blocks, Gs):
                m = len(b["z"])
                low = b["low"](b["z"]) if b["low"] else [[0] * m for _ in range(m)]
                if m and not _psd_ok_semi([[G[i][j] - low[i][j] for j in range(m)]
                                           for i in range(m)]):
                    ok = False
                    break
            if ok:
                return [b["z"] for b in blocks], Gs
        return None


def _linear_part(fs: list[dict], n: int) -> list[list[Fraction]]:
    """The Jacobian ``A`` of ``f`` at ``0``: ``A[j][i]`` is the coefficient of ``xᵢ`` in
    ``f[j]``."""
    unit = lambda i: tuple(int(k == i) for k in range(n))
    return [[Fraction(fs[j].get(unit(i), 0)) for i in range(n)] for j in range(n)]


def _lyapunov_quadratic(A: list[list[Fraction]], discrete: bool) -> list[list[Fraction]]:
    """The exact solution ``P`` of ``AᵀP + PA = −I`` (or ``AᵀPA − P = −I`` in discrete
    time); ``ValueError`` unless ``P ≻ 0`` (the linearisation is then stable)."""
    n = len(A)
    idx = _sym_index(n)
    cols = []
    for i, j in idx:
        E = _unit_sym(n, i, j)
        AtE = _matmul(_transpose(A), E)
        EA = _matmul(E, A)
        M = _matmul(AtE, A) if discrete else [[x + y for x, y in zip(r, q)]
                                               for r, q in zip(AtE, EA)]
        if discrete:
            M = [[M[a][b] - E[a][b] for b in range(n)] for a in range(n)]
        cols.append([M[a][b] for a, b in idx])
    rhs = [Fraction(1) if a == b else Fraction(0) for a, b in idx]  # moved: ... + I = 0
    rows = [[cols[k][r] for k in range(len(idx))] + [rhs[r]] for r in range(len(idx))]
    null = _nullspace(rows, len(idx) + 1)
    piv = next((v for v in null if v[-1] != 0), None)
    if piv is None:
        raise ValueError("the linearisation at 0 has no quadratic Lyapunov function")
    P = _sym_from([x / piv[-1] for x in piv[:-1]], n)
    if not all(x > 0 for x in _ldl_psd(P)[1]):
        raise ValueError("the linearisation at 0 is not stable: no region of attraction "
                         "from a quadratic V")
    return P


def _largest_eps(P: list[list[Fraction]], lin: list[int]) -> Fraction:
    """The largest ``ε`` (bisection, rounded down) with ``P − ε E ≽ 0``, ``E`` the identity
    on the positions ``lin``."""
    m = len(P)
    sub = lambda e: [[P[i][j] - e * (i == j and i in lin) for j in range(m)] for i in range(m)]
    lo, hi = Fraction(0), min(P[i][i] for i in lin)
    for _ in range(SWITCHED_BISECTION_STEPS):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if _psd_ok_semi(sub(mid)) else (lo, mid)
    return lo


def _largest_shift(Q: list[list[Fraction]], Pt: list[list[Fraction]], top: Fraction):
    """The largest ``t ∈ [0, top]`` (bisection, rounded down) with ``Q − t·Pt ≽ 0``."""
    m = len(Q)
    sh = lambda t: [[Q[i][j] - t * Pt[i][j] for j in range(m)] for i in range(m)]
    lo, hi = Fraction(0), Fraction(top)
    if _psd_ok_semi(sh(hi)):
        return hi
    for _ in range(SOS_ALPHA_STEPS):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if _psd_ok_semi(sh(mid)) else (lo, mid)
    return lo


def _embed(P, zV, z2):
    """``P`` (on the monomials ``zV``) as a matrix on ``z2 ⊇ zV``, zero elsewhere."""
    pos = [z2.index(m) for m in zV]
    Pt = [[Fraction(0)] * len(z2) for _ in z2]
    for a, pa in enumerate(pos):
        for b, pb in enumerate(pos):
            Pt[pa][pb] = P[a][b]
    return Pt


def _sos_json(m):
    return [list(x) for x in m]


def _region_search(fs, n, P, const_of, s_factor, degree):
    """Largest level ``c`` for which ``const_of(c) − s·s_factor(c) = z2ᵀQ2z2`` has a solution
    (multiplier ``s = z3ᵀSz3``), by doubling then bisection; returns the exact solution at
    ``SOS_LEVEL_FRACTION`` of that level."""
    lin = [tuple(int(k == i) for k in range(n)) for i in range(n)]
    z3 = _monomials(n, 1, max(1, (degree - 2 + 1) // 2))
    z2 = _monomials(n, 1, max(1, (degree + 1) // 2))

    def solve(c):
        blocks = [
            {"z": z3, "img": lambda z, E: _padd({}, _pmul(_gram_poly(z, E), s_factor(c)), -1),
             "low": None, "margin": True, "keep": set()},
            {"z": z2, "img": lambda z, E: _padd({}, _gram_poly(z, E), -1), "low": None,
             "margin": True, "keep": set(lin)}]
        return _gram_search(blocks, const_of(c))

    c = Fraction(1)
    if solve(c) is None:
        for _ in range(SOS_LEVEL_DOUBLINGS):
            c /= 2
            if solve(c) is not None:
                break
        else:
            raise ValueError("no region of attraction found around 0")
        lo, hi = c, 2 * c
    else:
        lo, hi = c, 2 * c
        for _ in range(SOS_LEVEL_DOUBLINGS):
            if solve(hi) is None:
                break
            lo, hi = hi, 2 * hi
        else:
            raise ValueError("the region grows without bound: try sos_lyapunov_certificate "
                             "(global)")
    for _ in range(SOS_LEVEL_STEPS):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if solve(mid) is not None else (lo, mid)
    c = Fraction(lo * SOS_LEVEL_FRACTION).limit_denominator(COMMON_ROUND_DENOMINATORS[-1])
    sol = solve(c)
    while sol is None:  # rounding moved c: shrink a little more
        c = c * SOS_LEVEL_FRACTION
        sol = solve(c)
    (z3, z2), (S, Q) = sol
    return c, z3, S, z2, Q


def _quad_poly(P, n):
    lin = [tuple(int(k == i) for k in range(n)) for i in range(n)]
    return _gram_poly(lin, P), lin


def _ldl_json(M):
    L, D = _ldl_psd(M) if M else ([], [])
    return [[_rat(x) for x in row] for row in L], [_rat(x) for x in D]


def sos_region_certificate(f, alpha=None) -> dict:
    """Build a ``sos-region`` certificate (a **region of attraction**) for the polynomial
    system ``ẋ = f(x)``, ``f`` as in ``sos_lyapunov_certificate``: ``V = xᵀPx`` with
    ``AᵀP + PA = −I`` for the linearisation ``A`` (exact), then the largest level ``c`` for
    which a multiplier ``s ≥ 0`` makes ``−∇V·f − 2αV − s·(c − V)`` a sum of squares
    (``SOS_LEVEL_DOUBLINGS``, ``SOS_LEVEL_STEPS``); the certificate uses
    ``SOS_LEVEL_FRACTION`` of it and the largest exact ``α`` (or ``alpha``). Every motion that
    starts with ``V(x(0)) < c`` stays there and decays
    (``Englib.Core.Dynamics.Lyapunov.SOS``). Untrusted search; the region is an estimate from
    inside, not the whole region of attraction. ``ValueError`` when the linearisation is not
    stable or nothing is found."""
    n = len(f)
    fs = [{tuple(m): Fraction(c) for m, c in p.items() if Fraction(c) != 0} for p in f]
    if any(len(m) != n for p in fs for m in p) or any(sum(m) == 0 for p in fs for m in p):
        raise ValueError(f"exponent tuples of length n = {n}, and f(0) = 0, are required")
    P = _lyapunov_quadratic(_linear_part(fs, n), discrete=False)
    V, lin = _quad_poly(P, n)
    lie: dict = {}
    for k in range(n):
        lie = _padd(lie, _pmul(_pd(V, k), fs[k]))
    a0 = Fraction(alpha) if alpha is not None else Fraction(0)
    const_of = lambda c: _padd(_padd({}, lie, -1), V, -2 * a0)
    s_factor = lambda c: _padd({(0,) * n: c}, V, -1)
    degree = max(sum(m) for p in fs for m in p) + 1
    c, z3, S, z2, Q = _region_search(fs, n, P, const_of, s_factor, degree)
    Pt = _embed(P, lin, z2)
    a = a0
    if alpha is None:  # exact rate: Q − 2(α − a0)·P̃ ≽ 0
        a = _largest_shift(Q, Pt, Fraction(2 ** CT_SECTOR_ALPHA_DOUBLINGS)) / 2
        Q = [[Q[i][j] - 2 * a * Pt[i][j] for j in range(len(z2))] for i in range(len(z2))]
    eps = _largest_eps(P, list(range(n)))
    Q1 = [[P[i][j] - eps * (i == j) for j in range(n)] for i in range(n)]
    pj = lambda p: [{"c": _rat(v), "e": list(m)} for m, v in sorted(p.items())]
    L1, D1 = _ldl_json(Q1)
    L2, D2 = _ldl_json(Q)
    L3, D3 = _ldl_json(S)
    return {"kind": "sos-region", "f": [pj(p) for p in fs], "V": pj(V), "epsilon": _rat(eps),
            "alpha": _rat(a), "level": _rat(c), "z1": _sos_json(lin), "L1": L1, "D1": D1,
            "z2": _sos_json(z2), "L2": L2, "D2": D2, "z3": _sos_json(z3), "L3": L3, "D3": D3}


def dt_sos_lyapunov_certificate(f, degree: int = 2, region: bool = False) -> dict:
    """Build a ``dt-sos-lyapunov`` certificate for the polynomial map ``x[k+1] = f(x[k])``
    (``f`` as in ``sos_lyapunov_certificate``), checked by
    ``Englib.Core.Dynamics.Lyapunov.SOSDiscrete``.

    * ``region=False``: a **global** certificate, a polynomial ``V`` of the given even
      ``degree`` with ``V ≥ ε|x|²`` and ``ρV − V∘f`` a sum of squares (ellipsoid search for
      ``V``, then the smallest exact ``ρ``). Every motion obeys ``x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε``.
    * ``region=True``: ``V = xᵀPx`` with ``AᵀPA − P = −I`` for the linearisation ``A``
      (exact), and the largest level ``c`` with a multiplier ``s ≥ 0`` making
      ``ρV − V∘f − s·(c − V)`` a sum of squares (as in ``sos_region_certificate``). Every
      motion that starts with ``V(x[0]) ≤ c`` stays there and decays.

    Untrusted search; ``V∘f`` has degree ``degree × deg f``: keep both small. ``ValueError``
    when nothing is found (this does not prove instability)."""
    n = len(f)
    fs = [{tuple(m): Fraction(c) for m, c in p.items() if Fraction(c) != 0} for p in f]
    if any(len(m) != n for p in fs for m in p) or any(sum(m) == 0 for p in fs for m in p):
        raise ValueError(f"exponent tuples of length n = {n}, and f(0) = 0, are required")
    df = max(sum(m) for p in fs for m in p)
    pj = lambda p: [{"c": _rat(v), "e": list(m)} for m, v in sorted(p.items())]
    lin = [tuple(int(k == i) for k in range(n)) for i in range(n)]
    if region:
        P = _lyapunov_quadratic(_linear_part(fs, n), discrete=True)
        V, _ = _quad_poly(P, n)
        Vf = _pcomp(V, fs)
        c, z3, S, z2, Q = _region_search(fs, n, P, lambda c: _padd(V, Vf, -1),
                                         lambda c: _padd({(0,) * n: c}, V, -1), 2 * df)
        zV = lin
    else:
        if degree < 2 or degree % 2:
            raise ValueError("degree must be even and at least 2")
        zV = _monomials(n, 1, degree // 2)
        z2 = _monomials(n, 1, max(degree // 2, degree * df // 2))
        support = set()
        for a in range(len(zV)):
            for b in range(a, len(zV)):
                W = {tuple(x + y for x, y in zip(zV[a], zV[b])): Fraction(1)}
                support |= set(W) | set(_pcomp(W, fs))
        z2 = _sos_reduce(z2, support)
        if any(m not in z2 for m in zV):
            raise ValueError(f"no global polynomial V of degree {degree} (a monomial of V "
                             "cannot appear in the decay)")
        blocks = [
            {"z": zV, "img": lambda z, E: _padd(_gram_poly(z, E), _pcomp(_gram_poly(z, E), fs),
                                                -1),
             "low": lambda z: [[Fraction(int(i == j and z[i] in lin)) for j in range(len(z))]
                               for i in range(len(z))], "margin": False, "keep": set(lin)},
            {"z": z2, "img": lambda z, E: _padd({}, _gram_poly(z, E), -1), "low": None,
             "margin": True, "keep": set(lin), "follow": 0}]
        sol = _gram_search(blocks, {})
        if sol is None:
            raise ValueError(f"no global polynomial V of degree {degree} found (try region=True "
                             "or another degree; no certificate does not prove instability)")
        (zV, z2), (P, Q) = sol
        V = _gram_poly(zV, P)
        c, z3, S = Fraction(0), [], []
    Pt = _embed(P, zV, z2)
    t = _largest_shift(Q, Pt, Fraction(1))  # ρ = 1 − t
    Q = [[Q[i][j] - t * Pt[i][j] for j in range(len(z2))] for i in range(len(z2))]
    pos = [i for i, m in enumerate(zV) if m in lin]
    eps = _largest_eps(P, pos)
    if eps <= 0:
        raise ValueError("V is not shown to grow like |x|² (epsilon = 0)")
    Q1 = [[P[i][j] - eps * (i == j and i in pos) for j in range(len(zV))]
          for i in range(len(zV))]
    L1, D1 = _ldl_json(Q1)
    L2, D2 = _ldl_json(Q)
    L3, D3 = _ldl_json(S)
    return {"kind": "dt-sos-lyapunov", "f": [pj(p) for p in fs], "V": pj(V),
            "epsilon": _rat(eps), "rho": _rat(1 - t), "level": _rat(c), "z1": _sos_json(zV),
            "L1": L1, "D1": D1, "z2": _sos_json(z2), "L2": L2, "D2": D2, "z3": _sos_json(z3),
            "L3": L3, "D3": D3}


def dwell_time_certificate(As, dwell: int | None = None, Ps=None) -> dict:
    """Build a ``dlti-dwell-time`` certificate for ``x[k+1] = A_{s(k)} x[k]``: stability when
    the modes switch slowly enough, even when switching at every step is unstable.

    Each mode gets its own ``V_m(x) = xᵀ P_m x``: by default the solution of the Lyapunov
    equation of ``A_m / r``, for the scale ``r`` in ``DWELL_SHAPE_SCALES`` that gives the
    shortest dwell time. ``λ`` (the decay per step) and ``jump`` (the cost of a switch) are
    found by exact bisection and rounded up; the dwell time is the smallest ``τ`` with
    ``jump · λ^τ < 1``, or ``dwell`` when given (refused, with the shortest one, when too
    short). ``Ps`` supplies the shapes instead. Raises ``ValueError`` when a mode is unstable.
    """
    As = [_frac_matrix(A) for A in As]
    n = len(As[0])
    if len(As) < 2:
        raise ValueError("a dwell time needs at least two modes")
    candidates = []
    given = Ps is not None
    shapes = [[_frac_matrix(P) for P in Ps]] if given else _dwell_shapes(As)
    for Ps_r in shapes:
        d = _dwell_design(As, Ps_r)
        if d is None:
            continue
        lam, jump = d
        tau = 1
        while jump * lam ** tau >= 1 and tau <= DWELL_MAX:
            tau += 1
        if tau <= DWELL_MAX:
            candidates.append((tau, lam, jump, Ps_r))
    if not candidates:
        raise ValueError("no dwell-time certificate found (is a mode unstable?)")
    tau, lam, jump, Ps = min(candidates, key=lambda c: c[0])
    if dwell is not None:
        if jump * lam ** dwell >= 1:
            raise ValueError(f"dwell time {dwell} is too short for these shapes: the shortest "
                             f"certified is {tau} steps")
        tau = dwell
    eps = _dwell_eps(Ps, given)
    q = lambda X: [[_rat(x) for x in row] for row in X]
    T = _transpose
    modes = []
    for A, P in zip(As, Ps):
        L1, D1 = _ldl_psd([[P[i][j] - eps * (i == j) for j in range(n)] for i in range(n)])
        X = _matmul(_matmul(T(A), P), A)
        L2, D2 = _ldl_psd([[lam * P[i][j] - X[i][j] for j in range(n)] for i in range(n)])
        modes.append({"A": q(A), "P": q(P), "L1": q(L1), "D1": [_rat(x) for x in D1],
                      "L2": q(L2), "D2": [_rat(x) for x in D2]})
    return {"kind": "dlti-dwell-time", "epsilon": _rat(eps), "lambda": _rat(lam),
            "jump": _rat(jump), "dwell": tau, "modes": modes,
            "switches": _dwell_switches(Ps, jump)}


def ultimate_bound(cert: dict) -> Fraction:
    """Exact ultimate bound ``(1 + 1/η) γ / ((1 − (1 + η) ρ) ε)`` on every
    ``x[k]ᵢ²`` of a ``dlti-lyapunov`` certificate with a ``disturbance``, where
    ``γ = Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`` (the value ``englib-check`` proves)."""
    f = lambda r: read_fraction(r)
    P = [[f(x) for x in row] for row in cert["P"]]
    d = [f(x) for x in cert["disturbance"]["bound"]]
    eta, rho, eps = f(cert["disturbance"]["eta"]), f(cert["rho"]), f(cert["epsilon"])
    n = len(P)
    gamma = sum((abs(P[i][j]) * d[i] * d[j] for i in range(n) for j in range(n)), Fraction(0))
    return (1 + 1 / eta) * gamma / ((1 - (1 + eta) * rho) * eps)


def ultimate_bounds(cert: dict) -> list[Fraction]:
    """Exact ultimate bound on each ``x[k]ᵢ²``, one per state:
    ``(P⁻¹)ᵢᵢ (1 + 1/η) γ / (1 − (1 + η) ρ)``. Never larger than ``ultimate_bound``
    (``(P⁻¹)ᵢᵢ ≤ 1/ε``), often much smaller; these are the values ``englib-check``
    proves and reports as ``ultimateBounds``."""
    f = lambda r: read_fraction(r)
    P = [[f(x) for x in row] for row in cert["P"]]
    eps = f(cert["epsilon"])
    common = ultimate_bound(cert) * eps  # (1 + 1/η) γ / (1 − ρ')
    G = inverse(P)
    return [G[i][i] * common for i in range(len(P))]


def linear_system_certificate(*, K, f, v, R=None, limit=None) -> dict:
    """A ``linear-system`` certificate (matrix, vectors; R and limit optional)."""
    cert = {"kind": "linear-system", "K": [[_rat(Fraction(x)) for x in row] for row in K], "f": [_rat(Fraction(x)) for x in f], "v": [_rat(Fraction(x)) for x in v]}
    if R is not None:
        cert["R"] = [[_rat(Fraction(x)) for x in row] for row in R]
    if limit is not None:
        cert["limit"] = [_rat(Fraction(x)) for x in limit]
    return cert


def plastic_collapse_certificate(*, A, capacity, p, factor, s, v, required) -> dict:
    """A ``plastic-collapse`` certificate (equilibrium matrix, forces, load pattern, factors)."""
    return {"kind": "plastic-collapse", "A": [[_rat(Fraction(x)) for x in row] for row in A], "capacity": [_rat(Fraction(x)) for x in capacity], "p": [_rat(Fraction(x)) for x in p], "factor": _rat(Fraction(factor)), "s": [_rat(Fraction(x)) for x in s], "v": [_rat(Fraction(x)) for x in v], "required": _rat(Fraction(required))}


def lp_optimal_certificate(*, A, b, c, x, y, gap) -> dict:
    """A ``lp-optimal`` certificate (matrix, vectors, cost gap)."""
    return {"kind": "lp-optimal", "A": [[_rat(Fraction(x)) for x in row] for row in A], "b": [_rat(Fraction(x)) for x in b], "c": [_rat(Fraction(x)) for x in c], "x": [_rat(Fraction(x)) for x in x], "y": [_rat(Fraction(x)) for x in y], "gap": _rat(Fraction(gap))}


def combinations_certificate(*, effects, low, high, capacity) -> dict:
    """A ``combinations`` certificate (effects × actions, factors, capacities)."""
    return {"kind": "combinations", "effects": [[_rat(Fraction(x)) for x in row] for row in effects], "low": [_rat(Fraction(x)) for x in low], "high": [_rat(Fraction(x)) for x in high], "capacity": [_rat(Fraction(x)) for x in capacity]}


def _tree(f) -> dict:
    return f.tree if isinstance(f, Formula) else f


def _inputs(inputs) -> list:
    return [{"name": n, "lo": _rat(Fraction(lo)), "hi": _rat(Fraction(hi))} for n, lo, hi in inputs]


def robust_certificate(*, formula, inputs, low=None, high=None, split=None,
                       margins=False) -> dict:
    """A ``robust`` certificate (formula tree, input ranges, limits).

    ``split`` is how many times the checker may cut the ranges in two (default 12). With
    ``margins=True`` the checker also proves how far the result stays from the limits, how far
    each input range can grow, and how much each input changes the result."""
    cert = {"kind": "robust", "formula": _tree(formula), "inputs": _inputs(inputs)}
    if low is not None:
        cert["low"] = _rat(Fraction(low))
    if high is not None:
        cert["high"] = _rat(Fraction(high))
    if split is not None:
        cert["split"] = int(split)
    if margins:
        cert["margins"] = True
    return cert


def fault_tree_certificate(*, events, top, limit, independent=True) -> dict:
    """A ``fault-tree`` certificate. ``events`` are ``(name, lo, hi)``: each basic event and the
    range of its probability. ``top`` is the tree, built with ``event(i)``, ``all_of(...)`` (AND),
    ``any_of(...)`` (OR) and ``at_least(k, ...)``. The checker proves that the top event's
    probability is at most ``limit``. With ``independent=False`` nothing is assumed about
    dependence."""
    return {"kind": "fault-tree", "events": _inputs(events), "independent": bool(independent),
            "top": top, "limit": _rat(_frac(limit, 10**15))}


def design_code_certificate(*, rule, inputs, checks, split=None) -> dict:
    """A ``design-code`` certificate. ``rule`` is a dict with ``issuer``, ``identifier``,
    ``edition``, ``jurisdiction`` (ISO 3166 code, ``"EU"`` or ``"none"``) and ``force``
    (``"binding"``, ``"recommendation"`` or ``"standard"``). ``inputs`` are
    ``(name, lo, hi)``. ``checks`` are ``(name, clause, demand, capacity)``, with formulas built
    from ``inp``. Copy the formulas and constants from the official text, never from memory, and
    have a qualified person review the copy: the checker cannot."""
    cert = {"kind": "design-code", "rule": dict(rule), "inputs": _inputs(inputs),
            "checks": [{"name": n, "clause": c, "demand": _tree(Formula._w(d)),
                        "capacity": _tree(Formula._w(k))} for n, c, d, k in checks]}
    if split is not None:
        cert["split"] = int(split)
    return cert


def _branches(branches) -> list:
    """Branches as (a, b, g) or (a, b, g, limit) tuples, or as dicts."""
    out = []
    for b in branches:
        if isinstance(b, dict):
            out.append(b)
            continue
        d = {"a": int(b[0]), "b": int(b[1]), "g": _rat(Fraction(b[2]))}
        if len(b) > 3 and b[3] is not None:
            d["limit"] = _rat(Fraction(b[3]))
        out.append(d)
    return out


def potential_network_certificate(*, free, fixed, branches, sources, v, R=None, node_limit=None) -> dict:
    """A ``potential-network`` certificate (nodes, potentials, conductances, flows)."""
    cert = {"kind": "potential-network", "free": int(free), "fixed": [_rat(Fraction(x)) for x in fixed], "branches": _branches(branches), "sources": [_rat(Fraction(x)) for x in sources], "v": [_rat(Fraction(x)) for x in v]}
    if R is not None:
        cert["R"] = [[_rat(Fraction(x)) for x in row] for row in R]
    if node_limit is not None:
        cert["nodeLimit"] = [_rat(Fraction(x)) for x in node_limit]
    return cert


def buckling_certificate(*, K, KG, factor, trial=None, required=None, level=None, load=None,
                         displacement=None, limit=None, modes=None) -> dict:
    """A ``buckling`` certificate (stiffness matrices, load factor).

    ``level``, ``load``, ``displacement`` and ``limit`` (all four or none) add a second-order
    check: ``(K - level KG) displacement = load`` and every ``|displacement| <= limit``.
    ``modes``, claims ``(mode, lo, hi)``, says buckling factor number ``mode`` (1 is the lowest)
    lies in ``[lo, hi)``; ``buckling_brackets`` gives such claims. A claim
    ``(mode, lo, hi, shape, mac)`` also says the MAC between ``shape`` and the true buckled
    shape is at least ``mac`` (``buckling_shapes`` gives such claims)."""
    cert = {"kind": "buckling", "K": [[_rat(Fraction(x)) for x in row] for row in K], "KG": [[_rat(Fraction(x)) for x in row] for row in KG], "factor": _rat(Fraction(factor))}
    if trial is not None:
        cert["trial"] = [_rat(Fraction(x)) for x in trial]
    if required is not None:
        cert["required"] = _rat(Fraction(required))
    if level is not None:
        cert["level"] = _rat(Fraction(level))
        cert["load"] = [_rat(Fraction(x)) for x in load]
        cert["displacement"] = [_rat(Fraction(x)) for x in displacement]
        cert["limit"] = _rat(Fraction(limit))
    if modes is not None:
        cert["modes"] = []
        for m in modes:
            d = {"mode": int(m[0]), "lo": _rat(_frac(m[1], 10**12)),
                 "hi": _rat(_frac(m[2], 10**12))}
            if len(m) > 3:
                d["shape"] = [_rat(_frac(x, 10**12)) for x in m[3]]
                d["mac"] = _rat(_frac(m[4], 10**12))
            cert["modes"].append(d)
    return cert


def root_certificate(*, formula, inputs, unknown, unique=False, split=None) -> dict:
    """A ``root`` certificate (formula tree, input ranges, unknown index).

    ``unique=True`` asks the checker to prove that the root is the only one in the range.
    ``split`` (default 12) is how many times the checker may cut the ranges in half to show
    that the slope keeps one sign."""
    cert = {"kind": "root", "formula": _tree(formula), "inputs": _inputs(inputs),
            "unknown": int(unknown)}
    if unique:
        cert["unique"] = True
    if split is not None:
        cert["split"] = int(split)
    return cert


def _hermite(pts, x: float) -> float:
    """A curve table ``[[x, y, slope], ...]`` read at ``x`` (cubic Hermite), as a float."""
    xs = [float(_q(p[0])) for p in pts]
    ys = [float(_q(p[1])) for p in pts]
    ds = [float(_q(p[2])) for p in pts]
    if x <= xs[0]:
        return ys[0]
    for i in range(len(xs) - 1):
        if x <= xs[i + 1]:
            h = xs[i + 1] - xs[i]
            t = (x - xs[i]) / h
            return ((2 * t**3 - 3 * t**2 + 1) * ys[i] + (t**3 - 2 * t**2 + t) * h * ds[i]
                    + (-2 * t**3 + 3 * t**2) * ys[i + 1] + (t**3 - t**2) * h * ds[i + 1])
    return ys[-1]


def _linear(pts, x: float) -> float:
    """A table ``[[x, y], ...]`` read at ``x`` on straight lines, as a float."""
    xs = [float(_q(p[0])) for p in pts]
    ys = [float(_q(p[1])) for p in pts]
    if x <= xs[0]:
        return ys[0]
    for i in range(len(xs) - 1):
        if x <= xs[i + 1]:
            t = (x - xs[i]) / (xs[i + 1] - xs[i])
            return ys[i] + t * (ys[i + 1] - ys[i])
    return ys[-1]


def _q(r) -> Fraction:
    """A JSON fraction, in any of its forms, as a ``Fraction``."""
    return read_fraction(r)


def formula_value(f, x) -> float:
    """The value of a formula (a ``Formula`` or its JSON tree) at the inputs ``x``, in ordinary
    floating point. For producers only (solving, estimating slopes): the checker never uses it."""
    t = _tree(f)
    if "input" in t:
        return float(x[t["input"]])
    if "const" in t:
        return float(_q(t["const"]))
    op = t["op"]
    if op == "pi":
        return math.pi
    a = [formula_value(g, x) for g in t.get("args", [])]
    unary = {"neg": lambda u: -u, "sqrt": math.sqrt, "exp": math.exp, "log": math.log,
             "sin": math.sin, "cos": math.cos, "atan": math.atan, "asin": math.asin,
             "abs": abs}
    if op in unary:
        return unary[op](a[0])
    if op == "add":
        return a[0] + a[1]
    if op == "sub":
        return a[0] - a[1]
    if op == "mul":
        return a[0] * a[1]
    if op == "div":
        return a[0] / a[1]
    if op in ("min", "max"):
        return min(a) if op == "min" else max(a)
    if op == "pow":
        return a[0] ** t["n"]
    if op == "table":
        return _linear(t["points"], a[0])
    if op == "curve":
        return _hermite(t["points"], a[0])
    if op in ("table2", "curve2"):
        rows = t["rows"]
        ys = [float(_q(r["at"])) for r in rows]
        read = _linear if op == "table2" else _hermite
        vals = [read(r["points"], a[0]) for r in rows]
        y = a[1]
        if y <= ys[0]:
            return vals[0]
        for i in range(len(ys) - 1):
            if y <= ys[i + 1]:
                h = ys[i + 1] - ys[i]
                u = (y - ys[i]) / h
                if op == "table2":
                    return vals[i] + u * (vals[i + 1] - vals[i])
                d0 = _hermite(rows[i]["ySlopes"], a[0])
                d1 = _hermite(rows[i + 1]["ySlopes"], a[0])
                return ((2 * u**3 - 3 * u**2 + 1) * vals[i] + (u**3 - 2 * u**2 + u) * h * d0
                        + (-2 * u**3 + 3 * u**2) * vals[i + 1] + (u**3 - u**2) * h * d1)
        return vals[-1]
    raise ValueError(f"formula_value: unknown operation {op}")


def _solve_newton(equations, x0, p, steps: int = 100):
    """Newton's method in floating point for ``equations(x, p) = 0`` (slopes by central
    differences). Returns the solution and the slope matrix there."""
    n = len(equations)
    x = [float(v) for v in x0]

    def values(xs):
        return [formula_value(e, list(xs) + list(p)) for e in equations]

    def jac(xs):
        J = [[0.0] * n for _ in range(n)]
        for j in range(n):
            h = 1e-7 * max(1.0, abs(xs[j]))
            up, dn = list(xs), list(xs)
            up[j] += h
            dn[j] -= h
            fu, fd = values(up), values(dn)
            for i in range(n):
                J[i][j] = (fu[i] - fd[i]) / (2 * h)
        return J

    for _ in range(steps):
        J = jac(x)
        dx = _solve_float(J, [-v for v in values(x)])
        x = [a + b for a, b in zip(x, dx)]
        if max(abs(d) for d in dx) <= 1e-14 * max(1.0, max(abs(v) for v in x)):
            break
    return x, jac(x)


def _equations_box(equations, starts, params, widen, floor, digits):
    """One box: solve at the middle of the parameter ranges ``params`` and with each parameter
    at each end; the box is centred on the middle solution, its half-width ``widen`` times the
    largest move plus ``floor`` times the size. Returns the piece and each parameter's influence
    (largest move of an unknown, relative to the box)."""
    n = len(equations)
    mid = [(float(lo) + float(hi)) / 2 for lo, hi in params]
    x, J = _solve_newton(equations, starts, mid)
    moves = []
    for k, (lo, hi) in enumerate(params):
        mk = [0.0] * n
        for v in (lo, hi):
            p = list(mid)
            p[k] = float(v)
            xk, _ = _solve_newton(equations, x, p)
            mk = [max(m, abs(a - b)) for m, a, b in zip(mk, xk, x)]
        moves.append(mk)
    move = [max((mk[i] for mk in moves), default=0.0) for i in range(n)]
    den = 10 ** digits
    guess = [_frac(v, den) for v in x]
    half = [Fraction(widen * m + floor * max(1.0, abs(v))).limit_denominator(den)
            for m, v in zip(move, x)]
    piece = {"box": [[_rat(g - h), _rat(g + h)] for g, h in zip(guess, half)],
             "guess": [_rat(g) for g in guess],
             "inverse": [[_rat(_frac(v, den)) for v in row] for row in _inverse_float(J)]}
    influence = [max(mk[i] / float(h) for i, h in enumerate(half)) for mk in moves]
    return piece, influence, x


def equations_certificate(*, equations, unknowns, parameters=(), widen=2, floor=1e-9,
                          digits: int = 12, max_rounds: int = 12) -> dict:
    """An ``equations`` certificate: ``equations`` (formulas, each meaning ``= 0``) in the
    ``unknowns`` ``(name, start)`` (inputs ``0 … n − 1``), with ``parameters`` ``(name, lo, hi)``
    (the next inputs).

    Each box comes from Newton's method (see ``_equations_box``). The producer checks all boxes
    with the checker, and cuts the parameter range of each box that fails in two, along the
    parameter that moves the solution most, for at most ``max_rounds`` rounds. None of this is
    trusted: the checker proves the final certificate or says what failed."""
    n = len(equations)
    if len(unknowns) != n:
        raise ValueError("equations_certificate: as many unknowns as equations are needed")
    names = [name for name, _ in unknowns]
    pars = [(Fraction(lo), Fraction(hi)) for _, lo, hi in parameters]
    trees = [_tree(e) for e in equations]
    base = {"kind": "equations", "equations": trees, "unknowns": names,
            "parameters": _inputs(parameters)}

    def leaf_cert(ranges, piece):
        c = dict(base)
        c["parameters"] = _inputs([(name, lo, hi) for (name, _, _), (lo, hi)
                                   in zip(parameters, ranges)])
        c["pieces"] = piece
        return c

    # Each open leaf: (path in the tree, parameter ranges, starting point).
    root: dict = {}
    open_leaves = [(root, pars, [float(s) for _, s in unknowns])]
    for _ in range(max_rounds + 1):
        built = []
        for node, ranges, start in open_leaves:
            piece, influence, x = _equations_box(equations, start, ranges, widen, floor, digits)
            built.append((node, ranges, piece, influence, x))
        results = check([leaf_cert(r, pc) for _, r, pc, _, _ in built])
        open_leaves = []
        for (node, ranges, piece, influence, x), res in zip(built, results):
            if res.ok or not ranges:
                node.update(piece)
                continue
            k = max(range(len(ranges)), key=lambda j: influence[j])
            lo, hi = ranges[k]
            at = (lo + hi) / 2
            below, above = {}, {}
            node.update({"parameter": k, "at": _rat(at), "below": below, "above": above})
            r1, r2 = list(ranges), list(ranges)
            r1[k], r2[k] = (lo, at), (at, hi)
            open_leaves += [(below, r1, x), (above, r2, x)]
        if not open_leaves:
            break
    else:
        for node, ranges, start in open_leaves:
            node.update(_equations_box(equations, start, ranges, widen, floor, digits)[0])
    cert = dict(base)
    cert["pieces"] = root
    return cert


def bar_error_certificate(*, a, c=0, load, nodes, values, tol) -> dict:
    """A ``bar-error`` certificate for ``-a u'' + c u = load(x)`` on ``[0, L]``, with ``u`` fixed
    at both ends. ``load`` gives polynomial coefficients, lowest power first. ``nodes`` (from 0,
    increasing) and ``values`` are the finite element solution, joined by straight lines. The
    checker proves that every exact solution is within ``tol`` of it, everywhere on the bar."""
    def r(v):
        return _rat(_frac(v, 10**12))
    return {"kind": "bar-error", "a": r(a), "c": r(c), "load": [r(v) for v in load],
            "nodes": [r(v) for v in nodes], "values": [r(v) for v in values], "tol": r(tol)}


def mode_frequencies_certificate(*, K, M, modes) -> dict:
    """A ``mode-frequencies`` certificate: ``K`` (symmetric) and ``M``, and ``modes``
    ``(mode, lo, hi)``: frequency number ``mode`` (1 is the lowest) lies in ``[lo, hi)`` hertz.
    A claim can also be ``(mode, lo, hi, shape, mac)``: then ``mode`` must be the only one in
    the range, and the MAC between ``shape`` and the true mode is at least ``mac``.
    ``mode_brackets`` and ``mode_shapes`` give such claims."""
    def mat(A):
        return [[_rat(_frac(v, 10**12)) for v in row] for row in A]
    out = []
    for c in modes:
        d = {"mode": int(c[0]), "lo": _rat(_frac(c[1], 10**12)), "hi": _rat(_frac(c[2], 10**12))}
        if len(c) > 3:
            d["shape"] = [_rat(_frac(x, 10**12)) for x in c[3]]
            d["mac"] = _rat(_frac(c[4], 10**12))
        out.append(d)
    return {"kind": "mode-frequencies", "K": mat(K), "M": mat(M), "modes": out}


def frequency_bands_certificate(*, K, M, above=None, bands=()) -> dict:
    """A ``frequency-bands`` certificate: stiffness ``K`` and mass ``M`` (square, consistent
    units, exact or rounded to fractions), a frequency ``above`` (hertz) that every natural
    frequency must exceed, and ``bands`` ``(low, high)`` in hertz that must hold none. The checker
    needs nothing else: it computes and checks everything with exact fractions."""
    def mat(A):
        return [[_rat(_frac(v, 10**12)) for v in row] for row in A]
    cert = {"kind": "frequency-bands", "K": mat(K), "M": mat(M),
            "bands": [[_rat(_frac(a, 10**12)), _rat(_frac(b, 10**12))] for a, b in bands]}
    if above is not None:
        cert["above"] = _rat(_frac(above, 10**12))
    return cert


def trajectory_certificate(*, equations, state, times, states, start_error, radius,
                           parameters=(), low=None, high=None, coordinates=None,
                           mid_states=None, find_coordinates=False, den=10**9) -> dict:
    """A ``trajectory`` certificate: a path computed by an ODE solver, checked by the Lean checker.

    ``equations`` are formulas for ``x' = F(t, x, p)``, one per name in ``state``: inputs
    ``0 .. n-1`` are the state values, input ``n`` is the time, inputs after it the parameters
    (``(name, lo, hi)``). ``times`` and ``states`` are the solver's output; floats are rounded to
    fractions with denominator at most ``den`` (the checker proves its claim about the path it is
    given, so rounding cannot make a wrong path pass). ``start_error`` (JSON ``startError``) bounds how far the true start
    is from the first state, ``radius`` is the tube where the checker bounds how fast the equations
    change. ``low`` and ``high`` give a limit per state value (``None`` for none).

    ``coordinates=(P, Q)`` (square matrices, rows first, with ``P Q = I``) is for systems that
    swing: ``x = P w`` and ``w = Q x``, in coordinates where the swing is a turning. The checker
    proves ``P Q = I`` and measures errors there as one length.

    ``mid_states`` (one per step) is the solver's state at the middle of each step. Without
    them, the checker takes the middle from the slopes of the equations at both ends. Either way,
    each step is a cubic curve, which follows the solution much better than a line, so far fewer
    steps are needed.

    ``find_coordinates=True`` (without ``coordinates``) lets the checker find new coordinates
    itself, from the linear system near the first state, and again along the way when the
    system slowly changes."""
    cert = {"kind": "trajectory", "equations": [_tree(f) for f in equations],
            "state": list(state), "parameters": _inputs(parameters),
            "times": [_rat(_frac(t, den)) for t in times],
            "states": [[_rat(_frac(v, den)) for v in row] for row in states],
            "startError": _rat(Fraction(start_error)), "radius": _rat(Fraction(radius))}
    for key, lim in (("low", low), ("high", high)):
        if lim is not None:
            cert[key] = [None if v is None else _rat(Fraction(v)) for v in lim]
    if find_coordinates and coordinates is None:
        cert["findCoordinates"] = True
    if mid_states is not None:
        cert["midStates"] = [[_rat(_frac(v, den)) for v in row] for row in mid_states]
    if coordinates is not None:
        P, Q = coordinates
        cert["coordinates"] = {name: [[_rat(Fraction(v)) for v in row] for row in M]
                               for name, M in (("P", P), ("Q", Q))}
    return cert


def boiler_certificate(*, feed_pressure, feed_temperature, steam_pressure, steam_temperature,
                       flow, heat, tolerance) -> dict:
    """A ``boiler`` certificate: MPa, K, kg/s, kW, relative tolerance."""
    data = {"feedPressure": feed_pressure, "feedTemperature": feed_temperature,
            "steamPressure": steam_pressure, "steamTemperature": steam_temperature,
            "flow": flow, "heat": heat, "tolerance": tolerance}
    return {"kind": "boiler", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def turbine_certificate(*, in_pressure, in_temperature, out_pressure, out_temperature, flow,
                        power, tolerance) -> dict:
    """A ``turbine`` certificate: MPa, K, kg/s, kW, relative tolerance."""
    data = {"inPressure": in_pressure, "inTemperature": in_temperature,
            "outPressure": out_pressure, "outTemperature": out_temperature, "flow": flow,
            "power": power, "tolerance": tolerance}
    return {"kind": "turbine", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def wet_steam_certificate(*, temperature, dryness, enthalpy, tolerance) -> dict:
    """A ``wet-steam`` certificate: K, dryness from 0 to 1, kJ/kg, absolute tolerance in kJ/kg."""
    data = {"temperature": temperature, "dryness": dryness, "enthalpy": enthalpy,
            "tolerance": tolerance}
    return {"kind": "wet-steam", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def wet_turbine_certificate(*, in_pressure, in_temperature, out_temperature, out_dryness, flow,
                            power, tolerance) -> dict:
    """A ``wet-turbine`` certificate: MPa, K, dryness, kg/s, kW, relative tolerance."""
    data = {"inPressure": in_pressure, "inTemperature": in_temperature,
            "outTemperature": out_temperature, "outDryness": out_dryness, "flow": flow,
            "power": power, "tolerance": tolerance}
    return {"kind": "wet-turbine", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def water_certificate(phase: str, *, pressure, temperature, enthalpy, volume,
                      tolerance) -> dict:
    """A ``water`` certificate: ``phase`` is ``"liquid"`` or ``"steam"``; pressure in MPa,
    temperature in K, enthalpy in kJ/kg, volume in m³/kg, relative tolerance."""
    data = {"pressure": pressure, "temperature": temperature, "enthalpy": enthalpy,
            "volume": volume, "tolerance": tolerance}
    return {"kind": "water", "phase": phase, **{k: _rat(Fraction(x)) for k, x in data.items()}}


def controllability_certificate(A, *, B=None, C=None, states=None) -> dict:
    """A ``controllability`` certificate for ``x(k+1) = A x(k) + B u(k)``, ``y(k) = C x(k)``.
    Give ``B`` to ask whether the inputs can steer every state, ``C`` to ask whether the
    sensors can see every state (at least one). Matrices are lists of rows of numbers;
    ``states`` names the states for the messages. Englib finds the answer itself."""
    if B is None and C is None:
        raise ValueError("give B, C or both")
    def mat(M):
        return [[_rat(Fraction(x)) for x in row] for row in M]
    cert = {"kind": "controllability", "A": mat(A)}
    if states is not None:
        cert["states"] = list(states)
    if B is not None:
        cert["B"] = mat(B)
    if C is not None:
        cert["C"] = mat(C)
    return cert


def tolerance_certificate(parts, *, low, high) -> dict:
    """A ``tolerance`` certificate. ``parts`` is a list of ``(weight, nominal, tolerance)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "tolerance", "parts": [{"weight": q(w), "nominal": q(m), "tolerance": q(t)}
                                           for w, m, t in parts], "low": q(low), "high": q(high)}


@dataclass
class CheckResult:
    """Outcome of checking one certificate."""

    file: str
    ok: bool
    error: str | None = None
    nodes: int | None = None
    elements: int | None = None
    kind: str | None = None
    #: "stable", "determinate", "mechanism" (trusses) or "exponentially-stable"
    verdict: str | None = None
    #: Lyapunov certificates: the certified contraction rate, as "num/den"
    rho: str | None = None
    #: continuous-time Lyapunov certificates: the certified decay rate, "num/den"
    alpha: str | None = None
    #: pipe networks: certified energy tolerance and total supply, "num/den"
    tolerance: str | None = None
    supply: str | None = None
    #: DC power flow: power injected at the slack bus, "num/den"
    slack_injection: str | None = None
    #: natural frequencies: certified lower bound on every ω², "num/den"
    lam: str | None = None
    #: natural frequencies: Rayleigh upper bound on the smallest ω², "num/den"
    upper: str | None = None
    #: cash flows: exact NPV at the discount rate, and the IRR bracket
    npv: str | None = None
    irr_bracket: str | None = None
    #: Lyapunov with a disturbance: the proved ultimate bound on every x[k]ᵢ², "num/den"
    ultimate_bound: str | None = None
    #: what was proved (or why not), in words
    summary: str | None = None
    #: what the proof assumes and must be checked by other means
    evidence_needed: list | None = None
    #: Lyapunov: (P⁻¹)ᵢᵢ per state, so that xᵢ² ≤ (P⁻¹)ᵢᵢ V(x); "num/den" strings
    state_bound_factors: list | None = None
    #: Lyapunov with a disturbance: the proved ultimate bound on each x[k]ᵢ², "num/den"
    ultimate_bounds: list | None = None
    #: the checker's whole JSON line; with ``report=True`` it also holds "sha256" (of the
    #: certificate file), "englib" (version), "commit", "lean", "verifier" (the Lean function
    #: that checked it) and "guarantee" (the type it returned, whose proofs the verdict rests on)
    raw: dict | None = None

    @property
    def validity(self) -> str | None:
        """For a kind with measured numbers: ``"in-range"`` when the certificate's ``validity``
        block holds (the numbers lie in the span of its tests), ``"none"`` when it has no block
        (the formula is checked, but nothing says it applies here); ``None`` for the other kinds.
        A certificate outside its range is refused. See ``docs/validation.md``."""
        return (self.raw or {}).get("validity")

    @property
    def outcome(self) -> str | None:
        """For a refused certificate: ``"not-proved"`` when its evidence (multipliers, a split of
        a box, ...) does not prove its claim but better evidence may, ``"refused"`` otherwise (a
        malformed certificate, or a claim found false), ``"kind-not-in-build"`` when a custom
        build of the checker does not have its kind; ``None`` when it passes."""
        return None if self.ok else (self.raw or {}).get("outcome", "refused")


def _installed_checker() -> Path | None:
    """The compiled checker of the package ``englib-check``, if it is installed."""
    try:
        import englib_check
        return englib_check.path()
    except (ImportError, FileNotFoundError):
        return None


def _file_refs(c) -> list[str]:
    """The files that the references of a certificate (a dict) name (``Englib.Cert.Arrays``)."""
    if isinstance(c, dict):
        if "file" in c and "sha256" in c:
            return [c["file"]]
        return [f for v in c.values() for f in _file_refs(v)]
    if isinstance(c, list):
        return [f for v in c for f in _file_refs(v)]
    return []


def _copy_refs(c, src: Path, dst: Path) -> None:
    """Copy the files that the certificate ``c`` refers to from ``src`` to ``dst``."""
    for f in _file_refs(c):
        if Path(f).is_absolute() or ".." in Path(f).parts:
            continue  # the checker refuses it
        target = dst / f
        target.parent.mkdir(parents=True, exist_ok=True)
        if (src / f).exists():
            shutil.copyfile(src / f, target)


def check(certs: Sequence[dict | str | Path], checker: Path | None = None,
          timeout: float = 600, *, image: str | None = None,
          report: bool = False, base: str | Path | None = None) -> list[CheckResult]:
    """Check certificates (dicts or paths) with the Lean checker.

    The checker is ``checker`` (a path to ``englib-check``), else the container image ``image``
    or ``ENGLIB_IMAGE`` (for example ``ghcr.io/englib-community/englib-check:0.8.0``, run with
    ``docker``, or the program named by ``ENGLIB_CONTAINER_TOOL``, such as ``podman``), else the
    program in the environment variable ``ENGLIB_CHECK``, as in the other languages, else the
    compiled checker of the package ``englib-check`` when it is installed (``pip install
    "englib-cert[check]"``), else ``scripts/englib-check`` of the checkout ``ENGLIB_HOME``. With an image, nothing needs to be
    installed but the container tool: the certificates are copied to a temporary folder that the
    container reads. With ``report=True``, each result's ``raw`` also holds the SHA-256 of the
    certificate, the Englib version and commit and the Lean function and type the verdict rests
    on. Each result's ``file`` is the path given, or ``<certificate j>`` for a dict. Arrays in
    files (``{"file": ..., "sha256": ...}``, see ``array_file``) are read relative to the
    certificate's folder, for a dict ``base`` (by default the current folder).

    Raises ``RuntimeError`` on usage or environment errors (exit status 2).
    """
    image = None if checker else (image or ENGLIB_IMAGE)
    if not image:
        checker = checker or os.environ.get("ENGLIB_CHECK") or _installed_checker() or \
            ENGLIB_HOME / "scripts" / "englib-check"
        if not Path(checker).exists():
            raise RuntimeError(f"englib-check not found at {checker}: set ENGLIB_HOME to a "
                               "built Englib checkout (lake exe cache get && lake build), pass "
                               "checker=, install the compiled checker (pip install "
                               "'englib-cert[check]'), or use the container image (image= or "
                               "ENGLIB_IMAGE)")
    flag = "--report" if report else "--json"
    with tempfile.TemporaryDirectory(prefix="englib-") as tmp:
        names, paths = [], []
        for j, c in enumerate(certs):
            if isinstance(c, dict):
                names.append(f"<certificate {j}>")
                path = Path(tmp) / f"cert{j}.json"
                path.write_text(json.dumps(c))
                _copy_refs(c, Path(base or "."), Path(tmp))
            else:
                names.append(str(c))
                path = Path(c)
                if image:      # the container sees only the temporary folder
                    path = Path(tmp) / f"cert{j}-{Path(c).name}"
                    shutil.copyfile(c, path)
                    text = path.read_text()
                    if '"sha256"' in text:
                        _copy_refs(json.loads(text), Path(c).parent, Path(tmp))
            paths.append(path)
        if image:
            for d, _, fs in os.walk(tmp):
                os.chmod(d, 0o755)
                for f in fs:
                    os.chmod(Path(d) / f, 0o644)
            cmd = [CONTAINER_TOOL, "run", "--rm", "-v", f"{tmp}:/work:ro", image, flag,
                   *(p.name for p in paths)]
        else:
            cmd = [str(checker), flag, *map(str, paths)]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        except FileNotFoundError as e:
            raise RuntimeError(f"cannot run {cmd[0]}: {e}") from e
    if proc.returncode not in (0, 1):
        raise RuntimeError(f"englib-check failed: {proc.stderr.strip()}")
    results = []
    for line, name in zip(proc.stdout.splitlines(), names):
        o = json.loads(line)
        results.append(CheckResult(name, o["ok"], o.get("error"), o.get("nodes"),
                                   o.get("elements"), o.get("kind"), o.get("verdict"),
                                   o.get("rho"), o.get("alpha"), o.get("tolerance"),
                                   o.get("supply"), o.get("slackInjection"),
                                   o.get("lambda"), o.get("upper"), o.get("npv"),
                                   o.get("irrBracket"), o.get("ultimateBound"),
                                   o.get("summary"), o.get("evidenceNeeded"),
                                   o.get("stateBoundFactors"), o.get("ultimateBounds"), o))
    if len(results) != len(names):
        raise RuntimeError(f"englib-check gave {len(results)} results for {len(names)} "
                           f"certificates: {proc.stderr.strip()}")
    return results
