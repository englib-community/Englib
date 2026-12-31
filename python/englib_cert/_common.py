"""Helpers shared by the producers of several fields (exact arithmetic, matrices, the checker's
invocation). Split out of the former single __init__.py; the public names are re-exported by
englib_cert."""

from __future__ import annotations


import math
import threading
import re
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Sequence

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "compact",
    "fraction_text",
    "with_validity",
    "read_fraction",
    "BOX_GROW_DOUBLINGS",
    "BOX_GROW_STEPS",
    "BR_BISECTION_STEPS",
    "BR_DELTA",
    "BR_GAMMA_MARGIN",
    "BR_ITERATIONS",
    "BR_RESIDUAL",
    "Buckling",
    "COMMON_BOX",
    "COMMON_ENOUGH",
    "COMMON_LOG_RATIO",
    "COMMON_RHO_STEPS",
    "COMMON_ROUND_DENOMINATORS",
    "CT_CAYLEY_ALPHA",
    "CT_DELTAS",
    "CT_SECTOR_ALPHA_DOUBLINGS",
    "DCGrid",
    "DWELL_BISECTION_STEPS",
    "DWELL_MAX",
    "DWELL_SHAPE_SCALES",
    "ELLIPSOID_BISECTION_STEPS",
    "ELLIPSOID_DIGITS",
    "ELLIPSOID_KAPPA_BUMPS",
    "ELLIPSOID_LMI_ALPHA_MULTIPLES",
    "ELLIPSOID_LMI_RATES",
    "ELLIPSOID_RATE_FRACTIONS",
    "EULER_V1",
    "FR_CODE_TRAVAIL_V1",
    "Formula",
    "H2_EPSILON",
    "JOHNSON_V1",
    "Mat",
    "Member",
    "PAS_ROUND_DENOMINATORS",
    "PAS_SHORTAGES",
    "PI",
    "PI_SQ_LOWER",
    "SWITCHED_BISECTION_STEPS",
    "TrussProblem",
    "Vec",
    "_EDGES",
    "_GAUSS4",
    "_boundary_sides",
    "_br_riccati",
    "_buckle_mac_bound",
    "_cayley",
    "_ceil_sig",
    "_cell_points",
    "_cholesky_float",
    "_common_margin",
    "_congruence",
    "_count_below",
    "_dc_cert",
    "_dwell_design",
    "_dwell_eps",
    "_dwell_shapes",
    "_dwell_switches",
    "_eig_lam",
    "_eig_min_float",
    "_ellipsoid_core",
    "_ellipsoid_from",
    "_ellipsoid_lmi",
    "_ellipsoid_parts",
    "_floor_sig",
    "_frac",
    "_frac_matrix",
    "_h2_cert",
    "_inside",
    "_inverse_float",
    "_lagrange",
    "_ldl_psd",
    "_lmi_margin",
    "_mac_bound",
    "_matmul",
    "_on_edges",
    "_p2_add",
    "_p2_along",
    "_p2_antix",
    "_p2_dx",
    "_p2_dy",
    "_p2_eval",
    "_p2_intrect",
    "_p2_mul",
    "_p2_outer",
    "_p2_scale",
    "_p2_swap",
    "_parameters",
    "_pas_matrix",
    "_passivity_certificate",
    "_per_cell",
    "_plate_shape",
    "_positive_definite",
    "_project_pb",
    "_psd_ok",
    "_psd_ok_semi",
    "_q2",
    "_q2d",
    "_rat",
    "_root_up",
    "_rounded_symmetric",
    "_rref",
    "_shape_json",
    "_solve",
    "_solve_float",
    "_supply_riccati",
    "_sym_basis",
    "_sym_of",
    "_then_search",
    "_transpose",
    "acos",
    "all_of",
    "any_of",
    "asin",
    "at_least",
    "atan",
    "axial_forces",
    "buckling_brackets",
    "buckling_shapes",
    "clip",
    "clyap_exact",
    "common_lyapunov_search",
    "cos",
    "ct_h2_certificate",
    "ct_hinf_norm_estimate",
    "ct_lyapunov_certificate",
    "ct_passivity_certificate",
    "curve",
    "curve2",
    "dc_power_flow",
    "dc_power_flow_certificate",
    "dlyap_exact",
    "dlyap_switched_exact",
    "ellipsoid_contains",
    "event",
    "exp",
    "gauss_solve",
    "generator_contingencies",
    "h2_certificate",
    "hinf_norm_estimate",
    "inp",
    "input_delay_loop",
    "invariant_ellipsoid_certificate",
    "inverse",
    "irr_bracket",
    "jitter_loop",
    "largest_operating_box",
    "ldl",
    "line_flows",
    "log",
    "maximum",
    "member_utilisation",
    "minimum",
    "mode_brackets",
    "mode_shapes",
    "monotone_slopes",
    "n1_contingencies",
    "npv_exact",
    "parameter_corners",
    "passivity_certificate",
    "plate_error_certificate",
    "plate_eta2",
    "plate_fem",
    "plate_goal",
    "redispatch",
    "sin",
    "sqrt",
    "table",
    "table2",
    "tan",
    "warren_truss",
]


Vec = list[Fraction]


@dataclass
class TrussProblem:
    """A pin-jointed truss: node coordinates, elements, loads and supports."""

    coords: list[Vec]
    elements: list[tuple[int, int]]
    loads: list[Vec]
    #: ``(node, restrained_flags)``, one flag per spatial dimension.
    supports: list[tuple[int, list[bool]]] = field(default_factory=list)

    @property
    def n(self) -> int:
        return len(self.coords)

    @property
    def dim(self) -> int:
        return len(self.coords[0]) if self.coords else 0

    def restrained_dofs(self) -> list[tuple[int, int]]:
        """Distinct restrained ``(node, dof)`` pairs, in support order."""
        seen: list[tuple[int, int]] = []
        for node, flags in self.supports:
            for k, f in enumerate(flags):
                if f and (node, k) not in seen:
                    seen.append((node, k))
        return seen


def warren_truss(panels: int, load: Fraction | int = -10, height: Fraction | int = 1) -> TrussProblem:
    """Warren truss with ``panels`` panels of width 2.

    Bottom nodes ``0..panels`` at ``(2i, 0)``; top nodes ``panels+1 ..`` at
    ``(2i+1, height)``. Pinned at node 0, vertical roller at node ``panels``,
    vertical load ``load`` at every top node.
    """
    if panels < 1:
        raise ValueError("panels must be >= 1")
    F = Fraction
    bottom = [[F(2 * i), F(0)] for i in range(panels + 1)]
    top = [[F(2 * i + 1), F(height)] for i in range(panels)]
    coords = bottom + top
    t = lambda i: panels + 1 + i  # index of top node i
    elements: list[tuple[int, int]] = []
    elements += [(i, i + 1) for i in range(panels)]          # bottom chord
    elements += [(t(i), t(i + 1)) for i in range(panels - 1)]  # top chord
    for i in range(panels):                                    # diagonals
        elements += [(i, t(i)), (t(i), i + 1)]
    loads = [[F(0), F(0)] for _ in coords]
    for i in range(panels):
        loads[t(i)] = [F(0), F(load)]
    supports = [(0, [True, True]), (panels, [False, True])]
    return TrussProblem(coords, elements, loads, supports)


def gauss_solve(A: Sequence[Sequence[Fraction]], b: Sequence[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination for a square nonsingular rational system."""
    n = len(A)
    if any(len(row) != n for row in A):
        raise ValueError(f"system is {n} x {len(A[0])}: truss is not statically determinate")
    M = [list(row) + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            raise ValueError("singular system: truss is a mechanism")
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def _rat(x: Fraction | int):
    """A fraction as certificates write it: its short form (``fraction_text``)."""
    return fraction_text(x)


def with_validity(cert: dict, tests: Sequence[dict], fields: Sequence[str] | None = None,
                  conditions: dict | None = None) -> dict:
    """A copy of a certificate with the range of validity of its measured numbers.

    ``tests`` are the conditions of the tests that measured them: one dictionary per test, with
    the value that each named field had in it (the certificate's own field names, such as
    ``{"speed": 8, "slowing": 4}``). ``fields`` are the fields of the certificate that must lie
    in the span of the tests (by default the names that the tests give). The checker computes the
    range from the tests, refuses a value outside it, and for a kind with measured numbers
    refuses a block that leaves one of them out (``docs/validation.md`` lists them). Not
    every kind takes a block; the others refuse the field. A field may be a list of numbers.
    ``conditions`` states what the certificate does not contain, such as ``{"temperature": 350}``
    for an equilibrium constant: the tests then record it too, and the value must lie in their
    span (that the place of use really has it is evidence you supply).
    """
    given = set(conditions or {})
    names = list(fields) if fields is not None else [
        k for k in dict.fromkeys(k for t in tests for k in t) if k not in given]
    block = {"fields": names,
             "tests": [{k: _rat(Fraction(v)) for k, v in t.items()} for t in tests]}
    if conditions:
        block["conditions"] = {k: _rat(Fraction(v)) for k, v in conditions.items()}
    return {**cert, "validity": block}


def read_fraction(v) -> Fraction:
    """An exact fraction written in any of the three forms a certificate accepts.

    ``{"num": n, "den": d}``, a string ``"n/d"`` or ``"n"``, or a number. A number is taken as
    the decimal written: ``0.1`` is 1/10 (as the checker reads it), not the binary double
    nearest to it, so a float is converted through its shortest decimal (``repr``)."""
    if isinstance(v, dict):
        return Fraction(v["num"], v["den"])
    if isinstance(v, bool):
        raise ValueError(f"not a fraction: {v!r}")
    if isinstance(v, float):
        return Fraction(repr(v))
    if isinstance(v, (int, Fraction)):
        return Fraction(v)
    if isinstance(v, str) and re.fullmatch(r"-?[0-9]+(/[0-9]+)?", v):
        return Fraction(v)
    raise ValueError(f"not a fraction: {v!r}")


def exact_number(v) -> Fraction:
    """The exact number that a user gives to a producer: as ``read_fraction``, and also a decimal
    written as a text (``"0.68"``) and the numbers of numpy."""
    if hasattr(v, "item"):
        v = v.item()
    number = r"[-+]?([0-9]+\.?[0-9]*|\.[0-9]+)([eE][-+]?[0-9]+)?"
    if isinstance(v, str) and re.fullmatch(number, v.strip()):
        return Fraction(v.strip())
    return read_fraction(v)


def fraction_text(x: Fraction | int):
    """The short form of a fraction: an integer as an integer, a fraction with a short decimal
    form as that decimal (``0.55``, ``2e-14``: a float whose ``repr`` is exactly that decimal, so
    that ``json`` writes it and the checker reads back the same fraction), anything else as the
    string ``"n/d"`` (``"1/3"``)."""
    x = Fraction(x)
    if x.denominator == 1:
        return x.numerator
    d = float(x)
    if math.isfinite(d) and Fraction(repr(d)) == x:
        return d
    return f"{x.numerator}/{x.denominator}"


def compact(cert):
    """A copy of a certificate (or any part of one) with every ``{"num", "den"}`` object written
    in its short form (``fraction_text``): ``3`` and ``"3/4"`` instead of
    ``{"num": 3, "den": 1}`` and ``{"num": 3, "den": 4}``. The checker reads both forms alike."""
    if isinstance(cert, dict):
        if set(cert) == {"num", "den"} and all(
                isinstance(cert[k], int) and not isinstance(cert[k], bool) for k in cert) \
                and cert["den"] > 0:
            return fraction_text(read_fraction(cert))
        return {k: compact(v) for k, v in cert.items()}
    if isinstance(cert, list):
        return [compact(v) for v in cert]
    return cert


#: Rational lower bound for π² used by the Lean checker (``piSqLower``).
PI_SQ_LOWER = Fraction(9869, 1000)


@dataclass
class Member:
    """Section and material of a member (coherent units, e.g. m², Pa, m⁴)."""

    area: Fraction
    allowable_stress: Fraction
    yield_stress: Fraction
    young_modulus: Fraction
    second_moment: Fraction


#: Buckling laws known to the checker, as ``(name, version)``.
EULER_V1 = ("euler", 1)


JOHNSON_V1 = ("johnson-parabola", 1)


@dataclass(frozen=True)
class Buckling:
    """A buckling law with all its parameters (nothing is assumed by default).

    ``pi_sq`` is the rational used in place of π²; the checker rejects it
    unless it is a certified lower bound."""

    law: tuple[str, int]
    factor: Fraction
    length_factor: Fraction
    pi_sq: Fraction


def member_utilisation(p: TrussProblem, q: Sequence[Fraction], members: Sequence[Member],
                       buckling: Buckling) -> list[tuple[float, float]]:
    """Floating-point utilisations ``(strength, buckling)`` per member, under the
    laws of the certificate (buckling is ``0`` in tension). For display only:
    the checker decides exactly, and also checks the range of the law."""
    if buckling.law not in (EULER_V1, JOHNSON_V1):
        raise ValueError(f"unknown buckling law {buckling.law}")
    out = []
    for (u, v), qe, mb in zip(p.elements, q, members):
        L2 = sum((float(p.coords[v][k]) - float(p.coords[u][k])) ** 2 for k in range(p.dim))
        N = float(qe) * math.sqrt(L2)
        strength = abs(N) / float(mb.area * mb.allowable_stress)
        T = float(buckling.length_factor) ** 2 * L2
        euler = math.pi ** 2 * float(mb.young_modulus * mb.second_moment) / T
        if buckling.law == EULER_V1:
            load = euler
        else:
            squash = float(mb.area * mb.yield_stress)
            load = squash * (1 - squash / (4 * euler))
        out.append((strength, abs(N) * float(buckling.factor) / load if qe < 0 else 0.0))
    return out


def _transpose(X: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [list(col) for col in zip(*X)]


def _matmul(X: Sequence[Sequence[Fraction]], Y: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    Yt = _transpose(Y)
    return [[sum((a * b for a, b in zip(row, col)), Fraction(0)) for col in Yt] for row in X]


def _rref(X: Sequence[Sequence[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
    """Exact reduced row echelon form and pivot columns."""
    M = [list(r) for r in X]
    rows, cols = len(M), len(M[0]) if M else 0
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return M, pivots


def inverse(X: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Exact inverse of a nonsingular square matrix."""
    n = len(X)
    aug = [list(row) + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(X)]
    R, piv = _rref(aug)
    if piv[:n] != list(range(n)):
        raise ValueError("matrix is singular")
    return [row[n:] for row in R]


Mat = list[list[Fraction]]


def _frac_matrix(A: Sequence[Sequence[Fraction | int | str]]) -> Mat:
    return [[Fraction(x) for x in row] for row in A]


def dlyap_exact(A: Sequence[Sequence[Fraction]], Q: Sequence[Sequence[Fraction]] | None = None) -> Mat:
    """Exact solution ``P`` of ``Aᵀ P A − P = −Q`` (default ``Q = I``).

    Solves the ``n² × n²`` linear system with exact Gauss–Jordan elimination;
    fine for the small state dimensions of typical controllers."""
    A = _frac_matrix(A)
    n = len(A)
    Q = _frac_matrix(Q) if Q is not None else [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    idx = lambda k, l: k * n + l
    N = n * n
    M = [[Fraction(0)] * N for _ in range(N)]
    rhs = [Fraction(0)] * N
    for i in range(n):
        for j in range(n):
            row = idx(i, j)
            for k in range(n):
                for l in range(n):
                    M[row][idx(k, l)] += A[k][i] * A[l][j]
            M[row][row] -= 1
            rhs[row] = -Q[i][j]
    sol = gauss_solve(M, rhs)
    return [[sol[idx(i, j)] for j in range(n)] for i in range(n)]


def ldl(M: Sequence[Sequence[Fraction]]) -> tuple[Mat, list[Fraction]]:
    """Exact ``M = L·diag(D)·Lᵀ`` for a symmetric positive definite ``M``.

    ``L`` is unit lower triangular. Raises ``ValueError`` if a pivot is not
    positive (``M`` is not positive definite)."""
    M = _frac_matrix(M)
    n = len(M)
    L = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        D[j] = M[j][j] - sum((L[j][k] ** 2 * D[k] for k in range(j)), Fraction(0))
        if D[j] <= 0:
            raise ValueError(f"not positive definite (pivot {j} = {D[j]})")
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum((L[i][k] * L[j][k] * D[k] for k in range(j)), Fraction(0))) / D[j]
    return L, D


def input_delay_loop(A: Sequence[Sequence[Fraction | int | str]],
                     B: Sequence[Sequence[Fraction | int | str]],
                     K: Sequence[Sequence[Fraction | int | str]], d: int) -> Mat:
    """The loop ``x[k+1] = A x[k] + B K x[k−d]`` (a delay of ``d ≥ 1`` samples) as one
    matrix, for a ``dlti-lyapunov`` certificate (``Englib.StateSpace.inputDelayLoop``).

    The state is ``x`` (``n`` entries) followed by the last ``d`` commands (``m`` entries
    each; slot ``s`` reaches the plant in ``s`` steps), ``n + d·m`` in all. ``B`` is
    ``n × m`` and ``K`` is ``m × n``."""
    A, B, K = _frac_matrix(A), _frac_matrix(B), _frac_matrix(K)
    if d < 1:
        raise ValueError("the delay d must be at least 1 sample")
    n, m = len(A), len(K)
    N = n + d * m
    M = [[Fraction(0)] * N for _ in range(N)]
    for i in range(n):
        for j in range(n):
            M[i][j] = A[i][j]
        for a in range(m):
            M[i][n + a] = B[i][a]  # slot 0 reaches the plant now
    for s in range(d - 1):
        for a in range(m):
            M[n + s * m + a][n + (s + 1) * m + a] = Fraction(1)  # slots move down by one
    for a in range(m):
        for j in range(n):
            M[n + (d - 1) * m + a][j] = K[a][j]  # the new command enters the last slot
    return M


def jitter_loop(A: Sequence[Sequence[Fraction | int | str]],
                B: Sequence[Sequence[Fraction | int | str]],
                K: Sequence[Sequence[Fraction | int | str]], D: int) -> list[Mat]:
    """The loop ``x[k+1] = A x[k] + B K x[k−1−d(k)]`` whose delay may change at every step,
    between ``1`` and ``D`` samples: one matrix per delay (``Englib.StateSpace.jitterLoop``),
    for a ``dlti-switched-lyapunov`` certificate.

    The state is ``x`` (``n`` entries) followed by the last ``D`` commands (``m`` entries
    each; slot ``j`` holds ``u[k−1−j]``, ``u = K x``), ``n + D·m`` in all. Mode ``d`` (a delay
    of ``d + 1`` samples) applies slot ``d``."""
    A, B, K = _frac_matrix(A), _frac_matrix(B), _frac_matrix(K)
    if D < 1:
        raise ValueError("the largest delay D must be at least 1 sample")
    n, m = len(A), len(K)
    N = n + D * m
    modes = []
    for d in range(D):
        M = [[Fraction(0)] * N for _ in range(N)]
        for i in range(n):
            for j in range(n):
                M[i][j] = A[i][j]
            for a in range(m):
                M[i][n + d * m + a] = B[i][a]  # the command from d + 1 samples ago
        for a in range(m):
            for j in range(n):
                M[n + a][j] = K[a][j]  # the new command enters slot 0
        for t in range(D - 1):
            for a in range(m):
                M[n + (t + 1) * m + a][n + t * m + a] = Fraction(1)  # slots move up by one
        modes.append(M)
    return modes


def dlyap_switched_exact(As: Sequence[Sequence[Sequence[Fraction]]],
                         Q: Sequence[Sequence[Fraction]] | None = None) -> Mat:
    """Exact solution ``P`` of ``Σ_m A_mᵀ P A_m − P = −Q`` (default ``Q = I``).

    When ``P`` is positive definite, each ``A_mᵀ P A_m ≼ P − Q``, so ``P`` is a common
    Lyapunov matrix for every mode. This needs more than each mode being stable (the sum
    must be "stable"), so it can fail where a common ``P`` exists."""
    As = [_frac_matrix(A) for A in As]
    n = len(As[0])
    Q = _frac_matrix(Q) if Q is not None else [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    idx = lambda k, l: k * n + l
    N = n * n
    M = [[Fraction(0)] * N for _ in range(N)]
    rhs = [Fraction(0)] * N
    for i in range(n):
        for j in range(n):
            row = idx(i, j)
            for A in As:
                for k in range(n):
                    for l in range(n):
                        M[row][idx(k, l)] += A[k][i] * A[l][j]
            M[row][row] -= 1
            rhs[row] = -Q[i][j]
    sol = gauss_solve(M, rhs)
    return [[sol[idx(i, j)] for j in range(n)] for i in range(n)]


#: bisection steps used to choose ``ε`` and ``ρ`` exactly (each halves the gap)
SWITCHED_BISECTION_STEPS = 30


#: the search box of ``common_lyapunov_search``: ``I ≼ P ≼ COMMON_BOX · I`` (``P`` is only
#: defined up to scale, so the box costs nothing unless the best ``P`` is very elongated)
COMMON_BOX = 1000.0


#: bisection steps on the decay rate ``ρ`` in ``common_lyapunov_search``
COMMON_RHO_STEPS = 12


#: the margin ``s`` in ``ρP − AᵀPA ≽ sI`` at which a search stops: ample for rounding ``P`` to
#: fractions (``P ≽ I``)
COMMON_ENOUGH = 1.0


#: volume reduction of the ellipsoid method, as ``ln`` of the radius ratio: the number of
#: steps of one search is ``2 d² · COMMON_LOG_RATIO`` for ``d`` unknowns
COMMON_LOG_RATIO = math.log(1e7)


#: denominators tried, in order, to round the floating-point ``P`` found by the search
COMMON_ROUND_DENOMINATORS = (10**6, 10**4, 10**2)


def _eig_min_float(M: list[list[float]]) -> tuple[float, list[float]]:
    """Smallest eigenvalue and a unit eigenvector of a symmetric float matrix (cyclic
    Jacobi rotations; floating point, used only to guide the search)."""
    n = len(M)
    A = [row[:] for row in M]
    V = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(100):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(i + 1, n))
        if off < 1e-22 * (1 + sum(A[i][i] ** 2 for i in range(n))):
            break
        for p in range(n):
            for q in range(p + 1, n):
                if A[p][q] == 0:
                    continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1)
                sn = t * c
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * akp - sn * akq, sn * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * apk - sn * aqk, sn * apk + c * aqk
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p], V[k][q] = c * vkp - sn * vkq, sn * vkp + c * vkq
    i = min(range(n), key=lambda i: A[i][i])
    return A[i][i], [V[k][i] for k in range(n)]


def _sym_basis(n: int) -> list[list[list[float]]]:
    """The symmetric unit matrices ``E_ij`` (``i ≤ j``) of size ``n``: the coordinates of a
    symmetric matrix in the LMI searches."""
    out = []
    for i in range(n):
        for j in range(i, n):
            E = [[0.0] * n for _ in range(n)]
            E[i][j] = E[j][i] = 1.0
            out.append(E)
    return out


def _lmi_margin(d: int, lmis, center: list[float], radius: float, enough: float):
    """The ellipsoid method for linear matrix inequalities: maximise a margin ``s`` over
    ``z ∈ ℝ^d`` subject to ``F_k(z) = F_k0 + Σ_i z_i F_ki ≽ s I`` (or ``≽ 0`` for the
    inequalities given without margin). ``lmis`` is a list of ``(F0, [F_1 … F_d], margin)``
    (float matrices). A violated inequality gives a cut through an eigenvector; a feasible
    point gives a cut on ``s``. Stops when ``s ≥ enough`` or after
    ``2 D² · COMMON_LOG_RATIO`` steps (``D = d + 1``). Returns the best feasible ``(s, z)``,
    or ``None``. Floating point, untrusted: only a proposal for an exact certificate."""
    D = d + 1
    z = list(center) + [0.0]
    E = [[radius * radius * (a == b) for b in range(D)] for a in range(D)]
    best = None
    for _ in range(int(2 * D * D * COMMON_LOG_RATIO) + 1):
        g = None
        for F0, Fs, margin in lmis:
            k = len(F0)
            F = [[F0[i][j] + sum(z[t] * Fs[t][i][j] for t in range(d))
                  - (z[-1] if margin and i == j else 0.0) for j in range(k)] for i in range(k)]
            lam, v = _eig_min_float(F)
            if lam < 0:
                vFv = lambda M: sum(v[i] * M[i][j] * v[j] for i in range(k) for j in range(k))
                g = [vFv(Fi) for Fi in Fs] + [-sum(x * x for x in v) if margin else 0.0]
                break
        if g is None:  # every inequality holds: keep it, then ask for a larger margin
            if best is None or z[-1] > best[0]:
                best = (z[-1], z[:-1])
            if z[-1] >= enough:
                break
            g = [0.0] * d + [1.0]
        # keep the half g·(z' − z) ≥ 0 (central cut)
        Eg = [sum(E[p][q] * g[q] for q in range(D)) for p in range(D)]
        gEg = sum(g[p] * Eg[p] for p in range(D))
        if gEg <= 0:
            break
        bv = [x / math.sqrt(gEg) for x in Eg]
        z = [z[p] + bv[p] / (D + 1) for p in range(D)]
        f, h = D * D / (D * D - 1.0), 2.0 / (D + 1)
        E = [[f * (E[p][q] - h * bv[p] * bv[q]) for q in range(D)] for p in range(D)]
    return best


def _sym_of(z: list[float], n: int) -> list[list[float]]:
    """The symmetric ``n × n`` matrix with coordinates ``z`` in ``_sym_basis(n)``."""
    P = [[0.0] * n for _ in range(n)]
    k = 0
    for i in range(n):
        for j in range(i, n):
            P[i][j] = P[j][i] = z[k]
            k += 1
    return P


def _congruence(A: list[list[float]], E: list[list[float]], C: list[list[float]]):
    """``Aᵀ E C`` in floats."""
    rows, cols, n = len(A[0]), len(C[0]), len(E)
    EC = [[sum(E[i][k] * C[k][j] for k in range(n)) for j in range(cols)] for i in range(n)]
    return [[sum(A[k][i] * EC[k][j] for k in range(n)) for j in range(cols)] for i in range(rows)]


def _common_margin(As: list[list[list[float]]], rho: float):
    """Maximise ``s`` subject to ``I ≼ P ≼ COMMON_BOX · I`` and ``ρP − A_mᵀPA_m ≽ sI`` for
    every mode (``_lmi_margin``). Returns ``(s, P)`` or ``None``."""
    n = len(As[0])
    basis = _sym_basis(n)
    R = COMMON_BOX
    Id = [[float(i == j) for j in range(n)] for i in range(n)]
    lmis = [([[-x for x in row] for row in Id], basis, False),
            ([[R * x for x in row] for row in Id], [[[-x for x in row] for row in E]
                                                   for E in basis], False)]
    for A in As:
        lmis.append(([[0.0] * n for _ in range(n)],
                     [[[rho * E[i][j] - X[i][j] for j in range(n)] for i in range(n)]
                      for E, X in ((E, _congruence(A, E, A)) for E in basis)], True))
    center = [((R + 1) / 2 if i == j else 0.0) for i in range(n) for j in range(i, n)]
    r = _lmi_margin(len(basis), lmis, center, 2 * R * math.sqrt(len(basis) + 1),
                    COMMON_ENOUGH)
    return None if r is None else (r[0], _sym_of(r[1], n))


def common_lyapunov_search(As) -> list[list[float]] | None:
    """A common Lyapunov matrix for the modes ``A_m``, found in floating point: the
    smallest ``ρ`` (bisection, ``COMMON_RHO_STEPS``) for which the ellipsoid method finds
    ``P`` with ``I ≼ P`` and ``ρP − A_mᵀPA_m ≻ 0`` in every mode. Returns ``P`` (floats), or
    ``None`` when none is found with ``ρ < 1``.

    Untrusted and approximate: it only proposes ``P``; the producers round it to fractions
    and build an exact certificate that the checker arbitrates. Pure Python, no dependency:
    about ``2 d²·COMMON_LOG_RATIO`` steps per ``ρ`` for ``d = n(n+1)/2 + 1`` unknowns, seconds
    for a few states, minutes beyond about eight."""
    Af = [[[float(x) for x in row] for row in A] for A in As]
    lo, hi, best = 0.0, 1.0, None
    for _ in range(COMMON_RHO_STEPS):
        mid = (lo + hi) / 2 if best is not None else 1.0
        r = _common_margin(Af, mid)
        if r is not None and r[0] > 0:
            best, hi = r[1], mid
        elif best is None:
            return None
        else:
            lo = mid
    return best


def _rounded_symmetric(P: list[list[float]]) -> list[Mat]:
    """``P`` rounded to fractions with each of ``COMMON_ROUND_DENOMINATORS``, made exactly
    symmetric."""
    n = len(P)
    out = []
    for den in COMMON_ROUND_DENOMINATORS:
        Q = [[Fraction(P[i][j]).limit_denominator(den) for j in range(n)] for i in range(n)]
        out.append([[(Q[i][j] + Q[j][i]) / 2 for j in range(n)] for i in range(n)])
    return out


def _psd_ok(M: Mat) -> bool:
    try:
        ldl(M)
        return True
    except ValueError:
        return False


def parameter_corners(f, **ranges) -> list:
    """The model ``f`` at every corner of a box of parameters, for certificates that hold for
    every parameter within its bounds: ``f(**params)`` returns a matrix (or a tuple of
    matrices, such as ``(A, B)``), and ``ranges`` gives each parameter's ``(low, high)``.

    A switched certificate for the corners covers every matrix in their convex hull (Lean:
    ``SwitchedLyapunovCert.Valid.decay_of_mem_convexHull``), even when the parameters change
    at every step. The hull contains every ``f(params)`` when ``f`` is affine in the
    parameters; this is checked exactly at the centre of the box and at the middle of every
    edge, and a ``ValueError`` says so otherwise (reparametrise, for instance by ``1/m``
    instead of a mass ``m``)."""
    names = list(ranges)
    box = [(Fraction(lo), Fraction(hi)) for lo, hi in ranges.values()]
    frac = lambda v: (tuple(_frac_matrix(x) for x in v) if isinstance(v, tuple)
                      else _frac_matrix(v))
    corners, values = [], []
    for k in range(2 ** len(names)):
        point = [box[i][(k >> i) & 1] for i in range(len(names))]
        corners.append(point)
        values.append(frac(f(**dict(zip(names, point)))))

    def flat(v):
        return [x for M in (v if isinstance(v, tuple) else (v,)) for row in M for x in row]

    def mean(vs):
        fl = [flat(v) for v in vs]
        return [sum(col, Fraction(0)) / len(fl) for col in zip(*fl)]

    tests = [([(lo + hi) / 2 for lo, hi in box], values)]
    for i in range(len(names)):          # the middle of every edge along parameter i
        for k, point in enumerate(corners):
            if (k >> i) & 1 == 0:
                mid = list(point)
                mid[i] = (box[i][0] + box[i][1]) / 2
                tests.append((mid, [values[k], values[k | (1 << i)]]))
    for point, ends in tests:
        if flat(frac(f(**dict(zip(names, point))))) != mean(ends):
            shown = ", ".join(f"{n} = {float(v):.6g}" for n, v in zip(names, point))
            raise ValueError(f"the model is not affine in the parameters (at {shown} it is not "
                             "the average of the corners), so the corners' hull may miss some "
                             "parameters: reparametrise, for instance by 1/m for a mass m")
    return values


def _then_search(candidates, As, search: bool):
    """The ``candidates``, then, when ``search`` and none was used, the rounded results of
    ``common_lyapunov_search`` (computed only if needed)."""
    yield from candidates
    if search:
        Pf = common_lyapunov_search(As)
        if Pf is not None:
            yield from _rounded_symmetric(Pf)


#: scales r tried for the shapes P_m (Lyapunov equation of A_m / r, so that λ ≈ r²): a small
#: r decays fast but makes a switch costly; the r with the shortest dwell time wins
DWELL_SHAPE_SCALES = tuple(Fraction(k, 20) for k in range(2, 21))


#: in continuous time, how many times the trial rate ``α`` is doubled (from
#: ``CT_SECTOR_ALPHA_START``) before the search stops looking for a faster one
CT_SECTOR_ALPHA_DOUBLINGS = 20


def _psd_ok_semi(M: Mat) -> bool:
    try:
        _ldl_psd(M)
        return True
    except ValueError:
        return False


#: bisection steps for λ and for the cost of a switch (exact LDLᵀ at each step)
DWELL_BISECTION_STEPS = 30


#: the longest dwell time searched, in steps
DWELL_MAX = 10**4


def _dwell_design(As, Ps):
    """``(λ, jump)`` for the shapes ``Ps``: the smallest ``λ`` with
    ``λ P_m − A_mᵀ P_m A_m ≽ 0`` and the smallest ``jump`` with ``jump P_m − P_{m'} ≽ 0``,
    both found by bisection and rounded up; ``None`` when ``λ ≥ 1``."""
    n = len(As[0])
    T = _transpose
    AtPA = [_matmul(_matmul(T(A), P), A) for A, P in zip(As, Ps)]

    def lam_ok(l):
        return all(_positive_definite([[l * P[i][j] - X[i][j] for j in range(n)]
                                       for i in range(n)]) for P, X in zip(Ps, AtPA))

    def jump_ok(mu):
        return all(_positive_definite([[mu * Ps[a][i][j] - Ps[b][i][j] for j in range(n)]
                                       for i in range(n)])
                   for a in range(len(Ps)) for b in range(len(Ps)) if a != b)

    if not lam_ok(Fraction(1)):
        return None
    lo, hi = Fraction(0), Fraction(1)
    for _ in range(DWELL_BISECTION_STEPS):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if lam_ok(mid) else (mid, hi)
    lam = min(_ceil_sig(hi), Fraction(1))
    hi = Fraction(2)
    while not jump_ok(hi):
        hi *= 2
    lo = Fraction(1)
    for _ in range(DWELL_BISECTION_STEPS):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if jump_ok(mid) else (mid, hi)
    return lam, _ceil_sig(hi)


def _dwell_shapes(As):
    """The candidate shapes ``P_m``: for each scale ``r`` in ``DWELL_SHAPE_SCALES``, the
    solutions of the Lyapunov equations of ``A_m / r``, when all are positive definite."""
    shapes = []
    for r in DWELL_SHAPE_SCALES:
        try:
            Ps_r = [dlyap_exact([[a / r for a in row] for row in A]) for A in As]
        except (ZeroDivisionError, ValueError, StopIteration):
            continue
        if all(_positive_definite(P) for P in Ps_r):
            shapes.append(Ps_r)
    return shapes


def _dwell_eps(Ps, given: bool) -> Fraction:
    """An ``ε > 0`` with ``P_m − ε I ≻ 0`` for every mode: ``1/2`` for the default shapes
    (``P_m ≽ I``), otherwise the smallest diagonal entry, halved until it works."""
    n = len(Ps[0])
    eps = Fraction(1, 2) if not given else min(min(P[i][i] for i in range(n)) for P in Ps)
    while not all(_positive_definite([[P[i][j] - eps * (i == j) for j in range(n)]
                                       for i in range(n)]) for P in Ps):
        eps /= 2
    return eps


def _dwell_switches(Ps, jump: Fraction) -> list[dict]:
    """The factorisation of ``jump · P_a − P_b`` for every ordered pair of modes."""
    n = len(Ps[0])
    q = lambda X: [[_rat(x) for x in row] for row in X]
    switches = []
    for a, Pa in enumerate(Ps):
        for b, Pb in enumerate(Ps):
            if a != b:
                L, D = _ldl_psd([[jump * Pa[i][j] - Pb[i][j] for j in range(n)]
                                 for i in range(n)])
                switches.append({"from": a, "to": b, "L": q(L), "D": [_rat(x) for x in D]})
    return switches


#: doubling steps, bisection steps on γ, and the relative margin added to the γ found
BR_ITERATIONS, BR_BISECTION_STEPS, BR_GAMMA_MARGIN = 100, 30, 1e-3


#: the strict margin δ in the Riccati equation (P − AᵀPA − CᵀC − … = δ I), so that the
#: rounded certificate stays positive definite
BR_DELTA = 1e-6


#: largest accepted relative residual of the floating-point Riccati solution
BR_RESIDUAL = 1e-9


def _br_riccati(A, B, C, D, g2: float, delta: float = BR_DELTA):
    """The storage matrix ``P`` of the bounded-real lemma for ``γ² = g2``, in floating point:
    ``_supply_riccati`` with the supply ``γ² |w|² − |C x + D w|²``. ``None`` when it fails
    (then ``γ`` is too small)."""
    f = lambda X: [[float(v) for v in row] for row in X]
    A, B, C, D = f(A), f(B), f(C), f(D)
    T = _transpose
    CtC, CtD, DtD = _matmul(T(C), C), _matmul(T(C), D), _matmul(T(D), D)
    m = len(B[0])
    return _supply_riccati(A, B, [[-v for v in row] for row in CtC],
                           [[-v for v in row] for row in CtD],
                           [[g2 * (i == j) - v for j, v in enumerate(row)]
                            for i, row in enumerate(DtD)], delta)


def _supply_riccati(A, B, Qh, Sh, Rh, delta: float = BR_DELTA):
    """A storage matrix ``P`` for the quadratic supply ``s(x, w) = xᵀQ̂x + 2xᵀŜw + wᵀR̂w`` of
    ``x[k+1] = A x + B w``, in floating point: the stabilising solution of
    ``P = AᵀPA + Q + X R⁻¹ Xᵀ``, ``X = AᵀPB − Ŝ``, ``R = R̂ − BᵀPB``, ``Q = −Q̂ + δI``, by
    the structure-preserving doubling algorithm (quadratic convergence), so that
    ``V(x⁺) − V(x) ≤ s(x, w) − δ|x|²``. ``None`` when it fails or the result does not satisfy
    ``R ≻ 0`` and ``P ≻ 0``."""
    import math
    n = len(A)
    f = lambda X: [[float(v) for v in row] for row in X]
    A, B, Qh, Sh, Rh = f(A), f(B), f(Qh), f(Sh), f(Rh)
    I = [[float(i == j) for j in range(n)] for i in range(n)]
    add = lambda X, Y: [[u + v for u, v in zip(r, q)] for r, q in zip(X, Y)]
    sub = lambda X, Y: [[u - v for u, v in zip(r, q)] for r, q in zip(X, Y)]
    T = _transpose
    # standard form with Rbar = −R̂ and cross term S = −Ŝ
    Rb = [[-v for v in row] for row in Rh]
    try:
        Rbi = _inverse_float(Rb)
    except ValueError:
        return None
    S = [[-v for v in row] for row in Sh]
    Q = add([[-v for v in row] for row in Qh], [[delta * v for v in row] for row in I])
    Ak = sub(A, _matmul(_matmul(B, Rbi), T(S)))
    Gk = _matmul(_matmul(B, Rbi), T(B))
    Hk = sub(Q, _matmul(_matmul(S, Rbi), T(S)))
    for _ in range(BR_ITERATIONS):
        try:
            W = _inverse_float(add(I, _matmul(Gk, Hk)))
        except ValueError:
            return None
        AW = _matmul(Ak, W)
        An = _matmul(AW, Ak)
        Gn = add(Gk, _matmul(_matmul(AW, Gk), T(Ak)))
        Hn = add(Hk, _matmul(_matmul(T(Ak), Hk), _matmul(W, Ak)))
        size = max(abs(v) for row in Hn for v in row)
        if not math.isfinite(size) or size > 1e12:
            return None
        done = max(abs(Hn[i][j] - Hk[i][j]) for i in range(n) for j in range(n)) <= 1e-13 * size
        Ak, Gk, Hk = An, Gn, Hn
        if done:
            break
    else:
        return None
    P = [[(Hk[i][j] + Hk[j][i]) / 2 for j in range(n)] for i in range(n)]
    BtPB = _matmul(_matmul(T(B), P), B)
    R = sub(Rh, BtPB)
    try:
        _cholesky_float(R)
        _cholesky_float(P)
        Ri = _inverse_float(R)
    except ValueError:
        return None
    # the doubling may stall without solving the equation: check the residual
    X = add(_matmul(_matmul(T(A), P), B), S)
    res = sub(add(add(_matmul(_matmul(T(A), P), A), Q), _matmul(_matmul(X, Ri), T(X))), P)
    size = max(abs(v) for row in P for v in row)
    if max(abs(v) for row in res for v in row) > BR_RESIDUAL * size:
        return None
    return P


def _cholesky_float(M):
    """Raise ``ValueError`` unless the symmetric float matrix ``M`` is positive definite."""
    n = len(M)
    L = [[0.0] * n for _ in range(n)]
    for j in range(n):
        d = M[j][j] - sum(L[j][k] ** 2 for k in range(j))
        if d <= 0:
            raise ValueError("not positive definite")
        L[j][j] = d ** 0.5
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] for k in range(j))) / L[j][j]
    return L


def hinf_norm_estimate(A, B, C, D) -> float:
    """Floating-point estimate of the smallest ``γ`` for which the bounded-real Riccati
    iteration settles (bisection), i.e. of the ``H∞`` norm. Display and search only."""
    lo, hi = 0.0, 1.0
    while _br_riccati(A, B, C, D, hi * hi) is None:
        hi *= 2
        if hi > 1e9:
            raise ValueError("no finite gain found (is A unstable?)")
    for _ in range(BR_BISECTION_STEPS):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if _br_riccati(A, B, C, D, mid * mid) is not None else (mid, hi)
    return hi


#: the pole ``α`` of the Cayley (bilinear) transform ``s = α (z − 1)/(z + 1)`` used to map a
#: continuous system to a discrete one with the same ``H∞`` norm and storage matrix
CT_CAYLEY_ALPHA = 1.0


#: strict margins tried, in order, until the rounded continuous certificate factorises
CT_DELTAS = (1e-6, 1e-4, 1e-3, 1e-2)


def _cayley(A, B, C, D, alpha: float = CT_CAYLEY_ALPHA):
    """Floating-point discrete system with the same ``H∞`` norm as ``ẋ = A x + B w``,
    ``z = C x + D w``: ``Ad = (αI + A)(αI − A)⁻¹``, ``Bd = √(2α)(αI − A)⁻¹B``,
    ``Cd = √(2α) C (αI − A)⁻¹``, ``Dd = D + C (αI − A)⁻¹ B``. Its bounded-real storage
    matrix also proves the continuous inequality, up to rounding."""
    import math
    n = len(A)
    f = lambda X: [[float(v) for v in row] for row in X]
    A, B, C, D = f(A), f(B), f(C), f(D)
    Fm = _inverse_float([[alpha * (i == j) - A[i][j] for j in range(n)] for i in range(n)])
    Ad = _matmul([[alpha * (i == j) + A[i][j] for j in range(n)] for i in range(n)], Fm)
    r = math.sqrt(2 * alpha)
    Bd = [[r * v for v in row] for row in _matmul(Fm, B)]
    Cd = [[r * v for v in row] for row in _matmul(C, Fm)]
    CFB = _matmul(_matmul(C, Fm), B)
    Dd = [[D[i][j] + CFB[i][j] for j in range(len(D[0]))] for i in range(len(D))]
    return Ad, Bd, Cd, Dd


def ct_hinf_norm_estimate(A, B, C, D) -> float:
    """Floating-point estimate of the ``H∞`` norm of ``ẋ = A x + B w``, ``z = C x + D w``
    (through the Cayley transform). Display and search only."""
    return hinf_norm_estimate(*_cayley(A, B, C, D))


#: the strict margin ``ε`` of the ``H₂`` producers: ``P`` solves the Lyapunov equation with
#: ``CᵀC + εI``, so the ``H₂`` matrix is ``εI`` (positive definite) and ``ν`` exceeds the
#: exact squared norm by ``ε`` times a trace of the controllability Gramian
H2_EPSILON = Fraction(1, 10**6)


def _h2_cert(kind, A, B, C, D, P, M):
    """Assemble an ``H₂`` certificate; ``ν`` is the exact trace ``trace(BᵀPB + DᵀD)``."""
    m = len(B[0])
    BtPB = _matmul(_matmul(_transpose(B), P), B)
    DtD = _matmul(_transpose(D), D)
    nu = sum((BtPB[j][j] + DtD[j][j] for j in range(m)), Fraction(0))
    try:
        L0, D0 = ldl(P)
        LM, DM = ldl(M)
    except ValueError:
        raise ValueError("no H2 certificate: P is not positive definite (is A unstable?)") \
            from None
    q = lambda X: [[_rat(x) for x in row] for row in X]
    return {"kind": kind, "A": q(A), "B": q(B), "C": q(C), "D": q(D), "P": q(P),
            "nu": _rat(nu), "L0": q(L0), "D0": [_rat(x) for x in D0], "LM": q(LM),
            "DM": [_rat(x) for x in DM]}


def h2_certificate(A, B, C, D, eps: Fraction = H2_EPSILON) -> dict:
    """Build a ``dlti-h2`` certificate: the squared ``H₂`` norm of ``x[k+1] = A x + B w``,
    ``z = C x + D w`` (the total energy of the impulse responses) is at most ``ν``.

    ``P`` solves ``P − AᵀPA = CᵀC + εI`` exactly (``dlyap_exact``), so the certificate is
    exact; ``ν = trace(BᵀPB + DᵀD)``. Raises ``ValueError`` when ``A`` is not stable."""
    A, B, C, D = (_frac_matrix(X) for X in (A, B, C, D))
    n = len(A)
    eps = Fraction(eps)
    CtC = _matmul(_transpose(C), C)
    Q = [[CtC[i][j] + eps * (i == j) for j in range(n)] for i in range(n)]
    P = dlyap_exact(A, Q)
    M = [[eps * (i == j) for j in range(n)] for i in range(n)]
    return _h2_cert("dlti-h2", A, B, C, D, P, M)


def ct_h2_certificate(A, B, C, eps: Fraction = H2_EPSILON) -> dict:
    """Build a ``ctlti-h2`` certificate: the squared ``H₂`` norm of ``ẋ = A x + B w``,
    ``z = C x`` (the total energy of the impulse responses) is at most ``ν``.

    ``P`` solves ``AᵀP + PA = −(CᵀC + εI)`` exactly (``clyap_exact``); ``D`` is zero (with a
    direct feedthrough the continuous ``H₂`` norm is infinite). Raises ``ValueError`` when
    ``A`` is not stable."""
    A, B, C = (_frac_matrix(X) for X in (A, B, C))
    n, m, p = len(A), len(B[0]), len(C)
    eps = Fraction(eps)
    CtC = _matmul(_transpose(C), C)
    Q = [[CtC[i][j] + eps * (i == j) for j in range(n)] for i in range(n)]
    P = clyap_exact(A, Q)
    M = [[eps * (i == j) for j in range(n)] for i in range(n)]
    D = [[Fraction(0)] * m for _ in range(p)]
    return _h2_cert("ctlti-h2", A, B, C, D, P, M)


#: small shortages ``ε`` subtracted from ``ν`` in the floating-point solve only, so that it
#: stays regular when the system has no margin to spare; the exact check never uses them
PAS_SHORTAGES = (0.0, 1e-8, 1e-6, 1e-4)


#: denominators tried, in order, to round the floating-point ``P``: fine rounding keeps a
#: strict margin, coarse rounding recovers an exact storage that is unique (with ``D = 0``
#: and damping on few states, ``P B = Cᵀ`` and a singular dissipation leave no slack, and
#: simple rational data often have a simple rational ``P``, such as the physical energy)
PAS_ROUND_DENOMINATORS = (10**9, 10**6, 10**4, 10**2)


def _ldl_psd(M: Mat) -> tuple[Mat, list[Fraction]]:
    """Exact ``M = L·diag(D)·Lᵀ`` with ``D ≥ 0`` for a symmetric positive *semi*definite
    ``M``: a zero pivot is accepted when the rest of its column is zero too. Raises
    ``ValueError`` otherwise."""
    n = len(M)
    L = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        D[j] = M[j][j] - sum((L[j][k] ** 2 * D[k] for k in range(j)), Fraction(0))
        if D[j] < 0:
            raise ValueError(f"not positive semidefinite (pivot {j} = {D[j]})")
        for i in range(j + 1, n):
            r = M[i][j] - sum((L[i][k] * L[j][k] * D[k] for k in range(j)), Fraction(0))
            if D[j] == 0:
                if r != 0:
                    raise ValueError(f"not positive semidefinite (zero pivot {j})")
            else:
                L[i][j] = r / D[j]
    return L, D


def _pas_matrix(A, B, C, D, P, nu, rho, continuous: bool):
    """Exact passivity matrix ``[[S − ρCᵀC, Cᵀ − X − ρCᵀD], [·, D + Dᵀ − Y − νI − ρDᵀD]]``
    with ``S = P − AᵀPA``, ``X = AᵀPB``, ``Y = BᵀPB`` (discrete) or ``S = −(AᵀP + PA)``,
    ``X = PB``, ``Y = 0`` (continuous)."""
    n, m = len(A), len(B[0])
    T = _transpose
    if continuous:
        AtP, PA = _matmul(T(A), P), _matmul(P, A)
        S = [[-(AtP[i][j] + PA[i][j]) for j in range(n)] for i in range(n)]
        X = _matmul(P, B)
        Y = [[Fraction(0)] * m for _ in range(m)]
    else:
        AtPA = _matmul(_matmul(T(A), P), A)
        S = [[P[i][j] - AtPA[i][j] for j in range(n)] for i in range(n)]
        X = _matmul(_matmul(T(A), P), B)
        Y = _matmul(_matmul(T(B), P), B)
    CtC, CtD, DtD = _matmul(T(C), C), _matmul(T(C), D), _matmul(T(D), D)
    TL = [[S[i][j] - rho * CtC[i][j] for j in range(n)] for i in range(n)]
    TR = [[C[j][i] - X[i][j] - rho * CtD[i][j] for j in range(m)] for i in range(n)]
    BR = [[D[i][j] + D[j][i] - Y[i][j] - nu * (i == j) - rho * DtD[i][j] for j in range(m)]
          for i in range(m)]
    return [TL[i] + TR[i] for i in range(n)] + [T(TR)[i] + BR[i] for i in range(m)]


def _project_pb(P, B, C):
    """The symmetric matrix nearest to ``P`` with ``P B = Cᵀ`` exactly (when ``BᵀB`` is
    invertible and ``C B`` symmetric): a passive system with a singular ``D + Dᵀ − νI``
    needs that equality. ``None`` when it does not exist."""
    T = _transpose
    n = len(P)
    try:
        Gi = inverse(_matmul(T(B), B))
    except (ValueError, ZeroDivisionError):
        return None
    E = [[C[j][i] - v for j, v in enumerate(row)] for i, row in enumerate(_matmul(P, B))]
    K = _matmul(B, Gi)                                   # B (BᵀB)⁻¹
    BtE = _matmul(T(B), E)
    if any(BtE[i][j] != BtE[j][i] for i in range(len(BtE)) for j in range(len(BtE))):
        return None
    D1 = _matmul(E, T(K))
    D2 = _matmul(_matmul(K, BtE), T(K))
    return [[P[i][j] + D1[i][j] + D1[j][i] - D2[i][j] for j in range(n)] for i in range(n)]


def _passivity_certificate(kind, A, B, C, D, nu, rho, P, continuous):
    A, B, C, D = (_frac_matrix(X) for X in (A, B, C, D))
    n, m = len(A), len(B[0])
    if len(C) != m or len(D) != m or any(len(r) != m for r in D):
        raise ValueError("passivity needs as many outputs as inputs (C is m x n, D is m x m)")
    nu, rho = Fraction(nu), Fraction(rho)
    q = lambda X: [[_rat(x) for x in row] for row in X]

    def attempt(P):
        P = [[(P[i][j] + P[j][i]) / 2 for j in range(n)] for i in range(n)]
        for cand in (P, _project_pb(P, B, C)):
            if cand is None:
                continue
            try:
                L0, D0 = _ldl_psd(cand)
                LM, DM = _ldl_psd(_pas_matrix(A, B, C, D, cand, nu, rho, continuous))
            except ValueError:
                continue
            return {"kind": kind, "A": q(A), "B": q(B), "C": q(C), "D": q(D), "P": q(cand),
                    "nu": _rat(nu), "rho": _rat(rho), "L0": q(L0), "D0": [_rat(x) for x in D0],
                    "LM": q(LM), "DM": [_rat(x) for x in DM]}
        return None

    if P is not None:
        cert = attempt(_frac_matrix(P))
        if cert is None:
            raise ValueError("the supplied P does not prove passivity with these excesses")
        return cert
    Af, Bf, Cf, Df = _cayley(A, B, C, D) if continuous else (
        [[float(v) for v in row] for row in X] for X in (A, B, C, D))
    T = _transpose
    CtC, CtD, DtD = _matmul(T(Cf), Cf), _matmul(T(Cf), Df), _matmul(T(Df), Df)
    r = float(rho)
    Qh = [[-r * v for v in row] for row in CtC]
    Sh = [[Cf[j][i] - r * CtD[i][j] for j in range(m)] for i in range(n)]
    for eps in PAS_SHORTAGES:
        nus = float(nu) - eps
        Rh = [[Df[i][j] + Df[j][i] - nus * (i == j) - r * DtD[i][j] for j in range(m)]
              for i in range(m)]
        for delta in CT_DELTAS:
            Pf = _supply_riccati(Af, Bf, Qh, Sh, Rh, delta)
            if Pf is None:
                continue
            for den in PAS_ROUND_DENOMINATORS:
                cert = attempt([[Fraction(v).limit_denominator(den) for v in row]
                                for row in Pf])
                if cert is not None:
                    return cert
    raise ValueError(f"no passivity certificate with nu = {nu}, rho = {rho} "
                     "(try smaller excesses, or supply P)")


def passivity_certificate(A, B, C, D, nu=0, rho=0, P=None) -> dict:
    """Build a ``dlti-passivity`` certificate: ``x[k+1] = A x + B w``, ``z = C x + D w`` (as
    many outputs as inputs) is passive with input excess ``ν`` and output excess ``ρ``:
    from rest, ``ν Σ|w|² + ρ Σ|z|² ≤ 2 Σ w·z``.

    ``P`` comes from a floating-point Riccati solver for the passivity supply
    (``_supply_riccati``, ``PAS_SHORTAGES``, ``CT_DELTAS``), rounded to fractions (``PAS_ROUND_DENOMINATORS``); both factorisations are then
    computed exactly, so the checker never trusts the floats. You may supply ``P`` instead
    (for example the physical energy). A discrete passive system needs ``D + Dᵀ`` large
    enough: with ``D = 0`` only ``ν ≤ 0`` and ``BᵀPB = 0`` are possible. Raises
    ``ValueError`` when no certificate is found."""
    return _passivity_certificate("dlti-passivity", A, B, C, D, nu, rho, P, False)


def ct_passivity_certificate(A, B, C, D, nu=0, rho=0, P=None) -> dict:
    """Build a ``ctlti-passivity`` certificate: ``ẋ = A x + B w``, ``z = C x + D w`` (as many
    outputs as inputs) is passive with input excess ``ν`` and output excess ``ρ``: from rest,
    ``ν ∫|w|² + ρ ∫|z|² ≤ 2 ∫ w·z``.

    As ``passivity_certificate``, through the Cayley transform (``_cayley``). With ``D = 0``
    (a force driving a mechanism, measured by its velocity) the exact ``P`` must satisfy
    ``P B = Cᵀ``: the rounded ``P`` is projected onto that equality (``_project_pb``)
    before the exact check. You may supply ``P`` instead (for example the physical energy,
    ``diag(k, m)`` for a spring ``k`` and a mass ``m``). Supplying it is the way when the
    system has no margin to spare (damping on a few states only, several modes): the
    floating-point solve then converges too slowly to round onto the exact storage."""
    return _passivity_certificate("ctlti-passivity", A, B, C, D, nu, rho, P, True)


def clyap_exact(A: Sequence[Sequence[Fraction]], Q: Sequence[Sequence[Fraction]] | None = None) -> Mat:
    """Exact solution ``P`` of ``Aᵀ P + P A = −Q`` (default ``Q = I``).

    Solves the ``n² × n²`` linear system with exact Gauss–Jordan elimination.
    Raises ``ValueError`` if the system is singular (``A`` has eigenvalues
    ``λ, μ`` with ``λ + μ = 0``, e.g. on the imaginary axis)."""
    A = _frac_matrix(A)
    n = len(A)
    Q = _frac_matrix(Q) if Q is not None else [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    idx = lambda k, l: k * n + l
    N = n * n
    M = [[Fraction(0)] * N for _ in range(N)]
    rhs = [Fraction(0)] * N
    for i in range(n):
        for j in range(n):
            row = idx(i, j)
            for k in range(n):
                M[row][idx(k, j)] += A[k][i]   # (Aᵀ P)_ij = Σ_k A_ki P_kj
                M[row][idx(i, k)] += A[k][j]   # (P A)_ij  = Σ_k P_ik A_kj
            rhs[row] = -Q[i][j]
    try:
        sol = gauss_solve(M, rhs)
    except (ZeroDivisionError, ValueError, StopIteration):
        raise ValueError("Lyapunov equation is singular: no certificate (is A unstable?)") from None
    return [[sol[idx(i, j)] for j in range(n)] for i in range(n)]


def ct_lyapunov_certificate(A: Sequence[Sequence[Fraction | int | str]],
                            P: Sequence[Sequence[Fraction]] | None = None,
                            eps: Fraction | None = None, alpha: Fraction | None = None,
                            Q: Sequence[Sequence[Fraction]] | None = None,
                            maximize_alpha: bool = False, digits: int = 4) -> dict:
    """Build a ``ctlti-lyapunov`` certificate for ``ẋ = A x``.

    By default ``P`` solves ``AᵀP + PA = −Q`` exactly (``Q = I`` unless given);
    then ``ε = 1/(2·trace P⁻¹)`` (at most half the smallest eigenvalue of ``P``),
    and for ``Q = I`` the rate ``α = 1/(4·trace P)`` always works when ``A`` is
    Hurwitz. With ``maximize_alpha=True``, ``α`` is the
    largest value (rounded down to ``digits`` significant digits) for which
    ``Q − 2αP`` is positive definite, found by bisection with exact ``LDLᵀ``
    factorisations. A well-scaled ``Q`` (e.g. an energy weighting) gives much
    sharper rates. ``P``, ``ε`` and ``α`` can be supplied instead. Raises
    ``ValueError`` when no certificate is found (e.g. ``A`` unstable).
    """
    A = _frac_matrix(A)
    n = len(A)
    P = _frac_matrix(P) if P is not None else clyap_exact(A, Q)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    if alpha is None and maximize_alpha:
        At = _transpose(A)
        AtP, PA = _matmul(At, P), _matmul(P, A)
        Qeff = [[-(AtP[i][j] + PA[i][j]) for j in range(n)] for i in range(n)]
        shifted = lambda a: [[Qeff[i][j] - 2 * a * P[i][j] for j in range(n)] for i in range(n)]
        if not _positive_definite(Qeff):
            raise ValueError("-(AᵀP + PA) is not positive definite: no certificate (is A unstable?)")
        lo, hi = Fraction(0), min(Qeff[i][i] / (2 * P[i][i]) for i in range(n) if P[i][i] > 0)
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if _positive_definite(shifted(mid)) else (lo, mid)
        if lo == 0:
            raise ValueError("no positive decay rate: no certificate")
        e = math.floor(math.log10(lo)) - digits + 1
        alpha = Fraction(math.floor(lo / Fraction(10) ** e)) * Fraction(10) ** e
    if eps is None or alpha is None:
        try:
            Pinv = inverse(P)
        except (ZeroDivisionError, ValueError, StopIteration):
            raise ValueError("P is singular: no certificate (is A unstable?)") from None
        tr, tr_inv = (sum((X[i][i] for i in range(n)), Fraction(0)) for X in (P, Pinv))
        if tr <= 0 or tr_inv <= 0:
            raise ValueError("P is not positive definite: no certificate (is A unstable?)")
        eps = eps if eps is not None else 1 / (2 * tr_inv)
        alpha = alpha if alpha is not None else 1 / (4 * tr)
    eps, alpha = Fraction(eps), Fraction(alpha)
    M1 = [[P[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)]
    At = _transpose(A)
    AtP, PA = _matmul(At, P), _matmul(P, A)
    M2 = [[-(AtP[i][j] + PA[i][j]) - 2 * alpha * P[i][j] for j in range(n)] for i in range(n)]
    try:
        L1, D1 = ldl(M1)
        L2, D2 = ldl(M2)
    except ValueError as e:
        raise ValueError(f"no Lyapunov certificate with these parameters: {e}") from None
    m = lambda X: [[_rat(x) for x in row] for row in X]
    return {
        "kind": "ctlti-lyapunov",
        "A": m(A), "P": m(P), "epsilon": _rat(eps), "alpha": _rat(alpha),
        "L1": m(L1), "D1": [_rat(x) for x in D1],
        "L2": m(L2), "D2": [_rat(x) for x in D2],
    }


#: fractions of the largest decay rate tried; the one that tolerates the largest disturbance
#: wins (a faster decay leaves more room for the disturbance, but makes kappa larger)
ELLIPSOID_RATE_FRACTIONS = (Fraction(1, 8), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4),
                            Fraction(7, 8))


#: bisection steps for the largest decay rate (exact LDLᵀ at each step)
ELLIPSOID_BISECTION_STEPS = 30


#: significant digits kept when kappa and the scale of P are rounded up
ELLIPSOID_DIGITS = 6


def _ceil_sig(x: Fraction, digits: int = ELLIPSOID_DIGITS) -> Fraction:
    """The smallest number with ``digits`` significant digits that is ``>= x > 0``."""
    e = math.floor(math.log10(x)) - digits + 1
    step = Fraction(10) ** e
    return -((-x) // step) * step


def _floor_sig(x: Fraction, digits: int = ELLIPSOID_DIGITS) -> Fraction:
    """The largest number with ``digits`` significant digits that is ``<= x``, for ``x > 0``."""
    e = math.floor(math.log10(x)) - digits + 1
    step = Fraction(10) ** e
    return (x // step) * step


def _ellipsoid_parts(A, B, P0, continuous):
    """``Q₀`` (the dissipation of ``P₀``) and the blocks needed for the invariance matrix."""
    T = _transpose
    n = len(A)
    if continuous:
        AtP, PA = _matmul(T(A), P0), _matmul(P0, A)
        Q0 = [[-(AtP[i][j] + PA[i][j]) for j in range(n)] for i in range(n)]
        X = _matmul(P0, B)                                   # P B
        Y = [[Fraction(0)] * len(B[0]) for _ in B[0]]
    else:
        AtPA = _matmul(_matmul(T(A), P0), A)
        Q0 = [[P0[i][j] - AtPA[i][j] for j in range(n)] for i in range(n)]
        X = _matmul(_matmul(T(A), P0), B)                    # Aᵀ P B
        Y = _matmul(_matmul(T(B), P0), B)                    # Bᵀ P B
    return Q0, X, Y


#: bisection steps on the size of the box in ``largest_operating_box`` (relative precision
#: ``2⁻ᵏ``), and the most doublings tried to find a box that fails
BOX_GROW_STEPS, BOX_GROW_DOUBLINGS = 8, 20


def largest_operating_box(A, B=None, limits=(), mu=0, corners=(), continuous=False):
    """The largest box of the given proportions that a safe operating region can contain:
    the largest factor ``t`` (bisection, ``BOX_GROW_STEPS``) for which
    ``invariant_ellipsoid_certificate`` finds an ellipsoid containing every ``t · corner``.
    Returns ``(t, certificate)``; the certificate's ``starts`` are the scaled corners, so the
    checker proves the limits from the whole scaled box.

    ``t`` is the largest the search finds, not a proof that no larger box can be certified:
    the search tries a grid of rates and one shape per rate. Raises ``ValueError`` when not
    even a tiny box fits (an unstable loop, or a disturbance too large for the limits)."""
    corners = [[Fraction(v) for v in c0] for c0 in corners]
    if not corners:
        raise ValueError("give the corners of the box (or any points) to scale")

    def attempt(t):
        try:
            return invariant_ellipsoid_certificate(A, B, limits, mu, continuous=continuous,
                                                   starts=[[t * v for v in c0]
                                                           for c0 in corners])
        except ValueError:
            return None

    lo, hi, best = Fraction(0), Fraction(1), None
    for _ in range(BOX_GROW_DOUBLINGS):
        c = attempt(hi)
        if c is None:
            break
        lo, best, hi = hi, c, hi * 2
    else:
        raise ValueError("the box can grow without bound (are the limits too loose?)")
    if best is None:
        hi = Fraction(1)
        for _ in range(BOX_GROW_DOUBLINGS):
            lo = hi / 2
            c = attempt(lo)
            if c is not None:
                best = c
                break
            hi = lo
        else:
            raise ValueError("not even a tiny box fits in a safe operating region")
    for _ in range(BOX_GROW_STEPS):
        mid = (lo + hi) / 2
        c = attempt(mid)
        lo, hi, best = (mid, hi, c) if c is not None else (lo, mid, best)
    return lo, best


def _inside(P, s0) -> bool:
    """``s₀ᵀ P s₀ ≤ 1``, exactly."""
    n = len(P)
    return sum(s0[i] * P[i][j] * s0[j] for i in range(n) for j in range(n)) <= 1


def invariant_ellipsoid_certificate(A, B=None, limits=(), mu=0, P=None,
                                    continuous: bool = False, starts=()) -> dict:
    """Build a ``dlti-invariant-ellipsoid`` (or, with ``continuous=True``,
    ``ctlti-invariant-ellipsoid``) certificate: the largest ellipsoid ``xᵀPx ≤ 1`` of the
    shape ``P₀`` in which every limit holds, and which no disturbance with ``|w|² ≤ mu``
    can leave.

    ``A`` is the closed-loop matrix (``A_plant + B_u K`` for a state feedback ``u = K x``),
    ``B`` the disturbance input (``None``: no disturbance). ``limits`` is a list of
    ``(name, h, b)``: ``|h · x| ≤ b`` must hold everywhere in the ellipsoid (for a command
    ``u_j = K_j x`` with ``|u_j| ≤ ū_j``, ``h = K_j`` and ``b = ū_j``). ``P`` gives the shape
    ``P₀`` (default: the exact solution of ``AᵀP₀A − P₀ = −I``, or ``AᵀP₀ + P₀A = −I`` in
    continuous time).

    The construction is exact: the largest rate ``r`` with ``Q₀ − r P₀ ≻ 0`` by bisection,
    a few fractions of it tried (``ELLIPSOID_RATE_FRACTIONS``), the disturbance weight from
    the trace of a Schur complement, and the scale of ``P₀`` set by the tightest limit.
    Raises ``ValueError`` when no certificate is found, saying why (for instance the largest
    ``mu`` this shape can certify).

    ``starts`` lists states that must lie in the ellipsoid, for instance
    the corners of a box of operating states: the limits then hold from every state in their
    convex hull. When the ellipsoid of the shape ``P₀`` misses one, an LMI search
    (``_ellipsoid_lmi``, pure Python) looks for another shape that contains them all.
    """
    A = _frac_matrix(A)
    n = len(A)
    B = _frac_matrix(B) if B is not None else [[] for _ in range(n)]
    if P is not None:
        P0 = _frac_matrix(P)
    else:
        try:
            P0 = clyap_exact(A) if continuous else dlyap_exact(A)
        except (ZeroDivisionError, ValueError, StopIteration):
            raise ValueError("the Lyapunov equation is singular (is A unstable?)") from None
    starts = [[Fraction(v) for v in s0] for s0 in starts]
    try:
        core = _ellipsoid_core([(A, B)], limits, mu, P0, continuous)
    except ValueError:
        if not starts:
            raise
        core = None
    if starts and (core is None or not all(_inside(core[0], s0) for s0 in starts)):
        core = _ellipsoid_lmi([(A, B)], limits, mu, starts, continuous, P0)
    P, rate, kappa, mu, facts, out_limits = core
    q = lambda X: [[_rat(x) for x in row] for row in X]
    LM, DM = facts[0]
    cert = {"kind": ("ctlti" if continuous else "dlti") + "-invariant-ellipsoid",
            "A": q(A), "B": q(B), "P": q(P)}
    cert["alpha" if continuous else "lambda"] = _rat(rate)
    cert.update({"kappa": _rat(kappa), "mu": _rat(mu), "LM": q(LM),
                 "DM": [_rat(x) for x in DM], "limits": out_limits})
    if starts:
        cert["starts"] = q(starts)
    return cert


def _ellipsoid_core(modes, limits, mu, P0, continuous):
    """The common construction of the invariant-ellipsoid producers, for one or several
    modes ``(A_m, B_m)`` sharing the shape ``P₀``: returns ``P``, the rate, ``κ``, ``μ``, the
    factorisation of each mode's invariance matrix, and the limits with theirs."""
    n = len(P0)
    m = len(modes[0][1][0]) if n else 0
    mu = Fraction(mu)
    lims = [(name, [Fraction(v) for v in h], Fraction(b)) for name, h, b in limits]
    for name, h, b in lims:
        if len(h) != n:
            raise ValueError(f"limit {name!r}: h needs {n} entries")
        if b <= 0:
            raise ValueError(f"limit {name!r}: the bound b = {b} must be positive")
    parts = [_ellipsoid_parts(A, B, P0, continuous) for A, B in modes]
    if not _positive_definite(P0) or not all(_positive_definite(Q0) for Q0, _, _ in parts):
        raise ValueError("P does not decay along the closed loop (is A unstable, or the "
                         "shape P wrong?)")
    shifted = lambda Q0, r: [[Q0[i][j] - r * P0[i][j] for j in range(n)] for i in range(n)]
    lo = Fraction(0)
    hi = min(Q0[i][i] / P0[i][i] for Q0, _, _ in parts for i in range(n))
    if not continuous:
        hi = min(hi, Fraction(1))
    for _ in range(ELLIPSOID_BISECTION_STEPS):
        mid = (lo + hi) / 2
        ok = all(_positive_definite(shifted(Q0, mid)) for Q0, _, _ in parts)
        lo, hi = (mid, hi) if ok else (lo, mid)
    if lo == 0:
        raise ValueError("no positive decay rate for this shape P")
    best = None
    for t in ELLIPSOID_RATE_FRACTIONS:
        r = _floor_sig(t * lo)
        kappa0 = Fraction(0)
        for Q0, X, Y in parts:
            if m:
                S = _matmul(_matmul(_transpose(X), inverse(shifted(Q0, r))), X)
                tr = sum((S[i][i] + Y[i][i] for i in range(m)), Fraction(0))
                if tr > 0:
                    kappa0 = max(kappa0, _ceil_sig(tr))
        # tolerance r / kappa0 (larger is better); with no disturbance, the fastest decay
        score = (r / kappa0) if kappa0 > 0 else r
        if best is None or score > best[0]:
            best = (score, r, kappa0)
    _, r, kappa0 = best
    P0inv = inverse(P0)
    reach = [sum((h[i] * P0inv[i][k] * h[k] for i in range(n) for k in range(n)), Fraction(0))
             / (b * b) for _, h, b in lims]
    scale = _ceil_sig(max(reach)) if reach and max(reach) > 0 else Fraction(1)
    if kappa0 * mu * scale > r:
        raise ValueError(f"the disturbance bound mu = {mu} is too large for these limits: "
                         f"with this shape P, at most mu = {float(r / (kappa0 * scale)):.6g} "
                         "can be certified (loosen a limit, or try another shape P)")
    P = [[scale * x for x in row] for row in P0]
    kappa = scale * kappa0
    rate = r if continuous else 1 - r
    T = _transpose
    facts = []
    for (A, _), (Q0, X, Y) in zip(modes, parts):
        if continuous:
            TLs = [[scale * x for x in row] for row in shifted(Q0, r)]   # −(AᵀP + PA) − αP
        else:
            AtPA = _matmul(_matmul(T(A), P), A)
            TLs = [[rate * P[i][j] - AtPA[i][j] for j in range(n)] for i in range(n)]
        TR = [[-scale * X[i][j] for j in range(m)] for i in range(n)]
        BR = [[kappa * (i == j) - scale * Y[i][j] for j in range(m)] for i in range(m)]
        M = [TLs[i] + TR[i] for i in range(n)] + [T(TR)[i] + BR[i] for i in range(m)]
        facts.append(_ldl_psd(M))
    q = lambda X: [[_rat(x) for x in row] for row in X]
    out_limits = []
    for name, h, b in lims:
        N = [[b * b] + h] + [[h[i]] + P[i] for i in range(n)]
        L, D = _ldl_psd(N)
        out_limits.append({"name": name, "h": [_rat(x) for x in h], "b2": _rat(b * b),
                           "L": q(L), "D": [_rat(x) for x in D]})
    return P, rate, kappa, mu, facts, out_limits


#: decay rates ``λ = 1 − 1/k`` tried by the region search (``_ellipsoid_lmi``): a fast rate
#: leaves room for the disturbance, a slow one allows larger regions; the largest margin wins
ELLIPSOID_LMI_RATES = tuple(1 - Fraction(1, k)
                            for k in (2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 32, 50, 64, 100))


#: multiples of the decay rate of the default shape tried as ``α`` by the continuous-time
#: region search (``α`` has a time scale, so the grid is relative)
ELLIPSOID_LMI_ALPHA_MULTIPLES = (Fraction(1, 16), Fraction(1, 8), Fraction(1, 4),
                                 Fraction(1, 2), Fraction(3, 4), Fraction(1), Fraction(3, 2),
                                 Fraction(2))


#: relative increases of the disturbance weight ``κ`` tried when the rounded certificate
#: misses by rounding
ELLIPSOID_KAPPA_BUMPS = (Fraction(0), Fraction(1, 10**6), Fraction(1, 10**4),
                         Fraction(1, 10**2))


def _ellipsoid_from(modes, lims, mu, P, lam, kappa_f, continuous=False):
    """The exact parts of a discrete invariant-ellipsoid certificate for a given ``P`` and
    ``λ`` (the result of ``_ellipsoid_lmi``): ``κ`` is ``kappa_f`` rounded up, raised by
    ``ELLIPSOID_KAPPA_BUMPS`` until every invariance matrix factorises. Raises
    ``ValueError`` when it does not, or when ``λ + κμ > 1`` or a limit fails."""
    T = _transpose
    n = len(P)
    m = len(modes[0][1][0]) if n else 0
    base = _ceil_sig(Fraction(kappa_f)) if kappa_f > 0 else Fraction(0)
    for bump in ELLIPSOID_KAPPA_BUMPS:
        kappa = base * (1 + bump)
        if (kappa * mu > lam) if continuous else (lam + kappa * mu > 1):
            break
        try:
            facts = []
            for A, B in modes:
                AtP = _matmul(T(A), P)
                if continuous:   # [[−(AᵀP + PA) − αP, −PB], [·, κI]]
                    PA = _matmul(P, A)
                    TL = [[-(AtP[i][j] + PA[i][j]) - lam * P[i][j] for j in range(n)]
                          for i in range(n)]
                    X = _matmul(P, B)
                    Y = [[Fraction(0)] * m for _ in range(m)]
                else:            # [[λP − AᵀPA, −AᵀPB], [·, κI − BᵀPB]]
                    TL = [[lam * P[i][j] - x for j, x in enumerate(row)]
                          for i, row in enumerate(_matmul(AtP, A))]
                    X = _matmul(AtP, B)
                    Y = _matmul(_matmul(T(B), P), B)
                M = [TL[i] + [-x for x in X[i]] for i in range(n)] + \
                    [[-X[j][i] for j in range(n)] + [kappa * (i == j) - Y[i][j]
                                                      for j in range(m)] for i in range(m)]
                facts.append(_ldl_psd(M))
        except ValueError:
            continue
        q = lambda X: [[_rat(x) for x in row] for row in X]
        out_limits = []
        for name, h, b in lims:
            N = [[b * b] + h] + [[h[i]] + P[i] for i in range(n)]
            L, D = _ldl_psd(N)
            out_limits.append({"name": name, "h": [_rat(x) for x in h], "b2": _rat(b * b),
                               "L": q(L), "D": [_rat(x) for x in D]})
        return P, lam, kappa, mu, facts, out_limits
    raise ValueError("the rounded ellipsoid is not invariant")


def _ellipsoid_lmi(modes, limits, mu, starts, continuous=False, P0=None):
    """An invariant ellipsoid that contains every start, found by an LMI search: for each
    rate ``λ`` in ``ELLIPSOID_LMI_RATES``, the ellipsoid method (``_lmi_margin``) looks for
    ``P`` and ``κ`` with every invariance matrix, every limit matrix and ``1 − sᵀPs`` (each
    start) positive, and ``λ + κμ ≤ 1``; the largest margin wins. ``P`` is then rounded to
    fractions and the certificate built exactly (``_ellipsoid_from``). Returns the parts as
    ``_ellipsoid_core`` does. Raises ``ValueError`` when no such ellipsoid is found.

    In continuous time (``continuous=True``) the rate is ``α``, the invariance matrix
    ``[[−(AᵀP + PA) − αP, −PB], [·, κI]]`` and the condition ``κμ ≤ α``; the rates tried are
    ``ELLIPSOID_LMI_ALPHA_MULTIPLES`` of the decay rate of the shape ``P0``."""
    n = len(modes[0][0])
    m = len(modes[0][1][0]) if n else 0
    mu = Fraction(mu)
    lims = [(name, [Fraction(v) for v in h], Fraction(b)) for name, h, b in limits]
    fl = lambda X: [[float(x) for x in row] for row in X]
    fmodes = [(fl(A), fl(B)) for A, B in modes]
    basis = _sym_basis(n)
    d = len(basis) + 1                                   # P, then κ
    zero = lambda r, c: [[0.0] * c for _ in range(r)]
    scale = max([1.0] + [1.0 / max(1e-300, sum(float(v) ** 2 for v in s0)) for s0 in starts]
                + [sum(float(v) ** 2 for v in h) / float(b) ** 2 for _, h, b in lims])
    R = COMMON_BOX * scale
    Rk = R * (1.0 + max([sum(float(x) ** 2 for row in B for x in row) for _, B in fmodes]))
    if continuous:
        Id = [[float(i == j) for j in range(n)] for i in range(n)]
        P0f = [[float(x) for x in row] for row in P0]
        A0 = fmodes[0][0]
        Q0 = [[-(sum(A0[k][i] * P0f[k][j] for k in range(n)) +
                 sum(P0f[i][k] * A0[k][j] for k in range(n))) for j in range(n)]
              for i in range(n)]
        lo, hi = 0.0, max(Q0[i][i] / P0f[i][i] for i in range(n))
        for _ in range(ELLIPSOID_BISECTION_STEPS):   # decay rate of P0: Q0 − rP0 ≻ 0
            mid = (lo + hi) / 2
            ok = _eig_min_float([[Q0[i][j] - mid * P0f[i][j] for j in range(n)]
                                 for i in range(n)])[0] > 0
            lo, hi = (mid, hi) if ok else (lo, mid)
        rates = [_floor_sig(Fraction(lo) * t) for t in ELLIPSOID_LMI_ALPHA_MULTIPLES if lo > 0]
    else:
        rates = list(ELLIPSOID_LMI_RATES)
    best = None
    for lam in rates:
        lf = float(lam)
        lmis = []
        for A, B in fmodes:
            Fs = []
            for E in basis:
                if continuous:
                    AtE = _congruence(A, E, Id)
                    TL = [[-(AtE[i][j] + AtE[j][i]) - lf * E[i][j] for j in range(n)]
                          for i in range(n)]
                    X = [[sum(E[i][k] * B[k][j] for k in range(n)) for j in range(m)]
                         for i in range(n)]
                    Y = zero(m, m)
                else:
                    TL = [[lf * E[i][j] - x for j, x in enumerate(row)]
                          for i, row in enumerate(_congruence(A, E, A))]
                    X = _congruence(A, E, B) if m else zero(n, 0)
                    Y = _congruence(B, E, B) if m else zero(0, 0)
                Fs.append([TL[i] + [-x for x in X[i]] for i in range(n)] +
                          [[-X[j][i] for j in range(n)] + [-y for y in Y[i]] for i in range(m)])
            Fs.append([[0.0] * (n + m) for _ in range(n)] +
                      [[0.0] * n + [float(i == j) for j in range(m)] for i in range(m)])
            lmis.append((zero(n + m, n + m), Fs, True))
        for _, h, b in lims:
            F0 = [[float(b * b)] + [float(v) for v in h]] + [[float(v)] + [0.0] * n for v in h]
            Fs = [[[0.0] * (n + 1)] + [[0.0] + E[i] for i in range(n)] for E in basis]
            lmis.append((F0, Fs + [zero(n + 1, n + 1)], True))
        for s0 in starts:
            sf = [float(v) for v in s0]
            Fs = [[[-sum(sf[i] * E[i][j] * sf[j] for i in range(n) for j in range(n))]]
                  for E in basis]
            lmis.append(([[1.0]], Fs + [[[0.0]]], True))
        lmis.append(([[lf if continuous else 1.0 - lf]],
                     [[[0.0]] for _ in basis] + [[[-float(mu)]]], True))
        lmis.append((zero(n, n), basis + [zero(n, n)], True))                   # P ≽ s I
        lmis.append(([[R * (i == j) for j in range(n)] for i in range(n)],
                     [[[-x for x in row] for row in E] for E in basis] + [zero(n, n)], False))
        lmis.append(([[Rk]], [[[0.0]] for _ in basis] + [[[-1.0]]], False))
        center = [(R / 2 if i == j else 0.0) for i in range(n) for j in range(i, n)] + [Rk / 2]
        r = _lmi_margin(d, lmis, center, 2 * max(R, Rk) * math.sqrt(d + 1), COMMON_ENOUGH)
        if r is not None and r[0] > 0 and (best is None or r[0] > best[0]):
            best = (r[0], lam, _sym_of(r[1][:-1], n), r[1][-1])
    if best is None:
        raise ValueError("no invariant ellipsoid contains every start within the limits "
                         "(loosen a limit, shrink the starts or the disturbance)")
    _, lam, Pf, kf = best
    err = None
    for Pq in _rounded_symmetric(Pf):
        if not all(sum(s0[i] * Pq[i][j] * s0[j] for i in range(n) for j in range(n)) <= 1
                   for s0 in starts):
            continue
        try:
            return _ellipsoid_from(modes, lims, mu, Pq, lam, kf, continuous)
        except ValueError as e:
            err = e
    raise ValueError(f"the ellipsoid found does not survive rounding ({err})")


def ellipsoid_contains(cert: dict, x) -> bool:
    """Whether the state ``x`` lies in the certified ellipsoid ``xᵀPx ≤ 1`` (exact)."""
    f = lambda r: read_fraction(r)
    P = [[f(v) for v in row] for row in cert["P"]]
    x = [Fraction(v) for v in x]
    n = len(P)
    return sum((x[i] * P[i][j] * x[j] for i in range(n) for j in range(n)), Fraction(0)) <= 1


@dataclass
class DCGrid:
    """Lines ``(u, v, susceptance, limit)`` in p.u., a slack bus, and the
    injection (generation minus load) at every bus (slack entry ignored)."""

    n: int
    lines: list[tuple[int, int, Fraction, Fraction]]
    slack: int
    injections: list[Fraction]


def dc_power_flow(grid: DCGrid) -> list[Fraction]:
    """Exact bus angles: solve ``B' θ = P`` with the slack row and column
    removed (``B`` the bus susceptance matrix). Raises ``ValueError`` if the
    grid is not connected."""
    others = [i for i in range(grid.n) if i != grid.slack]
    idx = {bus: k for k, bus in enumerate(others)}
    B = [[Fraction(0)] * len(others) for _ in others]
    for u, v, b, _ in grid.lines:
        for a, c in ((u, v), (v, u)):
            if a in idx:
                B[idx[a]][idx[a]] += b
                if c in idx:
                    B[idx[a]][idx[c]] -= b
    theta = gauss_solve(B, [Fraction(grid.injections[i]) for i in others]) if others else []
    angles = [Fraction(0)] * grid.n
    for i in others:
        angles[i] = theta[idx[i]]
    return angles


def line_flows(grid: DCGrid, angles: Sequence[Fraction]) -> list[Fraction]:
    return [b * (angles[u] - angles[v]) for u, v, b, _ in grid.lines]


def n1_contingencies(grid: DCGrid, emergency: Sequence[Fraction]) -> list[dict]:
    """Post-contingency angles for every single line outage (exact).

    Raises ``ValueError`` naming the first outage that islands the grid or
    overloads a remaining line beyond ``emergency``: then the grid is not
    N−1 secure and no certificate exists."""
    out = []
    for k in range(len(grid.lines)):
        reduced = DCGrid(grid.n, [l for j, l in enumerate(grid.lines) if j != k], grid.slack,
                         grid.injections)
        try:
            angles = dc_power_flow(reduced)
        except ValueError:
            raise ValueError(f"not N-1 secure: the outage of line {k} islands part of the grid") from None
        for j, (u, v, b, _) in enumerate(grid.lines):
            if j != k and abs(b * (angles[u] - angles[v])) > emergency[j]:
                f = float(b * (angles[u] - angles[v]))
                raise ValueError(f"not N-1 secure: after the outage of line {k}, line {j} carries "
                                 f"{f:+.3f} p.u. > emergency limit {float(emergency[j]):.3f}")
        out.append({"line": k, "angles": [_rat(a) for a in angles]})
    return out


def redispatch(grid: DCGrid, generators: Sequence[tuple[int, Fraction, Fraction, Fraction]],
               k: int) -> tuple[list[Fraction], list[Fraction]]:
    """Injections and generator outputs after generator ``k`` trips: the others
    pick up its output in proportion to their participation factors (the rule
    ``DCGrid.redispatch`` of the Lean library). Generators are
    ``(bus, output, participation, capacity)``."""
    den = sum(Fraction(a) for j, (_, _, a, _) in enumerate(generators) if j != k)
    if den == 0:
        raise ValueError(f"generator {k}: the other generators have zero total participation")
    lost = Fraction(generators[k][1])
    post = [Fraction(0) if j == k else Fraction(out) + Fraction(a) * (lost / den)
            for j, (_, out, a, _) in enumerate(generators)]
    inj = [Fraction(p) for p in grid.injections]
    for (bus, out, _, _), new in zip(generators, post):
        inj[bus] += new - Fraction(out)
    return inj, post


def generator_contingencies(grid: DCGrid, generators, emergency: Sequence[Fraction]) -> list[dict]:
    """Exact post-contingency angles for every single generator outage, or
    ``ValueError`` naming the first outage that overloads a line or a
    generator."""
    out = []
    for k in range(len(generators)):
        inj, post = redispatch(grid, generators, k)
        angles = dc_power_flow(DCGrid(grid.n, grid.lines, grid.slack, inj))
        for j, (u, v, b, _) in enumerate(grid.lines):
            f = b * (angles[u] - angles[v])
            if abs(f) > emergency[j]:
                raise ValueError(f"not N-1 secure: after the outage of generator {k}, line {j} "
                                 f"carries {float(f):+.3f} p.u. > emergency limit {float(emergency[j]):.3f}")
        for j, ((_, _, _, cap), new) in enumerate(zip(generators, post)):
            if j != k and new > cap:
                raise ValueError(f"not N-1 secure: after the outage of generator {k}, generator {j} "
                                 f"must produce {float(new):.3f} p.u. > capacity {float(cap):.3f}")
        out.append({"generator": k, "angles": [_rat(a) for a in angles]})
    return out


def dc_power_flow_certificate(grid: DCGrid, angles: Sequence[Fraction] | None = None,
                              n1: bool = False, emergency_factor: Fraction | int = 1,
                              generators=None) -> dict:
    """A ``dc-power-flow`` certificate with exact angles (solved here unless
    given). The checker also verifies that every line is within its limit.
    With ``n1=True`` it adds post-contingency states for every single line
    outage, checked against emergency limits ``emergency_factor × limit``,
    and, if ``generators`` ``(bus, output, participation, capacity)`` are
    given, for every single generator outage with redispatch (raises
    ``ValueError`` if the grid is not N−1 secure)."""
    if angles is None:
        angles = dc_power_flow(grid)
    cert = _dc_cert(grid, angles)
    if n1:
        emergency = [Fraction(emergency_factor) * f for *_, f in grid.lines]
        cert["emergencyLimits"] = [_rat(e) for e in emergency]
        cert["contingencies"] = n1_contingencies(grid, emergency)
        if generators:
            cert["generators"] = [{"bus": bus, "output": _rat(Fraction(o)), "participation":
                                   _rat(Fraction(a)), "capacity": _rat(Fraction(c))}
                                  for bus, o, a, c in generators]
            cert["generatorContingencies"] = generator_contingencies(grid, generators, emergency)
    return cert


def _dc_cert(grid: DCGrid, angles: Sequence[Fraction]) -> dict:
    return {
        "kind": "dc-power-flow",
        "lines": [{"u": u, "v": v, "susceptance": _rat(b), "limit": _rat(f)}
                  for u, v, b, f in grid.lines],
        "slack": grid.slack,
        "injections": [_rat(Fraction(p)) for p in grid.injections],
        "angles": [_rat(a) for a in angles],
    }


def _positive_definite(M: Sequence[Sequence[Fraction]]) -> bool:
    try:
        ldl(M)
        return True
    except ValueError:
        return False


def _root_up(x: Fraction, digits: int = 9) -> Fraction:
    """A fraction at least the square root of ``x >= 0``, and close to it."""
    s = 10 ** digits
    n = x.numerator * x.denominator * s * s
    r = math.isqrt(n)
    return Fraction(r if r * r == n else r + 1, x.denominator * s)


def _parameters(d) -> list:
    return [{"name": n, "value": _rat(Fraction(v))} for n, v in d.items()]


class Formula:
    """A formula for ``robust`` certificates: build it with ``inp(i)``, numbers, + - * / ** -,
    ``sqrt``, ``exp``, ``log``, ``sin``, ``cos``, ``tan``, ``atan``, ``asin``, ``acos`` (radians),
    ``abs``, ``minimum``, ``maximum``, ``clip``, ``PI``, ``table`` and ``table2``."""

    def __init__(self, tree: dict) -> None:
        self.tree = tree

    @staticmethod
    def _w(x) -> "Formula":
        if isinstance(x, Formula):
            return x
        if hasattr(x, "item"):          # numpy scalars, also np.float64, which is a float too
            x = x.item()
            if isinstance(x, Formula):
                return x
        if isinstance(x, float):
            x = Fraction(repr(x))
        if not isinstance(x, (int, Fraction, str)):
            raise TypeError(f"{x!r} cannot stand in a formula: a number is expected")
        return Formula({"const": _rat(Fraction(x))})

    def _op(self, op: str, *args) -> "Formula":
        return Formula({"op": op, "args": [Formula._w(a).tree for a in args]})

    def __add__(self, o): return self._op("add", self, o)
    def __radd__(self, o): return self._op("add", o, self)
    def __sub__(self, o): return self._op("sub", self, o)
    def __rsub__(self, o): return self._op("sub", o, self)
    def __mul__(self, o): return self._op("mul", self, o)
    def __rmul__(self, o): return self._op("mul", o, self)
    def __truediv__(self, o): return self._op("div", self, o)
    def __rtruediv__(self, o): return self._op("div", o, self)
    def __neg__(self): return self._op("neg", self)

    def __pow__(self, n) -> "Formula":
        if isinstance(n, Formula):
            return exp(n * log(self))
        if n == 0.5:
            return sqrt(self)
        if n != int(n):                 # x ** p with x > 0, which the checker makes sure of
            return exp(Formula._w(n) * log(self))
        if n < 0:
            return 1 / Formula({"op": "pow", "args": [self.tree], "n": -int(n)})
        return Formula({"op": "pow", "args": [self.tree], "n": int(n)})

    def __rpow__(self, base) -> "Formula":
        return exp(self * log(Formula._w(base)))

    def __pos__(self):
        return self

    def __abs__(self) -> "Formula":
        return self._op("abs", self)

    def clip(self, min=None, max=None, out=None, **_) -> "Formula":
        """``np.clip(f, low, high)`` calls this."""
        return clip(self, min, max)

    # A comparison has an answer only where the program that reads the formula can give it
    # (``Condition.decide``); there is no default answer, also not for ``==``.
    def __lt__(self, o): return Condition(self, "<", o)
    def __le__(self, o): return Condition(self, "<=", o)
    def __gt__(self, o): return Condition(self, ">", o)
    def __ge__(self, o): return Condition(self, ">=", o)
    def __eq__(self, o): return Condition(self, "==", o)
    def __ne__(self, o): return Condition(self, "!=", o)
    __hash__ = object.__hash__

    def __bool__(self):
        raise TypeError("a formula has no true/false value: compare it with a number")

    def _no_number(self, *_):
        Condition.decide.refused = "a step in it needs one number"
        raise TypeError("this step needs one number, but a formula is read for whole ranges of its "
                        "inputs. Use np.sqrt, np.exp, ... in place of the functions of `math`; "
                        "float(), int(), round() and np.interp cannot be used")
    __float__ = __int__ = __index__ = __round__ = __trunc__ = __floor__ = __ceil__ = _no_number

    # numpy: np.sqrt(f), np.exp(f), f * array scalar ... build formulas too.
    __array_priority__ = 1000

    def __array_ufunc__(self, ufunc, method, *args, **kwargs):
        if method != "__call__" or kwargs:
            return NotImplemented
        one = {"sqrt": sqrt, "exp": exp, "log": log, "sin": sin, "cos": cos, "tan": tan,
               "arctan": atan, "arcsin": asin, "arccos": acos, "negative": lambda a: -a,
               "positive": lambda a: a, "square": lambda a: a ** 2,
               "reciprocal": lambda a: 1 / a, "log10": lambda a: log(a) / log(Formula._w(10)),
               "absolute": abs, "fabs": abs}
        two = {"add": lambda a, b: a + b, "subtract": lambda a, b: a - b,
               "multiply": lambda a, b: a * b, "true_divide": lambda a, b: a / b,
               "divide": lambda a, b: a / b, "power": lambda a, b: a ** b,
               "maximum": maximum, "minimum": minimum, "fmax": maximum, "fmin": minimum,
               "hypot": lambda a, b: sqrt(a ** 2 + b ** 2),
               "less": lambda a, b: a < b, "less_equal": lambda a, b: a <= b,
               "greater": lambda a, b: a > b, "greater_equal": lambda a, b: a >= b,
               "equal": lambda a, b: a == b, "not_equal": lambda a, b: a != b}
        args = [a.item() if hasattr(a, "item") and getattr(a, "ndim", 1) == 0 else a
                for a in args]
        args = [Formula._w(float(a)) if type(a).__module__ == "numpy" else a for a in args]
        if ufunc.__name__ in one and len(args) == 1:
            return one[ufunc.__name__](Formula._w(args[0]))
        if ufunc.__name__ in two and len(args) == 2:
            a, b = args
            if ufunc.__name__ == "power" and not isinstance(b, Formula):
                return Formula._w(a) ** b
            return two[ufunc.__name__](Formula._w(a), Formula._w(b))
        if ufunc.__name__ == "clip" and len(args) == 3:
            return clip(*args)
        raise TypeError(f"numpy.{ufunc.__name__} is not available in an Englib formula")


class Condition:
    """A comparison of formulas, such as ``w > 3``. Used as true or false (``if``, ``and``, ``min``), it
    asks ``Condition.decide.by``, a function that gives True or False only if this is the answer for
    every input, and raises otherwise. Without such a function, it raises ``TypeError``."""

    #: ``by``: the function that decides, separately in each thread; ``refused``: why a formula could
    #: not be read, also when the function that is read goes on after the error
    decide = threading.local()

    __slots__ = ("left", "sign", "right")
    __array_ufunc__ = None

    def __init__(self, left, sign: str, right) -> None:
        try:
            self.left, self.sign, self.right = Formula._w(left), sign, Formula._w(right)
        except (TypeError, ValueError):
            raise TypeError(f"a formula cannot be compared with {right!r}") from None

    def __bool__(self) -> bool:
        by = getattr(Condition.decide, "by", None)
        if by is None:
            raise TypeError("a formula has no true/false value: write it without `if`, `min` or "
                            "`max` (np.minimum and np.maximum are allowed)")
        return by(self)


def sqrt(f) -> Formula:
    """Square root in a ``robust`` formula."""
    return Formula({"op": "sqrt", "args": [Formula._w(f).tree]})


def exp(f) -> Formula:
    """Exponential in a ``robust`` formula."""
    return Formula({"op": "exp", "args": [Formula._w(f).tree]})


def log(f) -> Formula:
    """Natural logarithm in a ``robust`` formula."""
    return Formula({"op": "log", "args": [Formula._w(f).tree]})


def minimum(f, g) -> Formula:
    """The smaller of two values in a ``robust`` formula (``np.minimum``)."""
    return Formula({"op": "min", "args": [Formula._w(f).tree, Formula._w(g).tree]})


def maximum(f, g) -> Formula:
    """The greater of two values in a ``robust`` formula (``np.maximum``)."""
    return Formula({"op": "max", "args": [Formula._w(f).tree, Formula._w(g).tree]})


def clip(f, low=None, high=None) -> Formula:
    """``f`` kept between ``low`` and ``high`` in a ``robust`` formula (``np.clip``): the smaller of
    ``high`` and the greater of ``f`` and ``low``. Either limit may be missing."""
    f = Formula._w(f)
    if low is not None:
        f = maximum(f, low)
    return f if high is None else minimum(f, high)


def sin(f) -> Formula:
    """Sine (radians) in a ``robust`` formula."""
    return Formula({"op": "sin", "args": [Formula._w(f).tree]})


def cos(f) -> Formula:
    """Cosine (radians) in a ``robust`` formula."""
    return Formula({"op": "cos", "args": [Formula._w(f).tree]})


def table(f, points) -> Formula:
    """A table of points ``(x, y)`` read at ``f`` by linear interpolation in a ``robust`` formula.
    The ``x`` must increase; the checker refuses a range of ``f`` outside the table."""
    pts = [[_rat(Fraction(x)), _rat(Fraction(y))] for x, y in points]
    return Formula({"op": "table", "args": [Formula._w(f).tree], "points": pts})


def monotone_slopes(points) -> list:
    """Slopes for a curve through ``points`` ``(x, y)`` that does not overshoot between them
    (Fritsch-Carlson, with exact fractions): 0 at a peak or a dip, otherwise the harmonic mean
    of the two neighbouring straight-line slopes; at the ends, the end line's slope."""
    xs = [Fraction(x) for x, _ in points]
    ys = [Fraction(y) for _, y in points]
    lines = [(ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i]) for i in range(len(xs) - 1)]
    if not lines:
        return [Fraction(0)] * len(xs)
    out = [lines[0]]
    for a, b in zip(lines, lines[1:]):
        out.append(Fraction(0) if a * b <= 0 else 2 / (1 / a + 1 / b))
    out.append(lines[-1])
    return out


def curve(f, points, slopes=None) -> Formula:
    """A table read at ``f`` on a smooth curve (cubic Hermite) in a ``robust`` formula. ``points``
    are ``(x, y)`` with increasing ``x``; ``slopes`` are the curve's slopes at the points (by
    default ``monotone_slopes``, so the curve does not overshoot). The checker refuses a range of
    ``f`` outside the table."""
    if slopes is None:
        slopes = monotone_slopes(points)
    pts = [[_rat(Fraction(x)), _rat(Fraction(y)), _rat(Fraction(d))]
           for (x, y), d in zip(points, slopes)]
    return Formula({"op": "curve", "args": [Formula._w(f).tree], "points": pts})


def curve2(f, g, xs, ys, values) -> Formula:
    """A table of two inputs read at ``(f, g)`` on smooth curves in a ``robust`` formula. The
    table is a grid: ``values[i][k]`` is the value at ``x = xs[k]`` (along ``f``) and
    ``y = ys[i]`` (along ``g``), with ``xs`` and ``ys`` increasing. Each row is a smooth curve
    along ``x``, and between rows the value follows a smooth curve along ``y``. The slopes come
    from ``monotone_slopes`` (along ``x`` in each row, along ``y`` in each column), so the curves
    do not overshoot the grid values. The checker refuses ranges outside the table."""
    xs = [Fraction(x) for x in xs]
    ys = [Fraction(y) for y in ys]
    z = [[Fraction(v) for v in row] for row in values]
    if len(ys) < 2 or len(z) != len(ys) or any(len(row) != len(xs) for row in z):
        raise ValueError("curve2: need at least two rows, and one value per x in every row")
    # Slopes along y, column by column.
    dz = [[Fraction(0)] * len(xs) for _ in ys]
    for k in range(len(xs)):
        col = monotone_slopes([(ys[i], z[i][k]) for i in range(len(ys))])
        for i in range(len(ys)):
            dz[i][k] = col[i]
    rows = []
    for i in range(len(ys)):
        vx = monotone_slopes(list(zip(xs, z[i])))
        dx = monotone_slopes(list(zip(xs, dz[i])))
        rows.append({
            "at": _rat(ys[i]),
            "points": [[_rat(x), _rat(v), _rat(d)] for x, v, d in zip(xs, z[i], vx)],
            "ySlopes": [[_rat(x), _rat(v), _rat(d)] for x, v, d in zip(xs, dz[i], dx)]})
    return Formula({"op": "curve2", "args": [Formula._w(f).tree, Formula._w(g).tree],
                    "rows": rows})


def table2(f, g, rows) -> Formula:
    """A table of two inputs read at ``(f, g)`` in a ``robust`` formula. ``rows`` is a list of
    ``(y, points)``: each row sits at one value ``y`` of ``g`` and has points ``(x, z)`` along
    ``f``. Each row is read at ``f`` on straight lines, then the value at ``g`` is read on the
    straight line between the two rows around it. The ``y`` and the ``x`` of each row must
    increase; the checker refuses ranges outside the table."""
    out = [{"at": _rat(Fraction(y)),
            "points": [[_rat(Fraction(x)), _rat(Fraction(z))] for x, z in pts]}
           for y, pts in rows]
    return Formula({"op": "table2", "args": [Formula._w(f).tree, Formula._w(g).tree],
                    "rows": out})


def atan(f) -> Formula:
    """Arctangent (radians) in a ``robust`` formula."""
    return Formula({"op": "atan", "args": [Formula._w(f).tree]})


def asin(f) -> Formula:
    """Arcsine (radians) in a ``robust`` formula; the checker needs the range of ``f`` within
    [-1, 1]."""
    return Formula({"op": "asin", "args": [Formula._w(f).tree]})


def tan(f) -> Formula:
    """Tangent (radians) in a ``robust`` formula, written as ``sin(f) / cos(f)``."""
    return sin(f) / cos(f)


def acos(f) -> Formula:
    """Arccosine (radians) in a ``robust`` formula, written as ``pi / 2 - asin(f)``."""
    return PI / 2 - asin(f)


PI = Formula({"op": "pi"})
"""The number pi in a ``robust`` formula (the checker bounds it to 20 decimals)."""


def inp(i: int) -> Formula:
    """Input number ``i`` of a ``robust`` formula."""
    return Formula({"input": int(i)})


def event(i: int) -> dict:
    """Basic event ``i`` of a fault tree."""
    return {"event": int(i)}


def all_of(*args) -> dict:
    """An AND gate: all inputs happen."""
    return {"and": list(args)}


def any_of(*args) -> dict:
    """An OR gate: at least one input happens."""
    return {"or": list(args)}


def at_least(k: int, *args) -> dict:
    """A vote gate: at least ``k`` of the inputs happen (for example 2 of 3 sensors)."""
    return {"atLeast": int(k), "of": list(args)}


def buckling_brackets(K, KG, count, rel=0.01, digits=6):
    """Brackets ``(mode, lo, hi)`` for the lowest ``count`` buckling factors, each about ``rel``
    wide on either side, found by bisection on the pivot count of ``K − μ KG`` (floats, not
    trusted: the checker proves each bracket exactly)."""
    import math
    out = []
    for k in range(1, count + 1):
        lo, hi = 0.0, 1.0
        while _count_below(K, KG, hi) < k:
            hi *= 2
            if hi > 1e300:
                raise ValueError(f"fewer than {k} buckling factors: the load does not soften "
                                 f"{k} independent shapes")
        for _ in range(200):
            mid = (lo + hi) / 2
            if _count_below(K, KG, mid) < k:
                lo = mid
            else:
                hi = mid
        q = Fraction(10) ** digits
        out.append((k, Fraction(math.floor(hi * (1 - rel) * q)) / q,
                    Fraction(math.ceil(hi * (1 + rel) * q)) / q))
    return out


def buckling_shapes(K, KG, count, digits=9):
    """Claims ``(mode, lo, hi, shape, mac)`` for the lowest ``count`` buckling factors. Each
    range runs from halfway between the factor and the one below to halfway to the one above,
    so it holds this factor alone. The shape comes from inverse iteration; ``mac`` is the bound
    the checker can prove (the MAC weighs by the stiffness ``K``), rounded down. Floats, not
    trusted: the checker proves everything again with exact fractions."""
    import math
    n = len(K)
    Kf = [[float(v) for v in r] for r in K]
    Gf = [[float(v) for v in r] for r in KG]
    mus = [_eig_lam(Kf, Gf, k) for k in range(1, min(count + 1, n) + 1)]
    if count >= n:
        mus.append(2 * mus[-1])
    out = []
    for k in range(1, count + 1):
        mu = mus[k - 1]
        lo = mu / 2 if k == 1 else (mus[k - 2] + mu) / 2
        hi = (mu + mus[k]) / 2
        sh = mu * (1 - 1e-7)
        A = [[Kf[i][j] - sh * Gf[i][j] for j in range(n)] for i in range(n)]
        x = [1.0] * n
        for _ in range(4):
            y = _solve(A, [sum(Gf[i][j] * x[j] for j in range(n)) for i in range(n)])
            big = max(abs(t) for t in y)
            x = [t / big for t in y]
        lo_q = Fraction(math.ceil(lo * (1 + 1e-6) * 10 ** 6), 10 ** 6)
        hi_q = Fraction(math.floor(hi * (1 - 1e-6) * 10 ** 6), 10 ** 6)
        v = [Fraction(round(t * 10 ** digits), 10 ** digits) for t in x]
        out.append((k, lo_q, hi_q, v, _buckle_mac_bound(K, KG, lo_q, hi_q, v)))
    return out


def _buckle_mac_bound(K, KG, lo, hi, v):
    """The MAC the checker can prove for buckled shape ``v`` in range ``[lo, hi)``, rounded
    down. The pair is ``(−KG, K)`` with ``λ = −1/μ``."""
    import math
    n = len(K)
    Kq = [[Fraction(x) for x in r] for r in K]
    Gq = [[-Fraction(x) for x in r] for r in KG]
    Gv = [sum(Gq[i][j] * v[j] for j in range(n)) for i in range(n)]
    Kv = [sum(Kq[i][j] * v[j] for j in range(n)) for i in range(n)]
    q = sum(v[i] * Kv[i] for i in range(n))
    lam = sum(v[i] * Gv[i] for i in range(n)) / q
    r = [Gv[i] - lam * Kv[i] for i in range(n)]
    w = _solve([[float(x) for x in row] for row in Kq], [float(x) for x in r])
    rho = sum(float(r[i]) * w[i] for i in range(n))
    a, b = -1 / float(lo), -1 / float(hi)
    gam = min(float(lam) - a, b - float(lam))
    bound = rho / (gam ** 2 * float(q))
    return Fraction(math.floor((1 - 2 * bound - 1e-12) * 10 ** 12), 10 ** 12)


def _solve_float(A, b):
    """Solve ``A y = b`` by Gaussian elimination with row pivoting (floats)."""
    n = len(b)
    M = [list(map(float, row)) + [float(v)] for row, v in zip(A, b)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c]))
        if M[piv][c] == 0:
            raise ValueError("the slope matrix is singular at the guess")
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c:
                k = M[r][c] / M[c][c]
                M[r] = [u - k * v for u, v in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def _inverse_float(A):
    """The inverse of a square matrix (floats)."""
    n = len(A)
    cols = [_solve_float(A, [1.0 if i == j else 0.0 for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def _count_below(K, M, lam) -> int:
    """How many natural frequencies have ``λ < lam``: the negative pivots of ``K − lam M``
    (floats; only used to choose brackets, which the checker then proves exactly)."""
    n = len(K)
    A = [[float(K[i][j]) - lam * float(M[i][j]) for j in range(n)] for i in range(n)]
    neg = 0
    for k in range(n):
        d = A[k][k]
        if d == 0:
            d = 1e-300
        neg += d < 0
        for i in range(k + 1, n):
            f = A[i][k] / d
            for j in range(k + 1, n):
                A[i][j] -= f * A[k][j]
    return neg


def mode_brackets(K, M, count, rel=0.01, digits=6):
    """Brackets ``(mode, lo, hi)`` in hertz for the lowest ``count`` frequencies, each about
    ``rel`` wide on either side, found by bisection on the pivot count (floats, not trusted)."""
    import math
    out = []
    for k in range(1, count + 1):
        lo, hi = 0.0, 1.0
        while _count_below(K, M, hi) < k:
            hi *= 2
        for _ in range(200):
            mid = (lo + hi) / 2
            if _count_below(K, M, mid) < k:
                lo = mid
            else:
                hi = mid
        f = math.sqrt(hi) / (2 * math.pi)
        q = Fraction(10) ** digits
        out.append((k, Fraction(math.floor(f * (1 - rel) * q)) / q,
                    Fraction(math.ceil(f * (1 + rel) * q)) / q))
    return out


def _eig_lam(K, M, k):
    """The k-th lowest λ (K φ = λ M φ), by bisection on the pivot count (floats)."""
    lo, hi = 0.0, 1.0
    while _count_below(K, M, hi) < k:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if _count_below(K, M, mid) < k:
            lo = mid
        else:
            hi = mid
    return hi


def mode_shapes(K, M, count, digits=9):
    """Claims ``(mode, lo, hi, shape, mac)`` for the lowest ``count`` modes. Each range runs
    from halfway (in λ) between the mode and the one below to halfway to the one above, so it
    holds this mode alone. The shape comes from inverse iteration; ``mac`` is the bound the
    checker can prove, rounded down (floats, not trusted)."""
    n = len(K)
    Kf = [[float(v) for v in r] for r in K]
    Mf = [[float(v) for v in r] for r in M]
    lams = [_eig_lam(Kf, Mf, k) for k in range(1, min(count + 1, n) + 1)]
    if count >= n:
        lams.append(2 * lams[-1])
    out = []
    for k in range(1, count + 1):
        lam = lams[k - 1]
        a = 0.0 if k == 1 else (lams[k - 2] + lam) / 2
        b = (lam + lams[k]) / 2
        # Inverse iteration with a shift just off the eigenvalue.
        sh = lam * (1 - 1e-7)
        A = [[Kf[i][j] - sh * Mf[i][j] for j in range(n)] for i in range(n)]
        x = [1.0] * n
        for _ in range(4):
            y = _solve(A, [sum(Mf[i][j] * x[j] for j in range(n)) for i in range(n)])
            big = max(abs(t) for t in y)
            x = [t / big for t in y]
        lo = math.sqrt(a) / (2 * math.pi)
        hi = math.sqrt(b) / (2 * math.pi)
        q = 10 ** digits
        lo_q = Fraction(math.ceil(lo * (1 + 1e-6) * 10 ** 6), 10 ** 6) if k > 1 else Fraction(0)
        hi_q = Fraction(math.floor(hi * (1 - 1e-6) * 10 ** 6), 10 ** 6)
        v = [Fraction(round(t * q), q) for t in x]
        out.append((k, lo_q, hi_q, v, _mac_bound(K, M, lo_q, hi_q, v)))
    return out


def _mac_bound(K, M, lo, hi, v):
    """The MAC the checker can prove for shape ``v`` in range ``[lo, hi)`` Hz, rounded down
    (exact fractions, then floats for the last step)."""
    n = len(K)
    Kq = [[Fraction(x) for x in r] for r in K]
    Mq = [[Fraction(x) for x in r] for r in M]
    Kv = [sum(Kq[i][j] * v[j] for j in range(n)) for i in range(n)]
    Mv = [sum(Mq[i][j] * v[j] for j in range(n)) for i in range(n)]
    q = sum(v[i] * Mv[i] for i in range(n))
    mu = sum(v[i] * Kv[i] for i in range(n)) / q
    r = [Kv[i] - mu * Mv[i] for i in range(n)]
    w = _solve([[float(x) for x in row] for row in Mq], [float(x) for x in r])
    rho = sum(float(r[i]) * w[i] for i in range(n))
    pi_hi, pi_lo = 3.141593, 3.141592
    a = (2 * pi_hi * float(lo)) ** 2
    b = (2 * pi_lo * float(hi)) ** 2
    gam = min(float(mu) - a, b - float(mu))
    bound = rho / (gam ** 2 * float(q))
    return Fraction(math.floor((1 - 2 * bound - 1e-12) * 10 ** 12), 10 ** 12)


def _frac(x, den) -> Fraction:
    """A float rounded to a fraction with denominator at most ``den``; fractions are kept."""
    return Fraction(x).limit_denominator(den) if isinstance(x, float) else Fraction(x)


def _grid(x, den) -> Fraction:
    """A float rounded to the nearest multiple of ``1 / den``; fractions are kept.

    Unlike ``_frac``, every value lands on one common grid, so sums of many of them keep short
    numbers. Producers that build exact sums from floats (the balanced fluxes of the finite
    element certificates) use it: the checker's work grows with the length of the numbers."""
    return Fraction(round(x * den), den) if isinstance(x, float) else Fraction(x)


#: France: transcription of the Code du travail, R. 4451-6 to R. 4451-8 (country, law).
FR_CODE_TRAVAIL_V1 = ("FR", "code-travail-dose-v1")


def npv_exact(rate, cashflows) -> Fraction:
    r = Fraction(rate)
    return sum((Fraction(c) / (1 + r) ** t for t, c in enumerate(cashflows)), Fraction(0))


def irr_bracket(cashflows, lo=Fraction(-99, 100), hi=Fraction(10), width=Fraction(1, 10**6)
                ) -> tuple[Fraction, Fraction]:
    """A bracket ``[lo, hi]`` with ``NPV(lo) > 0 > NPV(hi)`` and ``hi − lo ≤ width``,
    by bisection on exact NPV values (rates on a grid of ``width``)."""
    lo, hi = Fraction(lo), Fraction(hi)
    if not (npv_exact(lo, cashflows) > 0 > npv_exact(hi, cashflows)):
        raise ValueError("NPV does not change sign from positive to negative in the search bracket")
    while hi - lo > width:
        mid = (lo + hi) / 2
        mid = Fraction(round(mid / width)) * width
        if mid <= lo or mid >= hi:
            break
        v = npv_exact(mid, cashflows)
        if v > 0:
            lo = mid
        elif v < 0:
            hi = mid
        else:  # exact root on the grid: bracket it tightly
            lo, hi = mid - width / 2, mid + width / 2
            break
    return lo, hi


def axial_forces(p: TrussProblem, q: Sequence[Fraction]) -> list[float]:
    """Member axial forces ``N_e = q_e * L_e`` (floating point; ``L_e`` needs a sqrt)."""
    out = []
    for (u, v), qe in zip(p.elements, q):
        L = sum((p.coords[v][k] - p.coords[u][k]) ** 2 for k in range(p.dim)) ** 0.5
        out.append(float(qe) * float(L))
    return out


def _p2_add(p, q):
    n = max(len(p), len(q))
    out = []
    for k in range(n):
        a = p[k] if k < len(p) else []
        b = q[k] if k < len(q) else []
        m = max(len(a), len(b))
        out.append([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(m)])
    return out


def _p2_scale(s, p):
    return [[s * c for c in row] for row in p]


def _p2_outer(px, py):
    """The product of a polynomial in x and a polynomial in y."""
    return [[a * b for b in py] for a in px]


def _p2_dx(p):
    return [[k * c for c in p[k]] for k in range(1, len(p))]


def _p2_dy(p):
    return [[m * row[m] for m in range(1, len(row))] for row in p]


def _p2_antix(p):
    """The antiderivative in x that is 0 at x = 0."""
    return [[]] + [[Fraction(c) / (k + 1) for c in p[k]] for k in range(len(p))]


def _p2_swap(p):
    """The same polynomial with x and y swapped."""
    m = max((len(r) for r in p), default=0)
    return [[(p[k][j] if j < len(p[k]) else Fraction(0)) for k in range(len(p))]
            for j in range(m)]


def _p2_eval(p, x, y):
    return sum(c * x ** k * y ** m for k, row in enumerate(p) for m, c in enumerate(row))


def _lagrange(nodes, i):
    """The 1D Lagrange polynomial (coefficients, lowest first) that is 1 at nodes[i]."""
    poly = [Fraction(1)]
    for j, t in enumerate(nodes):
        if j != i:
            d = Fraction(nodes[i]) - Fraction(t)
            new = [Fraction(0)] * (len(poly) + 1)
            for k, c in enumerate(poly):
                new[k] -= c * Fraction(t) / d
                new[k + 1] += c / d
            poly = new
    return poly


def _solve(A, b):
    """Dense Gaussian elimination with row swaps (floats)."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for k in range(n):
        p = max(range(k, n), key=lambda r: abs(M[r][k]))
        M[k], M[p] = M[p], M[k]
        for r in range(k + 1, n):
            f = M[r][k] / M[k][k]
            if f:
                for c in range(k, n + 1):
                    M[r][c] -= f * M[k][c]
    x = [0.0] * n
    for k in range(n - 1, -1, -1):
        x[k] = (M[k][n] - sum(M[k][c] * x[c] for c in range(k + 1, n))) / M[k][k]
    return x


_GAUSS4 = [(-0.8611363115940526, 0.3478548451374538), (-0.3399810435848563, 0.6521451548625461),
           (0.3399810435848563, 0.6521451548625461), (0.8611363115940526, 0.3478548451374538)]


def _cell_points(x0, x1, y0, y1):
    """Gauss points and weights on a cell (4 x 4)."""
    out = []
    for s, ws in _GAUSS4:
        for t, wt in _GAUSS4:
            out.append(((x0 + x1) / 2 + s * (x1 - x0) / 2, (y0 + y1) / 2 + t * (y1 - y0) / 2,
                        ws * wt * (x1 - x0) * (y1 - y0) / 4))
    return out


_EDGES = ("left", "right", "bottom", "top")


def _on_edges(I, J, NI, NJ):
    """The outer edges that grid node (I, J) lies on, in a grid of NI x NJ intervals."""
    out = set()
    if I == 0:
        out.add("left")
    if I == NI:
        out.add("right")
    if J == 0:
        out.add("bottom")
    if J == NJ:
        out.add("top")
    return out


def _per_cell(value, cells, N, M):
    """``cells[i][j]`` if given, else ``value`` on every cell."""
    if cells is None:
        return {(i, j): value for i in range(N) for j in range(M)}
    return {(i, j): cells[i][j] for i in range(N) for j in range(M)}


def _plate_shape(N, M, cells=None, insulated=(), insulated_x=None, insulated_y=None):
    """The shape of a plate on an N x M grid of cells, as three tables.

    ``inside[(i, j)]``: cell (i, j) is part of the plate (``cells[i][j]``; all cells if
    ``cells`` is None). ``insX[(i, j)]``: the side on the line ``x = x[i]`` in row ``j`` is
    insulated; ``insY[(i, j)]``: the side on ``y = y[j]`` in column ``i``. These come from
    ``insulated_x`` / ``insulated_y`` (a table or a function ``(i, j) -> bool``) when given, else
    from the edge names in ``insulated``. They matter only on the boundary of the plate."""
    ins = set(insulated)
    if not ins <= set(_EDGES):
        raise ValueError(f"insulated: unknown edge in {sorted(ins)}")

    def table(t, i, j):
        return bool(t(i, j)) if callable(t) else bool(t[i][j])
    inside = {(i, j): True if cells is None else table(cells, i, j)
              for i in range(N) for j in range(M)}
    insX = {(i, j): (table(insulated_x, i, j) if insulated_x is not None else
                     (i == 0 and "left" in ins) or (i == N and "right" in ins))
            for i in range(N + 1) for j in range(M)}
    insY = {(i, j): (table(insulated_y, i, j) if insulated_y is not None else
                     (j == 0 and "bottom" in ins) or (j == M and "top" in ins))
            for i in range(N) for j in range(M + 1)}
    return inside, insX, insY


def _boundary_sides(N, M, inside):
    """The sides on the boundary of the plate: ``("x", i, j)`` on the line ``x = x[i]`` in row
    ``j``, ``("y", i, j)`` on ``y = y[j]`` in column ``i``; each with its cell in the plate."""
    def isin(i, j):
        return 0 <= i < N and 0 <= j < M and inside[(i, j)]
    out = {}
    for i in range(N + 1):
        for j in range(M):
            a, b = isin(i - 1, j), isin(i, j)
            if a != b:
                out[("x", i, j)] = (i - 1, j) if a else (i, j)
    for i in range(N):
        for j in range(M + 1):
            a, b = isin(i, j - 1), isin(i, j)
            if a != b:
                out[("y", i, j)] = (i, j - 1) if a else (i, j)
    return out


def _shape_json(out, N, M, inside, insX, insY, custom):
    """Write the shape into a certificate when it is not a plain rectangle."""
    if custom:
        out["cells"] = [[inside[(i, j)] for j in range(M)] for i in range(N)]
        out["insulatedX"] = [[insX[(i, j)] for j in range(M)] for i in range(N + 1)]
        out["insulatedY"] = [[insY[(i, j)] for j in range(M + 1)] for i in range(N)]


def plate_fem(*, a, f, x, y, g=None, insulated=(), c=0, a_cells=None, c_cells=None,
              f_cells=None, cells=None, insulated_x=None, insulated_y=None):
    """Bilinear finite elements for ``-a (u_xx + u_yy) + c u = f`` on the grid ``x`` by ``y``.
    For a plate of several materials, ``a_cells[i][j]``, ``c_cells[i][j]`` and ``f_cells[i][j]``
    give the values on cell ``(i, j)`` instead.
    ``f[k][m]`` is the coefficient of ``x^k y^m``. The edges named in ``insulated`` (``"left"``,
    ``"right"``, ``"bottom"``, ``"top"``) have no flow across them; the others are held at
    ``u = g`` (a polynomial like ``f``; 0 if left out). Other shapes: ``cells[i][j]`` says which
    cells are part of the plate, and ``insulated_x`` / ``insulated_y`` which sides are insulated
    (see ``_plate_shape``). Returns the node values ``U[i][j]`` at ``(x[i], y[j])`` as floats
    (not trusted; None at nodes outside the plate)."""
    N, M = len(x) - 1, len(y) - 1
    inside, insX, insY = _plate_shape(N, M, cells, insulated, insulated_x, insulated_y)
    bnd = _boundary_sides(N, M, inside)
    if all((insX if k == "x" else insY)[(i, j)] for (k, i, j) in bnd):
        raise ValueError("at least one side on the boundary must be held")
    A_c, C_c, F_c = (_per_cell(a, a_cells, N, M), _per_cell(c, c_cells, N, M),
                     _per_cell(f, f_cells, N, M))
    gp = [[float(t) for t in row] for row in (g or [])]
    held = {}
    for (k, i, j) in bnd:
        if not (insX if k == "x" else insY)[(i, j)]:
            for nd in (((i, j), (i, j + 1)) if k == "x" else ((i, j), (i + 1, j))):
                held[nd] = _p2_eval(gp, float(x[nd[0]]), float(y[nd[1]]))
    idx = {}
    for i in range(N):
        for j in range(M):
            if inside[(i, j)]:
                for nd in ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)):
                    if nd not in held and nd not in idx:
                        idx[nd] = len(idx)
    n = len(idx)
    K = [[0.0] * n for _ in range(n)]
    F = [0.0] * n
    for i in range(N):
        for j in range(M):
            if not inside[(i, j)]:
                continue
            x0, x1, y0, y1 = float(x[i]), float(x[i + 1]), float(y[j]), float(y[j + 1])
            hx, hy = x1 - x0, y1 - y0
            ff = [[float(t) for t in row] for row in F_c[(i, j)]]
            aij, cij = float(A_c[(i, j)]), float(C_c[(i, j)])
            for px, py, w in _cell_points(x0, x1, y0, y1):
                s, t = (px - x0) / hx, (py - y0) / hy
                phi = {(0, 0): (1 - s) * (1 - t), (1, 0): s * (1 - t), (0, 1): (1 - s) * t,
                       (1, 1): s * t}
                gx = {(0, 0): -(1 - t) / hx, (1, 0): (1 - t) / hx, (0, 1): -t / hx, (1, 1): t / hx}
                gy = {(0, 0): -(1 - s) / hy, (1, 0): -s / hy, (0, 1): (1 - s) / hy, (1, 1): s / hy}
                fv = _p2_eval(ff, px, py)
                for A_ in phi:
                    ra = idx.get((i + A_[0], j + A_[1]))
                    if ra is None:
                        continue
                    F[ra] += w * fv * phi[A_]
                    for B_ in phi:
                        kab = w * (aij * (gx[A_] * gx[B_] + gy[A_] * gy[B_]) +
                                   cij * phi[A_] * phi[B_])
                        node = (i + B_[0], j + B_[1])
                        if node in idx:
                            K[ra][idx[node]] += kab
                        else:
                            F[ra] -= kab * held[node]
    sol = _solve(K, F) if n else []
    return [[sol[idx[(i, j)]] if (i, j) in idx else held.get((i, j)) for j in range(M + 1)]
            for i in range(N + 1)]


def _p2_along(p, edge, at):
    """The polynomial (one variable) along an edge: ``x = at`` for left and right, ``y = at``
    for bottom and top."""
    if edge in ("left", "right"):
        out = []
        for k, row in enumerate(p):
            for m, c in enumerate(row):
                while len(out) <= m:
                    out.append(Fraction(0))
                out[m] += c * Fraction(at) ** k
        return out
    return [sum((c * Fraction(at) ** m for m, c in enumerate(row)), Fraction(0)) for row in p]


def plate_error_certificate(*, a, f, x, y, U, g=None, insulated=(), c=0, tol=None,
                            digits=12, a_cells=None, c_cells=None, f_cells=None, cells=None,
                            insulated_x=None, insulated_y=None) -> dict:
    """A ``plate-error`` certificate for ``-a (u_xx + u_yy) + c u = f`` on the grid ``x`` by ``y``,
    with the bilinear finite element solution of node values ``U[i][j]`` (``plate_fem`` gives
    them). The edges named in ``insulated`` have no flow across them; the others are held at
    ``u = g`` (0 if left out), which must be a straight line along each held side (bilinear
    elements match nothing else exactly). ``a_cells``, ``c_cells`` and ``f_cells`` (indexed
    ``[i][j]``) give per-cell values for a plate of several materials.

    Other shapes: ``cells[i][j]`` says which cells are part of the plate (holes, notches, an L
    shape), and ``insulated_x`` / ``insulated_y`` (tables or functions of ``(i, j)``) which sides
    are insulated, so an edge can be held on one part and insulated on another (see
    ``_plate_shape``). Each connected part of the plate needs at least one held side.

    The balanced flux is built cell by cell. First, one number per cell side: how much flows
    across it. These are chosen close to the flow of ``u_h`` (least squares), so that every cell
    is balanced, and made exact along a spanning tree of the cells. Then, in each cell, a flux
    with exactly those flows across its sides and the right divergence. Last, the curl of a
    biquadratic ``ψ`` fitted by least squares, constant along each insulated stretch, brings it
    closer to ``a ∇u_h``. The balance holds exactly whatever ``ψ`` is. ``tol`` defaults to the
    bound found, rounded up. The checker proves that the energy of the error,
    ``Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)`` over the cells of the plate, is at most ``tol²``
    for every exact solution ``u`` (its slope may blow up at cell corners, more slowly than
    ``1/r``)."""
    def fr(v):
        return _grid(v, 10 ** digits)
    NN, MM = len(x) - 1, len(y) - 1
    custom = cells is not None or insulated_x is not None or insulated_y is not None
    inside, insX, insY = _plate_shape(NN, MM, cells, insulated, insulated_x, insulated_y)
    if not any(inside.values()):
        raise ValueError("cells: no cell is part of the plate")
    bnd = _boundary_sides(NN, MM, inside)

    def insulated_side(s):
        k, i, j = s
        return s in bnd and (insX if k == "x" else insY)[(i, j)]
    if all(insulated_side(s) for s in bnd):
        raise ValueError("at least one side on the boundary must be held")
    a = fr(a)
    cc = fr(c)
    f = [[fr(t) for t in row] for row in f]
    cells_ij = [(i, j) for i in range(NN) for j in range(MM) if inside[(i, j)]]
    A_raw, C_raw, F_raw = (_per_cell(a, a_cells, NN, MM), _per_cell(cc, c_cells, NN, MM),
                           _per_cell(f, f_cells, NN, MM))
    A_c = {k: (fr(A_raw[k]) if inside[k] else Fraction(1)) for k in A_raw}
    C_c = {k: (fr(C_raw[k]) if inside[k] else Fraction(0)) for k in C_raw}
    F_c = {k: ([[fr(t) for t in row] for row in F_raw[k]] if inside[k] else []) for k in F_raw}
    gq = [[fr(t) for t in row] for row in (g or [])]
    xs = [fr(v) for v in x]
    ys = [fr(v) for v in y]
    N, M = NN, MM
    held_nodes = set()
    for s in bnd:
        if insulated_side(s):
            continue
        k, i, j = s
        along = _p2_along(gq, "left" if k == "x" else "bottom", xs[i] if k == "x" else ys[j])
        if any(t != 0 for t in along[2:]):
            raise ValueError(f"g must be a straight line along the held side {s}")
        held_nodes.update(((i, j), (i, j + 1)) if k == "x" else ((i, j), (i + 1, j)))
    Uq = {}
    for (i, j) in cells_ij:
        for nd in ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)):
            Uq[nd] = (Fraction(_p2_eval(gq, xs[nd[0]], ys[nd[1]])) if nd in held_nodes
                      else fr(U[nd[0]][nd[1]]))
    # The finite element solution on each cell of the plate, exactly.
    uh = {}
    for (i, j) in cells_ij:
        p = []
        for di in (0, 1):
            for dj in (0, 1):
                lx = _lagrange([xs[i], xs[i + 1]], di)
                ly = _lagrange([ys[j], ys[j + 1]], dj)
                p = _p2_add(p, _p2_scale(Uq[(i + di, j + dj)], _p2_outer(lx, ly)))
        uh[(i, j)] = p
    rhs = {k: _p2_add(_p2_scale(C_c[k], uh[k]), _p2_scale(-1, F_c[k])) for k in cells_ij}
    load = {(i, j): _p2_intrect(rhs[(i, j)], xs[i], xs[i + 1], ys[j], ys[j + 1])
            for (i, j) in cells_ij}

    # 1. The flow across each side (the normal part of the flux there, as one number). A cell
    # gains (right − left) · height + (top − bottom) · width; it must equal its load.
    def sides_of(i, j):
        """(side, sign, length) for the four sides of cell (i, j)."""
        hx, hy = xs[i + 1] - xs[i], ys[j + 1] - ys[j]
        return [(("x", i + 1, j), 1, hy), (("x", i, j), -1, hy),
                (("y", i, j + 1), 1, hx), (("y", i, j), -1, hx)]
    free = {}                                   # side -> unknown number
    for (i, j) in cells_ij:
        for s, _, _ in sides_of(i, j):
            if not insulated_side(s) and s not in free:
                free[s] = len(free)
    # Target: the mean flow of a ∇u_h across the side, averaged over the cells beside it.
    target = [0.0] * len(free)
    count = [0] * len(free)
    for (i, j) in cells_ij:
        xm, ym = float((xs[i] + xs[i + 1]) / 2), float((ys[j] + ys[j + 1]) / 2)
        for s, sg, _ in sides_of(i, j):
            if s in free:
                k, si, sj = s
                d = _p2_dx(uh[(i, j)]) if k == "x" else _p2_dy(uh[(i, j)])
                at = (float(xs[si]), ym) if k == "x" else (xm, float(ys[sj]))
                target[free[s]] += float(A_c[(i, j)]) * _p2_eval(
                    [[float(t) for t in row] for row in d], *at)
                count[free[s]] += 1
    target = [t / max(n_, 1) for t, n_ in zip(target, count)]
    # Spanning trees of the cells, grown from the cells with a held side.
    parent, order = {}, []
    for (i, j) in cells_ij:
        for s, _, _ in sides_of(i, j):
            if s in free and s in bnd and (i, j) not in parent:
                parent[(i, j)] = (s, None)
                order.append((i, j))
    for c_ in order:                            # breadth first; `order` grows as we go
        i, j = c_
        for s, _, _ in sides_of(i, j):
            if s in free and s not in bnd:
                k, si, sj = s
                if k == "x":
                    nb = (i + 1, j) if si == i + 1 else (i - 1, j)
                else:
                    nb = (i, j + 1) if sj == j + 1 else (i, j - 1)
                if nb not in parent:
                    parent[nb] = (s, c_)
                    order.append(nb)
    for c_ in cells_ij:
        if c_ not in parent:
            raise ValueError(f"cell {c_}: this part of the plate has no held side, so the "
                             "solution is not fixed")
    # Least squares: the flows closest to the target (weighted by side length) that balance
    # every cell, in floating point.
    cid = {c_: k for k, c_ in enumerate(cells_ij)}
    nc = len(cells_ij)
    L = [[0.0] * nc for _ in range(nc)]
    res = [float(load[c_]) for c_ in cells_ij]
    col = {}                                    # side -> [(cell row, coefficient)]
    for c_ in cells_ij:
        for s, sg, ln in sides_of(*c_):
            if s in free:
                col.setdefault(s, []).append((cid[c_], sg * float(ln)))
                res[cid[c_]] -= sg * float(ln) * target[free[s]]
    for s, entries in col.items():
        ln = abs(entries[0][1])
        for r1, b1 in entries:
            for r2, b2 in entries:
                L[r1][r2] += b1 * b2 / ln
    lam = _solve(L, res)
    flow = {s: fr(target[free[s]] + sum(b * lam[r] for r, b in col[s]) / abs(col[s][0][1]))
            for s in free}
    # Make the balance exact: push each cell's leftover load down its tree to a held side.
    left = {c_: load[c_] - sum(sg * ln * flow[s] for s, sg, ln in sides_of(*c_) if s in free)
            for c_ in cells_ij}
    for c_ in reversed(order):
        s, p = parent[c_]
        sg, ln = next((sg, ln) for t, sg, ln in sides_of(*c_) if t == s)
        d = left[c_] / (sg * ln)
        flow[s] += d
        left[c_] = Fraction(0)
        if p is not None:
            sgp, lnp = next((sg2, ln2) for t, sg2, ln2 in sides_of(*p) if t == s)
            left[p] -= sgp * lnp * d

    # 2. In each cell, a flux with exactly these flows across its sides and divergence rhs.
    sp, spy = {}, {}
    for (i, j) in cells_ij:
        x0, x1, y0, y1 = xs[i], xs[i + 1], ys[j], ys[j + 1]
        hx, hy = x1 - x0, y1 - y0
        r = rhs[(i, j)]
        G = _p2_swap(_p2_antix(_p2_swap(r)))                    # ∫_0^y r
        gy0 = [[t] for t in _p2_along(G, "bottom", y0)]
        gy1 = [[t] for t in _p2_along(G, "bottom", y1)]
        my = _p2_scale(1 / hy, _p2_add(gy1, _p2_scale(-1, gy0)))  # mean over y, in x
        m = load[(i, j)] / (hx * hy)
        By = _p2_add(_p2_add(G, _p2_scale(-1, gy0)), _p2_scale(-1, _p2_mul(my, [[-y0, 1]])))
        H = _p2_antix(_p2_add(my, [[-m]]))
        h0 = _p2_along(H, "left", x0)
        Ax = _p2_add(H, [[-(h0[0] if h0 else 0)]])
        fl, fr_, fb, ft = (flow.get(("x", i, j), Fraction(0)),
                           flow.get(("x", i + 1, j), Fraction(0)),
                           flow.get(("y", i, j), Fraction(0)),
                           flow.get(("y", i, j + 1), Fraction(0)))
        sp[(i, j)] = _p2_add(Ax, [[fl - (fr_ - fl) * x0 / hx], [(fr_ - fl) / hx]])
        spy[(i, j)] = _p2_add(By, [[fb - (ft - fb) * y0 / hy, (ft - fb) / hy]])

    # 3. psi: one unknown per node of the plate, except that all nodes of a stretch of insulated
    # sides share one, and one node of each connected part is fixed at 0.
    parent_n = {}

    def find(v):
        while parent_n.get(v, v) != v:
            v = parent_n[v]
        return v
    for s in bnd:
        if insulated_side(s):
            k, i, j = s
            nds = ([(2 * i, 2 * j + d) for d in range(3)] if k == "x"
                   else [(2 * i + d, 2 * j) for d in range(3)])
            for nd in nds[1:]:
                ra, rb = find(nd), find(nds[0])
                if ra != rb:
                    parent_n[ra] = rb
    comp = {}
    for c0 in cells_ij:
        if c0 in comp:
            continue
        comp[c0] = c0
        stack = [c0]
        while stack:
            i, j = stack.pop()
            for nb in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
                if nb in inside and inside[nb] and nb not in comp:
                    comp[nb] = c0
                    stack.append(nb)
    gauges = {find((2 * c0[0], 2 * c0[1])) for c0 in set(comp.values())}
    gid = {}
    for (i, j) in cells_ij:
        for A_ in range(3):
            for B_ in range(3):
                r_ = find((2 * i + A_, 2 * j + B_))
                if r_ not in gauges and r_ not in gid:
                    gid[r_] = len(gid)
    n = len(gid)
    K = [[0.0] * n for _ in range(n)]
    Fv = [0.0] * n
    for (i, j) in cells_ij:
        x0f, x1f, y0f, y1f = (float(v) for v in (xs[i], xs[i + 1], ys[j], ys[j + 1]))
        xn, yn = [x0f, (x0f + x1f) / 2, x1f], [y0f, (y0f + y1f) / 2, y1f]
        uxf = [[float(c_) for c_ in row] for row in _p2_dx(uh[(i, j)])]
        uyf = [[float(c_) for c_ in row] for row in _p2_dy(uh[(i, j)])]
        spf = [[float(c_) for c_ in row] for row in sp[(i, j)]]
        spyf = [[float(c_) for c_ in row] for row in spy[(i, j)]]
        for px, py, w in _cell_points(x0f, x1f, y0f, y1f):
            gxv = float(A_c[(i, j)]) * _p2_eval(uxf, px, py) - _p2_eval(spf, px, py)
            gyv = float(A_c[(i, j)]) * _p2_eval(uyf, px, py) - _p2_eval(spyf, px, py)
            vals = {}
            for A_ in range(3):
                for B_ in range(3):
                    r_ = gid.get(find((2 * i + A_, 2 * j + B_)))
                    if r_ is None:
                        continue
                    lx, ly = _q2(xn, A_, px), _q2(yn, B_, py)
                    dx_, dy_ = _q2d(xn, A_, px) * ly, lx * _q2d(yn, B_, py)
                    ox, oy = vals.get(r_, (0.0, 0.0))
                    vals[r_] = (ox + dx_, oy + dy_)
            for r1, (vx, vy) in vals.items():
                Fv[r1] += w * (gxv * vy - gyv * vx)
                for r2, (wx, wy) in vals.items():
                    K[r1][r2] += w * (vx * wx + vy * wy)
    sol = _solve(K, Fv) if n else []

    def psi(I, J):
        r_ = gid.get(find((I, J)))
        return fr(sol[r_]) if r_ is not None else Fraction(0)
    sx, sy = {}, {}
    for (i, j) in cells_ij:
        xn = [xs[i], (xs[i] + xs[i + 1]) / 2, xs[i + 1]]
        yn = [ys[j], (ys[j] + ys[j + 1]) / 2, ys[j + 1]]
        p = []
        for A_ in range(3):
            for B_ in range(3):
                p = _p2_add(p, _p2_scale(psi(2 * i + A_, 2 * j + B_),
                                         _p2_outer(_lagrange(xn, A_), _lagrange(yn, B_))))
        sx[(i, j)] = _p2_add(sp[(i, j)], _p2_dy(p))
        sy[(i, j)] = _p2_add(spy[(i, j)], _p2_scale(-1, _p2_dx(p)))
    eta2 = plate_eta2(A_c, xs, ys, uh, sx, sy)
    if tol is None:
        tol = Fraction(math.ceil(math.sqrt(eta2) * 1.0001 * 10 ** 9), 10 ** 9)

    def pj(p):
        return [[_rat(c_) for c_ in row] for row in p]

    def per(D, i, j):
        return pj(D[(i, j)]) if (i, j) in D else []
    out = {"kind": "plate-error", "a": _rat(a), "f": pj(f), "x": [_rat(v) for v in xs],
           "y": [_rat(v) for v in ys],
           "uh": [[per(uh, i, j) for j in range(M)] for i in range(N)],
           "sx": [[per(sx, i, j) for j in range(M)] for i in range(N)],
           "sy": [[per(sy, i, j) for j in range(M)] for i in range(N)],
           "tol": _rat(fr(tol))}
    if cc:
        out["c"] = _rat(cc)
    if a_cells is not None:
        out["aCells"] = [[_rat(A_c[(i, j)]) for j in range(M)] for i in range(N)]
    if c_cells is not None:
        out["cCells"] = [[_rat(C_c[(i, j)]) for j in range(M)] for i in range(N)]
    if f_cells is not None:
        out["fCells"] = [[pj(F_c[(i, j)]) for j in range(M)] for i in range(N)]
    if gq:
        out["g"] = pj(gq)
    ins = set(insulated)
    if ins and not custom:
        out["insulated"] = [e for e in _EDGES if e in ins]
    _shape_json(out, N, M, inside, insX, insY, custom)
    return out


def _p2_mul(p, q):
    """Product of two polynomials in ``x`` and ``y`` (rows: powers of ``x``)."""
    out = [[Fraction(0)] * (max((len(r) for r in p), default=0) + max((len(r) for r in q),
                                                                     default=0))
           for _ in range(len(p) + len(q))]
    for k, r in enumerate(p):
        for l, c in enumerate(r):
            for k2, r2 in enumerate(q):
                for l2, c2 in enumerate(r2):
                    out[k + k2][l + l2] += c * c2
    return out


def _p2_intrect(p, x0, x1, y0, y1):
    """The exact integral of ``p`` over ``[x0, x1] × [y0, y1]`` (fractions)."""
    tot = Fraction(0)
    for k, r in enumerate(p):
        ix = (Fraction(x1) ** (k + 1) - Fraction(x0) ** (k + 1)) / (k + 1)
        for l, c in enumerate(r):
            tot += c * ix * (Fraction(y1) ** (l + 1) - Fraction(y0) ** (l + 1)) / (l + 1)
    return tot


def plate_goal(cert, weight, digits=12):
    """Add a ``goal`` to a ``plate-error`` certificate: a guaranteed range for the quantity
    ``J(u) = Σ ∫ weight · u`` over the cells (``weight[i][j]`` is a polynomial per cell; for
    the average over a region, ``1 / area`` on its cells and ``[]`` elsewhere).

    It solves the dual problem ``−a Δz + c z = weight`` (same grid, materials and edges, held
    edges at 0) with bilinear elements and builds its balanced flux. The checker proves that
    for every exact solution, ``J(u)`` lies in ``[lo, hi]``, with ``J_h ± tol · tol*`` (the two
    energy bounds) rounded outward. Returns a new certificate."""
    def q(r):
        return read_fraction(r)

    def poly(P):
        return [[q(c) for c in row] for row in P]
    xs = [q(v) for v in cert["x"]]
    ys = [q(v) for v in cert["y"]]
    N, M = len(xs) - 1, len(ys) - 1
    a_cells = ([[q(v) for v in col] for col in cert["aCells"]] if "aCells" in cert
               else [[q(cert["a"])] * M for _ in range(N)])
    c0 = q(cert["c"]) if "c" in cert else Fraction(0)
    c_cells = ([[q(v) for v in col] for col in cert["cCells"]] if "cCells" in cert
               else [[c0] * M for _ in range(N)])
    f_cells = ([[poly(P) for P in col] for col in cert["fCells"]] if "fCells" in cert
               else [[poly(cert["f"])] * M for _ in range(N)])
    w_cells = [[[[Fraction(c) for c in row] for row in weight[i][j]] for j in range(M)]
               for i in range(N)]
    ins = cert.get("insulated", [])
    shape = dict(cells=cert.get("cells"), insulated_x=cert.get("insulatedX"),
                 insulated_y=cert.get("insulatedY"))
    inside, _, _ = _plate_shape(N, M, shape["cells"])
    Z = plate_fem(a=1, f=[], x=xs, y=ys, insulated=ins, a_cells=a_cells, c_cells=c_cells,
                  f_cells=w_cells, **shape)
    dual = plate_error_certificate(a=1, f=[], x=xs, y=ys, U=Z, insulated=ins, a_cells=a_cells,
                                   c_cells=c_cells, f_cells=w_cells, digits=digits, **shape)
    jh = Fraction(0)
    for i in range(N):
        for j in range(M):
            if not inside[(i, j)]:
                continue
            uh = poly(cert["uh"][i][j])
            zh = poly(dual["uh"][i][j])
            g = _p2_add(_p2_add(_p2_mul(w_cells[i][j], uh), _p2_mul(f_cells[i][j], zh)),
                        _p2_scale(-1, _p2_add(
                            _p2_scale(a_cells[i][j], _p2_add(
                                _p2_mul(_p2_dx(zh), _p2_dx(uh)), _p2_mul(_p2_dy(zh), _p2_dy(uh)))),
                            _p2_scale(c_cells[i][j], _p2_mul(zh, uh)))))
            jh += _p2_intrect(g, xs[i], xs[i + 1], ys[j], ys[j + 1])
    r = q(cert["tol"]) * q(dual["tol"])
    den = 10 ** digits
    lo = Fraction(math.floor((jh - r) * den), den)
    hi = Fraction(math.ceil((jh + r) * den), den)
    out = dict(cert)
    out["goal"] = {"weight": [[[[_rat(c) for c in row] for row in w_cells[i][j]]
                               for j in range(M)] for i in range(N)],
                   "zh": dual["uh"], "tx": dual["sx"], "ty": dual["sy"],
                   "lo": _rat(lo), "hi": _rat(hi)}
    return out


def _q2(nodes, i, t):
    """Value at t of the quadratic Lagrange polynomial that is 1 at nodes[i] (floats)."""
    v = 1.0
    for j, s in enumerate(nodes):
        if j != i:
            v *= (t - s) / (nodes[i] - s)
    return v


def _q2d(nodes, i, t):
    """Derivative at t of the quadratic Lagrange polynomial that is 1 at nodes[i] (floats)."""
    tot = 0.0
    for k, sk in enumerate(nodes):
        if k == i:
            continue
        v = 1.0 / (nodes[i] - sk)
        for j, s in enumerate(nodes):
            if j not in (i, k):
                v *= (t - s) / (nodes[i] - s)
        tot += v
    return tot


def plate_eta2(a, xs, ys, uh, sx, sy) -> float:
    """``η² = Σ ∫ |σ − a ∇u_h|² / a`` (floats, by Gauss points; the checker computes it
    exactly). ``a`` is one number, or a dict of per-cell values."""
    tot = 0.0
    for (i, j), p in uh.items():
        aij = a[(i, j)] if isinstance(a, dict) else a
        tx = _p2_add(sx[(i, j)], _p2_scale(-aij, _p2_dx(p)))
        ty = _p2_add(sy[(i, j)], _p2_scale(-aij, _p2_dy(p)))
        txf = [[float(c) for c in row] for row in tx]
        tyf = [[float(c) for c in row] for row in ty]
        for px, py, w in _cell_points(float(xs[i]), float(xs[i + 1]), float(ys[j]),
                                      float(ys[j + 1])):
            tot += w * (_p2_eval(txf, px, py) ** 2 + _p2_eval(tyf, px, py) ** 2) / float(aij)
    return tot
