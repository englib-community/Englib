"""englib_cert: produce Englib certificates in Python and check them with Lean.

Standard library only (exact arithmetic with ``fractions.Fraction``). One
producer per certificate kind of the Lean checker (see
``docs/certificate-format.md`` in the Englib repository):

========================  ==========================================================
kind                      producer
========================  ==========================================================
``truss-equilibrium``     ``solve_exact`` + ``to_certificate`` (``TrussProblem``)
``truss-design``          ``design_certificate`` (``Member``)
``truss-stability``       ``stability_certificate``, ``assembly_certificate``
``dlti-lyapunov``         ``lyapunov_certificate``
``dlti-switched-lyapunov``  ``switched_lyapunov_certificate`` (``jitter_loop``)
``dlti-dwell-time``      ``dwell_time_certificate``
``dlti-bounded-real``     ``bounded_real_certificate`` (``hinf_norm_estimate``)
``ctlti-lyapunov``        ``ct_lyapunov_certificate``
``ctlti-bounded-real``    ``ct_bounded_real_certificate`` (``ct_hinf_norm_estimate``)
``dlti-h2``               ``h2_certificate``
``ctlti-h2``              ``ct_h2_certificate``
``dlti-lqr``              ``lqr_certificate`` (``lqr_gain``, ``lqr_cost_bounds``)
``servo-tracking``        ``servo_certificate`` (``following_bound``)
``dlti-small-gain``       ``small_gain_certificate``
``feedback-linearization`` ``feedback_linearization_certificate``
``sliding-mode`` ``sliding_mode_certificate``
``dlti-passivity``        ``passivity_certificate``
``ctlti-passivity``       ``ct_passivity_certificate``
``dlti-invariant-ellipsoid`` ``invariant_ellipsoid_certificate`` (``ellipsoid_contains``)
``ctlti-invariant-ellipsoid`` ``invariant_ellipsoid_certificate(continuous=True)``
``dlti-switched-invariant-ellipsoid`` ``switched_invariant_ellipsoid_certificate``
``pipe-network``          ``pipe_network_certificate`` (``PipeNetwork``)
``dc-power-flow``         ``dc_power_flow_certificate`` (``DCGrid``; N−1, generators)
``vibration-frequency``   ``frequency_certificate``
``forced-vibration``      ``forced_vibration_certificate``
``vibration-decay``       ``vibration_decay_certificate``
``static-equilibrium``    ``static_equilibrium_certificate``
``k-eff-bounds``          ``k_eff_certificate``
``k-eff-validation``      ``k_eff_validation_certificate``
``core-cooling``          ``core_cooling_certificate``
``steam-generator``       ``steam_generator_certificate``
``containment``           ``containment_certificate``
``pump``                  ``pump_certificate``
``heat-exchanger``        ``heat_exchanger_certificate``
``ac-grid``               ``ac_grid_certificate``
``spring``                ``spring_certificate``
``joint-group``           ``joint_group_certificate``
``pid``                   ``pid_certificate``
``chemical-equilibrium``  ``chemical_equilibrium_certificate``
``column``                ``column_certificate``
``bill``                  ``bill_certificate``
``cables``                ``cables_certificate``
``pv-string``             ``pv_string_certificate``
``erlang``                ``erlang_certificate``
``clash``                 ``clash_certificate``
``root``                  ``root_certificate``
``buckling``              ``buckling_certificate``
``potential-network``     ``potential_network_certificate``
``robust``                ``robust_certificate``
``combinations``          ``combinations_certificate``
``linear-system``         ``linear_system_certificate``
``plastic-collapse``      ``plastic_collapse_certificate``
``lp-optimal``            ``lp_optimal_certificate``
``sprayer``               ``sprayer_certificate``
``stall``                 ``stall_certificate``
``sterilization``         ``sterilization_certificate``
``deadweight``            ``deadweight_certificate``
``grade``                 ``grade_certificate``
``biogas``                ``biogas_certificate``
``contour``               ``contour_certificate``
``break-even``            ``break_even_certificate``
``scaffold``              ``scaffold_certificate``
``thermal-shock``         ``thermal_shock_certificate``
``motion-profile``        ``motion_profile_certificate``
``divider``               ``divider_certificate``
``recycling``             ``recycling_certificate``
``risk-reserve``           ``risk_reserve_certificate``
``landauer``              ``landauer_certificate``
``traverse``              ``traverse_certificate``
``runoff``                ``runoff_certificate``
``compost``               ``compost_certificate``
``conveyor``              ``conveyor_certificate``
``torsion-box``           ``torsion_box_certificate``
``pcr``                   ``pcr_certificate``
``bragg``                 ``bragg_certificate``
``following``             ``following_certificate``
``ramp``                  ``ramp_certificate``
``capacity``              ``capacity_certificate``
``draught``               ``draught_certificate``
``loan``                  ``loan_certificate``
``weight-balance``        ``weight_balance_certificate``
``hazard``                ``hazard_certificate``
``parcel-area``           ``parcel_area_certificate``
``ald``                   ``ald_certificate``
``irrigation``            ``irrigation_certificate``
``aeration``              ``aeration_certificate``
``remediation``           ``remediation_certificate``
``crack``                 ``crack_certificate``
``bearing``               ``bearing_certificate``
``fibre``                 ``fibre_certificate``
``joists``                ``joists_certificate``
``reverberation``         ``reverberation_certificate``
``vessel``                ``vessel_certificate``
``retaining-wall``        ``retaining_wall_certificate``
``boiler``                ``boiler_certificate``
``turbine``               ``turbine_certificate``
``wet-steam``             ``wet_steam_certificate``
``wet-turbine``           ``wet_turbine_certificate``
``water``                 ``water_certificate``
``braking``               ``braking_certificate``
``route``                 ``route_certificate``
``risk``                  ``risk_certificate``
``cable``                 ``cable_certificate``
``storeys``               ``storeys_certificate``
``logic``                 ``logic_certificate``
``amplifier``             ``amplifier_certificate``
``queue``                 ``queue_certificate``
``sampling``              ``sampling_certificate``
``dosing``                ``dosing_certificate``
``tolerance``             ``tolerance_certificate``
``concrete-section``      ``concrete_section_certificate``
``schedule``              ``schedule_certificate``
``floating``              ``floating_certificate``
``drift``                 ``drift_certificate``
``footing``               ``footing_certificate``
``heat-loss``             ``heat_loss_certificate``
``flash``                 ``flash_certificate``
``storage``               ``storage_certificate``
``pipe-loss``             ``pipe_loss_certificate``
``fatigue``               ``fatigue_certificate``
``circuit``               ``circuit_certificate`` (``Branch``)
``beam``                  ``beam_certificate``
``frame``                 ``frame_certificate`` (``FrameMember``)
``nuclear-steel``         ``nuclear_steel_certificate``
``main-circuit``          ``main_circuit_certificate``
``worker-dose``           ``worker_dose_certificate``
``cash-flow``             ``cash_flow_certificate``
========================  ==========================================================

``check(certs)`` runs ``englib-check`` and returns one ``CheckResult`` per
certificate. It uses the checker's container image when ``image=`` or the
environment variable ``ENGLIB_IMAGE`` is set (only ``docker`` or ``podman``
needed), otherwise a built Englib checkout: inside the repository it is found
automatically; for an installed package set ``ENGLIB_HOME`` (or pass
``checker=``). ``check(certs, report=True)`` adds the SHA-256 of each
certificate, the Englib version and commit, and the Lean function and type
the verdict rests on. The producers themselves need no Lean installation.

The producers are **untrusted**: the Lean checker decides. A verified
certificate establishes that the *stated mathematical model* has the claimed
property. It does not establish that a physical structure or system is safe;
see DISCLAIMER.md in the Englib repository.
"""

from __future__ import annotations

import json
import itertools
import math
import os
import shutil
import subprocess
import tempfile
from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence

Vec = list[Fraction]

#: Englib checkout used by ``check`` (default: the repository containing this
#: package; set the ENGLIB_HOME environment variable for an installed package).
ENGLIB_HOME = Path(os.environ.get("ENGLIB_HOME", Path(__file__).resolve().parents[2]))
#: Container image of the checker used by ``check`` when set (no Lean installation needed).
ENGLIB_IMAGE = os.environ.get("ENGLIB_IMAGE")
#: Program that runs the container image (``docker`` or ``podman``).
CONTAINER_TOOL = os.environ.get("ENGLIB_CONTAINER_TOOL", "docker")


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


def equilibrium_system(p: TrussProblem) -> tuple[list[list[Fraction]], list[Fraction]]:
    """Assemble ``A z = b`` with unknowns ``z = (q_0..q_{m-1}, reactions...)``.

    Row ``(i, k)`` is nodal equilibrium of node ``i`` in direction ``k``.
    """
    d, m = p.dim, len(p.elements)
    dofs = p.restrained_dofs()
    rows = p.n * d
    A = [[Fraction(0)] * (m + len(dofs)) for _ in range(rows)]
    b = [Fraction(0)] * rows
    for e, (u, v) in enumerate(p.elements):
        for k in range(d):
            A[u * d + k][e] += p.coords[v][k] - p.coords[u][k]
            A[v * d + k][e] += p.coords[u][k] - p.coords[v][k]
    for j, (i, k) in enumerate(dofs):
        A[i * d + k][m + j] = Fraction(1)
    for i in range(p.n):
        for k in range(d):
            b[i * d + k] = -p.loads[i][k]
    return A, b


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


def solve_exact(p: TrussProblem) -> tuple[list[Fraction], list[Vec]]:
    """Return force densities ``q`` and the reaction field ``r`` (per node)."""
    A, b = equilibrium_system(p)
    z = gauss_solve(A, b)
    m = len(p.elements)
    r = [[Fraction(0)] * p.dim for _ in range(p.n)]
    for j, (i, k) in enumerate(p.restrained_dofs()):
        r[i][k] = z[m + j]
    return z[:m], r


def _rat(x: Fraction | int) -> dict:
    x = Fraction(x)
    return {"num": x.numerator, "den": x.denominator}


def to_certificate(p: TrussProblem, q: Iterable[Fraction], r: Sequence[Vec]) -> dict:
    """Encode a claimed solution in the Englib certificate format."""
    return {
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v, "q": _rat(qe)} for (u, v), qe in zip(p.elements, q)],
        "loads": [[_rat(x) for x in row] for row in p.loads],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
        "reactions": [[_rat(x) for x in row] for row in r],
    }


# ---------------------------------------------------------------------------
# Design certificates: equilibrium + member strength and buckling
# (kind = "truss-design")
# ---------------------------------------------------------------------------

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
#: Strength law known to the checker.
ALLOWABLE_STRESS_V1 = ("allowable-stress", 1)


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


def design_certificate(p: TrussProblem, members: Sequence[Member], buckling: Buckling,
                       q: Sequence[Fraction] | None = None, r: Sequence[Vec] | None = None,
                       strength_law: tuple[str, int] = ALLOWABLE_STRESS_V1) -> dict:
    """A ``truss-design`` certificate: the exact equilibrium state (solved
    here unless ``q``, ``r`` are given), member properties and the laws."""
    if q is None or r is None:
        q, r = solve_exact(p)
    cert = {"kind": "truss-design", **to_certificate(p, q, r)}
    cert["members"] = [{"area": _rat(m.area), "allowableStress": _rat(m.allowable_stress),
                        "yieldStress": _rat(m.yield_stress),
                        "youngModulus": _rat(m.young_modulus), "secondMoment": _rat(m.second_moment)}
                       for m in members]
    cert["strengthLaw"] = {"name": strength_law[0], "version": strength_law[1]}
    cert["bucklingLaw"] = {"name": buckling.law[0], "version": buckling.law[1]}
    cert["bucklingFactor"] = _rat(Fraction(buckling.factor))
    cert["effectiveLengthFactor"] = _rat(Fraction(buckling.length_factor))
    cert["piSqLower"] = _rat(Fraction(buckling.pi_sq))
    return cert


# ---------------------------------------------------------------------------
# Stability / mechanism certificates (kind = "truss-stability")
# ---------------------------------------------------------------------------

def sorted_restrained_dofs(p: TrussProblem) -> list[tuple[int, int]]:
    """Restrained ``(node, dof)`` pairs sorted by ``node * d + dof``.

    This is the row order of the reaction part of a right inverse."""
    return sorted(set(p.restrained_dofs()))


def statics_matrix(p: TrussProblem) -> list[list[Fraction]]:
    """``S = [A | E]``: rows ``node*d + dof``, columns elements then sorted restrained DOFs."""
    d, m = p.dim, len(p.elements)
    dofs = sorted_restrained_dofs(p)
    S = [[Fraction(0)] * (m + len(dofs)) for _ in range(p.n * d)]
    for e, (u, v) in enumerate(p.elements):
        for k in range(d):
            S[u * d + k][e] += p.coords[v][k] - p.coords[u][k]
            S[v * d + k][e] += p.coords[u][k] - p.coords[v][k]
    for j, (i, k) in enumerate(dofs):
        S[i * d + k][m + j] = Fraction(1)
    return S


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


def left_null_vector(S: Sequence[Sequence[Fraction]]) -> list[Fraction] | None:
    """A nonzero ``u`` with ``Sᵀ u = 0``, or ``None`` if ``S`` has full row rank."""
    St = _transpose(S)
    R, piv = _rref(St)
    nvars = len(S)
    free = [c for c in range(nvars) if c not in piv]
    if not free:
        return None
    f = free[0]
    u = [Fraction(0)] * nvars
    u[f] = Fraction(1)
    for row, c in enumerate(piv):
        u[c] = -R[row][f]
    # scale to integers for readability
    from math import lcm
    den = lcm(*(x.denominator for x in u))
    return [x * den for x in u]


def inverse(X: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Exact inverse of a nonsingular square matrix."""
    n = len(X)
    aug = [list(row) + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(X)]
    R, piv = _rref(aug)
    if piv[:n] != list(range(n)):
        raise ValueError("matrix is singular")
    return [row[n:] for row in R]


def stability_certificate(p: TrussProblem) -> dict:
    """Exact rank analysis of ``S = [A | E]``.

    * full row rank  -> ``rightInverse`` ``G = Sᵀ (S Sᵀ)⁻¹`` (equal to ``S⁻¹`` when
      ``S`` is square, i.e. when the truss is statically determinate);
    * otherwise      -> ``mechanism``: a nonzero ``u`` with ``Sᵀ u = 0``.
    """
    S = statics_matrix(p)
    cert: dict = {
        "kind": "truss-stability",
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v} for u, v in p.elements],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
    }
    u = left_null_vector(S)
    if u is None:
        St = _transpose(S)
        G = _matmul(St, inverse(_matmul(S, St)))
        cert["rightInverse"] = [[_rat(x) for x in row] for row in G]
    else:
        d = p.dim
        cert["mechanism"] = [[_rat(u[i * d + k]) for k in range(d)] for i in range(p.n)]
    return cert


def _independent(rows: list[list[Fraction]]) -> bool:
    return len(_rref(rows)[1]) == len(rows) if rows else True


def rigid_modes(p: TrussProblem) -> list[list[list[Fraction]]]:
    """The ``d(d+1)/2`` rigid motions, in the checker's order: translations
    ``e_0 .. e_{d-1}``, then for each pair ``k < l`` the rotation
    ``x_l e_k - x_k e_l``. Each is a displacement field (``n`` rows of ``d``)."""
    d = p.dim
    modes = []
    for a in range(d):
        modes.append([[Fraction(int(k == a)) for k in range(d)] for _ in range(p.n)])
    for k in range(d):
        for l in range(k + 1, d):
            mode = []
            for x in p.coords:
                v = [Fraction(0)] * d
                v[k], v[l] = Fraction(x[l]), -Fraction(x[k])
                mode.append(v)
            modes.append(mode)
    return modes


def assembly_sequence(p: TrussProblem, rigid_base: bool = False
                      ) -> tuple[list[dict], list[dict] | None] | None:
    """Greedy Henneberg-type assembly, or ``None``.

    Repeatedly places a node held by ``d`` independent constraints: members
    to nodes already placed, or *fixed* directions of the node. Each step
    lists the chosen constraints as ``{"element": j}`` or ``{"direction": k}``.

    * ``rigid_base=False`` (from the ground): fixed directions are the
      supports. Placing a node never prevents placing another, so the greedy
      search finds a sequence whenever one exists.
    * ``rigid_base=True``: fixed directions are chosen freely, up to
      ``d(d+1)/2`` of them (the *base*), as long as the rigid motions stay
      independent on them; the supports are checked separately. Returns
      ``(steps, base)``. This greedy choice is a heuristic.
    """
    d = p.dim
    restrained = set(p.restrained_dofs())
    D = d * (d + 1) // 2
    modes = rigid_modes(p) if rigid_base else []
    incident: list[list[int]] = [[] for _ in range(p.n)]
    for j, (a, b) in enumerate(p.elements):
        incident[a].append(j)
        incident[b].append(j)
    placed: set[int] = set()
    steps: list[dict] = []
    base: list[dict] = []
    base_rows: list[list[Fraction]] = []
    unit = lambda k: [Fraction(int(i == k)) for i in range(d)]

    def held_by(v: int) -> list[tuple[dict, list[Fraction]]]:
        cands: list[tuple[dict, list[Fraction]]] = []
        if not rigid_base:
            cands += [({"direction": k}, unit(k)) for k in range(d) if (v, k) in restrained]
        for j in incident[v]:
            a, b = p.elements[j]
            w = b if a == v else a
            if w in placed:
                cands.append(({"element": j},
                              [Fraction(p.coords[w][i]) - Fraction(p.coords[v][i]) for i in range(d)]))
        chosen: list[tuple[dict, list[Fraction]]] = []
        for c in cands:
            if len(chosen) < d and _independent([r for _, r in chosen] + [c[1]]):
                chosen.append(c)
        return chosen

    def place(v: int, chosen: list[tuple[dict, list[Fraction]]]) -> None:
        placed.add(v)
        steps.append({"node": v, "constraints": [c for c, _ in chosen]})
        for j in incident[v]:
            a, b = p.elements[j]
            work.append(b if a == v else a)

    work = deque(range(p.n))
    while len(placed) < p.n:
        while work:  # place every node held by d constraints
            v = work.popleft()
            if v not in placed and len(chosen := held_by(v)) == d:
                place(v, chosen)
        if len(placed) == p.n:
            break
        if not rigid_base:
            return None
        # rigid base: take the best-held node, complete it with base directions
        v, chosen = max(((v, held_by(v)) for v in range(p.n) if v not in placed),
                        key=lambda t: len(t[1]))
        for k in range(d):
            if len(chosen) == d:
                break
            row = [mode[v][k] for mode in modes]
            if (len(base) < D and _independent([r for _, r in chosen] + [unit(k)])
                    and _independent(base_rows + [row])):
                chosen.append(({"direction": k}, unit(k)))
                base.append({"node": v, "direction": k})
                base_rows.append(row)
        if len(chosen) < d:
            return None
        place(v, chosen)
    if rigid_base:
        if len(base) != D:
            return None
        # the supports must stop every rigid motion
        S = [[mode[i][k] for mode in modes] for i, k in restrained]
        if len(_rref(S)[1]) < D if S else D > 0:
            return None
        return steps, base
    return steps, None


def assembly_certificate(p: TrussProblem) -> dict | None:
    """A ``truss-stability`` certificate with an ``assembly`` sequence.

    Tries an assembly from the ground first, then one relative to a rigid
    base. Its size is linear in the truss (``d`` small integers per node),
    whereas a ``rightInverse`` has ``(m + r) · d n`` rationals. ``None`` when
    no sequence was found (a mechanism, or a stable truss that needs another
    certificate; use ``stability_certificate``)."""
    found = assembly_sequence(p) or assembly_sequence(p, rigid_base=True)
    if found is None:
        return None
    steps, base = found
    cert = {
        "kind": "truss-stability",
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v} for u, v in p.elements],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
        "assembly": steps,
    }
    if base is not None:
        cert["base"] = base
    return cert


# ---------------------------------------------------------------------------
# Lyapunov certificates for x[k+1] = A x[k] (kind = "dlti-lyapunov")
# ---------------------------------------------------------------------------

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


#: scales r tried for the shapes P_m (Lyapunov equation of A_m / r, so that λ ≈ r²): a small
#: r decays fast but makes a switch costly; the r with the shortest dwell time wins
DWELL_SHAPE_SCALES = tuple(Fraction(k, 20) for k in range(2, 21))
#: upper bound on each multiplier ``τᵢ`` in the float search of ``sector_certificate``, as a
#: multiple of ``COMMON_BOX`` (``P`` is searched in ``I ≼ P ≼ COMMON_BOX · I``)
SECTOR_TAU_BOX = 10.0
#: in continuous time, how many times the trial rate ``α`` is doubled (from
#: ``CT_SECTOR_ALPHA_START``) before the search stops looking for a faster one
CT_SECTOR_ALPHA_DOUBLINGS = 20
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


#: doubling steps, bisection steps on γ, and the relative margin added to the γ found
BR_ITERATIONS, BR_BISECTION_STEPS, BR_GAMMA_MARGIN = 100, 30, 1e-3
#: the strict margin δ in the Riccati equation (P − AᵀPA − CᵀC − … = δ I), so that the
#: rounded certificate stays positive definite
BR_DELTA = 1e-6
#: largest accepted relative residual of the floating-point Riccati solution
BR_RESIDUAL = 1e-9
#: denominators used to round the floating-point P and γ² to fractions
BR_ROUND_DENOMINATOR = 10**6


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


#: the pole ``α`` of the Cayley (bilinear) transform ``s = α (z − 1)/(z + 1)`` used to map a
#: continuous system to a discrete one with the same ``H∞`` norm and storage matrix
CT_CAYLEY_ALPHA = 1.0
#: strict margins tried, in order, until the rounded continuous certificate factorises
CT_DELTAS = (1e-6, 1e-4, 1e-3, 1e-2)
#: denominators used to round the continuous-time ``P`` (finer: its margins are thinner)
CT_ROUND_DENOMINATOR = 10**9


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

def ultimate_bound(cert: dict) -> Fraction:
    """Exact ultimate bound ``(1 + 1/η) γ / ((1 − (1 + η) ρ) ε)`` on every
    ``x[k]ᵢ²`` of a ``dlti-lyapunov`` certificate with a ``disturbance``, where
    ``γ = Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`` (the value ``englib-check`` proves)."""
    f = lambda r: Fraction(r["num"], r["den"])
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
    f = lambda r: Fraction(r["num"], r["den"])
    P = [[f(x) for x in row] for row in cert["P"]]
    eps = f(cert["epsilon"])
    common = ultimate_bound(cert) * eps  # (1 + 1/η) γ / (1 − ρ')
    G = inverse(P)
    return [G[i][i] * common for i in range(len(P))]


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


# ---------------------------------------------------------------------------
# Invariant ellipsoids with limits (kind = "dlti-/ctlti-invariant-ellipsoid")
# ---------------------------------------------------------------------------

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


def ellipsoid_contains(cert: dict, x) -> bool:
    """Whether the state ``x`` lies in the certified ellipsoid ``xᵀPx ≤ 1`` (exact)."""
    f = lambda r: Fraction(r["num"], r["den"])
    P = [[f(v) for v in row] for row in cert["P"]]
    x = [Fraction(v) for v in x]
    n = len(P)
    return sum((x[i] * P[i][j] * x[j] for i in range(n) for j in range(n)), Fraction(0)) <= 1


# ---------------------------------------------------------------------------
# Water distribution networks (kind = "pipe-network")
# ---------------------------------------------------------------------------

#: Head-loss laws Englib knows: name -> (version, exponent of |Q|), ``h = r Q |Q|^e``.
#: Flow exponents from the US EPA Draft EPANET 2.2 Users Manual (2019), Table 3.1.
HEAD_LOSS_LAWS = {"quadratic": (1, Fraction(1)), "hazen-williams": (1, Fraction(213, 250))}


@dataclass
class PipeNetwork:
    """Pipes ``(u, v, r)`` with head loss ``r Q |Q|^e`` (``law``: ``"quadratic"``, e = 1, or
    ``"hazen-williams"``, e = 0.852); reservoirs ``{node: head}``; demand per node. Coherent
    units, e.g. m, m³/s and the matching resistance."""

    n: int
    pipes: list[tuple[int, int, Fraction]]
    reservoirs: dict[int, Fraction]
    demands: list[Fraction]
    law: str = "quadratic"


def _solve_dense(M: list[list[float]], b: list[float]) -> list[float]:
    n = len(M)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(A[r][c]))
        if abs(A[piv][c]) < 1e-300:
            raise ValueError("singular Jacobian")
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]


def solve_pipe_network(net: PipeNetwork, iters: int = 100) -> tuple[list[float], list[float]]:
    """Floating-point steady state by Newton's method (untrusted): flows and heads."""
    ex = float(HEAD_LOSS_LAWS[net.law][1])
    m, junctions = len(net.pipes), [i for i in range(net.n) if i not in net.reservoirs]
    col = {i: m + k for k, i in enumerate(junctions)}
    Q = [0.01] * m
    H = [float(net.reservoirs.get(i, 0)) for i in range(net.n)]
    if junctions:
        h0 = max(float(h) for h in net.reservoirs.values())
        for i in junctions:
            H[i] = h0
    for _ in range(iters):
        F, J = [], []
        for e, (u, v, r) in enumerate(net.pipes):
            row = [0.0] * (m + len(junctions))
            row[e] = -(1 + ex) * float(r) * max(abs(Q[e]), 1e-9) ** ex
            if u in col:
                row[col[u]] += 1
            if v in col:
                row[col[v]] -= 1
            F.append(H[u] - H[v] - float(r) * Q[e] * abs(Q[e]) ** ex)
            J.append(row)
        for i in junctions:
            row = [0.0] * (m + len(junctions))
            out = float(net.demands[i])
            for e, (u, v, _) in enumerate(net.pipes):
                if u == i:
                    row[e] += 1; out += Q[e]
                if v == i:
                    row[e] -= 1; out -= Q[e]
            F.append(out)
            J.append(row)
        if max(abs(f) for f in F) < 1e-13:
            break
        dx = _solve_dense(J, [-f for f in F])
        Q = [q + d for q, d in zip(Q, dx[:m])]
        for i in junctions:
            H[i] += dx[col[i]]
    return Q, H


def pipe_network_certificate(net: PipeNetwork, max_den: int = 10**9) -> dict:
    """A ``pipe-network`` certificate: continuity exact, energy within a tolerance.

    Solves in floating point, then rationalises the flows of the pipes that
    close loops, computes all other flows **exactly** from continuity on a
    spanning forest rooted at the reservoirs, and propagates heads exactly
    along that forest. Only loop-closing pipes keep an energy residual; the
    tolerance is the largest residual (zero for branched networks with the quadratic law; with
    another law, the losses are rounded and a small margin is added)."""
    version, ex = HEAD_LOSS_LAWS[net.law]
    exact = ex == 1

    def loss_of(r: Fraction, q: Fraction) -> Fraction:
        if exact:
            return r * q * abs(q)
        return r * q * Fraction(round(float(abs(q)) ** float(ex) * 10**15), 10**15)

    Qf, _ = solve_pipe_network(net)
    m = len(net.pipes)
    incident: list[list[int]] = [[] for _ in range(net.n)]
    for e, (u, v, _) in enumerate(net.pipes):
        incident[u].append(e)
        incident[v].append(e)
    parent: dict[int, int | None] = {i: None for i in net.reservoirs}
    order = list(net.reservoirs)
    queue = deque(order)
    while queue:  # multi-source BFS: a forest with one reservoir per tree
        i = queue.popleft()
        for e in incident[i]:
            u, v, _ = net.pipes[e]
            w = v if u == i else u
            if w not in parent:
                parent[w] = e
                order.append(w)
                queue.append(w)
    if len(parent) < net.n:
        raise ValueError("some junction is not connected to a reservoir")
    tree = {e for e in parent.values() if e is not None}
    Q: list[Fraction | None] = [None] * m
    for e in range(m):
        if e not in tree:
            Q[e] = Fraction(Qf[e]).limit_denominator(max_den)
    for i in reversed(order):  # leaves first: solve continuity for the parent pipe
        e = parent[i]
        if e is None:
            continue
        out = Fraction(-net.demands[i])  # required net outflow at junction i
        for f in incident[i]:
            if f != e:
                u, v, _ = net.pipes[f]
                out -= Q[f] if u == i else -Q[f]
        u, v, _ = net.pipes[e]
        Q[e] = out if u == i else -out
    H: dict[int, Fraction] = dict(net.reservoirs)
    for i in order:  # parents first: exact heads along the forest
        e = parent[i]
        if e is None:
            continue
        u, v, r = net.pipes[e]
        loss = loss_of(r, Q[e])
        H[i] = H[u] - loss if v == i else H[v] + loss
        if not exact:  # keep the numbers short: the tolerance covers the rounding
            H[i] = Fraction(round(H[i] * 10**12), 10**12)
    residual = max((abs(H[u] - H[v] - loss_of(r, Q[e])) for e, (u, v, r) in enumerate(net.pipes)),
                   default=Fraction(0))
    if not exact:  # margin for the rounded powers
        residual += Fraction(1, 10**9) * max((abs(loss_of(r, Q[e])) for e, (_, _, r)
                                             in enumerate(net.pipes)), default=Fraction(1))
    tol = Fraction(-((-residual * 10**12) // 1), 10**12)  # round up to 1e-12
    out = {
        "kind": "pipe-network",
        "pipes": [{"u": u, "v": v, "resistance": _rat(r)} for u, v, r in net.pipes],
        "reservoirs": [{"node": i, "head": _rat(h)} for i, h in net.reservoirs.items()],
        "demands": [_rat(d) for d in net.demands],
        "flows": [_rat(q) for q in Q],
        "heads": [_rat(H[i]) for i in range(net.n)],
        "tolerance": _rat(tol),
    }
    if net.law != "quadratic":
        out["law"] = {"name": net.law, "version": version}
    return out


# ---------------------------------------------------------------------------
# DC power flow (kind = "dc-power-flow")
# ---------------------------------------------------------------------------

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


# ---------------------------------------------------------------------------
# Natural frequencies (kind = "vibration-frequency")
# ---------------------------------------------------------------------------

def _positive_definite(M: Sequence[Sequence[Fraction]]) -> bool:
    try:
        ldl(M)
        return True
    except ValueError:
        return False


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


# ---------------------------------------------------------------------------
# Static equilibrium of wrench systems (kind = "static-equilibrium")
# ---------------------------------------------------------------------------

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


# ---------------------------------------------------------------------------
# Bounds of the multiplication factor (kind = "k-eff-bounds")
# ---------------------------------------------------------------------------

def _solve_float(A, b):
    """Gaussian elimination with partial pivoting (floats)."""
    n = len(A)
    M = [list(map(float, row)) + [float(b[i])] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n + 1):
                M[r][k] -= f * M[c][k]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (M[i][n] - sum(M[i][k] * x[k] for k in range(i + 1, n))) / M[i][i]
    return x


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


# ---------------------------------------------------------------------------
# Validation of a criticality code (kind = "k-eff-validation"), core cooling
# ---------------------------------------------------------------------------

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


# ---------------------------------------------------------------------------
# Electric circuits (kind = "circuit")
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Branch:
    """A branch from node ``u`` to node ``v``: resistance ``r > 0``, reactance ``x``, voltage
    source ``(real, imaginary)`` pushing current from ``u`` to ``v``, limit of the current."""

    u: int
    v: int
    r: Fraction
    limit: Fraction
    x: Fraction = Fraction(0)
    source: tuple = (0, 0)


def circuit_certificate(branches: Sequence[Branch], voltage_limits: Sequence, ground: int = 0,
                        injections: dict | None = None) -> dict:
    """A ``circuit`` certificate, solved exactly. ``voltage_limits`` has one entry per node;
    ``injections`` maps a node to ``(real, imaginary)`` current fed in, which leaves at the
    ground. Values are peak values. In direct current leave reactances and imaginary parts out."""
    n = len(voltage_limits)
    J = [[Fraction(0), Fraction(0)] for _ in range(n)]
    for i, (a, b) in (injections or {}).items():
        for k, val in enumerate((Fraction(a), Fraction(b))):
            J[i][k] += val
            J[ground][k] -= val
    # Real and imaginary parts of the node equations: unknowns v_re[i], v_im[i].
    A = [[Fraction(0)] * (2 * n) for _ in range(2 * n)]
    rhs = [J[i // 2][i % 2] for i in range(2 * n)]
    adm = []
    for b in branches:
        r, x = Fraction(b.r), Fraction(b.x)
        if r <= 0:
            raise ValueError(f"branch {b.u}-{b.v}: the resistance must be positive")
        z = r * r + x * x
        g, s = r / z, -x / z
        er, ei = Fraction(b.source[0]), Fraction(b.source[1])
        adm.append((g, s, er, ei))
        for node, sign in ((b.u, 1), (b.v, -1)):
            for other, t in ((b.u, sign), (b.v, -sign)):
                A[2 * node][2 * other] += t * g
                A[2 * node][2 * other + 1] -= t * s
                A[2 * node + 1][2 * other] += t * s
                A[2 * node + 1][2 * other + 1] += t * g
            rhs[2 * node] -= sign * (g * er - s * ei)
            rhs[2 * node + 1] -= sign * (s * er + g * ei)
    free = [d for d in range(2 * n) if d // 2 != ground]
    sol = gauss_solve([[A[r][c] for c in free] for r in free], [rhs[r] for r in free])
    V = [Fraction(0)] * (2 * n)
    for d, val in zip(free, sol):
        V[d] = val
    q = lambda val: _rat(Fraction(val))
    out = []
    for b, (g, s, er, ei) in zip(branches, adm):
        dr = V[2 * b.u] - V[2 * b.v] + er
        di = V[2 * b.u + 1] - V[2 * b.v + 1] + ei
        out.append({"u": b.u, "v": b.v, "r": q(b.r), "x": q(b.x), "eRe": q(er), "eIm": q(ei),
                    "iRe": q(g * dr - s * di), "iIm": q(s * dr + g * di), "limit": q(b.limit)})
    return {"kind": "circuit", "ground": ground, "branches": out,
            "nodes": [{"jRe": q(J[i][0]), "jIm": q(J[i][1]), "vRe": q(V[2 * i]),
                       "vIm": q(V[2 * i + 1]), "limit": q(voltage_limits[i])}
                      for i in range(n)]}


# ---------------------------------------------------------------------------
# Beams and plane frames (kinds "beam" and "frame")
# ---------------------------------------------------------------------------

def beam_certificate(support, *, span, modulus, inertia, fibre, stress, deflection,
                     uniform=0, point=0) -> dict:
    """A ``beam`` certificate, in consistent units. ``support`` is ``"simple"`` (two
    supports, ``point`` at mid span) or ``"cantilever"`` (``point`` at the free end).
    ``fibre`` is the distance from the axis to the farthest fibre; ``stress`` and
    ``deflection`` are limits."""
    data = {"span": span, "uniform": uniform, "point": point, "modulus": modulus,
            "inertia": inertia, "fibre": fibre, "stress": stress, "deflection": deflection}
    return {"kind": "beam", "support": support,
            **{k: _rat(Fraction(x)) for k, x in data.items()}}


@dataclass(frozen=True)
class FrameMember:
    """A straight member from node ``u`` to node ``v``: stiffnesses ``ea`` and ``ei``, and
    strengths in axial force, shear and bending."""

    u: int
    v: int
    ea: Fraction
    ei: Fraction
    axial: Fraction
    shear: Fraction
    bending: Fraction


def _root_up(x: Fraction, digits: int = 9) -> Fraction:
    """A fraction at least the square root of ``x >= 0``, and close to it."""
    s = 10 ** digits
    n = x.numerator * x.denominator * s * s
    r = math.isqrt(n)
    return Fraction(r if r * r == n else r + 1, x.denominator * s)


def frame_certificate(coords, members: Sequence[FrameMember], loads: dict, supports: dict) -> dict:
    """A ``frame`` certificate. ``loads`` maps a node to ``(horizontal, vertical,
    anticlockwise moment)`` and ``supports`` maps a node to three flags (horizontal,
    vertical, rotation). The elastic state is computed with lengths rounded to fractions;
    equilibrium is exact whatever the rounding. Strength is checked by Lean, not here."""
    xy = [(Fraction(x), Fraction(y)) for x, y in coords]
    ndof = 3 * len(xy)
    P = [Fraction(0)] * ndof
    for i, row in loads.items():
        for k, x in enumerate(row):
            P[3 * i + k] = Fraction(x)
    fixed = {3 * i + k for i, flags in supports.items() for k in range(3) if flags[k]}
    free = [d for d in range(ndof) if d not in fixed]
    K = [[Fraction(0)] * ndof for _ in range(ndof)]
    parts = []
    for mb in members:
        dx, dy = xy[mb.v][0] - xy[mb.u][0], xy[mb.v][1] - xy[mb.u][1]
        l2 = dx * dx + dy * dy
        if l2 == 0:
            raise ValueError(f"member {mb.u}-{mb.v} has no length")
        ln = _root_up(l2)
        # Forces at the two ends, from a = fx dx + fy dy and the two end moments.
        fx, fy = [dx / l2, -dy / l2, -dy / l2], [dy / l2, dx / l2, dx / l2]
        B = [fx, fy, [0, 1, 0], [-t for t in fx], [-t for t in fy], [0, 0, 1]]
        ea, ei = Fraction(mb.ea), Fraction(mb.ei)
        k = [[ea * ln, 0, 0], [0, 4 * ei / ln, 2 * ei / ln], [0, 2 * ei / ln, 4 * ei / ln]]
        kb = [[sum(k[a][c] * B[r][c] for c in range(3)) for r in range(6)] for a in range(3)]
        dofs = [3 * mb.u, 3 * mb.u + 1, 3 * mb.u + 2, 3 * mb.v, 3 * mb.v + 1, 3 * mb.v + 2]
        for r in range(6):
            for c in range(6):
                K[dofs[r]][dofs[c]] += sum(B[r][a] * kb[a][c] for a in range(3))
        parts.append((B, kb, dofs, l2))
    sol = gauss_solve([[K[r][c] for c in free] for r in free], [P[r] for r in free])
    U = [Fraction(0)] * ndof
    for d, x in zip(free, sol):
        U[d] = x
    total = [Fraction(0)] * ndof
    out = []
    for mb, (B, kb, dofs, l2) in zip(members, parts):
        q = [sum(kb[a][c] * U[dofs[c]] for c in range(6)) for a in range(3)]
        end = [sum(B[r][a] * q[a] for a in range(3)) for r in range(6)]
        for d, x in zip(dofs, end):
            total[d] += x
        data = {"fx": end[0], "fy": end[1], "ms": end[2], "me": end[5], "axial": mb.axial,
                "shear": mb.shear, "bending": mb.bending, "bound": _root_up(q[0] ** 2 / l2)}
        out.append({"u": mb.u, "v": mb.v, **{n: _rat(Fraction(x)) for n, x in data.items()}})
    rows = lambda v: [[_rat(v[3 * i + k]) for k in range(3)] for i in range(len(xy))]
    react = [total[d] - P[d] if d in fixed else Fraction(0) for d in range(ndof)]
    return {"kind": "frame", "coords": [[_rat(x), _rat(y)] for x, y in xy], "loads": rows(P),
            "reactions": rows(react),
            "supports": [{"node": i, "restrained": [bool(f) for f in flags]}
                         for i, flags in supports.items()],
            "members": out}


# ---------------------------------------------------------------------------
# Steam generator, containment, nuclear pressure equipment
# ---------------------------------------------------------------------------

def _parameters(d) -> list:
    return [{"name": n, "value": _rat(Fraction(v))} for n, v in d.items()]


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


# ---------------------------------------------------------------------------
# Pumps and heat exchangers
# ---------------------------------------------------------------------------

def pump_bracket(*, shutoff, fall, static, loss, curve_error=0, pipe_error=0, digits: int = 6
                 ) -> tuple[Fraction, Fraction]:
    """A bracket of the flow where the pump curve ``shutoff - fall Q²`` meets the pipes
    ``static + loss Q²``, errors included, rounded outwards."""
    shutoff, fall, static, loss = (Fraction(x) for x in (shutoff, fall, static, loss))
    err = Fraction(curve_error) + Fraction(pipe_error)
    if fall + loss <= 0:
        raise ValueError("fall and loss must not both be zero")
    low = (shutoff - static - err) / (fall + loss)
    if low <= 0:
        raise ValueError("the pump may give no flow")
    s = 10 ** digits
    lo = Fraction(math.isqrt(low.numerator * s * s // low.denominator), s)
    return lo, _root_up((shutoff - static + err) / (fall + loss), digits)


def pump_certificate(*, shutoff, fall, curve_error, static, loss, pipe_error, suction,
                     suction_loss, required, margin, weight, efficiency, motor, tests,
                     bracket=None, conditions=None) -> dict:
    """A ``pump`` certificate, in consistent units (heads in length of fluid). ``tests`` is a
    list of dictionaries of parameters; each gives at least ``flow``. The checker refuses a
    flow outside the tests. ``bracket`` is computed when not given."""
    lo, hi = bracket or pump_bracket(shutoff=shutoff, fall=fall, static=static, loss=loss,
                                     curve_error=curve_error, pipe_error=pipe_error)
    data = {"shutoff": shutoff, "fall": fall, "curveError": curve_error, "static": static,
            "loss": loss, "pipeError": pipe_error, "suction": suction,
            "suctionLoss": suction_loss, "required": required, "margin": margin,
            "weight": weight, "efficiency": efficiency, "motor": motor, "lo": lo, "hi": hi}
    return {"kind": "pump", **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def pipe_loss_certificate(*, friction, length, diameter, roughness, speed, viscosity, gravity,
                          allowed, tests, conditions=None) -> dict:
    """A ``pipe-loss`` certificate, in consistent units. ``friction`` is an upper bound of the
    Darcy friction factor, found by the tests; each test gives at least ``reynolds`` and
    ``roughness`` (relative). The checker refuses a pipe outside the tests."""
    data = {"friction": friction, "length": length, "diameter": diameter, "roughness": roughness,
            "speed": speed, "viscosity": viscosity, "gravity": gravity, "allowed": allowed}
    return {"kind": "pipe-loss", **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def ac_grid_certificate(buses, lines, *, tolerance, low, high) -> dict:
    """An ``ac-grid`` certificate. ``buses`` is a list of ``(re, im, power)``, with ``power`` either
    ``(active, reactive)`` or ``None`` when it is free; ``lines`` one of ``(u, v, r, x, limit)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "ac-grid", "tolerance": q(tolerance), "low": q(low), "high": q(high),
            "buses": [{"re": q(e), "im": q(f), "active": q(p[0] if p else 0),
                       "reactive": q(p[1] if p else 0), "free": p is None} for e, f, p in buses],
            "lines": [{"u": u, "v": v, "r": q(r), "x": q(x), "limit": q(m)}
                      for u, v, r, x, m in lines]}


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


def pid_certificate(*, mass, damping, stiffness, kp, ki, kd) -> dict:
    """A ``pid`` certificate; ``mass`` is ``(smallest, largest)``."""
    data = {"massLow": mass[0], "massHigh": mass[1], "damping": damping, "stiffness": stiffness,
            "kp": kp, "ki": ki, "kd": kd}
    return {"kind": "pid", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def chemical_equilibrium_certificate(start, reactant, product, *, constant, bracket=None,
                                     bits: int = 20) -> dict:
    """A ``chemical-equilibrium`` certificate. The bracket is found by halving ``bits`` times, between the
    start and the end of the reaction, unless it is given."""
    s, k = [Fraction(x) for x in start], Fraction(constant)

    def residual(x):
        p, r = Fraction(1), k
        for c, u, v in zip(s, reactant, product):
            p, r = p * (c + (v - u) * x) ** v, r * (c + (v - u) * x) ** u
        return p - r

    lo, hi = bracket if bracket else (Fraction(0), min(c / u for c, u in zip(s, reactant) if u))
    for _ in range(0 if bracket else bits):
        mid = (lo + hi) / 2
        if residual(mid) < 0:
            lo = mid
        else:
            hi = mid
    q = lambda x: _rat(Fraction(x))
    return {"kind": "chemical-equilibrium", "start": [q(x) for x in s], "reactant": list(reactant),
            "product": list(product), "constant": q(k), "lo": q(lo), "hi": q(hi)}


def column_certificate(*, volatility, reflux, feed, top, share, above: int, stages: int) -> dict:
    """A ``column`` certificate: ``above`` of the ``stages`` are above the feed."""
    data = {"volatility": volatility, "reflux": reflux, "feed": feed, "top": top, "share": share}
    return {"kind": "column", **{k: _rat(Fraction(x)) for k, x in data.items()}, "above": above,
            "stages": stages}


def bill_certificate(quantity, price, *, budget) -> dict:
    """A ``bill`` certificate: largest quantity and largest price of each item, and the budget."""
    return {"kind": "bill", "quantity": [_rat(Fraction(x)) for x in quantity],
            "price": [_rat(Fraction(x)) for x in price], "budget": _rat(Fraction(budget))}


def cables_certificate(*, resistivity, length, current, area, max_drop) -> dict:
    """A ``cables`` certificate: one entry per circuit (Ω mm²/m, m, A, mm², V)."""
    def v(xs):
        return [_rat(Fraction(x)) for x in xs]
    return {"kind": "cables", "resistivity": v(resistivity), "length": v(length),
            "current": v(current), "area": v(area), "maxDrop": v(max_drop)}


def pv_string_certificate(*, inverter_max, voc, beta, tref, tmin, modules) -> dict:
    """A ``pv-string`` certificate: V, V, 1/K, °C, °C and the number of modules in series."""
    return {"kind": "pv-string", "inverterMax": _rat(Fraction(inverter_max)),
            "voc": _rat(Fraction(voc)), "beta": _rat(Fraction(beta)), "tref": _rat(Fraction(tref)),
            "tmin": _rat(Fraction(tmin)), "modules": int(modules)}


def erlang_certificate(*, traffic, lines, target) -> dict:
    """An ``erlang`` certificate: traffic (erlangs), number of lines, largest blocked share."""
    return {"kind": "erlang", "traffic": _rat(Fraction(traffic)), "lines": int(lines),
            "target": _rat(Fraction(target))}


def clash_certificate(boxes, clashes) -> dict:
    """A ``clash`` certificate: boxes as ``(lo, hi)`` corners and the list of clashing pairs."""
    return {"kind": "clash", "lo": [[_rat(Fraction(x)) for x in lo] for lo, _ in boxes],
            "hi": [[_rat(Fraction(x)) for x in hi] for _, hi in boxes],
            "clashes": [[int(a), int(b)] for a, b in clashes]}


def fibre_certificate(*, power, attenuation, length, losses, sensitivity, margin) -> dict:
    """A ``fibre`` certificate (dBm, dB/km, km, dB, dBm, dB)."""
    return {"kind": "fibre", "power": _rat(Fraction(power)), "attenuation": _rat(Fraction(attenuation)), "length": _rat(Fraction(length)), "losses": _rat(Fraction(losses)), "sensitivity": _rat(Fraction(sensitivity)), "margin": _rat(Fraction(margin))}


def joists_certificate(*, load, span, modulus, inertia, ratio) -> dict:
    """A ``joists`` certificate (N/m, m, Pa, m⁴, ratio)."""
    return {"kind": "joists", "load": [_rat(Fraction(x)) for x in load], "span": [_rat(Fraction(x)) for x in span], "modulus": [_rat(Fraction(x)) for x in modulus], "inertia": [_rat(Fraction(x)) for x in inertia], "ratio": [_rat(Fraction(x)) for x in ratio]}


def reverberation_certificate(*, volume, coefficient, area, max_time) -> dict:
    """A ``reverberation`` certificate (m³, 0 to 1, m², s)."""
    return {"kind": "reverberation", "volume": _rat(Fraction(volume)), "coefficient": [_rat(Fraction(x)) for x in coefficient], "area": [_rat(Fraction(x)) for x in area], "maxTime": _rat(Fraction(max_time))}


def vessel_certificate(*, pressure, radius, thickness, ratio, allowable) -> dict:
    """A ``vessel`` certificate (consistent units, e.g. MPa, mm, mm, ratio, MPa)."""
    return {"kind": "vessel", "pressure": _rat(Fraction(pressure)), "radius": _rat(Fraction(radius)), "thickness": _rat(Fraction(thickness)), "ratio": _rat(Fraction(ratio)), "allowable": _rat(Fraction(allowable))}


def retaining_wall_certificate(*, k, soil, height, weight, arm, friction, factor) -> dict:
    """A ``retaining-wall`` certificate (-, kN/m³, m, kN, m, -, -)."""
    return {"kind": "retaining-wall", "k": _rat(Fraction(k)), "soil": _rat(Fraction(soil)), "height": _rat(Fraction(height)), "weight": _rat(Fraction(weight)), "arm": _rat(Fraction(arm)), "friction": _rat(Fraction(friction)), "factor": _rat(Fraction(factor))}


def crack_certificate(*, shape, stress, size, toughness) -> dict:
    """A ``crack`` certificate (-, MPa, m, MPa √m)."""
    return {"kind": "crack", "shape": _rat(Fraction(shape)), "stress": _rat(Fraction(stress)), "size": _rat(Fraction(size)), "toughness": _rat(Fraction(toughness))}


def bearing_certificate(*, rating, exponent, turns, load, max_damage) -> dict:
    """A ``bearing`` certificate (kN, whole exponent, millions of turns, kN, share)."""
    return {"kind": "bearing", "rating": _rat(Fraction(rating)), "exponent": int(exponent), "turns": [_rat(Fraction(x)) for x in turns], "load": [_rat(Fraction(x)) for x in load], "maxDamage": _rat(Fraction(max_damage))}


def weight_balance_certificate(*, mass, arm, forward, aft, max_mass) -> dict:
    """A ``weight-balance`` certificate (kg, m, m, m, kg)."""
    return {"kind": "weight-balance", "mass": [_rat(Fraction(x)) for x in mass], "arm": [_rat(Fraction(x)) for x in arm], "forward": _rat(Fraction(forward)), "aft": _rat(Fraction(aft)), "maxMass": _rat(Fraction(max_mass))}


def hazard_certificate(*, conc, rfd, intake, frequency, duration, body_weight, averaging) -> dict:
    """A ``hazard`` certificate (consistent units, see the format guide)."""
    return {"kind": "hazard", "conc": [_rat(Fraction(x)) for x in conc], "rfd": [_rat(Fraction(x)) for x in rfd], "intake": _rat(Fraction(intake)), "frequency": _rat(Fraction(frequency)), "duration": _rat(Fraction(duration)), "bodyWeight": _rat(Fraction(body_weight)), "averaging": _rat(Fraction(averaging))}


def parcel_area_certificate(*, x, y, area) -> dict:
    """A ``parcel-area`` certificate (m, m, m²)."""
    return {"kind": "parcel-area", "x": [_rat(Fraction(x)) for x in x], "y": [_rat(Fraction(x)) for x in y], "area": _rat(Fraction(area))}


def ald_certificate(*, target, growth, cycles) -> dict:
    """A ``ald`` certificate (nm, nm per cycle, cycles)."""
    return {"kind": "ald", "target": _rat(Fraction(target)), "growth": _rat(Fraction(growth)), "cycles": int(cycles)}


def irrigation_certificate(*, kc, et0, rain, efficiency, applied) -> dict:
    """A ``irrigation`` certificate (-, mm, mm, 0 to 1, mm)."""
    return {"kind": "irrigation", "kc": _rat(Fraction(kc)), "et0": _rat(Fraction(et0)), "rain": _rat(Fraction(rain)), "efficiency": _rat(Fraction(efficiency)), "applied": _rat(Fraction(applied))}


def aeration_certificate(*, kla, saturation, uptake, minimum) -> dict:
    """A ``aeration`` certificate (1/h, mg/L, mg/(L h), mg/L)."""
    return {"kind": "aeration", "kla": _rat(Fraction(kla)), "saturation": _rat(Fraction(saturation)), "uptake": _rat(Fraction(uptake)), "minimum": _rat(Fraction(minimum))}


def remediation_certificate(*, start, target, rate, time) -> dict:
    """A ``remediation`` certificate (mg/kg, mg/kg, 1/day, days)."""
    return {"kind": "remediation", "start": _rat(Fraction(start)), "target": _rat(Fraction(target)), "rate": _rat(Fraction(rate)), "time": _rat(Fraction(time))}


def following_certificate(*, speed, reaction, leader_braking, follower_braking, gap) -> dict:
    """A ``following`` certificate (m/s, s, m/s², m/s², m)."""
    return {"kind": "following", "speed": _rat(Fraction(speed)), "reaction": _rat(Fraction(reaction)), "leaderBraking": _rat(Fraction(leader_braking)), "followerBraking": _rat(Fraction(follower_braking)), "gap": _rat(Fraction(gap))}


def ramp_certificate(*, rise, run, max_slope) -> dict:
    """A ``ramp`` certificate (m, m, rise over run)."""
    return {"kind": "ramp", "rise": _rat(Fraction(rise)), "run": _rat(Fraction(run)), "maxSlope": _rat(Fraction(max_slope))}


def capacity_certificate(*, capacity, demand) -> dict:
    """A ``capacity`` certificate (any unit, the same for capacity and demand of an item)."""
    return {"kind": "capacity", "capacity": [_rat(Fraction(x)) for x in capacity], "demand": [_rat(Fraction(x)) for x in demand]}


def draught_certificate(*, draught, density, lowest_density, max_draught) -> dict:
    """A ``draught`` certificate (m, kg/m³, kg/m³, m)."""
    return {"kind": "draught", "draught": _rat(Fraction(draught)), "density": _rat(Fraction(density)), "lowestDensity": _rat(Fraction(lowest_density)), "maxDraught": _rat(Fraction(max_draught))}


def loan_certificate(*, amount, rate, periods, payment) -> dict:
    """A ``loan`` certificate (money, rate per period, periods, money)."""
    return {"kind": "loan", "amount": _rat(Fraction(amount)), "rate": _rat(Fraction(rate)), "periods": int(periods), "payment": _rat(Fraction(payment))}


def traverse_certificate(*, legs, lengths, corrected) -> dict:
    """A ``traverse`` certificate (m)."""
    return {"kind": "traverse", "legs": [_rat(Fraction(x)) for x in legs], "lengths": [_rat(Fraction(x)) for x in lengths], "corrected": [_rat(Fraction(x)) for x in corrected]}


def runoff_certificate(*, coefficient, area, limit) -> dict:
    """A ``runoff`` certificate (no unit, m², no unit)."""
    return {"kind": "runoff", "coefficient": [_rat(Fraction(x)) for x in coefficient], "area": [_rat(Fraction(x)) for x in area], "limit": _rat(Fraction(limit))}


def compost_certificate(*, mass, carbon, nitrogen, low, high) -> dict:
    """A ``compost`` certificate (kg, fractions, ratios)."""
    return {"kind": "compost", "mass": [_rat(Fraction(x)) for x in mass], "carbon": [_rat(Fraction(x)) for x in carbon], "nitrogen": [_rat(Fraction(x)) for x in nitrogen], "low": _rat(Fraction(low)), "high": _rat(Fraction(high))}


def conveyor_certificate(*, density, area, speed, demand) -> dict:
    """A ``conveyor`` certificate (kg/m³, m², m/s, kg/s)."""
    return {"kind": "conveyor", "density": _rat(Fraction(density)), "area": _rat(Fraction(area)), "speed": _rat(Fraction(speed)), "demand": _rat(Fraction(demand))}


def torsion_box_certificate(*, torque, area, thickness, allowable) -> dict:
    """A ``torsion-box`` certificate (N·m, m², m, Pa)."""
    return {"kind": "torsion-box", "torque": _rat(Fraction(torque)), "area": _rat(Fraction(area)), "thickness": _rat(Fraction(thickness)), "allowable": _rat(Fraction(allowable))}


def pcr_certificate(*, initial, efficiency, cycles, target) -> dict:
    """A ``pcr`` certificate (copies, fraction, cycles, copies)."""
    return {"kind": "pcr", "initial": _rat(Fraction(initial)), "efficiency": _rat(Fraction(efficiency)), "cycles": int(cycles), "target": _rat(Fraction(target))}


def bragg_certificate(*, wavelength, index, thickness) -> dict:
    """A ``bragg`` certificate (nm, no unit, nm)."""
    return {"kind": "bragg", "wavelength": _rat(Fraction(wavelength)), "index": [_rat(Fraction(x)) for x in index], "thickness": [_rat(Fraction(x)) for x in thickness]}


def sprayer_certificate(*, flow, speed, width, max_rate) -> dict:
    """A ``sprayer`` certificate (m³/s, m/s, m, m³/m²)."""
    return {"kind": "sprayer", "flow": _rat(Fraction(flow)), "speed": _rat(Fraction(speed)), "width": _rat(Fraction(width)), "maxRate": _rat(Fraction(max_rate))}


def stall_certificate(*, weight, density, area, lift_coefficient, speed) -> dict:
    """A ``stall`` certificate (N, kg/m³, m², no unit, m/s)."""
    return {"kind": "stall", "weight": _rat(Fraction(weight)), "density": _rat(Fraction(density)), "area": _rat(Fraction(area)), "liftCoefficient": _rat(Fraction(lift_coefficient)), "speed": _rat(Fraction(speed))}


def sterilization_certificate(*, initial, reductions, target) -> dict:
    """A ``sterilization`` certificate (number, count, number)."""
    return {"kind": "sterilization", "initial": _rat(Fraction(initial)), "reductions": int(reductions), "target": _rat(Fraction(target))}


def deadweight_certificate(*, displacement, lightship, consumables, cargo) -> dict:
    """A ``deadweight`` certificate (t)."""
    return {"kind": "deadweight", "displacement": _rat(Fraction(displacement)), "lightship": _rat(Fraction(lightship)), "consumables": _rat(Fraction(consumables)), "cargo": _rat(Fraction(cargo))}


def grade_certificate(*, mass, gravity, rolling, grade, force) -> dict:
    """A ``grade`` certificate (kg, m/s², no unit, rise over run, N)."""
    return {"kind": "grade", "mass": _rat(Fraction(mass)), "gravity": _rat(Fraction(gravity)), "rolling": _rat(Fraction(rolling)), "grade": _rat(Fraction(grade)), "force": _rat(Fraction(force))}


def biogas_certificate(*, solids, methane_yield, heating_value, energy) -> dict:
    """A ``biogas`` certificate (kg, m³/kg, MJ/m³, MJ)."""
    return {"kind": "biogas", "solids": _rat(Fraction(solids)), "methaneYield": _rat(Fraction(methane_yield)), "heatingValue": _rat(Fraction(heating_value)), "energy": _rat(Fraction(energy))}


def contour_certificate(*, z1, z2, fraction, height) -> dict:
    """A ``contour`` certificate (m, m, no unit, m)."""
    return {"kind": "contour", "z1": _rat(Fraction(z1)), "z2": _rat(Fraction(z2)), "fraction": _rat(Fraction(fraction)), "height": _rat(Fraction(height))}


def break_even_certificate(*, price, variable_cost, fixed_cost, quantity) -> dict:
    """A ``break-even`` certificate (currency per unit, currency per unit, currency, units)."""
    return {"kind": "break-even", "price": _rat(Fraction(price)), "variableCost": _rat(Fraction(variable_cost)), "fixedCost": _rat(Fraction(fixed_cost)), "quantity": _rat(Fraction(quantity))}


def scaffold_certificate(*, surface, consumption, diffusivity, thickness) -> dict:
    """A ``scaffold`` certificate (mol/m³, mol/(m³·s), m²/s, m)."""
    return {"kind": "scaffold", "surface": _rat(Fraction(surface)), "consumption": _rat(Fraction(consumption)), "diffusivity": _rat(Fraction(diffusivity)), "thickness": _rat(Fraction(thickness))}


def thermal_shock_certificate(*, modulus, expansion, poisson, jump, strength) -> dict:
    """A ``thermal-shock`` certificate (Pa, 1/K, no unit, K, Pa)."""
    return {"kind": "thermal-shock", "modulus": _rat(Fraction(modulus)), "expansion": _rat(Fraction(expansion)), "poisson": _rat(Fraction(poisson)), "jump": _rat(Fraction(jump)), "strength": _rat(Fraction(strength))}


def motion_profile_certificate(*, distance, speed, acceleration, time) -> dict:
    """A ``motion-profile`` certificate (m, m/s, m/s², s)."""
    return {"kind": "motion-profile", "distance": _rat(Fraction(distance)), "speed": _rat(Fraction(speed)), "acceleration": _rat(Fraction(acceleration)), "time": _rat(Fraction(time))}


def divider_certificate(*, supply, r1_low, r1_high, r2_low, r2_high, low, high,
                        series=None, strict=None) -> dict:
    """A ``divider`` certificate (V, Ω, Ω, Ω, Ω, V, V).

    ``series`` ("E6" to "E96") names the series the resistors are bought from; ``strict``
    refuses resistors outside it instead of warning."""
    c = {"kind": "divider", "supply": _rat(Fraction(supply)), "r1Low": _rat(Fraction(r1_low)), "r1High": _rat(Fraction(r1_high)), "r2Low": _rat(Fraction(r2_low)), "r2High": _rat(Fraction(r2_high)), "low": _rat(Fraction(low)), "high": _rat(Fraction(high))}
    if series is not None:
        c["series"] = series
    if strict is not None:
        c["strict"] = strict
    return c


def recycling_certificate(*, recycled, generated, target) -> dict:
    """A ``recycling`` certificate (t, t, fraction)."""
    return {"kind": "recycling", "recycled": [_rat(Fraction(x)) for x in recycled], "generated": [_rat(Fraction(x)) for x in generated], "target": _rat(Fraction(target))}


def risk_reserve_certificate(*, probability, cost, reserve) -> dict:
    """A ``risk-reserve`` certificate (fraction, currency, currency)."""
    return {"kind": "risk-reserve", "probability": [_rat(Fraction(x)) for x in probability], "cost": [_rat(Fraction(x)) for x in cost], "reserve": _rat(Fraction(reserve))}


def landauer_certificate(*, quantum, transmission, required) -> dict:
    """A ``landauer`` certificate (S, no unit, S)."""
    return {"kind": "landauer", "quantum": _rat(Fraction(quantum)), "transmission": [_rat(Fraction(x)) for x in transmission], "required": _rat(Fraction(required))}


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



class Formula:
    """A formula for ``robust`` certificates: build it with ``inp(i)``, numbers, + - * / ** -,
    ``sqrt``, ``exp``, ``log``, ``sin``, ``cos``, ``tan``, ``atan``, ``asin``, ``acos`` (radians),
    ``PI``, ``table`` and ``table2``."""

    def __init__(self, tree: dict) -> None:
        self.tree = tree

    @staticmethod
    def _w(x) -> "Formula":
        if isinstance(x, Formula):
            return x
        if isinstance(x, float):
            x = Fraction(repr(x))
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
        if n != int(n):
            raise ValueError(f"power {n}: only whole powers and 0.5 (square root) are allowed; "
                             "write exp(p * log(x)) for x ** p with x > 0")
        if n < 0:
            return 1 / Formula({"op": "pow", "args": [self.tree], "n": -int(n)})
        return Formula({"op": "pow", "args": [self.tree], "n": int(n)})

    def __rpow__(self, base) -> "Formula":
        return exp(self * log(Formula._w(base)))

    def __pos__(self):
        return self

    def __bool__(self):
        raise TypeError("a formula has no true/false value: write it without `if`, `min` or `max` "
                        "(Englib checks one formula over whole ranges of its inputs)")

    def __float__(self):
        raise TypeError("a formula is not a number here: use numpy (np.sqrt, np.exp, ...) or "
                        "englib_cert.sqrt, not the math module")

    # numpy: np.sqrt(f), np.exp(f), f * array scalar ... build formulas too.
    __array_priority__ = 1000

    def __array_ufunc__(self, ufunc, method, *args, **kwargs):
        if method != "__call__" or kwargs:
            return NotImplemented
        one = {"sqrt": sqrt, "exp": exp, "log": log, "sin": sin, "cos": cos, "tan": tan,
               "arctan": atan, "arcsin": asin, "arccos": acos, "negative": lambda a: -a,
               "positive": lambda a: a, "square": lambda a: a ** 2,
               "reciprocal": lambda a: 1 / a, "log10": lambda a: log(a) / log(Formula._w(10))}
        two = {"add": lambda a, b: a + b, "subtract": lambda a, b: a - b,
               "multiply": lambda a, b: a * b, "true_divide": lambda a, b: a / b,
               "divide": lambda a, b: a / b, "power": lambda a, b: a ** b}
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
        raise TypeError(f"numpy.{ufunc.__name__} is not available in an Englib formula")


def sqrt(f) -> Formula:
    """Square root in a ``robust`` formula."""
    return Formula({"op": "sqrt", "args": [Formula._w(f).tree]})


def exp(f) -> Formula:
    """Exponential in a ``robust`` formula."""
    return Formula({"op": "exp", "args": [Formula._w(f).tree]})


def log(f) -> Formula:
    """Natural logarithm in a ``robust`` formula."""
    return Formula({"op": "log", "args": [Formula._w(f).tree]})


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
    """A JSON fraction ``{"num": n, "den": d}`` as a ``Fraction``."""
    return Fraction(r["num"], r["den"])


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
             "sin": math.sin, "cos": math.cos, "atan": math.atan, "asin": math.asin}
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


def _frac(x, den) -> Fraction:
    """A float rounded to a fraction with denominator at most ``den``; fractions are kept."""
    return Fraction(x).limit_denominator(den) if isinstance(x, float) else Fraction(x)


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


def braking_certificate(*, speed, reaction, slowing, distance) -> dict:
    """A ``braking`` certificate, in consistent units (for example m and s)."""
    data = {"speed": speed, "reaction": reaction, "slowing": slowing, "distance": distance}
    return {"kind": "braking", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def route_certificate(links, start: int, finish: int, *, route=None) -> dict:
    """A ``route`` certificate. ``links`` is a list of one-way ``(from, to, length)``, lengths not
    negative. The shortest route is found unless it is given; prices are distances from ``start``."""
    links = [(a, b, Fraction(w)) for a, b, w in links]
    n = 1 + max(max(a, b) for a, b, _ in links)
    far = sum(w for _, _, w in links) + 1
    price, last = [far] * n, [None] * n
    price[start] = Fraction(0)
    for _ in range(n):
        for a, b, w in links:
            if price[a] + w < price[b]:
                price[b], last[b] = price[a] + w, a
    if route is None:
        route = [finish]
        while last[route[0]] is not None:
            route.insert(0, last[route[0]])
    return {"kind": "route", "links": [{"a": a, "b": b, "length": _rat(w)} for a, b, w in links],
            "route": list(route), "prices": [_rat(x) for x in price]}


def budget_certificate(items, *, quantity, unit) -> dict:
    """A ``budget`` certificate: ``items`` is a list of dicts with ``name``, ``own`` and, if
    needed, ``parent`` (listed before), ``margin`` (fraction), ``allocation`` and ``total``."""
    out = []
    for it in items:
        d = {"name": it["name"]}
        if it.get("parent") is not None:
            d["parent"] = it["parent"]
        d["own"] = _rat(Fraction(it["own"]))
        for k in ("margin", "allocation", "total"):
            if it.get(k) is not None:
                d[k] = _rat(Fraction(it[k]))
        out.append(d)
    return {"kind": "budget", "quantity": quantity, "unit": unit, "items": out}


def requirements_certificate(requirements) -> dict:
    """A ``requirements`` certificate: a list of dicts with ``id``, ``text`` and, if needed,
    ``parent`` (listed before) and ``evidence``: dicts with ``method`` (``certificate``,
    ``test``, ``analysis``, ``inspection``, ``demonstration``), ``ref`` and, except for
    certificates, ``status`` (``passed``, ``failed``, ``open``)."""
    out = []
    for r in requirements:
        d = {"id": r["id"], "text": r["text"]}
        if r.get("parent") is not None:
            d["parent"] = r["parent"]
        if r.get("evidence"):
            d["evidence"] = [dict(e) for e in r["evidence"]]
        out.append(d)
    return {"kind": "requirements", "requirements": out}


def fmea_certificate(parts, modes, *, scale, severity_level, rpn_level, method=None) -> dict:
    """An ``fmea`` certificate. ``modes`` is a list of dicts with ``part``, ``mode``,
    ``effect``, ``severity``, ``occurrence``, ``detection`` and, if any, ``action`` and
    ``after`` (a dict of the three ratings expected after the action)."""
    c = {"kind": "fmea"}
    if method is not None:
        c["method"] = method
    c.update({"scale": scale, "severityLevel": severity_level, "rpnLevel": rpn_level,
              "parts": list(parts), "modes": [dict(m) for m in modes]})
    return c


def derating_certificate(parts, *, rule=None, strict=None) -> dict:
    """A ``derating`` certificate. ``parts`` is a list of dicts with ``name``, ``quantity``,
    ``unit``, ``rating``, ``load``, ``factor`` and, if known, ``status`` (``active``,
    ``nrnd``, ``obsolete``)."""
    c = {"kind": "derating"}
    if rule is not None:
        c["rule"] = rule
    if strict is not None:
        c["strict"] = strict
    out = []
    for p in parts:
        d = {"name": p["name"], "quantity": p["quantity"], "unit": p["unit"]}
        for k in ("rating", "load", "factor"):
            d[k] = _rat(Fraction(p[k]))
        if p.get("status") is not None:
            d["status"] = p["status"]
        out.append(d)
    c["parts"] = out
    return c


def operating_range_certificate(zones, parts) -> dict:
    """An ``operating-range`` certificate. ``zones``: dicts with ``name`` and ``conditions``
    (dicts with ``condition``, ``unit``, ``lo``, ``hi``). ``parts``: dicts with ``name``,
    ``zone`` and ``ratings`` (dicts with ``condition``, ``lo``, ``hi``)."""
    def cond(c):
        d = {"condition": c["condition"]}
        if c.get("unit") is not None:
            d["unit"] = c["unit"]
        d["lo"] = _rat(Fraction(c["lo"]))
        d["hi"] = _rat(Fraction(c["hi"]))
        return d
    return {"kind": "operating-range",
            "zones": [{"name": z["name"], "conditions": [cond(c) for c in z["conditions"]]}
                      for z in zones],
            "parts": [{"name": p["name"], "zone": p["zone"],
                       "ratings": [cond(c) for c in p["ratings"]]} for p in parts]}


def fault_spread_certificate(parts, arrows) -> dict:
    """A ``fault-spread`` certificate. ``parts``: dicts with ``name`` and optional booleans
    ``start``, ``barrier``, ``hazard``. ``arrows``: pairs ``(from, to)`` of part names."""
    return {"kind": "fault-spread", "parts": [dict(p) for p in parts],
            "arrows": [[a, b] for a, b in arrows]}


def testability_certificate(faults, tests, *, isolate=None) -> dict:
    """A ``testability`` certificate. ``tests``: dicts with ``name`` and ``sees`` (fault
    names). ``isolate=True``: also require every two faults to be told apart."""
    c = {"kind": "testability", "faults": list(faults),
         "tests": [{"name": t["name"], "sees": list(t["sees"])} for t in tests]}
    if isolate is not None:
        c["isolate"] = bool(isolate)
    return c


def bolts_certificate(*, thread, cls, count, load, safety_factor, rule=None) -> dict:
    """A ``bolts`` certificate: ``thread`` as sold (``"M12"``), property class ``cls``
    (``"8.8"``), ``count`` bolts, ``load`` (N) and ``safety_factor``."""
    c = {"kind": "bolts", "thread": thread, "class": cls, "count": count,
         "load": _rat(Fraction(load)), "safetyFactor": _rat(Fraction(safety_factor))}
    if rule is not None:
        c["rule"] = rule
    return c


def end_of_life_certificate(parts, *, target, counts=("reuse", "recycle"), unit="kg") -> dict:
    """An ``end-of-life`` certificate. ``parts``: dicts with ``name``, ``mass`` and ``route``
    (``"reuse"``, ``"recycle"``, ``"energy"`` or ``"landfill"``). ``target``: a share."""
    return {"kind": "end-of-life", "unit": unit, "target": _rat(Fraction(target)),
            "counts": list(counts),
            "parts": [{"name": p["name"], "mass": _rat(Fraction(p["mass"])), "route": p["route"]}
                      for p in parts]}


def lifts_certificate(cranes, lifts, *, radius_unit="m", load_unit="t", share=None) -> dict:
    """A ``lifts`` certificate. ``cranes``: a dict from name to a list of (radius, capacity)
    rows by increasing radius. ``lifts``: dicts with ``name``, ``crane``, ``radius`` and
    ``load`` (with hook block and rigging)."""
    c = {"kind": "lifts", "radiusUnit": radius_unit, "loadUnit": load_unit,
         "cranes": [{"name": n, "chart": [{"radius": _rat(Fraction(r)),
                                           "capacity": _rat(Fraction(w))} for r, w in rows]}
                    for n, rows in cranes.items()],
         "lifts": [{"name": l["name"], "crane": l["crane"], "radius": _rat(Fraction(l["radius"])),
                    "load": _rat(Fraction(l["load"]))} for l in lifts]}
    if share is not None:
        c["share"] = _rat(Fraction(share))
    return c


def machines_certificate(machines, parts) -> dict:
    """A ``machines`` certificate. ``machines``: a dict from name to a list of limits, each a
    dict with ``property`` and optional ``unit``, ``min``, ``max``. ``parts``: dicts with
    ``name``, ``machine`` and ``needs`` (a dict from property to value)."""
    ms = []
    for name, limits in machines.items():
        ls = []
        for lim in limits:
            d = {"property": lim["property"]}
            if lim.get("unit"):
                d["unit"] = lim["unit"]
            for k in ("min", "max"):
                if lim.get(k) is not None:
                    d[k] = _rat(Fraction(lim[k]))
            ls.append(d)
        ms.append({"name": name, "limits": ls})
    return {"kind": "machines", "machines": ms,
            "parts": [{"name": p["name"], "machine": p["machine"],
                       "needs": [{"property": k, "value": _rat(Fraction(v))}
                                 for k, v in p["needs"].items()]} for p in parts]}


def mix_ups_certificate(parts, *, zones=None) -> dict:
    """A ``mix-ups`` certificate. ``parts``: dicts with ``name``, ``fit`` and ``way``
    (``"any"``, ``"keyed"`` or ``"unkeyed"``). ``zones``: a dict from zone name to part
    names; all parts in one zone if left out."""
    c = {"kind": "mix-ups",
         "parts": [{"name": p["name"], "fit": p["fit"], "way": p["way"]} for p in parts]}
    if zones is not None:
        c["zones"] = [{"name": z, "parts": list(ps)} for z, ps in zones.items()]
    return c


def trade_off_certificate(criteria, options, *, chosen) -> dict:
    """A ``trade-off`` certificate. ``criteria``: dicts with ``name``, ``better`` (``"lower"``
    or ``"higher"``) and optional ``unit``. ``options``: a dict from name to the list of
    values, one per criterion."""
    crit = []
    for c in criteria:
        d = {"name": c["name"], "better": c["better"]}
        if c.get("unit"):
            d["unit"] = c["unit"]
        crit.append(d)
    return {"kind": "trade-off", "criteria": crit, "chosen": chosen,
            "options": [{"name": n, "values": [_rat(Fraction(x)) for x in vals]}
                        for n, vals in options.items()]}


def single_points_certificate(parts, links, *, source, target, redundant=None) -> dict:
    """A ``single-points`` certificate. ``links``: pairs of part names (both ways)."""
    c = {"kind": "single-points", "parts": list(parts),
         "links": [[a, b] for a, b in links], "source": source, "target": target}
    if redundant is not None:
        c["redundant"] = bool(redundant)
    return c


def calibration_chain_certificate(steps, *, unit, coverage) -> dict:
    """A ``calibration-chain`` certificate. ``steps``, from the reference down: dicts with
    ``name``, ``u`` and optional ``limit``."""
    out = []
    for s in steps:
        d = {"name": s["name"], "u": _rat(Fraction(s["u"]))}
        if s.get("limit") is not None:
            d["limit"] = _rat(Fraction(s["limit"]))
        out.append(d)
    return {"kind": "calibration-chain", "unit": unit, "coverage": _rat(Fraction(coverage)),
            "steps": out}


def uncertainty_budget_certificate(sources, *, quantity, unit, coverage, limit) -> dict:
    """An ``uncertainty-budget`` certificate. ``sources``: dicts with ``name``, ``u`` (standard
    uncertainty) and optional ``sensitivity``."""
    out = []
    for s in sources:
        d = {"name": s["name"], "u": _rat(Fraction(s["u"]))}
        if s.get("sensitivity") is not None:
            d["sensitivity"] = _rat(Fraction(s["sensitivity"]))
        out.append(d)
    return {"kind": "uncertainty-budget", "quantity": quantity, "unit": unit,
            "coverage": _rat(Fraction(coverage)), "limit": _rat(Fraction(limit)),
            "sources": out}


def radioactive_decay_certificate(substances, *, unit, time_unit, wait, limit) -> dict:
    """A ``radioactive-decay`` certificate. ``substances``: dicts with ``name``, ``amount`` (at
    the start, in ``unit``) and ``half_life`` (in ``time_unit``)."""
    return {"kind": "radioactive-decay", "unit": unit, "timeUnit": time_unit,
            "wait": _rat(Fraction(wait)), "limit": _rat(Fraction(limit)),
            "substances": [{"name": s["name"], "amount": _rat(Fraction(s["amount"])),
                            "halfLife": _rat(Fraction(s["half_life"]))} for s in substances]}


def fit_certificate(diameter, fit, *, min_clearance=None, max_clearance=None) -> dict:
    """A ``fit`` certificate: ``diameter`` in mm, ``fit`` like ``"H7/g6"``, clearances in µm
    (negative: overlap)."""
    out = {"kind": "fit", "diameter": _rat(Fraction(diameter)), "fit": fit}
    if min_clearance is not None:
        out["minClearance"] = _rat(Fraction(min_clearance))
    if max_clearance is not None:
        out["maxClearance"] = _rat(Fraction(max_clearance))
    return out


def logic_levels_certificate(links, *, margin=None) -> dict:
    """A ``logic-levels`` certificate. ``links``: dicts with ``name``, ``driver`` (``vol``,
    ``voh``, ``top``) and ``receiver`` (``vmax`` and ``family`` with ``supply``, or ``vil`` and
    ``vih``). Volts."""
    def rats(d):
        return {k: (v if isinstance(v, str) else _rat(Fraction(v))) for k, v in d.items()}
    out = {"kind": "logic-levels",
           "links": [{"name": l["name"], "driver": rats(l["driver"]),
                      "receiver": rats(l["receiver"])} for l in links]}
    if margin is not None:
        out["margin"] = _rat(Fraction(margin))
    return out


def tool_room_certificate(tools, fasteners, obstacles, *, unit) -> dict:
    """A ``tool-room`` certificate. ``tools``: ``name``, ``radius``, ``length``;
    ``fasteners``: ``name``, ``x``, ``y``, ``tool``, ``headroom``; ``obstacles``: ``name``,
    ``x``, ``y``, ``radius``."""
    def rats(d, keys):
        return {k: (_rat(Fraction(d[k])) if k in keys else d[k]) for k in d}
    return {"kind": "tool-room", "unit": unit,
            "tools": [rats(t, ("radius", "length")) for t in tools],
            "fasteners": [rats(f, ("x", "y", "headroom")) for f in fasteners],
            "obstacles": [rats(o, ("x", "y", "radius")) for o in obstacles]}



def spanner_direction(degrees, digits=6) -> dict:
    """The direction at ``degrees`` (counterclockwise from ``x``), as ``{"x", "y"}`` rounded
    to ``digits`` decimal places. The certificate proves the swing between the directions it
    is given, so the rounding only moves the swing by a tiny angle."""
    import math
    scale = 10 ** digits
    rad = math.radians(degrees)
    return {"x": _rat(Fraction(round(math.cos(rad) * scale), scale)),
            "y": _rat(Fraction(round(math.sin(rad) * scale), scale))}


def spanner_swing_certificate(spanners, fasteners, obstacles, *, unit) -> dict:
    """A ``spanner-swing`` certificate. ``spanners``: ``name``, ``length``, ``width``;
    ``fasteners``: ``name``, ``x``, ``y``, ``spanner``, and the swing as ``start`` and
    ``finish`` directions (``(x, y)`` pairs) or as ``startDeg`` and ``finishDeg`` angles;
    ``obstacles``: ``name``, ``x``, ``y``, ``radius``."""
    def rats(d, keys):
        return {k: (_rat(Fraction(d[k])) if k in keys else d[k]) for k in d}
    def site(f):
        out = rats({k: v for k, v in f.items() if k not in
                    ("start", "finish", "startDeg", "finishDeg")}, ("x", "y"))
        for key in ("start", "finish"):
            if key + "Deg" in f:
                out[key] = spanner_direction(f[key + "Deg"])
            else:
                x, y = f[key]
                out[key] = {"x": _rat(Fraction(x)), "y": _rat(Fraction(y))}
        return out
    return {"kind": "spanner-swing", "unit": unit,
            "spanners": [rats(s, ("length", "width")) for s in spanners],
            "fasteners": [site(f) for f in fasteners],
            "obstacles": [rats(o, ("x", "y", "radius")) for o in obstacles]}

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

def assembly_order_certificate(parts, in_the_way, *, order=None, reach=None) -> dict:
    """An ``assembly`` certificate. ``in_the_way``: pairs ``(part, blocker)``, the blocker
    being in the way of the part."""
    out = {"kind": "assembly", "parts": list(parts),
           "inTheWay": [{"part": a, "blocker": b} for a, b in in_the_way]}
    if order is not None:
        out["order"] = list(order)
    if reach is not None:
        out["reach"] = list(reach)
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


def availability_certificate(parts, *, time_unit, target) -> dict:
    """An ``availability`` certificate. ``parts``: dicts with ``name``, ``mtbf``, ``mttr`` and
    optional ``copies``."""
    out = []
    for p in parts:
        d = {"name": p["name"], "mtbf": _rat(Fraction(p["mtbf"])),
             "mttr": _rat(Fraction(p["mttr"]))}
        if p.get("copies") is not None:
            d["copies"] = int(p["copies"])
        out.append(d)
    return {"kind": "availability", "timeUnit": time_unit, "target": _rat(Fraction(target)),
            "parts": out}


def spares_certificate(parts, *, time_unit, period, target) -> dict:
    """A ``spares`` certificate. ``parts``: dicts with ``name``, ``in_service`` (count),
    ``rate`` (failures per part per time unit) and ``stock`` (count)."""
    return {"kind": "spares", "timeUnit": time_unit, "period": _rat(Fraction(period)),
            "target": _rat(Fraction(target)),
            "parts": [{"name": p["name"], "inService": int(p["in_service"]),
                       "rate": _rat(Fraction(p["rate"])), "stock": int(p["stock"])}
                      for p in parts]}


def risk_certificate(parts, causes, *, limit) -> dict:
    """A ``risk`` certificate: ``parts`` are chances of failure, ``causes`` sets of parts that must
    all fail for the accident."""
    return {"kind": "risk", "parts": [_rat(Fraction(x)) for x in parts],
            "causes": [list(c) for c in causes], "limit": _rat(Fraction(limit))}


def cable_certificate(*, span, load, pull, strength, sag) -> dict:
    """A ``cable`` certificate, in consistent units."""
    data = {"span": span, "load": load, "pull": pull, "strength": strength, "sag": sag}
    return {"kind": "cable", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def storeys_certificate(floors) -> dict:
    """A ``storeys`` certificate. ``floors`` is a list of ``(force, stiffness, strength, drift)``,
    lowest first. The forces are given: no seismic standard is checked."""
    names = ("force", "stiffness", "strength", "drift")
    return {"kind": "storeys", **{name: [_rat(Fraction(f[i])) for f in floors]
                                  for i, name in enumerate(names)}}


def logic_certificate(inputs: int, left, right) -> dict:
    """A ``logic`` certificate: two circuits, each ``(gates, outputs)``. ``gates`` is a list of the
    two wires each NAND gate reads; wires are numbered, inputs first."""
    circuit = lambda c: {"gates": [list(g) for g in c[0]], "outputs": list(c[1])}
    return {"kind": "logic", "inputs": inputs, "left": circuit(left), "right": circuit(right)}


def amplifier_certificate(*, alone, r, s, tolerance, low, high) -> dict:
    """An ``amplifier`` certificate: resistances ``r`` (to ground) and ``s`` (feedback) with a
    relative ``tolerance``; the gain must lie between ``low`` and ``high``."""
    r, s, t = Fraction(r), Fraction(s), Fraction(tolerance)
    data = {"alone": alone, "rLow": r * (1 - t), "rHigh": r * (1 + t), "sLow": s * (1 - t),
            "sHigh": s * (1 + t), "low": low, "high": high}
    return {"kind": "amplifier", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def queue_certificate(*, arrive, serve, places: int, lost) -> dict:
    """A ``queue`` certificate: at most the share ``lost`` of the customers finds the line full."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "queue", "arrive": q(arrive), "serve": q(serve), "places": places,
            "lost": q(lost)}


def sampling_certificate(*, size: int, allowed: int, good, refuse, bad, miss) -> dict:
    """A ``sampling`` certificate: a batch with a share ``good`` of bad parts is refused with a
    chance of at most ``refuse``; one with a share ``bad`` is accepted with at most ``miss``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "sampling", "size": size, "allowed": allowed, "good": q(good),
            "refuse": q(refuse), "bad": q(bad), "miss": q(miss)}


def dosing_certificate(*, dose, keep_low, keep_high, after: int, low, high) -> dict:
    """A ``dosing`` certificate. A model only, not medical advice."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "dosing", "dose": q(dose), "keepLow": q(keep_low), "keepHigh": q(keep_high),
            "after": after, "low": q(low), "high": q(high)}


def tolerance_certificate(parts, *, low, high) -> dict:
    """A ``tolerance`` certificate. ``parts`` is a list of ``(weight, nominal, tolerance)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "tolerance", "parts": [{"weight": q(w), "nominal": q(m), "tolerance": q(t)}
                                           for w, m, t in parts], "low": q(low), "high": q(high)}


def concrete_section_certificate(*, width, depth, steel, yield_stress, modulus, stress, ratio,
                                 strain, moment) -> dict:
    """A ``concrete-section`` certificate, in consistent units. No standard is checked."""
    data = {"width": width, "depth": depth, "steel": steel, "yield": yield_stress,
            "modulus": modulus, "stress": stress, "ratio": ratio, "strain": strain,
            "moment": moment}
    return {"kind": "concrete-section", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def schedule_certificate(duration, before, *, start=None, finish=None, critical=None) -> dict:
    """A ``schedule`` certificate. ``before`` holds pairs ``(i, j)``: task ``i`` ends before ``j``
    starts. The earliest plan and its critical chain are computed unless given."""
    d = [Fraction(x) for x in duration]
    s, last = [Fraction(0)] * len(d), [None] * len(d)
    for _ in d:  # enough passes when there is no loop of dependencies
        for i, j in before:
            if s[i] + d[i] > s[j]:
                s[j], last[j] = s[i] + d[i], i
    end = max(range(len(d)), key=lambda i: s[i] + d[i])
    chain, i = [], end
    while i is not None and len(chain) <= len(d):
        chain.insert(0, i)
        i = last[i]
    s = s if start is None else [Fraction(x) for x in start]
    finish = s[end] + d[end] if finish is None else Fraction(finish)
    return {"kind": "schedule", "duration": [_rat(x) for x in d],
            "before": [list(e) for e in before], "start": [_rat(x) for x in s],
            "finish": _rat(finish), "critical": chain if critical is None else list(critical)}


def floating_certificate(*, length, breadth, deck, mass, centre, water, tilt, margin) -> dict:
    """A ``floating`` certificate for a box-shaped barge, in consistent units; ``tilt`` is the
    tangent of the largest tilt."""
    data = {"length": length, "breadth": breadth, "deck": deck, "mass": mass, "centre": centre,
            "water": water, "tilt": tilt, "margin": margin}
    return {"kind": "floating", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def drift_certificate(A, *, disturbance, start, box, limit, spread=None) -> dict:
    """A ``drift`` certificate for ``x[k+1] = A x[k] + w[k]``: no step goes beyond ``limit``.
    ``spread`` is the tolerance of each entry of ``A`` (none by default)."""
    vec = lambda v: [_rat(Fraction(x)) for x in v]
    spread = spread or [[0] * len(row) for row in A]
    return {"kind": "drift", "A": [vec(r) for r in A], "spread": [vec(r) for r in spread],
            "disturbance": vec(disturbance), "start": vec(start), "box": vec(box),
            "limit": vec(limit)}


def footing_certificate(layers, *, width, length, load, moment, pressure, settlement) -> dict:
    """A ``footing`` certificate. ``layers`` is a list of ``(thickness, stiffness)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "footing", "width": q(width), "length": q(length), "load": q(load),
            "moment": q(moment), "pressure": q(pressure),
            "layers": [{"thickness": q(t), "stiffness": q(e)} for t, e in layers],
            "settlement": q(settlement)}


def heat_loss_certificate(walls, *, room, cold, extra, heating, dew) -> dict:
    """A ``heat-loss`` certificate. ``walls`` is a list of ``(area, inside, outside, layers)``,
    ``layers`` a list of ``(thickness, conductivity)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "heat-loss", "room": q(room), "cold": q(cold), "extra": q(extra),
            "heating": q(heating), "dew": q(dew),
            "walls": [{"area": q(a), "inside": q(i), "outside": q(o),
                       "layers": [{"thickness": q(t), "conductivity": q(c)} for t, c in ls]}
                      for a, i, o, ls in walls]}


def flash_certificate(z, k, *, bits: int = 20, bracket=None) -> dict:
    """A ``flash`` certificate: the share of vapour of a feed ``z`` with equilibrium numbers ``k``
    lies in a bracket, found by halving ``bits`` times unless ``bracket`` is given."""
    z, k = [Fraction(x) for x in z], [Fraction(x) for x in k]
    lo, hi = (Fraction(0), Fraction(1)) if bracket is None else map(Fraction, bracket)
    for _ in range(bits if bracket is None else 0):
        mid = (lo + hi) / 2
        if sum(a * (b - 1) / (1 + mid * (b - 1)) for a, b in zip(z, k)) >= 0:
            lo = mid
        else:
            hi = mid
    return {"kind": "flash", "z": [_rat(x) for x in z], "k": [_rat(x) for x in k],
            "lo": _rat(lo), "hi": _rat(hi)}


def storage_certificate(hours, *, into, out, start, reserve, capacity, max_charge, max_discharge,
                        max_bought) -> dict:
    """A ``storage`` certificate. ``hours`` is a list of
    ``(solar, demand, bought, charge, discharge)``, energies per step."""
    q = lambda x: _rat(Fraction(x))
    names = ("solar", "demand", "bought", "charge", "discharge")
    return {"kind": "storage", "into": q(into), "out": q(out), "start": q(start),
            "reserve": q(reserve), "capacity": q(capacity), "maxCharge": q(max_charge),
            "maxDischarge": q(max_discharge), "maxBought": q(max_bought),
            "hours": [{n: q(x) for n, x in zip(names, h, strict=True)} for h in hours]}


def heat_exchanger_certificate(arrangement, *, hot_flow, cold_flow, conductance, hot, cold,
                               needed, tests, conditions=None) -> dict:
    """A ``heat-exchanger`` certificate. ``arrangement`` is ``"parallel"`` or ``"counter"``;
    flows are heat capacity flows; each test gives at least ``hotFlow``, ``coldFlow``, ``hot``
    and ``cold``. The checker refuses a use outside the tests."""
    data = {"hotFlow": hot_flow, "coldFlow": cold_flow, "conductance": conductance, "hot": hot,
            "cold": cold, "needed": needed}
    return {"kind": "heat-exchanger", "arrangement": arrangement,
            **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


# ---------------------------------------------------------------------------
# Fatigue of metals (kind = "fatigue")
# ---------------------------------------------------------------------------

def fatigue_certificate(history, *, constant, slope: int, limit, tests, conditions=None) -> dict:
    """A ``fatigue`` certificate. ``history`` is a list of ``(stress range, cycles)``; the life
    at the stress range ``S`` is ``constant / S**slope``. Each test gives at least ``stress``.
    The checker refuses a stress outside the tests."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "fatigue", "constant": q(constant), "slope": slope, "limit": q(limit),
            "history": [{"stress": q(s), "cycles": q(n)} for s, n in history],
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


# ---------------------------------------------------------------------------
# Worker dose limits, by country (kind = "worker-dose")
# ---------------------------------------------------------------------------

#: France: transcription of the Code du travail, R. 4451-6 to R. 4451-8 (country, law).
FR_CODE_TRAVAIL_V1 = ("FR", "code-travail-dose-v1")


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


# ---------------------------------------------------------------------------
# Discounted cash flow (kind = "cash-flow")
# ---------------------------------------------------------------------------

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


def cash_flow_certificate(cashflows, discount_rate=None, bracket=True) -> dict:
    """A ``cash-flow`` certificate: exact NPV at ``discount_rate`` and, with
    ``bracket=True``, an IRR bracket of width ``10⁻⁶``."""
    cf = [Fraction(c) for c in cashflows]
    cert = {"kind": "cash-flow", "cashflows": [_rat(c) for c in cf]}
    if discount_rate is not None:
        cert["discountRate"] = _rat(Fraction(discount_rate))
    if bracket:
        lo, hi = irr_bracket(cf)
        cert["irrBracket"] = [_rat(lo), _rat(hi)]
    return cert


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


def check(certs: Sequence[dict | str | Path], checker: Path | None = None,
          timeout: float = 600, *, image: str | None = None,
          report: bool = False) -> list[CheckResult]:
    """Check certificates (dicts or paths) with the Lean checker.

    The checker is ``checker`` (a path to ``englib-check``), else the container image ``image``
    or ``ENGLIB_IMAGE`` (for example ``ghcr.io/englib-community/englib-check:0.8.0``, run with
    ``docker``, or the program named by ``ENGLIB_CONTAINER_TOOL``, such as ``podman``), else
    ``scripts/englib-check`` of the checkout ``ENGLIB_HOME``. With an image, nothing needs to be
    installed but the container tool: the certificates are copied to a temporary folder that the
    container reads. With ``report=True``, each result's ``raw`` also holds the SHA-256 of the
    certificate, the Englib version and commit and the Lean function and type the verdict rests
    on. Each result's ``file`` is the path given, or ``<certificate j>`` for a dict.

    Raises ``RuntimeError`` on usage or environment errors (exit status 2).
    """
    image = None if checker else (image or ENGLIB_IMAGE)
    if not image:
        checker = checker or ENGLIB_HOME / "scripts" / "englib-check"
        if not Path(checker).exists():
            raise RuntimeError(f"englib-check not found at {checker}: set ENGLIB_HOME to a "
                               "built Englib checkout (lake exe cache get && lake build), pass "
                               "checker=, or use the container image (image= or ENGLIB_IMAGE)")
    flag = "--report" if report else "--json"
    with tempfile.TemporaryDirectory(prefix="englib-") as tmp:
        names, paths = [], []
        for j, c in enumerate(certs):
            if isinstance(c, dict):
                names.append(f"<certificate {j}>")
                path = Path(tmp) / f"cert{j}.json"
                path.write_text(json.dumps(c))
            else:
                names.append(str(c))
                path = Path(c)
                if image:      # the container sees only the temporary folder
                    path = Path(tmp) / f"cert{j}-{Path(c).name}"
                    shutil.copyfile(c, path)
            paths.append(path)
        if image:
            os.chmod(tmp, 0o755)
            for path in paths:
                os.chmod(path, 0o644)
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


def axial_forces(p: TrussProblem, q: Sequence[Fraction]) -> list[float]:
    """Member axial forces ``N_e = q_e * L_e`` (floating point; ``L_e`` needs a sqrt)."""
    out = []
    for (u, v), qe in zip(p.elements, q):
        L = sum((p.coords[v][k] - p.coords[u][k]) ** 2 for k in range(p.dim)) ** 0.5
        out.append(float(qe) * float(L))
    return out


# ---------------------------------------------------------------------------------------------
# Plates: finite elements for -a (u_xx + u_yy) = f on a rectangle, u = 0 on the edges.
# A polynomial in x and y is a 2D list c, with c[k][m] the coefficient of x^k y^m.
# ---------------------------------------------------------------------------------------------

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
        return _frac(v, 10 ** digits)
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
        return Fraction(r["num"], r["den"])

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


from .brick import brick_error_certificate, brick_eta2, brick_fem
from .drawing import (cable_currents, cables_from_topology,  # noqa: E402,F401
                      circuit_topology_certificate, dimension_chain_certificate,
                      dimension_chain_from_csv, dimension_chain_from_dxf)
from .schematics import (flow_network_certificate, flow_network_from_csv,  # noqa: E402,F401
                         logic_schematic_certificate, logic_schematic_from_yosys,
                         logic_truth_table, model_references_certificate,
                         model_references_from_ifc)
from .drawing_rules import GDT_DATUM_RULES, feature_control_certificate  # noqa: E402,F401
from .spice import spice_circuit_certificate, spice_parse  # noqa: E402,F401
from .arithmetic import (adder_spec, adder_steps, bits, final_adder_step,  # noqa: E402,F401
                         find_final_adder,
                         logic_arithmetic_certificate, multiplier_spec, word)
from .property import (CoverNotFound, PropertyFails,  # noqa: E402,F401
                       logic_property_certificate)
from .sparse import (nested_dissection, solve_spd,  # noqa: E402,F401
                     sparse_system_certificate)
from .equivalence import (NotEquivalent, StepFails, logic_equivalence_certificate,  # noqa: E402,F401
                          miter as logic_miter)
from .tri import (tri_boundary, tri_error_certificate, tri_fem, tri_goal,  # noqa: E402,F401
                  tri_grid)
from .frame3d import SpaceMember, space_frame_certificate  # noqa: E402,F401
from .section import polygon_section_certificate, section_properties  # noqa: E402,F401
from .rc import (ConcreteLaw, SteelLaw, rc_interaction_certificate,  # noqa: E402,F401
                 rc_section_forces, rc_ultimate_planes)
from .modal import cqc, modal_combination_certificate, srss  # noqa: E402,F401
from .cases import case, formula_cases_certificate, when  # noqa: E402,F401
from .optimal import dare, lqr_certificate, lqr_cost_bounds, lqr_gain  # noqa: E402,F401
from .servo import following_bound, servo_certificate  # noqa: E402,F401
from .smallgain import small_gain_certificate  # noqa: E402,F401
from .feedback_lin import feedback_linearization_certificate  # noqa: E402,F401
from .sliding import sliding_mode_certificate  # noqa: E402,F401
