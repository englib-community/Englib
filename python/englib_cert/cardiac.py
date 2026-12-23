"""Producers of cardiac electrophysiology certificates: convergence of a solver on the FDA test
problems with exact solutions (``cardiac-ep-convergence``, and ``cardiac-bath-convergence`` for
the bidomain-with-bath problems; FDA/CDRH, *Verification Test Problems Cardiac
Electrophysiology Modeling Software*, 2023, after Pathmanathan and Gray 2014).

The exact transmembrane voltage of the monodomain and bidomain problems is
``V(t, x) = sqrt(1 + t) * prod_j cos((j + 1) * pi * x_j)`` on ``[0, 1]^d``; ``fda_exact_v``
evaluates it in floating point, for plots. The checker computes it itself, with proved bounds.
``fda_bath_exact`` gives ``V`` and the grounded ``phi_e`` of the bath problems.

Quantities of interest read off voltage traces (``activation-times``): ``activation_time`` and
``action_potential_duration`` compute them as the checker does (the first crossing of the trace
interpolated linearly between samples), so that the claims of a certificate follow the same
conventions.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "action_potential_duration",
    "activation_time",
    "activation_times_certificate",
    "FDA_BATH_PROBLEMS",
    "FDA_CARDIAC_PROBLEMS",
    "cardiac_bath_certificate",
    "cardiac_ep_certificate",
    "fda_bath_exact",
    "guccione_stress",
    "guccione_stress_certificate",
    "guccione_uniaxial_certificate",
    "guccione_uniaxial_stress",
    "LAND_2015_GUCCIONE",
    "NIEDERER_2011_SETUP",
    "niederer_benchmark_certificate",
    "fda_exact_v",
]

#: The FDA test problems the checker knows, with their dimension (FDA 2023, Sections 3.1-3.2).
FDA_CARDIAC_PROBLEMS = {"monodomain-1d": 1, "monodomain-2d": 2, "monodomain-3d": 3,
                        "bidomain-1d": 1, "bidomain-2d": 2, "bidomain-3d": 3}

#: The FDA bidomain-with-bath problems the checker knows, with their dimension (Section 3.3).
FDA_BATH_PROBLEMS = {"bath-1d": 1, "bath-2d": 2, "bath-3d": 3}


def _f(x) -> Fraction:
    return Fraction(str(x)) if isinstance(x, float) else Fraction(x)


def fda_exact_v(t: float, x: Sequence[float]) -> float:
    """The exact voltage of the FDA problems, ``sqrt(1 + t) * prod cos((j + 1) pi x_j)``."""
    v = math.sqrt(1 + t)
    for j, a in enumerate(x):
        v *= math.cos((j + 1) * math.pi * a)
    return v


def cardiac_ep_certificate(*, problem: str, time, levels: Sequence[tuple], formal_order,
                           tolerance, solver: str | None = None) -> dict:
    """A ``cardiac-ep-convergence`` certificate. ``levels``: ``(spacing, axes, values)`` from
    coarse to fine, with ``axes`` one list of coordinates per direction and ``values`` the
    computed ``V`` at the grid nodes, the last direction varying fastest."""
    if problem not in FDA_CARDIAC_PROBLEMS:
        raise ValueError(f"unknown problem {problem!r}; one of {sorted(FDA_CARDIAC_PROBLEMS)}")
    cert = {"kind": "cardiac-ep-convergence", "problem": problem, "time": _rat(_f(time)),
            "formalOrder": _rat(_f(formal_order)), "tolerance": _rat(_f(tolerance)),
            "levels": [{"spacing": _rat(_f(h)), "axes": [[_rat(_f(a)) for a in ax] for ax in axes],
                        "V": [_rat(_f(v)) for v in values]} for h, axes, values in levels]}
    if solver is not None:
        cert["solver"] = solver
    return cert


def fda_bath_exact(t: float, x: float) -> tuple[float | None, float]:
    """The exact ``(V, phi_e)`` of the FDA bath problems at ``x_1 = x`` (FDA 2023, Section 3.3),
    with ``phi_e`` grounded (``0`` at ``x = -1``); ``V`` is ``None`` outside the tissue."""
    kappa = 1 / math.sqrt(2)
    sigma_e = (1 - kappa) * (1.1 / math.pi ** 2) / kappa
    a = 0.01 / sigma_e
    b = 2 * a
    r = math.sqrt(1 + t)
    c = kappa * r + b
    v = r * math.cos(math.pi * x) - a * x if 0 <= x <= 1 else None
    if x < 0:
        phi = -kappa * r + b * x + c
    elif x <= 1:
        phi = -kappa * r * math.cos(math.pi * x) + a * x + c
    else:
        phi = kappa * r + a + b * (x - 1) + c
    return v, phi


def cardiac_bath_certificate(*, problem: str, ground: bool, time, levels: Sequence[tuple],
                             formal_order, tolerance, solver: str | None = None) -> dict:
    """A ``cardiac-bath-convergence`` certificate. ``levels``: ``(spacing, axes, phi_e, v)``
    from coarse to fine: ``axes`` one list of coordinates per direction (the first from -1 to
    2), ``phi_e`` the computed extracellular potential at every node and ``v`` the computed
    voltage at the tissue nodes (``0 <= x_1 <= 1``), the last direction varying fastest.
    ``ground``: whether the solver fixes ``phi_e = 0`` at ``x_1 = -1``; otherwise the checker
    subtracts the first value."""
    if problem not in FDA_BATH_PROBLEMS:
        raise ValueError(f"unknown problem {problem!r}; one of {sorted(FDA_BATH_PROBLEMS)}")
    cert = {"kind": "cardiac-bath-convergence", "problem": problem, "ground": bool(ground),
            "time": _rat(_f(time)), "formalOrder": _rat(_f(formal_order)),
            "tolerance": _rat(_f(tolerance)),
            "levels": [{"spacing": _rat(_f(h)),
                        "axes": [[_rat(_f(a)) for a in ax] for ax in axes],
                        "phiE": [_rat(_f(p)) for p in phi], "V": [_rat(_f(v)) for v in vs]}
                       for h, axes, phi, vs in levels]}
    if solver is not None:
        cert["solver"] = solver
    return cert


def _cross(ts, vs, level, up: bool, start: int = 0):
    """The time the linearly interpolated trace first crosses ``level`` (from below if ``up``),
    from sample ``start`` on, or ``None``; the samples before must be on the other side."""
    for k in range(start, len(ts) - 1):
        a, b = vs[k], vs[k + 1]
        below = a < level if up else a > level
        if not below:
            return None
        if (b >= level) if up else (b <= level):
            return ts[k] + (level - a) * (ts[k + 1] - ts[k]) / (b - a)
    return None


def activation_time(t: Sequence, v: Sequence, threshold=0):
    """The first time the trace, interpolated linearly, reaches ``threshold`` from below (0 mV in
    Niederer et al. 2011), or ``None``. Exact with ``Fraction`` inputs."""
    return _cross(list(t), list(v), threshold, True)


def action_potential_duration(t: Sequence, v: Sequence, fraction, threshold=0):
    """``APD_x``: the first time after the peak the trace falls to
    ``peak - fraction * (peak - v[0])``, minus the activation time; ``None`` if either is
    missing."""
    t, v = list(t), list(v)
    act = activation_time(t, v, threshold)
    peak = max(v)
    k = next(i for i, a in enumerate(v) if a >= peak)
    rep = _cross(t, v, peak - fraction * (peak - v[0]), False, k)
    return None if act is None or rep is None else rep - act


def activation_times_certificate(*, traces: Sequence[dict], threshold=0, tolerance,
                                 velocities: Sequence[dict] = (),
                                 source: str | None = None) -> dict:
    """An ``activation-times`` certificate. ``traces``: dicts with ``name``, ``t``, ``V``,
    ``activation`` (claimed), optionally ``position`` and ``apd`` = ``(fraction, value)``.
    ``velocities``: dicts with ``from``, ``to``, ``value`` and ``tolerance``. Units are yours
    (ms, mV, mm give velocities in mm/ms = m/s)."""
    out = []
    for tr in traces:
        d = {"name": tr["name"], "t": [_rat(_f(x)) for x in tr["t"]],
             "V": [_rat(_f(x)) for x in tr["V"]], "activation": _rat(_f(tr["activation"]))}
        if tr.get("position") is not None:
            d["position"] = [_rat(_f(x)) for x in tr["position"]]
        if tr.get("apd") is not None:
            frac, val = tr["apd"]
            d["apd"] = {"fraction": _rat(_f(frac)), "value": _rat(_f(val))}
        out.append(d)
    cert = {"kind": "activation-times", "threshold": _rat(_f(threshold)),
            "tolerance": _rat(_f(tolerance)), "traces": out}
    if velocities:
        cert["velocities"] = [{"from": v["from"], "to": v["to"], "value": _rat(_f(v["value"])),
                               "tolerance": _rat(_f(v["tolerance"]))} for v in velocities]
    if source is not None:
        cert["source"] = source
    return cert


#: Guccione law parameters of the cardiac mechanics benchmark (Land et al., Proc. R. Soc. A 471
#: (2015) 20150641, Section 2(c)): ``(C in kPa, b_f, b_t, b_fs)`` for problems 1 and 3, and 2.
LAND_2015_GUCCIONE = {"problem-1": (2, 8, 2, 4), "problem-2": (10, 1, 1, 1),
                      "problem-3": (2, 8, 2, 4)}


def guccione_stress(F, C, bf, bt, bfs, active_tension=0):
    """``(S, W)`` of the Guccione law at the deformation gradient ``F`` (3 x 3, fibre
    coordinates): ``E = (F^T F - I) / 2``, ``Q = sum B_ij E_ij^2``, ``W = C/2 (e^Q - 1)``,
    ``S_ij = C e^Q B_ij E_ij``, plus ``active_tension`` on ``S_11`` (Land et al. 2015,
    Eq. (2.13)); no pressure term. Floats."""
    import math
    E = [[(sum(F[k][i] * F[k][j] for k in range(3)) - (1 if i == j else 0)) / 2
          for j in range(3)] for i in range(3)]
    B = [[bf if i == 0 and j == 0 else bfs if i == 0 or j == 0 else bt for j in range(3)]
         for i in range(3)]
    Q = sum(B[i][j] * E[i][j] ** 2 for i in range(3) for j in range(3))
    eQ = math.exp(Q)
    S = [[C * eQ * B[i][j] * E[i][j] for j in range(3)] for i in range(3)]
    S[0][0] += active_tension
    return S, C / 2 * (eQ - 1)


def guccione_stress_certificate(*, material: Sequence, points: Sequence, tolerance,
                                active_tension=None, solver: str | None = None) -> dict:
    """A ``guccione-stress`` certificate. ``material``: ``(C, b_f, b_t, b_fs)``; ``points``:
    ``(F, S)`` or ``(F, S, W)`` with 3 x 3 ``F`` (fibre coordinates) and ``S`` (passive second
    Piola-Kirchhoff stress, the units of ``C``)."""
    C, bf, bt, bfs = material
    pts = []
    for pt in points:
        F, S = pt[0], pt[1]
        d = {"F": [[_rat(_f(x)) for x in row] for row in F],
             "S": [[_rat(_f(x)) for x in row] for row in S]}
        if len(pt) > 2 and pt[2] is not None:
            d["W"] = _rat(_f(pt[2]))
        pts.append(d)
    cert = {"kind": "guccione-stress",
            "material": {"C": _rat(_f(C)), "bf": _rat(_f(bf)), "bt": _rat(_f(bt)),
                         "bfs": _rat(_f(bfs))},
            "tolerance": _rat(_f(tolerance)), "points": pts}
    if active_tension is not None:
        cert["activeTension"] = _rat(_f(active_tension))
    if solver is not None:
        cert["solver"] = solver
    return cert


def guccione_uniaxial_stress(stretch, C, bf, bt, bfs=None, active_tension=0):
    """The exact nominal fibre stress (force per reference area) of an incompressible block of
    Guccione material stretched by ``stretch`` along its fibres, lateral faces free:
    ``lam C e^Q (b_f E11 - b_t E22 / lam^3) + lam T_a`` with ``E11 = (lam^2 - 1)/2``,
    ``E22 = (1/lam - 1)/2``, ``Q = b_f E11^2 + 2 b_t E22^2``. Float."""
    import math
    lam = stretch
    e1, e2 = (lam * lam - 1) / 2, (1 / lam - 1) / 2
    q = bf * e1 ** 2 + 2 * bt * e2 ** 2
    return lam * C * (bf * e1 - bt * e2 / lam ** 3) * math.exp(q) + lam * active_tension


def guccione_uniaxial_certificate(*, material: Sequence, points: Sequence, tolerance,
                                  active_tension=None, solver: str | None = None) -> dict:
    """A ``guccione-uniaxial`` certificate: ``points`` are ``(stretch, nominal_stress)``
    computed by your code for the uniaxial fibre test; ``material`` is ``(C, b_f, b_t, b_fs)``."""
    C, bf, bt, bfs = material
    cert = {"kind": "guccione-uniaxial",
            "material": {"C": _rat(_f(C)), "bf": _rat(_f(bf)), "bt": _rat(_f(bt)),
                         "bfs": _rat(_f(bfs))},
            "tolerance": _rat(_f(tolerance)),
            "points": [{"stretch": _rat(_f(l)), "nominalStress": _rat(_f(P))}
                       for l, P in points]}
    if active_tension is not None:
        cert["activeTension"] = _rat(_f(active_tension))
    if solver is not None:
        cert["solver"] = solver
    return cert


#: The set-up of the N-version benchmark of Niederer et al. (2011), Table 3, in its units:
#: slab (mm), stimulus cube edge (mm), duration (ms) and current (uA/cm^3), chi (1/mm),
#: C_m (uF/mm^2), and the monodomain conductivities s_i s_e / (s_e + s_i) (S/m).
NIEDERER_2011_SETUP = {
    "dimensions": (Fraction(20), Fraction(7), Fraction(3)),
    "stimulusEdge": Fraction(3, 2), "stimulusDuration": Fraction(2),
    "stimulusAmplitude": Fraction(50000), "chi": Fraction(140), "capacitance": Fraction(1, 100),
    "sigmaLong": Fraction(17, 100) * Fraction(62, 100) / (Fraction(17, 100) + Fraction(62, 100)),
    "sigmaTrans": (Fraction(19, 1000) * Fraction(24, 100)
                   / (Fraction(19, 1000) + Fraction(24, 100))),
}


def niederer_benchmark_certificate(*, runs: Sequence, uncertainty, formal_order: int = 2,
                                   setup: dict | None = None, setup_tolerance="1e-9",
                                   cell_model: str = "ten Tusscher and Panfilov 2006, epicardium",
                                   code: str | None = None) -> dict:
    """A ``niederer-benchmark`` certificate: ``runs`` are ``(dx_mm, dt_ms, p8_ms)``, the
    activation time at P8 for benchmark steps (``dx`` in 0.5, 0.2, 0.1 mm; ``dt`` in 0.05,
    0.01, 0.005 ms); ``uncertainty`` is the claimed uncertainty (ms) of that time on the 0.1 mm
    mesh; ``setup`` the values the code used (``NIEDERER_2011_SETUP`` by default)."""
    st = dict(NIEDERER_2011_SETUP if setup is None else setup)
    cert: dict = {
        "kind": "niederer-benchmark", "cellModel": cell_model,
        "setup": {"dimensions": [_rat(_f(x)) for x in st["dimensions"]],
                  **{k: _rat(_f(st[k])) for k in ("stimulusEdge", "stimulusDuration",
                                                  "stimulusAmplitude", "chi", "capacitance",
                                                  "sigmaLong", "sigmaTrans")}},
        "setupTolerance": _rat(_f(setup_tolerance)),
        "runs": [{"dx": _rat(_f(dx)), "dt": _rat(_f(dt)), "p8": _rat(_f(t))}
                 for dx, dt, t in runs],
        "formalOrder": int(formal_order), "uncertainty": _rat(_f(uncertainty))}
    if code is not None:
        cert["code"] = code
    return cert
