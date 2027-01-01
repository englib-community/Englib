"""Finite elements on tetrahedra when the conductivity depends on the temperature, and the
``nonlinear-tet-error`` certificate.

The model: ``-div (k(u) grad u) + c u = f`` in a solid made of tetrahedra, for example steady heat
in steel, which conducts less when it is hot. A material is a list of points ``(u, k)`` with growing
``u``: straight lines in between, constant before the first point and after the last one.

``tet_law_fem`` solves it with linear elements (floats, not trusted).
``tet_law_certificate`` turns its answer, or the node values of any other solver with linear
elements, into a certificate. The Lean checker then proves a bound on the error of **every**
solution of the model (``Englib.Core.FiniteElement.TetLaw``); ``tet_law_goal`` adds a proved range
for a quantity of interest, such as an average temperature.

Meshes, faces, ``fixed``, ``inflow`` and ``exchange`` are described in ``englib_cert.tet``.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import _grid, _rat, read_fraction
from .tet import (_FACE, _bound, _cells, _Data, _dot, _entering, _estimate, _fem, _fixed_values,
                  _Mesh, _normals)

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "tet_law_certificate",
    "tet_law_fem",
    "tet_law_goal",
]

#: The part of what is not kept that pays for the bends of the curve (as in the checker).
_BEND = Fraction(1, 10)

#: Steps of the solver, and the relative change at which it stops.
_STEPS, _CHANGE = 100, 1e-11

#: How much the second field pays for the second problem, as a part of the first: what is tried.
_SECOND = (0.2, 0.05, 0.01)

#: The relative change at which the second problem is settled.
_SETTLED = 1e-9

#: How far half of the range is widened, so that what floats lose does not matter.
_HALF_MARGIN = 1e-6

#: What is tried for the second field, from the sharpest bound to the easiest proof: how far the
#: part that is not kept is from the least one possible, how steep the field is, and the least part
#: that is not kept (more on coarse meshes, where the field fits worse).
_TRIES = ((0.4, 1.3, 0.05), (0.25, 1.5, 0.15), (0.1, 1.5, 0.4))

#: The largest part that is not kept.
_PART_MOST = 0.95

#: Rounds to repair the second field where it does not pay enough, and the margins used.
_ROUNDS, _MORE, _MORE_SQUARE = 6, 1.1, 1.02


def _points(material):
    """The points of a material, as fractions, checked."""
    pts = [(read_fraction(u), read_fraction(k)) for u, k in material]
    if not pts:
        raise ValueError("a material needs at least one point (u, k)")
    if any(p[0] >= q[0] for p, q in zip(pts, pts[1:])):
        raise ValueError("a material: u must grow from point to point")
    if any(k <= 0 for _, k in pts):
        raise ValueError("a material: k must be above 0")
    return pts


def _at(pts, u):
    """The conductivity at ``u``."""
    if u <= pts[0][0]:
        return pts[0][1]
    for (a, x), (b, y) in zip(pts, pts[1:]):
        if u <= b:
            return x + (y - x) * (u - a) / (b - a)
    return pts[-1][1]


def _steepest(pts):
    """The largest slope of the curve, in size."""
    return max((abs((q[1] - p[1]) / (q[0] - p[0])) for p, q in zip(pts, pts[1:])),
               default=Fraction(0))


def _floats(laws):
    return [[(float(u), float(k)) for u, k in pts] for pts in laws]


def tet_law_fem(*, nodes, tetrahedra, materials, material, f, fixed, inflow=None, c=0,
                c_cells=None, f_cells=None, exchange=None):
    """Linear finite elements for ``-div (k(u) grad u) + c u = f``. ``materials`` is a list of
    materials, each a list of points ``(u, k)``, and ``material`` the index of the one of each
    tetrahedron. Each step solves the linear problem with the conductivity at the last values.
    Returns the value at each node (floats)."""
    n = len(tetrahedra)
    P = [tuple(Fraction(v) for v in p) for p in nodes]
    held = _fixed_values(P, tetrahedra, fixed)
    laws = _floats([_points(m) for m in materials])
    C, F = _cells(c, c_cells, n), _cells(f, f_cells, n)
    enter, _, coef = _entering(inflow, exchange)
    known = [float(v) for v in held.values()] + [float(v) for _, v in (exchange or {}).values()]
    U = [sum(known) / len(known) if known else 0.0] * len(P)
    for _ in range(_STEPS):
        A = [_at(laws[material[k]], sum(U[nd] for nd in t) / 4) for k, t in enumerate(tetrahedra)]
        V = _fem(P, tetrahedra, A, C, F, held, enter, None, coef)
        change = max(abs(p - q) for p, q in zip(U, V))
        U = V
        if change <= _CHANGE * (1 + max(map(abs, U))):
            return U
    raise ValueError(f"the solver did not settle in {_STEPS} steps: the conductivity changes too "
                     "fast; give the values of another solver to tet_law_certificate")


def _slope(M, U, k):
    """The slope of the field with node values ``U`` on tetrahedron ``k`` (floats)."""
    N, J, u = _normals(M.floats[k]), float(M.J[k]), [float(U[nd]) for nd in M.T[k]]
    return [-sum(u[i] * N[i][j] for i in range(4)) / J for j in range(3)]


class _Cells:
    """The lines in place of the curve, per tetrahedron (as in the checker)."""

    def __init__(self, d, M, laws, material):
        fl = _floats(laws)
        self.low = [float(min(k for _, k in laws[j])) for j in material]
        self.lip = [float(_steepest(laws[j])) for j in material]
        self.G = [_slope(M, d.U, k) for k in range(M.n)]
        self.G2 = [_dot(g, g) for g in self.G]
        self.line, self.dev, self.values = [], [], []
        self.points = [fl[j] for j in material]
        for k, t in enumerate(d.T):
            pts, u = fl[material[k]], [float(d.U[nd]) for nd in t]
            lo, hi = min(u), max(u)
            a = _at(pts, lo)
            be = (_at(pts, hi) - a) / (hi - lo) if lo < hi else 0.0
            al = a - be * lo
            self.line.append((al, be))
            self.dev.append(max((abs(q - al - be * p) for p, q in pts if lo < p < hi),
                                default=0.0))
            self.values.append(u)

    def bends(self):
        """Per tetrahedron: how much the slope of the curve can differ from that of the line, and
        the room up to the next bend (0 if there is one inside)."""
        J, room = [], []
        for k, (pts, u) in enumerate(zip(self.points, self.values)):
            be, lo, hi = self.line[k][1], min(u), max(u)
            J.append(max([abs((q[1] - p[1]) / (q[0] - p[0]) - be) for p, q in zip(pts, pts[1:])]
                         + [abs(be)]))
            gaps = [lo - p for p, _ in pts if p <= lo] + [p - hi for p, _ in pts if p >= hi]
            room.append(min(gaps) if gaps and not self.dev[k] and lo < hi else 0.0)
        return J, room

    def parts(self, kept):
        """Per tetrahedron: ``(m, mu, rho)``."""
        out = []
        for low, dev in zip(self.low, self.dev):
            rest = (1 - kept) * low
            rho = float(_BEND) * rest if dev else 0.0
            out.append((kept * low, (rest - rho) / 2, rho))
        return out


def _second_field(d, M, cells, G2, digits):
    """``(kept, flows)``: the part of the conductivity that is kept, and a balanced field that
    pays for the change of the conductivity, with the sharpest of ``_TRIES`` that works. ``G2``:
    the square of the slope it must pay for, per tetrahedron."""
    n = M.n
    if not any(lip * g for lip, g in zip(cells.lip, G2)):
        return 1 - Fraction(_TRIES[0][2]).limit_denominator(100), [[Fraction(0)] * 4] * n
    held = {d.T[k][j]: 0 for k, i in d.held_faces for j in _FACE[i]}
    quarter = {x: h / 4 for x, h in d.coef.items()}
    # A linear problem that says how much of the conductivity the change uses up.
    beta0 = [lip ** 2 * g / (2 * low) for lip, g, low in zip(cells.lip, G2, cells.low)]
    psi0 = _fem(d.P, d.T, [v / 2 for v in cells.low], [0] * n, beta0, held, {}, None, quarter)
    vol = [float(J) / 6 for J in M.J]
    for aim, steep, least in _TRIES:
        part = max(math.sqrt(max(psi0) / aim), least)
        if part > _PART_MOST:
            continue
        kept = 1 - Fraction(math.ceil(part * 100), 100)
        parts = cells.parts(float(kept))
        nu = [mu for _, mu, _ in parts]
        beta = [lip ** 2 * g / (4 * mu) for lip, g, mu in zip(cells.lip, G2, nu)]
        psi = _fem(d.P, d.T, nu, [0] * n, beta, held, {}, None, quarter)
        if max(psi) >= 1:
            continue
        rise = steep / (1 - max(psi))
        phi = [1 + rise * v for v in psi]
        mean = [sum(phi[nd] for nd in t) / 4 for t in d.T]
        want = [[nu[k] * v / mean[k] for v in _slope(M, phi, k)] for k in range(n)]
        out_of = [vol[k] * (beta[k] * rise / mean[k] + _dot(want[k], want[k]) / nu[k])
                  for k in range(n)]
        # What it carries through the faces that exchange: at most a quarter of their coefficient.
        # When nothing is fixed, that flow must be free, so that the field can be balanced.
        rim = {(k, i): h * Fraction(rise * sum(psi[d.T[k][j]] / phi[d.T[k][j]] for j in _FACE[i])
                                    / 3).limit_denominator(1000) for (k, i), h in quarter.items()}
        if d.held_faces:
            W = _Mesh(d.P, d.T, nu, [0] * n, d.held_faces, M.given | set(rim))
        else:
            W, rim = _Mesh(d.P, d.T, nu, [0] * n, set(rim), M.given), {}
        for _ in range(_ROUNDS):
            # At least six digits of the largest number, also in units where all are small.
            fine = max(digits, 6 - math.floor(math.log10(max(out_of))))
            w = W.flows([0] * len(d.P), [Fraction(math.ceil(v * 10 ** fine), 10 ** fine)
                                         for v in out_of], rim, want, fine)
            good, out_of = True, []
            for k in range(n):
                Q, J, x = M.floats[k], float(M.J[k]), [float(v) for v in w[k]]
                most = max(sum((2 / J * sum(x[i] * (p[j] - Q[i][j]) for i in range(4))) ** 2
                               for j in range(3)) for p in Q) / nu[k]
                good = good and sum(x) / vol[k] >= (most + beta[k]) * (1 + 1e-9)
                out_of.append(vol[k] * (_MORE * beta[k] + _MORE_SQUARE * most))
            if good:
                break
        if good and all(w[k][i] <= h for (k, i), h in quarter.items()):
            return kept, w
    raise ValueError("no proof found: the conductivity changes too much over the range of u for "
                     "this method (or the mesh is too coarse)")


def _solved(d, laws, material, cells, G2, tol, digits) -> dict:
    """The fields of a certificate that prove the bound on the error."""
    M = d.mesh(d.A)
    n = M.n
    kept, second = _second_field(d, M, cells, G2, digits)
    parts = cells.parts(float(kept))
    M = d.mesh([Fraction(m) for m, _, _ in parts])
    at = _change(cells, parts, cells.G)
    out = M.flows(d.U, M.load(d.U, d.F), d.enter, _means(at), digits)
    if tol is None:
        bends = sum(float(M.J[k]) / 6 * cells.dev[k] ** 2 * cells.G2[k] / (4 * parts[k][2])
                    for k in range(n) if cells.dev[k])
        tol = _bound(M.eta2(d.U, out, at, d.enter, at_corners=True) + 2 * bends)
    return {"kind": "nonlinear-tet-error",
            "materials": [[[_rat(u), _rat(k)] for u, k in pts] for pts in laws],
            "material": list(material),
            "flow": [[_rat(v) for v in w] for w in out],
            "second": [[_rat(v) for v in w] for w in second],
            "kept": _rat(kept), "tol": _rat(read_fraction(tol)), **d.written()}


def _change(cells, parts, slopes):
    """The load on the slope that stands for the change of the conductivity, at the corners of each
    tetrahedron, for a field with the given slopes."""
    return [[[(parts[k][0] - al - be * u) * g for g in slopes[k]] for u in cells.values[k]]
            for k, (al, be) in enumerate(cells.line)]


def _means(at):
    return [[sum(v[j] for v in x) / 4 for j in range(3)] for x in at]


def tet_law_certificate(*, nodes, tetrahedra, materials, material, f, U, fixed, inflow=None, c=0,
                        c_cells=None, f_cells=None, exchange=None, tol=None, digits=9) -> dict:
    """A ``nonlinear-tet-error`` certificate for ``-div (k(u) grad u) + c u = f``, from the values
    ``U`` of a linear finite element solution at the nodes (``tet_law_fem`` gives them, or any other
    solver). ``materials`` and ``material`` are as in ``tet_law_fem``, the rest as in
    ``tet_error_certificate``.

    Raises ``ValueError`` if the conductivity changes so much that no proof is found. ``tol``
    defaults to the bound found, rounded up."""
    n = len(tetrahedra)
    laws = [_points(m) for m in materials]
    if len(material) != n:
        raise ValueError(f"need one material per tetrahedron ({n}), got {len(material)}")
    if any(not 0 <= j < len(laws) for j in material):
        raise ValueError("material: no such material")
    d = _Data(nodes, tetrahedra, [1] * n, f, U, fixed, inflow, c, c_cells, f_cells, exchange,
              digits)
    cells = _Cells(d, d.mesh(d.A), laws, material)
    return _solved(d, laws, material, cells, cells.G2, tol, digits)


def tet_law_goal(cert, *, weight=None, face_weight=None, digits=9) -> dict:
    """The certificate ``cert`` with a quantity of interest and its proved range:
    ``Q(u) = Σ ∫ weight · u`` over the tetrahedra, plus each number of ``face_weight`` times the
    average of ``u`` on its face.

    ``weight`` is a list with one number per tetrahedron, ``face_weight`` a dict ``{face: number}``
    for faces that are not fixed. For the average over some tetrahedra, use ``1 / volume`` on them
    and 0 elsewhere; for the average over a surface, ``tet_spread(nodes, tetrahedra, faces, 1)``.

    It solves a second problem, whose load is the quantity. The width of the range shrinks with the
    square of the size of the tetrahedra (a little slower where a curve has a sharp bend). The
    bound on the error is proved again, so ``tol``, ``kept`` and the flows may change."""
    def fr(v):
        return _grid(v, 10 ** digits)
    d = _read(cert, digits)
    laws, material = [_points(m) for m in cert["materials"]], cert["material"]
    M, n = d.mesh(d.A), len(d.T)
    W = [fr(v) for v in weight] if weight is not None else [Fraction(0)] * n
    if len(W) != n:
        raise ValueError(f"need one weight per tetrahedron ({n})")
    WF = {tuple(x): fr(v) for x, v in (face_weight or {}).items()}
    free = d.insulated | set(d.enter)
    if set(WF) - free:
        raise ValueError("face_weight: fixed faces, or not on the surface: "
                         f"{sorted(set(WF) - free)}")
    cells = _Cells(d, M, laws, material)
    Z = [fr(v) for v in _second_solution(d, M, cells, W, WF)]
    Gz = [_slope(M, Z, k) for k in range(n)]
    Gz2 = [_dot(g, g) for g in Gz]
    vol = [float(J) / 6 for J in M.J]
    # The second field also pays where `z` is steep and `u` is not.
    scale = sum(map(_times, vol, cells.G2)) / (sum(map(_times, vol, Gz2)) or 1)
    for more in _SECOND:
        G2 = [max(g, more * scale * z) for g, z in zip(cells.G2, Gz2)]
        try:
            cert = _solved(d, laws, material, cells, G2, None, digits)
            break
        except ValueError:
            if more == _SECOND[-1]:
                raise
    t, kept = float(read_fraction(cert["tol"])), float(read_fraction(cert["kept"]))
    parts = cells.parts(kept)
    cov = _paid(M, cert["second"], parts)
    share = max((cells.lip[k] * math.sqrt(Gz2[k] / (4 * cov[k] * parts[k][0]))
                 for k in range(n) if cov[k] > 0), default=0.0)
    # The second balanced flux.
    GG = [_dot(g, z) for g, z in zip(cells.G, Gz)]
    turn = [fr(be * v) for (_, be), v in zip(cells.line, GG)]
    N = d.mesh([Fraction(m) for m, _, _ in parts])
    at = _change(cells, parts, Gz)
    out = N.flows(Z, N.load(Z, [w - r for w, r in zip(W, turn)]), WF, _means(at), digits)
    tol = _bound(N.eta2(Z, out, at, WF, at_corners=True, faces=2))
    # The share for the bends that gives the narrowest range.
    ratio = max(.5, (1 - kept) / (2 * kept))
    J, room = cells.bends()
    off = [abs(be * v - float(r)) for (_, be), v, r in zip(cells.line, GG, turn)]

    def half(share, bend):
        total = float(tol) * t + (2 * share + (share + bend) * ratio) * t * t
        for k in range(n):
            g, x = abs(GG[k]), 0.0
            if cov[k] > 0 and bend:
                q, c = g * J[k], 4 * bend * cov[k]
                x = max(off[k] ** 2 / c, (q + off[k]) ** 2 / c - q * room[k])
            if share and cells.dev[k]:
                x += cells.dev[k] * (g + cells.dev[k] * Gz2[k] / (4 * share * parts[k][0]))
            total += vol[k] * x
        return total
    bend = min((share * 10 ** (i / 8) for i in range(-24, 41)), key=lambda b: half(share, b))
    share, bend = (_bound(v * v) if v else Fraction(0) for v in (share, bend))
    size = Fraction(half(float(share), float(bend)) * (1 + _HALF_MARGIN))
    line = []
    for k, t_ in enumerate(d.T):
        u, pts = [d.U[nd] for nd in t_], laws[material[k]]
        a = _at(pts, min(u))
        be = (_at(pts, max(u)) - a) / (max(u) - min(u)) if min(u) < max(u) else 0
        line.append(a + be * (sum(u) / 4 - min(u)))
    est = _estimate(d.mesh(line), d.U, Z, d.F, W, [(0, 0, 0)] * n, d.enter, WF)
    size += max(abs(est), size) * Fraction(1, 10 ** 12)     # the checker rounds each share
    goal = {"z": [_rat(v) for v in Z], "flow": [[_rat(v) for v in w] for w in out],
            "turn": [_rat(v) for v in turn], "share": [_rat(share), _rat(bend)],
            "tol": _rat(tol), "lo": _rat(Fraction(math.floor((est - size) * 10 ** digits),
                                                  10 ** digits)),
            "hi": _rat(Fraction(math.ceil((est + size) * 10 ** digits), 10 ** digits))}
    if any(W):
        goal["weight"] = [_rat(v) for v in W]
    if WF:
        goal["faceWeight"] = [{"face": list(x), "value": _rat(v)} for x, v in sorted(WF.items())]
    return dict(cert, goal=goal)


def _times(p, q):
    return p * q


def _read(cert, digits):
    """The model and the solution of a certificate."""
    n = len(cert["tetrahedra"])
    return _Data([[read_fraction(v) for v in p] for p in cert["nodes"]], cert["tetrahedra"],
                 [1] * n, read_fraction(cert["f"]), [read_fraction(v) for v in cert["u"]],
                 cert["fixed"], {tuple(e["face"]): e["value"] for e in cert.get("inflow", [])},
                 cert.get("c", 0), cert.get("cCells"), cert.get("fCells"),
                 {tuple(e["face"]): (e["value"], e["outside"]) for e in cert.get("exchange", [])},
                 digits)


def _second_solution(d, M, cells, W, WF):
    """Node values of the second problem: how a small heat source at each point would change the
    quantity. The change of the conductivity is put on the right, step by step."""
    held = {d.T[k][j]: 0 for k, i in d.held_faces for j in _FACE[i]}
    A = [al + be * sum(u) / 4 for (al, be), u in zip(cells.line, cells.values)]
    Z, turn = None, [0.0] * M.n
    for _ in range(_STEPS):
        last, Z = Z, _fem(d.P, d.T, A, d.C, [float(w) - r for w, r in zip(W, turn)], held, WF,
                          None, d.coef)
        size = max(map(abs, Z))
        if last and max(abs(p - q) for p, q in zip(Z, last)) <= _SETTLED * size:
            return Z
        turn = [be * _dot(cells.G[k], _slope(M, Z, k)) for k, (_, be) in enumerate(cells.line)]
    raise ValueError("the second problem did not settle: the conductivity changes too fast")


def _paid(M, second, parts):
    """How much of the square of the error the second field pays for, per tetrahedron (a little
    less, in floats)."""
    out = []
    for k, row in enumerate(second):
        Q, J, x = M.floats[k], float(M.J[k]), [float(read_fraction(v)) for v in row]
        nu = parts[k][1]
        out.append(min(6 * sum(x) / J - sum(
            (2 / J * sum(x[i] * (p[j] - Q[i][j]) for i in range(4))) ** 2 for j in range(3)) / nu
            for p in Q) * (1 - _HALF_MARGIN))
    return out
