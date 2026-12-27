"""Shakedown of ductile structures whose loads vary again and again: ``shakedown`` certificates.

The elastic answer at every corner of the range of loads is solved with fractions. A linear program
(SciPy's HiGHS) finds the largest load factor for which one constant field of self-balanced forces
keeps every corner within the strength (Melan); its multipliers are a mechanism of a load cycle
(Koiter). Both are made exact by solving their active equations again with fractions.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Sequence

from ._common import _rat, read_fraction
from .friction_contact import _reduce, _solve_near

__all__ = ["ShakedownCorner", "ShakedownPart", "frame_parts", "shakedown_certificate",
           "shakedown_factor", "truss_parts"]

#: Multipliers of the linear program below this are taken as 0.
LP_ZERO = 1e-9
#: The factor and the forces are lowered by this share when their exact limit is not found.
STEP_BACK = Fraction(1, 10**6)
#: A length that is not a fraction is replaced by one that is longer by less than 1 / this.
LENGTH_DENOMINATOR = 10**12


@dataclass(frozen=True)
class ShakedownPart:
    """A part of a structure with a few internal forces: a bar (its force), a beam (its end
    moments), a point of a body (its stresses).

    ``equilibrium`` has, for each internal force, a dict ``{equation: coefficient}``: what a unit of
    it adds to the equations ``A s = load``. ``flexibility`` is the symmetric matrix of the elastic
    strains per internal force. ``limits`` are pairs ``(normal, limit)`` that mean
    ``normal · forces <= limit``."""

    name: str
    equilibrium: Sequence[dict]
    flexibility: Sequence[Sequence]
    limits: Sequence[tuple]


@dataclass(frozen=True)
class ShakedownCorner:
    """A corner of the range of loads: the ``load`` of each equation, and the strains ``imposed`` on
    the parts, for example by heating (``{part name: [strain per internal force]}``)."""

    name: str
    load: Sequence
    imposed: dict = field(default_factory=dict)


def _q(x):
    return read_fraction(x.item() if hasattr(x, "item") else x)


def _length(l2: Fraction) -> Fraction:
    """The length whose square is ``l2``, or a fraction just above it."""
    a, b = math.isqrt(l2.numerator), math.isqrt(l2.denominator)
    if a * a == l2.numerator and b * b == l2.denominator:
        return Fraction(a, b)
    return Fraction(math.isqrt(l2.numerator * LENGTH_DENOMINATOR**2 // l2.denominator) + 1,
                    LENGTH_DENOMINATOR)


def _free(count, per_node, supports):
    """The equation number of every free direction of the nodes."""
    fixed = {(i, k) for i, flags in supports.items() for k in range(per_node) if flags[k]}
    at = {}
    for i in range(count):
        for k in range(per_node):
            if (i, k) not in fixed:
                at[i, k] = len(at)
    return at


def _both_ways(normal, limit):
    return [(list(normal), limit), ([-x for x in normal], limit)]


def truss_parts(coords, bars, supports):
    """The parts of a truss, in the plane or in space, for ``shakedown_certificate``.

    ``bars`` are tuples ``(name, node, node, EA, strength)``, or with a sixth number, the strength
    in compression when it differs. ``supports`` maps a node to a flag per direction (``True``:
    held). Returns ``(parts, equation)``, where ``equation[node, direction]`` is the number of the
    equation of a free direction. The internal force of a bar is its tension (when its length is
    not a fraction, a value within one part in 10¹¹ of it)."""
    xs = [[_q(x) for x in p] for p in coords]
    dim = len(xs[0])
    at = _free(len(xs), dim, supports)
    parts = []
    for name, a, b, ea, strength, *other in bars:
        d = [q - p for p, q in zip(xs[a], xs[b])]
        l2 = sum(x * x for x in d)
        if l2 == 0:
            raise ValueError(f"bar {name}: no length")
        ln = _length(l2)
        col = {}
        for node, sign in ((a, -1), (b, 1)):
            for k in range(dim):
                if (node, k) in at and d[k]:
                    e = at[node, k]
                    col[e] = col.get(e, 0) + sign * d[k] * ln / l2
        shade = l2 / ln**2                             # at most 1: on the safe side
        strength = _q(strength) * shade
        limits = [([1], strength), ([-1], _q(other[0]) * shade if other else strength)]
        parts.append(ShakedownPart(name, [col], [[ln / _q(ea)]], limits))
    return parts, at


def frame_parts(coords, members, supports):
    """The parts of a plane frame with rigid joints, for ``shakedown_certificate``.

    ``members`` are tuples ``(name, node, node, EA, EI, axial strength, bending strength)``.
    ``supports`` maps a node to three flags (horizontal, vertical, rotation). Returns
    ``(parts, equation)``, where ``equation[node, k]`` is the number of the equation of a free
    direction (``k`` = 0 horizontal, 1 vertical, 2 anticlockwise moment). The internal forces of a
    member are its tension and the anticlockwise moments on its two ends. The limits are the
    interaction ``|N| / axial + |M| / bending <= 1`` at both ends. Put a node where a hinge may form
    inside a member, under a load for example."""
    xs = [[_q(x) for x in p] for p in coords]
    at = _free(len(xs), 3, supports)
    parts = []
    for name, a, b, ea, ei, axial, bending in members:
        dx, dy = (q - p for p, q in zip(xs[a], xs[b]))
        l2 = dx * dx + dy * dy
        if l2 == 0:
            raise ValueError(f"member {name}: no length")
        ln = _length(l2)
        ea, ei, axial, bending = _q(ea), _q(ei), _q(axial) * l2 / ln**2, _q(bending)
        # what the member takes at its nodes, per unit of tension and of each end moment
        pull = {(a, 0): -dx * ln / l2, (a, 1): -dy * ln / l2,
                (b, 0): dx * ln / l2, (b, 1): dy * ln / l2}
        pair = {(a, 0): -dy / l2, (a, 1): dx / l2, (b, 0): dy / l2, (b, 1): -dx / l2}
        start, stop = dict(pair), dict(pair)
        start[a, 2] = stop[b, 2] = Fraction(1)
        cols = [{at[k]: x for k, x in c.items() if k in at and x} for c in (pull, start, stop)]
        c = ln / (6 * ei)
        flex = [[ln / ea, 0, 0], [0, 2 * c, -c], [0, -c, 2 * c]]
        limits = []
        for end in (1, 2):
            for sign in (1, -1):
                n = [1 / axial, 0, 0]
                n[end] = sign / bending
                limits += _both_ways(n, 1)
        parts.append(ShakedownPart(name, cols, flex, limits))
    return parts, at


class _Structure:
    """The parts and corners in fractions, with one index per internal force."""

    def __init__(self, parts, corners):
        if not parts or not corners:
            raise ValueError("at least one part and one corner are needed")
        self.names = [p.name for p in parts]
        if len(set(self.names)) != len(parts):
            raise ValueError("a part name is given twice")
        self.d = len(corners[0].load)
        self.col, self.flex, self.rows, self.where, self.first = [], [], [], [], []
        for e, p in enumerate(parts):
            r, base = len(p.equilibrium), len(self.col)
            if any(not 0 <= q < self.d for c in p.equilibrium for q in c):
                raise ValueError(f"part {p.name}: an equation does not exist")
            self.first.append(base)
            self.col += [{q: _q(x) for q, x in c.items() if _q(x)} for c in p.equilibrium]
            self.flex.append([[_q(x) for x in row] for row in p.flexibility])
            for k, (n, c) in enumerate(p.limits):
                if len(n) != r or _q(c) <= 0:
                    raise ValueError(f"part {p.name}: a limit needs {r} coefficients and a value "
                                     "above 0")
                self.rows.append({base + i: _q(x) for i, x in enumerate(n) if _q(x)})
                self.where.append((e, k, _q(c)))
        self.sizes = [len(f) for f in self.flex]
        self.counts = [len(p.limits) for p in parts]
        self.m = len(self.col)
        self.corners = []
        for c in corners:
            if len(c.load) != self.d:
                raise ValueError(f"corner {c.name}: {len(c.load)} loads, expected {self.d}")
            theta = [Fraction(0)] * self.m
            for name, xs in c.imposed.items():
                e = self.names.index(name)
                if len(xs) != self.sizes[e]:
                    raise ValueError(f"corner {c.name}: part {name} has {self.sizes[e]} strains")
                theta[self.first[e]:self.first[e] + len(xs)] = [_q(x) for x in xs]
            self.corners.append((c.name, [_q(x) for x in c.load], theta))
        self.elastic()

    def elastic(self):
        """The elastic answer at every corner: ``(internal forces, displacement)``."""
        stiff = []
        for e, f in enumerate(self.flex):
            n = len(f)
            rows = [{**{j: x for j, x in enumerate(r) if x}, -1 - i: Fraction(1)}
                    for i, r in enumerate(f)]
            piv = dict(_reduce(rows))
            if len(piv) < n:
                raise ValueError(f"part {self.names[e]}: the flexibility matrix is singular")
            stiff.append([[piv[i].get(-1 - j, Fraction(0)) for j in range(n)] for i in range(n)])
        K = [dict() for _ in range(self.d)]
        for e, k in enumerate(stiff):
            b = self.first[e]
            for i in range(len(k)):
                for j in range(len(k)):
                    if k[i][j]:
                        for p, x in self.col[b + i].items():
                            for q, y in self.col[b + j].items():
                                K[p][q] = K[p].get(q, 0) + x * k[i][j] * y
        # (A F⁻¹ Aᵀ) u = p + A F⁻¹ θ, one right-hand side per corner, with keys -1, -2, …
        push = []
        for c, (_, p, theta) in enumerate(self.corners):
            back = [Fraction(0)] * self.m
            for e, k in enumerate(stiff):
                b = self.first[e]
                for i in range(len(k)):
                    back[b + i] = sum(k[i][j] * theta[b + j] for j in range(len(k)))
            push.append(back)
            rhs = list(p)
            for i, x in enumerate(back):
                if x:
                    for q, a in self.col[i].items():
                        rhs[q] += a * x
            for q, x in enumerate(rhs):
                if x:
                    K[q][-1 - c] = x
        try:
            piv = dict(_reduce(K))
        except ArithmeticError:
            piv = {}
        if len(piv) < self.d:
            raise ValueError("the structure is a mechanism: its elastic answer does not exist")
        self.s, self.u = [], []
        for c in range(len(self.corners)):
            u = [piv[q].get(-1 - c, Fraction(0)) for q in range(self.d)]
            x = [sum(a * u[q] for q, a in col.items()) for col in self.col]
            s = [Fraction(0)] * self.m
            for e, k in enumerate(stiff):
                b = self.first[e]
                for i in range(len(k)):
                    s[b + i] = sum(k[i][j] * x[b + j] for j in range(len(k))) - push[c][b + i]
            self.s.append(s)
            self.u.append(u)
        #: per limit, the largest value of the elastic answers, and its corner
        self.top = []
        for row in self.rows:
            vals = [sum(a * s[i] for i, a in row.items()) for s in self.s]
            best = max(range(len(vals)), key=lambda c: vals[c])
            self.top.append((vals[best], best))

    def program(self):
        """The largest factor with its residual forces, and the multipliers, in floats."""
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import lil_matrix
        A = lil_matrix((self.d, self.m + 1))
        for i, c in enumerate(self.col):
            for q, x in c.items():
                A[q, i] = float(x)
        G = lil_matrix((len(self.rows), self.m + 1))
        limit = np.array([float(w[2]) for w in self.where])
        for r, row in enumerate(self.rows):
            for i, x in row.items():
                G[r, i] = float(x)
            G[r, self.m] = float(self.top[r][0])
        res = linprog(np.append(np.zeros(self.m), -1), A_ub=G.tocsr(), b_ub=limit, A_eq=A.tocsr(),
                      b_eq=np.zeros(self.d), bounds=[(None, None)] * self.m + [(0, None)],
                      method="highs-ds")
        if res.status == 3:
            raise ValueError("the loads never use the strength: every factor shakes down")
        if res.status != 0:
            raise ValueError(f"the linear program failed: {res.message}")
        return res.x, -res.ineqlin.marginals, res.eqlin.marginals, res.slack

    def safe(self, f, rho) -> bool:
        total = [Fraction(0)] * self.d
        for x, c in zip(rho, self.col):
            for q, a in c.items():
                total[q] += a * x
        return not any(total) and all(
            f * t + sum(a * rho[i] for i, a in row.items()) <= w[2]
            for row, (t, _), w in zip(self.rows, self.top, self.where))

    def melan(self, x, slack):
        """An exact factor and residual forces, from those of the linear program."""
        balance = [dict() for _ in range(self.d)]
        for i, c in enumerate(self.col):
            for q, a in c.items():
                balance[q][i] = a
        tight = [{**row, self.m: t, -1: w[2]} for row, (t, _), w, g in
                 zip(self.rows, self.top, self.where, slack) if g <= 1e-9 * float(w[2])]
        try:
            y = _solve_near(balance + [{k: v for k, v in r.items() if v} for r in tight], x)
            if y[-1] > 0 and self.safe(y[-1], y[:-1]):
                return y[-1], y[:-1]
        except ArithmeticError:
            pass
        back = 1 - float(STEP_BACK)
        f = Fraction(x[-1] * back).limit_denominator(10**7)
        if f > Fraction(x[-1]) * (1 - STEP_BACK / 2):
            f = Fraction(x[-1] * (2 * back - 1)).limit_denominator(10**7)
        size = max((abs(v) for v in x[:-1]), default=0) or 1.0
        den = 10**max(6, 9 - math.floor(math.log10(size)))
        rho = _solve_near(balance, [v * back for v in x[:-1]], den)
        if not self.safe(f, rho):
            raise ValueError("no exact residual forces found near those of the linear program")
        return f, rho

    def koiter(self, y, v):
        """An exact mechanism from the multipliers of the linear program: ``(multipliers per
        limit, displacement, bound)``, or ``None``."""
        used = [r for r in range(len(self.rows)) if y[r] > LP_ZERO * max(y)]
        n = len(used)
        eqs = [dict() for _ in range(self.m)]
        for k, r in enumerate(used):
            for i, a in self.rows[r].items():
                eqs[i][k] = a
        for i, c in enumerate(self.col):
            for q, a in c.items():
                eqs[i][n + q] = -a
        eqs.append({**{k: self.top[r][0] for k, r in enumerate(used) if self.top[r][0]},
                    -1: Fraction(1)})
        for sign in (1, -1):                           # the solver's sign of the marginals
            try:
                x = _solve_near(eqs, [y[r] for r in used] + [sign * a for a in v], 10**9)
            except ArithmeticError:
                return None
            if all(a >= 0 for a in x[:n]):
                return (dict(zip(used, x)), x[n:],
                        sum(x[k] * self.where[r][2] for k, r in enumerate(used)))
        return None

    def split(self, xs):
        """A list of numbers as one list per part."""
        return [[_rat(x) for x in xs[b:b + n]] for b, n in zip(self.first, self.sizes)]

    def json(self, parts, required):
        ps = []
        for e, p in enumerate(parts):
            b = self.first[e]
            ps.append({"name": p.name,
                       "equilibrium": [[{"equation": q, "value": _rat(x)} for q, x in c.items()]
                                       for c in self.col[b:b + self.sizes[e]]],
                       "flexibility": [[_rat(x) for x in row] for row in self.flex[e]],
                       "limits": [{"normal": [_rat(_q(x)) for x in n], "limit": _rat(_q(c))}
                                  for n, c in p.limits]})
        cs = []
        for (name, p, theta), s, u in zip(self.corners, self.s, self.u):
            c = {"name": name, "load": [_rat(x) for x in p]}
            if any(theta):
                c["imposed"] = self.split(theta)
            cs.append({**c, "forces": self.split(s), "displacement": [_rat(x) for x in u]})
        return {"kind": "shakedown", "equations": self.d, "parts": ps, "corners": cs,
                "required": _rat(required)}

    def mechanism_json(self, k):
        multipliers, v, _ = k
        out = [[[0] * n for n in self.counts] for _ in self.corners]
        for r, x in multipliers.items():
            e, i, _ = self.where[r]
            out[self.top[r][1]][e][i] = _rat(x)
        return {"displacement": [_rat(x) for x in v], "multipliers": out}


def _solve(parts, corners):
    st = _Structure(parts, corners)
    x, y, v, slack = st.program()
    return st, st.melan(x, slack), st.koiter(y, v)


def shakedown_factor(parts: Sequence[ShakedownPart], corners: Sequence[ShakedownCorner]):
    """``(low, high)``: the structure shakes down at every factor of the range of loads below
    ``low`` and at none above ``high`` (``None`` if no exact mechanism was found). When the limit
    is found exactly, the two are equal."""
    _, (f, _), k = _solve(parts, corners)
    return f, None if k is None else k[2]


def shakedown_certificate(parts: Sequence[ShakedownPart], corners: Sequence[ShakedownCorner],
                          required=1) -> dict:
    """A ``shakedown`` certificate: does the structure settle into an elastic answer when its loads
    vary again and again, in any order, in ``required`` times the polytope of ``corners``?

    If it does, the certificate bounds the total plastic work of every history (verdict
    ``shakes-down``) and brackets the largest factor. If not, it gives a mechanism of a load cycle
    which proves that the plastic flow never ends (verdict ``no-shakedown``). Raises ``ValueError``
    when ``required`` is the limit itself. Needs NumPy and SciPy."""
    g = _q(required)
    if g <= 0:
        raise ValueError("required must be above 0")
    st, (f, rho), k = _solve(parts, corners)
    cert = st.json(parts, g)
    if g < f:
        cert.update({"factor": _rat(f), "residual": st.split(rho)})
        if k is not None:
            cert["mechanism"] = st.mechanism_json(k)
        return cert
    if k is not None and k[2] < g:
        cert["mechanism"] = st.mechanism_json(k)
        return cert
    raise ValueError(f"required {float(g):g} is at the limit of shakedown, "
                     f"{float(f):.9g}: ask for a little less or a little more")
