"""Rigid bodies in contact with dry friction: ``friction-contact`` certificates.

A linear program (SciPy's HiGHS) looks for contact forces that balance every body, or for a virtual
motion that shows that there are none. The basis it ends with is solved again with fractions, so the
balance is exact. In the plane the friction cone has two edges and the search is exact. In space the
search replaces the round cone by a pyramid, inside the cone for the forces and around it for the
motion; the checker always tests the round cone. Between the two pyramids the search finds nothing
and says so.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Sequence

from ._common import _rat, read_fraction

__all__ = ["BodyLoad", "Contact", "force_closure_certificate", "friction_contact_certificate",
           "friction_limits"]

#: Edges of the pyramid that stands for a friction cone in the search, in space.
CONE_EDGES = 32
#: Denominator to which the edges of a pyramid are rounded.
EDGE_DENOMINATOR = 10**6
#: Relative size below which a value of the linear program is taken as 0.
LP_ZERO = 1e-9
#: Forces away from the limits of the cones may cost this many times the least cost.
INSIDE_COST = 2
#: Steps of the search for forces that use as little of the friction as possible.
SPARE_STEPS = 6


@dataclass(frozen=True)
class Contact:
    """A flat contact patch between ``body`` and ``other`` (``None``: the ground), both given by
    name. ``normal`` points into ``body`` and may have any length; ``points`` are the corners of
    the contact area (one for a point contact)."""

    name: str
    body: str
    normal: Sequence
    friction: object
    points: Sequence[Sequence]
    other: str | None = None


@dataclass(frozen=True)
class BodyLoad:
    """A force at a point of a body, and a couple (a number in the plane, 3 numbers in space)."""

    body: str
    point: Sequence
    force: Sequence
    moment: object = None


def _vec(v):
    v = [read_fraction(x) if not hasattr(x, "item") else read_fraction(x.item()) for x in v]
    if len(v) not in (2, 3):
        raise ValueError(f"a point or a vector has 2 or 3 components, got {len(v)}")
    return v + [Fraction(0)] * (3 - len(v))


def _turn(m):
    if m is None:
        return [Fraction(0)] * 3
    if hasattr(m, "__len__"):
        return _vec(m) if len(m) == 3 else [Fraction(0), Fraction(0), read_fraction(m[0])]
    return [Fraction(0), Fraction(0), read_fraction(m)]


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def _root(q: Fraction):
    """The square root of a fraction when it is a fraction, else ``None``."""
    a, b = math.isqrt(q.numerator), math.isqrt(q.denominator)
    return Fraction(a, b) if a * a == q.numerator and b * b == q.denominator else None


def _slopes(normal, mu, outside: bool, edges: int):
    """Vectors ``r`` along the surface such that the forces ``normal + r`` are the edges of a
    pyramid inside the friction cone, or around it (``outside``). The normal comes first, for the
    pyramid inside."""
    q = _dot(normal, normal)
    if mu == 0:
        return [[Fraction(0)] * 3]
    a = [abs(x) for x in normal]
    axis = [Fraction(int(i == a.index(min(a)))) for i in range(3)]
    t1 = _cross(normal, axis)
    t2 = _cross(normal, t1)
    n1, n2 = _dot(t1, t1), _dot(t2, t2)
    s1, s2 = _root(q / n1), _root(q / n2)
    exact = s1 is not None and s2 is not None
    if not exact:
        s1 = Fraction(math.sqrt(q / n1)).limit_denominator(EDGE_DENOMINATOR)
        s2 = Fraction(math.sqrt(q / n2)).limit_denominator(EDGE_DENOMINATOR)
    # around the cone: the pyramid whose faces touch it, and a little more for the rounding
    wide = Fraction(1 / math.cos(math.pi / edges) * (1 + 1e-5)).limit_denominator(10**7) \
        if outside else Fraction(1)
    out = [] if outside else [[Fraction(0)] * 3]
    for e in range(edges):
        angle = 2 * math.pi * e / edges
        if e % (edges // 4) == 0:                     # exact at the quarter turns
            c, s = [(1, 0), (0, 1), (-1, 0), (0, -1)][e // (edges // 4)]
        else:                                         # a rational point of the unit circle
            u = Fraction(math.tan(angle / 2)).limit_denominator(200)
            c, s = (1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)
        r = [mu * wide * (c * s1 * x + s * s2 * y) for x, y in zip(t1, t2)]
        if not outside and _dot(r, r) > mu * mu * q:
            r = [x * (1 - Fraction(4, EDGE_DENOMINATOR)) for x in r]
        out.append(r)
    return out


def _plane_slopes(normal, mu, outside: bool):
    r = [-mu * normal[1], mu * normal[0], Fraction(0)]
    edges = [r, [-x for x in r]] if mu else [[Fraction(0)] * 3]
    return edges if outside or not mu else [[Fraction(0)] * 3] + edges


def _reduce(rows: list[dict]) -> list[tuple[int, dict]]:
    """Reduced echelon form of sparse rows of fractions: ``(pivot column, row)`` pairs. Rows with
    few entries are used first, which keeps banded systems (a chain of blocks) sparse."""
    done: dict[int, dict] = {}
    where: dict[int, set] = {}
    for row in sorted((dict(r) for r in rows), key=len):
        for c in [c for c in row if c in done]:
            f = row.get(c)
            if f:
                for k, x in done[c].items():
                    y = row.get(k, 0) - f * x
                    if y:
                        row[k] = y
                    else:
                        row.pop(k, None)
        row = {k: x for k, x in row.items() if x}
        columns = [k for k in row if k >= 0]
        if not columns:
            if row:
                raise ArithmeticError("the equations contradict each other")
            continue
        p = min(columns, key=lambda k: (len(where.get(k, ())), k))
        f = row[p]
        row = {k: x / f for k, x in row.items()}
        for q in list(where.get(p, ())):
            other = done[q]
            g = other.get(p)
            if g:
                for k, x in row.items():
                    y = other.get(k, 0) - g * x
                    if y:
                        other[k] = y
                        if k >= 0:
                            where.setdefault(k, set()).add(q)
                    else:
                        other.pop(k, None)
                        where.get(k, set()).discard(q)
        done[p] = row
        for k in row:
            if k >= 0:
                where.setdefault(k, set()).add(p)
    return list(done.items())


def _solve_near(rows: list[dict], near: Sequence[float], den: int = 10**6) -> list[Fraction]:
    """An exact solution of ``row · x = row[-1]`` for every sparse row (the right-hand side has the
    key -1), near the given floats: the unknowns that are free are rounded, the others solved."""
    pivots = _reduce(rows)
    lead = {p for p, _ in pivots}
    x = [Fraction(0) if i in lead else Fraction(float(v)).limit_denominator(den)
         for i, v in enumerate(near)]
    for p, row in pivots:
        x[p] = row.get(-1, Fraction(0)) - sum(a * x[k] for k, a in row.items()
                                              if k >= 0 and k != p)
    return x


class _Problem:
    """The bodies and contacts in fractions, and the exact tests that the checker makes."""

    def __init__(self, bodies, contacts):
        self.bodies = list(bodies)
        index = {b: i for i, b in enumerate(self.bodies)}
        if len(index) != len(self.bodies):
            raise ValueError("bodies: a name is given twice")
        if not self.bodies or not contacts:
            raise ValueError("at least one body and one contact are needed")
        sizes = {len(p) for c in contacts for p in [c.normal, *c.points]}
        if len(sizes) != 1:
            raise ValueError("give all points and normals with 2 components, or all with 3")
        self.dim = sizes.pop()
        self.contacts = []
        for c in contacts:
            for b in (c.body, c.other):
                if b is not None and b not in index:
                    raise ValueError(f"contact {c.name}: there is no body {b!r}")
            mu = read_fraction(c.friction)
            normal = _vec(c.normal)
            if mu < 0:
                raise ValueError(f"contact {c.name}: friction must not be negative")
            if not any(normal):
                raise ValueError(f"contact {c.name}: the normal must not be 0")
            self.contacts.append((c.name, index[c.body],
                                  None if c.other is None else index[c.other], normal, mu,
                                  [_vec(p) for p in c.points]))
        self.index = index
        self.dofs = [0, 1, 5] if self.dim == 2 else [0, 1, 2, 3, 4, 5]
        self.edges = CONE_EDGES

    def short(self, v):
        return [_rat(x) for x in v[:self.dim]]

    def loads(self, loads):
        out = []
        for ld in loads:
            if not isinstance(ld, BodyLoad):
                ld = BodyLoad(*ld)
            if ld.body not in self.index:
                raise ValueError(f"a load acts on {ld.body!r}, which is not a body")
            out.append((self.index[ld.body], _vec(ld.point), _vec(ld.force), _turn(ld.moment)))
        return out

    def total(self, loads):
        t = [[Fraction(0)] * 6 for _ in self.bodies]
        for b, x, f, m in loads:
            for k, v in enumerate(f + [p + q for p, q in zip(_cross(x, f), m)]):
                t[b][k] += v
        return t

    def generators(self, scale, outside):
        """``(contact, corner, force)`` for every edge of every pyramid at every corner."""
        out = []
        for j, (_, _, _, normal, mu, corners) in enumerate(self.contacts):
            rs = (_plane_slopes(normal, mu * scale, outside) if self.dim == 2 else
                  _slopes(normal, mu * scale, outside, self.edges))
            fs = [[a + b for a, b in zip(normal, r)] for r in rs]
            out += [(j, c, f) for c in range(len(corners)) for f in fs]
        return out

    def column(self, g):
        """What a generator adds to the balance: ``{6 body + component: value}``."""
        j, c, f = g
        _, b, o, _, _, corners = self.contacts[j]
        w = f + _cross(corners[c], f)
        out = {6 * b + k: w[k] for k in self.dofs if w[k]}
        if o is not None:
            out.update({6 * o + k: -w[k] for k in self.dofs if w[k]})
        return out

    def rows(self):
        return [6 * b + k for b in range(len(self.bodies)) for k in self.dofs]

    def matrix(self, columns):
        import numpy as np
        from scipy.sparse import csc_matrix
        at = {d: i for i, d in enumerate(self.rows())}
        r, c, v = [], [], []
        for k, col in enumerate(columns):
            for d, x in col.items():
                r.append(at[d])
                c.append(k)
                v.append(float(x))
        return csc_matrix((np.array(v), (r, c)), shape=(len(at), len(columns)))

    def forces(self, loads, scale=Fraction(1)):
        """Contact forces per contact and corner that balance the loads, or ``None``. ``scale``
        multiplies the friction coefficients that the search may use."""
        import numpy as np
        from scipy.optimize import linprog
        total = self.total(loads)
        rhs = [-total[d // 6][d % 6] for d in self.rows()]
        gens = self.generators(scale, False)
        cols = [self.column(g) for g in gens]
        size = max([abs(float(x)) for x in rhs], default=0) or 1.0
        lengths = [math.sqrt(_dot(self.contacts[g[0]][3], self.contacts[g[0]][3])) for g in gens]
        # a little noise in the costs, so that the best vertex is one vertex
        cost = np.array(lengths) * np.random.default_rng(0).uniform(1, 1.001, len(gens))
        A, b = self.matrix(cols), np.array([float(x) / size for x in rhs])
        res = linprog(cost, A_eq=A, b_eq=b, method="highs-ds")
        if res.status != 0:
            return None
        used = [i for i in range(len(gens)) if res.x[i] > LP_ZERO]
        a = self.exact(cols, rhs, used, res.x * size)
        if a is None:                                 # a value so small that it was lost: stay away
            roomy = self.inside(cost, A, b, res.fun)  # from the limits, if there is room
            used = list(range(len(gens)))
            a = None if roomy is None else self.exact(cols, rhs, used, roomy * size)
        if a is None:
            return None
        out = [[[Fraction(0)] * 3 for _ in c[5]] for c in self.contacts]
        for x, g in zip(a, used):
            j, c, f = gens[g]
            out[j][c] = [p + x * q for p, q in zip(out[j][c], f)]
        return out

    def exact(self, cols, rhs, used, near):
        """Multipliers of the generators ``used`` that balance exactly, near the given floats;
        ``None`` if there are none or one is negative."""
        eqs: dict[int, dict] = {d: {-1: x} for d, x in zip(self.rows(), rhs) if x}
        for i, g in enumerate(used):
            for d, x in cols[g].items():
                eqs.setdefault(d, {})[i] = x
        try:
            a = _solve_near(list(eqs.values()), [near[g] for g in used])
        except ArithmeticError:
            return None
        return None if any(x < 0 for x in a) else a

    @staticmethod
    def inside(cost, A, b, least):
        """Multipliers as far from 0 as possible, with at most ``INSIDE_COST`` times the least
        cost; ``None`` if some must be 0."""
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import csc_matrix, hstack
        n = A.shape[1]
        ones = csc_matrix(A @ np.ones((n, 1)))        # multipliers t + y, with y >= 0
        room = np.append(cost, sum(cost)).reshape(1, -1)
        res = linprog(np.append(np.zeros(n), -1), A_eq=hstack([A, ones]), b_eq=b, A_ub=room,
                      b_ub=[INSIDE_COST * least], method="highs")
        if res.status != 0 or res.x[-1] <= LP_ZERO:
            return None
        return res.x[:n] + res.x[-1]

    def spare_forces(self, loads):
        """``forces`` with as little of the friction as a short search finds."""
        best = self.forces(loads)
        if best is None:
            return None
        low, high = Fraction(0), Fraction(1)
        for _ in range(SPARE_STEPS):
            mid = (low + high) / 2
            got = self.forces(loads, mid)
            if got is None:
                low = mid
            else:
                best, high = got, mid
        return best

    def opens(self, motion) -> bool:
        for _, b, o, normal, mu, corners in self.contacts:
            for x in corners:
                v = self.velocity(motion, b, o, x)
                a = _dot(v, normal)
                if a < 0 or mu * mu * _dot(normal, normal) * _dot(v, v) > (1 + mu * mu) * a * a:
                    return False
        return True

    @staticmethod
    def velocity(motion, b, o, x):
        def at(m):
            return [p + q for p, q in zip(m[:3], _cross(m[3:], x))]
        v = at(motion[b])
        return v if o is None else [p - q for p, q in zip(v, at(motion[o]))]

    def motion(self, loads):
        """A virtual motion that shows that no contact forces balance the loads, or ``None``."""
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import csc_matrix, hstack
        rows = self.rows()
        total = self.total(loads)
        power = {i: total[d // 6][d % 6] for i, d in enumerate(rows) if total[d // 6][d % 6]}
        if not power:
            return None
        cols = [self.column(g) for g in self.generators(Fraction(1), True)]
        A = self.matrix(cols).T                       # one row per generator: its work
        n = len(rows)
        size = max(abs(float(x)) for x in power.values())
        w = np.zeros((1, 2 * n))
        for i, x in power.items():
            w[0, i], w[0, n + i] = float(x) / size, -float(x) / size
        noise = np.random.default_rng(0).uniform(1, 1.001, 2 * n)
        res = linprog(noise, A_ub=hstack([-A, A]), b_ub=np.zeros(A.shape[0]), A_eq=w, b_eq=[1.0],
                      method="highs-ds")
        if res.status != 0:
            return None
        found = [res.x[:n] - res.x[n:]]
        # another one, as far as possible from sliding faster than it may
        reach = np.array([max(map(abs, map(float, c.values())), default=1.0) for c in cols])
        big = 10 * max(abs(found[0])) + 1
        res = linprog(np.append(np.zeros(n), -1), A_ub=hstack([-A, csc_matrix(reach).T]),
                      b_ub=np.zeros(A.shape[0]), A_eq=np.append(w[:, :n], 0).reshape(1, -1),
                      b_eq=[1.0], bounds=[(-big, big)] * n + [(0, big)], method="highs")
        if res.status == 0 and res.x[-1] > LP_ZERO * big:
            found.append(res.x[:n])
        for m in found:
            for den in (10**4, 10**8):
                out = self.exact_motion(cols, A @ m, m, power, den)
                if out is not None:
                    return out
        return None

    def exact_motion(self, cols, work, m, power, den):
        """The motion ``m`` in fractions, with the contacts that it does not open kept so; ``None``
        if it fails the exact test."""
        rows, n = self.rows(), len(m)
        scale = max(abs(m)) or 1.0
        at = {d: i for i, d in enumerate(rows)}
        eqs = [{at[d]: x for d, x in cols[g].items()} for g in range(len(cols))
               if work[g] < 1e-7 * scale]
        eqs += [{i: Fraction(1)} for i in range(n) if abs(m[i]) < LP_ZERO * scale]
        x = _solve_near(eqs, m / scale, den)          # the right-hand sides are 0: no conflict
        out = [[Fraction(0)] * 6 for _ in self.bodies]
        for d, i in at.items():
            out[d // 6][d % 6] = x[i]
        if sum(x[i] * p for i, p in power.items()) > 0 and self.opens(out):
            return out
        return None

    def json(self, claim):
        cs = []
        for name, b, o, normal, mu, corners in self.contacts:
            c = {"name": name, "body": b, "normal": self.short(normal), "friction": _rat(mu),
                 "points": [self.short(p) for p in corners]}
            if o is not None:
                c["other"] = o
            cs.append(c)
        return {"kind": "friction-contact", "dim": self.dim, "claim": claim,
                "bodies": self.bodies, "contacts": cs}

    def loads_json(self, loads):
        out = []
        for b, x, f, m in loads:
            d = {"body": b, "point": self.short(x), "force": self.short(f)}
            if any(m):
                d["moment"] = [_rat(v) for v in (m if self.dim == 3 else m[2:])]
            out.append(d)
        return out

    def forces_json(self, forces):
        return [[self.short(f) for f in row] for row in forces]

    def motion_json(self, motion):
        return [[_rat(m[k]) for k in self.dofs] for m in motion]


def _undecided(what):
    return ValueError(
        f"{what}: the search found neither contact forces nor a motion that rules them out. The "
        "loads are at the limit of what friction can hold, within the pyramid that the search uses "
        "for the cone: change the friction coefficient or the loads by about 1%")


def friction_contact_certificate(bodies: Sequence[str], contacts: Sequence[Contact],
                                 cases: dict, claim: str | None = None) -> dict:
    """A ``friction-contact`` certificate for rigid bodies in contact with dry friction.

    ``cases`` maps the name of each load case to its loads, a list of ``BodyLoad`` or of tuples
    ``(body, point, force)`` or ``(body, point, force, moment)``. Do not forget the weights.

    When contact forces can balance every load case, the certificate gives them, and it proves the
    same for every combination of the cases and every greater friction coefficient (claim
    ``"balance"``). Otherwise it gives, for the cases that fail, a virtual motion which proves that
    no contact forces can (claim ``"no-balance"``). Give ``claim`` to insist on one of them; a
    ``ValueError`` then says why it does not hold. Needs NumPy and SciPy."""
    if claim not in (None, "balance", "no-balance"):
        raise ValueError(f"claim: expected 'balance' or 'no-balance', got {claim!r}")
    if not cases:
        raise ValueError("cases: at least one load case is needed")
    pb = _Problem(bodies, contacts)
    held, lost = [], []
    for name, loads in cases.items():
        loads = pb.loads(loads)
        f = pb.spare_forces(loads)
        if f is not None:
            held.append((name, loads, f))
            continue
        m = pb.motion(loads)
        if m is None:
            raise _undecided(f"case {name}")
        lost.append((name, loads, m))
    if claim == "balance" and lost:
        raise ValueError(f"case {lost[0][0]}: no contact forces balance the loads")
    if claim == "no-balance" and held:
        raise ValueError(f"case {held[0][0]}: contact forces can balance the loads")
    if lost:
        return {**pb.json("no-balance"), "cases": [
            {"name": n, "loads": pb.loads_json(ld), "motion": pb.motion_json(m)}
            for n, ld, m in lost]}
    return {**pb.json("balance"), "cases": [
        {"name": n, "loads": pb.loads_json(ld), "forces": pb.forces_json(f)}
        for n, ld, f in held]}


def force_closure_certificate(bodies: Sequence[str], contacts: Sequence[Contact],
                              body: str) -> dict:
    """A ``friction-contact`` certificate that every force and couple on ``body`` can be balanced
    by the contacts, when they press hard enough (force closure). If some load cannot, the
    certificate proves that instead (claim ``"no-balance"``, with one such load)."""
    pb = _Problem(bodies, contacts)
    if body not in pb.index:
        raise ValueError(f"there is no body {body!r}")
    zero = [0] * pb.dim
    units = []
    # the order of the checker: forces along x and y, the couple about z, then the others
    for k in [0, 1, 5] if pb.dim == 2 else [0, 1, 5, 2, 3, 4]:
        for sign in (1, -1):
            force, turn = list(zero), [0, 0, 0]
            if k < 3:
                force[k] = sign
            else:
                turn[k - 3] = sign
            units.append((k, sign, pb.loads([BodyLoad(body, zero, force, turn)])))
    names = {0: "force x", 1: "force y", 2: "force z", 3: "couple x", 4: "couple y", 5: "couple z"}
    out = []
    for k, sign, loads in units:
        f = pb.forces(loads)
        if f is None:
            m = pb.motion(loads)
            name = f"{'+' if sign > 0 else '-'}{names[k]}"
            if m is None:
                raise _undecided(f"unit load {name}")
            return {**pb.json("no-balance"), "cases": [
                {"name": name, "loads": pb.loads_json(loads), "motion": pb.motion_json(m)}]}
        out.append(pb.forces_json(f))
    return {**pb.json("force-closure"), "body": pb.index[body], "unitForces": out}


def friction_limits(make: Callable[[Fraction], dict], low, high, steps: int = 12):
    """Bracket the value at which balance is lost or gained: a friction coefficient, a load, a
    slope, a position. ``make(x)`` returns the certificate for the value ``x`` (a fraction), for
    example a call of ``friction_contact_certificate``. The claims at ``low`` and ``high`` must
    differ. Returns ``(a, b, certificate at a, certificate at b)`` with ``a < b``, after ``steps``
    halvings. That the claim changes only once in between is up to you: it holds for a common
    friction coefficient and for a load factor (``DryContact.CanHold.mono``,
    ``DryContact.not_canHold_beyond``)."""
    low, high = read_fraction(low), read_fraction(high)
    a, b = make(low), make(high)
    if a["claim"] == b["claim"]:
        raise ValueError(f"the claim is {a['claim']!r} at both ends: widen the range")
    for _ in range(steps):
        mid = (low + high) / 2
        try:
            c = make(mid)
        except ValueError:                            # at the limit itself, in space
            break
        if c["claim"] == a["claim"]:
            low, a = mid, c
        else:
            high, b = mid, c
    return low, high, a, b
