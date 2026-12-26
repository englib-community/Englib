"""Producer of ``neural-loop`` certificates: a linear plant steered by a neural network stays in a
chain of regions at every step, whatever the disturbance and the errors within their bounds.

A step of the loop is a network graph (``Englib.Control.NeuralLoop.ops``), so the search is that of
``net-graph-proof``. Nothing here is trusted: the checker builds the graph and its claims again.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from .neural_net import _exact, _expand, _lit
from .neural_net_graph_proof import GraphCounterexample

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = ["neural_loop_certificate", "neural_loop_regions"]

#: Regions found by ``neural_loop_regions`` leave this part of their width around the states sampled.
_ROOM = Fraction(1, 50)


def _matrix(M):
    return [[_exact(a) for a in row] for row in M]


def _mul(M, N):
    return [[sum((a * N[k][j] for k, a in enumerate(row)), Fraction(0)) for j in range(len(N[0]))]
            for row in M]


def _inverse(T):
    """The inverse of a matrix of fractions."""
    n = len(T)
    M = [list(row) + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(T)]
    for i in range(n):
        p = next((k for k in range(i, n) if M[k][i] != 0), None)
        if p is None:
            raise ValueError("basis: the matrix has no inverse")
        M[i], M[p] = M[p], M[i]
        M[i] = [a / M[i][i] for a in M[i]]
        for k in range(n):
            if k != i and M[k][i] != 0:
                M[k] = [a - M[k][i] * b for a, b in zip(M[k], M[i])]
    return [row[n:] for row in M]


class _Loop:
    """The loop, with its step as a graph from ``(z, w, v, e)`` to the next ``z``."""

    def __init__(self, A, B, nodes, disturbance, command_error, measurement_error, basis, offset):
        self.A, self.B = _matrix(A), _matrix(B)
        n, m = len(self.A), len(self.B[0])
        self.n, self.m, self.nodes = n, m, nodes

        def bounds(what, v, k):
            v = [Fraction(0)] * k if v is None else [_exact(a) for a in v]
            if len(v) != k or min(v) < 0:
                raise ValueError(f"{what}: give {k} bounds, at least 0")
            return v

        self.W = bounds("disturbance", disturbance, n)
        self.V = bounds("command_error", command_error, m)
        self.E = bounds("measurement_error", measurement_error, n)
        self.c = [Fraction(0)] * n if offset is None else [_exact(a) for a in offset]
        one = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
        self.T = one if basis is None else _matrix(basis)
        self.Ti = _inverse(self.T)
        net, zero = _expand(nodes, n), [Fraction(0)] * n
        P, Q = _mul(self.Ti, _mul(self.A, self.T)), _mul(self.Ti, self.B)

        def row(*parts):
            return [(o + j, a) for o, r in parts for j, a in enumerate(r) if a != 0]

        def shift(op):
            if op[0] == "add":
                return ("add", op[1] + 1, op[2] + 1)
            return (op[0], op[1] + 1) + tuple(op[2:])

        k, z = len(net), 2 * n + m
        self.ops = [("affine", 0, [row((0, self.T[i]), (z, one[i])) for i in range(n)], zero)]
        self.ops += [shift(op) for op in net]
        self.ops += [
            ("affine", 0, [row((0, P[i]), (n, self.Ti[i]), (2 * n, Q[i])) for i in range(n)],
             [sum((a * b for a, b in zip(self.Ti[i], self.c)), Fraction(0)) for i in range(n)]),
            ("affine", k + 1, [row((0, Q[i])) for i in range(n)], zero),
            ("add", k + 2, k + 3)]

    def box(self, region):
        lo, hi = region
        errors = self.W + self.V + self.E
        return list(lo) + [-a for a in errors], list(hi) + errors

    def prove(self, region, target, max_leaves):
        """The proof that ``region`` goes into ``target``."""
        from ._graph_backward import Graph, search
        n = self.n
        claims = []
        for i in range(n):
            unit = [Fraction(int(i == j)) for j in range(n)]
            claims += [(unit, target[1][i]), ([-a for a in unit], -target[0][i])]
        lo, hi = self.box(region)
        S = Graph(self.ops, lo, hi)

        def test(point):
            out = S.run(point[None])[-1][0]
            for i in range(n):
                if not float(target[0][i]) - 1e-9 <= out[i] <= float(target[1][i]) + 1e-9:
                    x = [sum((a * Fraction(float(b)) for a, b in zip(row, point)), Fraction(0))
                         for row in self.T]
                    raise GraphCounterexample(
                        x, f"the state {[round(float(a), 6) for a in x]} may leave: coordinate {i} "
                           f"of the region becomes {out[i]:.6g}, outside "
                           f"[{float(target[0][i]):.6g}, {float(target[1][i]):.6g}]")

        proof = search(self.ops, lo, hi, claims, [], max_leaves, test)
        if proof is None:
            raise ValueError("no proof found for a step: the region may be kept by almost nothing")
        return proof


def neural_loop_regions(*, A: Sequence[Sequence], B: Sequence[Sequence], nodes: Sequence[dict],
                        start: tuple[Sequence, Sequence], disturbance: Sequence | None = None,
                        command_error: Sequence | None = None,
                        measurement_error: Sequence | None = None,
                        basis: Sequence[Sequence] | None = None, offset: Sequence | None = None,
                        max_regions: int = 50) -> list[tuple[list, list]]:
    """A chain of regions from ``start``, a pair of the lower and the upper ends of a box in the
    coordinates of ``basis``, for ``neural_loop_certificate``: each one holds the states sampled
    after the one before, with a little room, until they shrink no more. A guess: the certificate
    proves it, or fails."""
    import numpy as np

    from ._graph_backward import Graph

    loop = _Loop(A, B, nodes, disturbance, command_error, measurement_error, basis, offset)
    rng = np.random.default_rng(0)
    out = [([_exact(a) for a in start[0]], [_exact(a) for a in start[1]])]
    while len(out) < max_regions:
        lo, hi = loop.box(out[-1])
        S = Graph(loop.ops, lo, hi)
        t = rng.random((20000, len(lo)))
        t[:10000] = np.round(t[:10000])                 # corners, then the inside
        y = S.run(S.lo + (S.hi - S.lo) * t)[-1]
        low, high = [], []
        for i in range(loop.n):
            a, b = Fraction(float(y[:, i].min())), Fraction(float(y[:, i].max()))
            room = _ROOM * (b - a)
            low.append(max(out[-1][0][i], (a - room).limit_denominator(10 ** 6)))
            high.append(min(out[-1][1][i], (b + room).limit_denominator(10 ** 6)))
        old = sum((b - a for a, b in zip(*out[-1])), Fraction(0))
        if sum((b - a for a, b in zip(low, high)), Fraction(0)) > old * (1 - _ROOM):
            break
        out.append((low, high))
    return out


def neural_loop_certificate(*, A: Sequence[Sequence], B: Sequence[Sequence], nodes: Sequence[dict],
                            regions: Sequence[tuple[Sequence, Sequence]],
                            limits: Sequence | None = None, disturbance: Sequence | None = None,
                            command_error: Sequence | None = None,
                            measurement_error: Sequence | None = None,
                            basis: Sequence[Sequence] | None = None,
                            offset: Sequence | None = None, max_leaves: int = 4096,
                            name: str | None = None) -> dict:
    """A ``neural-loop`` certificate for ``x⁺ = A x + B (net(x + e) + v) + w + offset``, with the
    controller ``nodes`` (as in ``net_graph_bounds_certificate``) and ``|w|``, ``|v|``, ``|e|``
    bounded by ``disturbance``, ``command_error`` and ``measurement_error``.

    ``regions`` is a chain of pairs ``(low, high)``: the states ``T z`` with ``z`` between them and
    ``T`` the ``basis`` (default: the identity). Each region must go into the next one, and the last
    one into itself (``neural_loop_regions`` finds such chains). ``limits``, pairs ``(a, b)``, are
    claims ``a · x ≤ b`` on the state at every time.

    Raises ``GraphCounterexample`` when a state found leaves its region (its ``input`` is that
    state), and ``ValueError`` when no proof is found within ``max_leaves`` leaves for a step, or
    when a limit does not hold in a region."""
    loop = _Loop(A, B, nodes, disturbance, command_error, measurement_error, basis, offset)
    Ss = [([_exact(a) for a in lo], [_exact(a) for a in hi]) for lo, hi in regions]
    lims = [([_exact(a) for a in a_], _exact(b)) for a_, b in limits or []]
    for i, (a, b) in enumerate(lims):
        g = [sum((a[r] * loop.T[r][j] for r in range(loop.n)), Fraction(0)) for j in range(loop.n)]
        for k, (lo, hi) in enumerate(Ss):
            top = sum((v * (h if v >= 0 else l) for v, l, h in zip(g, lo, hi)), Fraction(0))
            if top > b:
                raise ValueError(f"limits[{i}]: a state of region {k} reaches {float(top):.6g}, above "
                                 f"{float(b):.6g}")
    proofs = [loop.prove(S, Ss[min(k + 1, len(Ss) - 1)], max_leaves) for k, S in enumerate(Ss)]
    cert: dict = {"kind": "neural-loop", "A": _lit(loop.A), "B": _lit(loop.B)}
    if offset is not None:
        cert["offset"] = _lit(loop.c)
    cert["nodes"] = [{k: _lit(v) for k, v in o.items()} for o in nodes]
    for key, given, v in (("disturbance", disturbance, loop.W),
                          ("commandError", command_error, loop.V),
                          ("measurementError", measurement_error, loop.E)):
        if given is not None:
            cert[key] = _lit(v)
    if basis is not None:
        cert["basis"], cert["inverse"] = _lit(loop.T), _lit(loop.Ti)
    cert["regions"] = [{"low": _lit(lo), "high": _lit(hi)} for lo, hi in Ss]
    if lims:
        cert["limits"] = [{"weights": _lit(a), "bound": _lit(b)} for a, b in lims]
    cert["proofs"] = proofs
    if name is not None:
        cert["name"] = name
    return cert
