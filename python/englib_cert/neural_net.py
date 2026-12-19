"""Producers of neural network certificates: output bounds of a feed-forward ReLU network over a
box of inputs (``relu-bounds``), and proofs of a linear property of its output by case splits on
neurons with Farkas multipliers (``relu-proof``).

Weights given as floats are taken **exactly** (``Fraction(0.1)`` is the binary value the network
uses, not 1/10): the certificate is about the network as stored. A network from PyTorch::

    layers = [(m.weight.tolist(), m.bias.tolist()) for m in model if isinstance(m, nn.Linear)]

(ReLU between the linear layers, none after the last; normalisation of inputs and outputs must be
folded into the first and last layers). Floating-point inference rounds: leave a margin.
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from typing import Sequence

from ._common import _rat

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "relu_bounds",
    "relu_bounds_certificate",
    "relu_eval",
    "relu_proof_certificate",
]

Layers = Sequence[tuple[Sequence[Sequence], Sequence]]


def _exact(x) -> Fraction:
    return Fraction(x)


def _layers(layers: Layers) -> list[tuple[list[list[Fraction]], list[Fraction]]]:
    return [([[_exact(w) for w in row] for row in W], [_exact(b) for b in bias])
            for W, bias in layers]


def relu_eval(layers: Layers, x: Sequence) -> list[Fraction]:
    """The output of the network for the input ``x``, in exact arithmetic."""
    v = [_exact(a) for a in x]
    net = _layers(layers)
    for i, (W, b) in enumerate(net):
        v = [sum((w * a for w, a in zip(row, v)), Fraction(0)) + bi for row, bi in zip(W, b)]
        if i < len(net) - 1:
            v = [max(Fraction(0), a) for a in v]
    return v


def _ibp(net, lo: list[Fraction], hi: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    for i, (W, b) in enumerate(net):
        nlo, nhi = [], []
        for row, bi in zip(W, b):
            nlo.append(sum((w * (l if w >= 0 else u) for w, l, u in zip(row, lo, hi)),
                           Fraction(0)) + bi)
            nhi.append(sum((w * (u if w >= 0 else l) for w, l, u in zip(row, lo, hi)),
                           Fraction(0)) + bi)
        lo, hi = nlo, nhi
        if i < len(net) - 1:
            lo = [max(Fraction(0), a) for a in lo]
            hi = [max(Fraction(0), a) for a in hi]
    return lo, hi


def _cells(lo: list[Fraction], hi: list[Fraction], splits: Sequence[int]):
    parts = [[(l + (u - l) * i / k, l + (u - l) * (i + 1) / k) for i in range(k)]
             for l, u, k in zip(lo, hi, splits)]
    for cell in itertools.product(*parts):
        yield [p[0] for p in cell], [p[1] for p in cell]


def relu_bounds(layers: Layers, input_low: Sequence, input_high: Sequence,
                splits: Sequence[int] | None = None) -> tuple[list[Fraction], list[Fraction]]:
    """The bounds the ``relu-bounds`` checker computes: interval propagation on each cell of the
    split input box, the least lower and greatest upper bound over the cells."""
    net = _layers(layers)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    ks = list(splits) if splits is not None else [1] * len(lo)
    out_lo: list[Fraction] | None = None
    out_hi: list[Fraction] = []
    for cl, cu in _cells(lo, hi, ks):
        a, b = _ibp(net, cl, cu)
        if out_lo is None:
            out_lo, out_hi = a, b
        else:
            out_lo = [min(p, q) for p, q in zip(out_lo, a)]
            out_hi = [max(p, q) for p, q in zip(out_hi, b)]
    assert out_lo is not None
    return out_lo, out_hi


def relu_bounds_certificate(*, layers: Layers, input_low: Sequence, input_high: Sequence,
                            output_low: Sequence | None = None,
                            output_high: Sequence | None = None,
                            splits: Sequence[int] | None = None,
                            training: Sequence[Sequence] | None = None,
                            name: str | None = None) -> dict:
    """A ``relu-bounds`` certificate. Without claimed bounds, those computed by ``relu_bounds``
    are claimed (add a margin for floating-point inference yourself)."""
    if output_low is None or output_high is None:
        a, b = relu_bounds(layers, input_low, input_high, splits)
        output_low = a if output_low is None else output_low
        output_high = b if output_high is None else output_high
    cert: dict = {"kind": "relu-bounds",
                  "layers": [{"weights": [[_rat(_exact(w)) for w in row] for row in W],
                              "bias": [_rat(_exact(b)) for b in bias]} for W, bias in layers],
                  "inputLow": [_rat(_exact(a)) for a in input_low],
                  "inputHigh": [_rat(_exact(a)) for a in input_high]}
    if splits is not None:
        cert["splits"] = [int(k) for k in splits]
    cert["outputLow"] = [_rat(_exact(a)) for a in output_low]
    cert["outputHigh"] = [_rat(_exact(a)) for a in output_high]
    if training is not None:
        cert["training"] = [[_rat(_exact(a)) for a in t] for t in training]
    if name is not None:
        cert["name"] = name
    return cert


# ---------------------------------------------------------------------------------------------
# relu-proof: case splits on neurons, Farkas multipliers at the leaves
# ---------------------------------------------------------------------------------------------


def _simplex_max(M, r, c, eps=1e-9):
    """``max c·x`` subject to ``M x = r``, ``x ≥ 0`` (dense, floats, Bland's rule). Returns
    ``(status, x, y)``: ``status`` is ``"optimal"`` (``y`` the dual values of the rows) or
    ``"infeasible"`` (``y`` the dual values of the first phase, a Farkas vector). Not trusted:
    the certificate is checked exactly."""
    m, n = len(M), len(c)
    sign = [-1.0 if r[i] < 0 else 1.0 for i in range(m)]
    T = [[sign[i] * v for v in M[i]] + [1.0 if k == i else 0.0 for k in range(m)] + [sign[i] * r[i]]
         for i in range(m)]
    basis = [n + i for i in range(m)]
    width = n + m

    def pivot(row, col):
        pv = T[row][col]
        T[row] = [v / pv for v in T[row]]
        for i in range(m):
            if i != row and T[i][col] != 0.0:
                f = T[i][col]
                Ti, Tr = T[i], T[row]
                T[i] = [a - f * b for a, b in zip(Ti, Tr)]
        basis[row] = col

    def run(obj, allowed):
        for _ in range(50 * (m + width)):
            cb = [obj[b] for b in basis]
            enter = None
            for j in range(allowed):
                if j in basis:
                    continue
                rc = obj[j] - sum(cb[i] * T[i][j] for i in range(m) if T[i][j] != 0.0)
                if rc > eps:
                    enter = j
                    break
            if enter is None:
                return True
            best, row = None, None
            for i in range(m):
                if T[i][enter] > eps:
                    ratio = T[i][-1] / T[i][enter]
                    if best is None or ratio < best - 1e-12 or (abs(ratio - best) <= 1e-12
                                                                  and basis[i] < basis[row]):
                        best, row = ratio, i
            if row is None:
                return False
            pivot(row, enter)
        return False

    def duals(obj):
        cb = [obj[b] for b in basis]
        return [sign[k] * sum(cb[i] * T[i][n + k] for i in range(m)) for k in range(m)]

    phase1 = [0.0] * n + [-1.0] * m
    run(phase1, width)
    if sum(T[i][-1] for i in range(m) if basis[i] >= n) > 1e-7:
        return "infeasible", None, duals(phase1)
    for i in range(m):                      # drive artificial variables out of the basis
        if basis[i] >= n:
            for j in range(n):
                if abs(T[i][j]) > 1e-9 and j not in basis:
                    pivot(i, j)
                    break
    obj = list(c) + [0.0] * m
    run(obj, n)
    x = [0.0] * n
    for i, b in enumerate(basis):
        if b < n:
            x[b] = T[i][-1]
    return "optimal", x, duals(obj)


class _ReluSearch:
    """The facts, the intervals and the leaf linear programs of ``relu-proof``, as the checker
    defines them (``Englib.Core.NeuralNet.Farkas``)."""

    def __init__(self, net, lo, hi, c, d):
        self.net, self.lo, self.hi, self.c, self.d = net, lo, hi, c, d
        self.nL = len(net)
        self.pl, self.ph = [], []
        bl, bh = lo, hi
        for i, (W, b) in enumerate(net):
            al = [sum((w * (l if w >= 0 else u) for w, l, u in zip(row, bl, bh)), Fraction(0)) + bi
                  for row, bi in zip(W, b)]
            ah = [sum((w * (u if w >= 0 else l) for w, l, u in zip(row, bl, bh)), Fraction(0)) + bi
                  for row, bi in zip(W, b)]
            self.pl.append(al)
            self.ph.append(ah)
            bl = [max(Fraction(0), a) for a in al]
            bh = [max(Fraction(0), a) for a in ah]
        self.keys = [(0, j) for j in range(len(lo))]
        for ell, (W, b) in enumerate(net):
            self.keys += [(2 * ell + 1, j) for j in range(len(self.pl[ell]))]
            if ell + 1 < self.nL:
                self.keys += [(2 * ell + 2, j) for j in range(len(self.pl[ell]))]
        self.col = {k: i for i, k in enumerate(self.keys)}

    def bnd(self, path, k):
        m, j = k[0] // 2, k[1]
        ph = dict(((e[0], e[1]), e[2]) for e in reversed(path))
        if k[0] % 2 == 0:
            if m == 0:
                return self.lo[j], self.hi[j]
            if m < self.nL:
                if ph.get((m - 1, j)) is False:
                    return Fraction(0), Fraction(0)
                return max(self.pl[m - 1][j], 0), max(self.ph[m - 1][j], 0)
            return Fraction(0), Fraction(0)
        if m < self.nL:
            p = ph.get((m, j))
            l, u = self.pl[m][j], self.ph[m][j]
            if p is True:
                return max(l, 0), u
            if p is False:
                return l, min(u, 0)
            return l, u
        return Fraction(0), Fraction(0)

    def facts(self, path):
        """The facts a leaf may use on this path: ``(kind, ℓ, j, equality, form)``, a form being
        ``({key: coefficient}, constant)``."""
        ph = dict(((e[0], e[1]), e[2]) for e in reversed(path))
        out = []
        for ell, (W, b) in enumerate(self.net):
            for j, (row, bj) in enumerate(zip(W, b)):
                f = {(2 * ell + 1, j): Fraction(1)}
                for i, w in enumerate(row):
                    f[(2 * ell, i)] = f.get((2 * ell, i), 0) - w
                out.append((0, ell, j, True, (f, -bj)))
            if ell + 1 == self.nL:
                break
            for j in range(len(self.pl[ell])):
                l, u = self.pl[ell][j], self.ph[ell][j]
                relu = ({(2 * ell + 2, j): Fraction(1), (2 * ell + 1, j): Fraction(-1)},
                        Fraction(0))
                if ph.get((ell, j)) is True or l >= 0:
                    out.append((3, ell, j, True, relu))
                elif ph.get((ell, j)) is None and l < 0 < u:
                    s = u / (u - l)
                    out.append((1, ell, j, False, relu))
                    out.append((2, ell, j, False,
                                ({(2 * ell + 1, j): s, (2 * ell + 2, j): Fraction(-1)}, -s * l)))
        return out

    def target(self):
        last = 2 * (self.nL - 1) + 1
        return {(last, j): -cj for j, cj in enumerate(self.c)}, self.d

    def low(self, path, facts, mult):
        """The checker's lower bound of ``d − c·y − Σ m · fact`` over the intervals."""
        coef, const = self.target()
        coef = dict(coef)
        for (kd, ell, j, eq, (f, k)), m in zip(facts, mult):
            for key, v in f.items():
                coef[key] = coef.get(key, 0) - m * v
            const -= m * k
        total = const
        for key, v in coef.items():
            lo, hi = self.bnd(path, key)
            total += v * lo if v >= 0 else v * hi
        return total

    def leaf(self, path):
        """Solve the leaf's linear program. Returns ``(entries, None)`` when the leaf is proved,
        else ``(None, values of the variables at the optimum)``."""
        facts = self.facts(path)
        nv = len(self.keys)
        B = [self.bnd(path, k) for k in self.keys]
        rows, rhs, slack = [], [], []
        for kd, ell, j, eq, (f, k) in facts:
            row = [0.0] * nv
            shift = float(k)
            for key, v in f.items():
                row[self.col[key]] += float(v)
                shift += float(v) * float(B[self.col[key]][0])
            rows.append(row)
            rhs.append(-shift)
            slack.append(not eq)
        n_s = sum(slack)
        M, r = [], []
        s_i = 0
        for row, rh, sl in zip(rows, rhs, slack):
            ext = [0.0] * (n_s + nv)
            if sl:
                ext[s_i] = -1.0
                s_i += 1
            M.append(row + ext)
            r.append(rh)
        for i in range(nv):                  # w_i + t_i = upper - lower
            row = [0.0] * (nv + n_s + nv)
            row[i] = 1.0
            row[nv + n_s + i] = 1.0
            M.append(row)
            r.append(float(B[i][1] - B[i][0]))
        tcoef, _ = self.target()
        cvec = [0.0] * (nv + n_s + nv)
        for key, v in tcoef.items():
            cvec[self.col[key]] = -float(v)          # maximise c · y
        status, x, y = _simplex_max(M, r, cvec)
        nf = len(facts)
        if status == "optimal":
            cands = [[-v for v in y[:nf]]]
        else:
            cands = [[-v * K for v in y[:nf]] for K in (1, 1e2, 1e4, 1e6, 1e9)]
        for cand in cands:
            mult = [Fraction(v).limit_denominator(10 ** 12) for v in cand]
            mult = [max(m, Fraction(0)) if not f[3] else m for m, f in zip(mult, facts)]
            if self.low(path, facts, mult) >= 0:
                entries = [[f[0], f[1], f[2], m] for f, m in zip(facts, mult) if m != 0]
                return entries, None
        if status != "optimal":
            return None, None
        vals = {k: float(B[i][0]) + x[i] for i, k in enumerate(self.keys)}
        return None, vals

    def choose(self, path, vals):
        """The unsplit unstable neuron whose ReLU the relaxation violates most."""
        done = {(e[0], e[1]) for e in path}
        best, pick = -1.0, None
        for ell in range(self.nL - 1):
            for j in range(len(self.pl[ell])):
                if (ell, j) in done or not (self.pl[ell][j] < 0 < self.ph[ell][j]):
                    continue
                gap = 0.0 if vals is None else (vals[(2 * ell + 2, j)]
                                                 - max(0.0, vals[(2 * ell + 1, j)]))
                width = float(self.ph[ell][j] - self.pl[ell][j])
                score = gap if vals is not None else width
                if score > best:
                    best, pick = score, (ell, j)
        return pick


def relu_proof_certificate(*, layers: Layers, input_low: Sequence, input_high: Sequence,
                           objective: Sequence, bound, max_leaves: int = 4096,
                           name: str | None = None) -> dict:
    """A ``relu-proof`` certificate: every input in the box ``[input_low, input_high]`` gives an
    output ``y`` with ``objective · y ≤ bound``.

    The proof is found by a search like that of Reluplex and Marabou: at each node, a linear
    program over the facts that hold there (the affine maps, ``a ≥ z`` and the triangle for the
    neurons not split, ``a = z`` for active ones, the intervals of every variable) is solved in
    floating point; its dual values become the Farkas multipliers of a leaf when the checker's
    exact computation accepts them; otherwise the neuron whose ReLU the solution violates most
    is split. Raises ``ValueError`` with a counterexample when the claim is false, or when more
    than ``max_leaves`` leaves would be needed."""
    net = _layers(layers)
    lo = [_exact(a) for a in input_low]
    hi = [_exact(a) for a in input_high]
    c = [_exact(a) for a in objective]
    d = _exact(bound)
    S = _ReluSearch(net, lo, hi, c, d)
    nodes: list[dict] = []
    count = [0]

    def grow(path):
        entries, vals = S.leaf(path)
        if entries is not None:
            count[0] += 1
            if count[0] > max_leaves:
                raise ValueError(f"more than {max_leaves} leaves needed")
            nodes.append({"leaf": [{"fact": e[:3], "m": _rat(e[3])} for e in entries]})
            return
        pick = S.choose(path, vals)
        if pick is None:
            if vals is not None:
                x = [Fraction(vals[(0, j)]).limit_denominator(10 ** 9) for j in range(len(lo))]
                x = [min(max(a, l), u) for a, l, u in zip(x, lo, hi)]
                y = relu_eval(layers, x)
                val = sum((ci * yi for ci, yi in zip(c, y)), Fraction(0))
                if val > d:
                    raise ValueError(f"the claim is false: the input {[float(a) for a in x]} "
                                     f"gives objective · output = {float(val)} > {float(d)}")
            raise ValueError("no proof found at a leaf with every unstable neuron split "
                             "(numerical trouble in the search)")
        nodes.append({"split": list(pick)})
        grow(path + [(pick[0], pick[1], False)])
        grow(path + [(pick[0], pick[1], True)])

    grow([])
    cert: dict = {"kind": "relu-proof",
                  "layers": [{"weights": [[_rat(_exact(w)) for w in row] for row in W],
                              "bias": [_rat(_exact(b)) for b in bias]} for W, bias in layers],
                  "inputLow": [_rat(a) for a in lo], "inputHigh": [_rat(a) for a in hi],
                  "objective": [_rat(a) for a in c], "bound": _rat(d), "nodes": nodes}
    if name is not None:
        cert["name"] = name
    return cert
