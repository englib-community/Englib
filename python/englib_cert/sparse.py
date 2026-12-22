"""Certificates for large sparse symmetric linear models (kind ``sparse-system``).

A finite element or network model gives ``K u = f`` with ``K`` sparse, symmetric and positive
definite. A solver returns ``v``. This module writes a certificate that lets the Lean checker
prove how far ``v`` is from the exact solution:

* it orders the unknowns by nested dissection, so the Cholesky factor stays small;
* it estimates the smallest stiffness ``λ`` of ``K`` (inverse iteration);
* it factors ``K − μ' I = L Lᵀ`` in floating point, with ``μ'`` below ``λ``;
* it rounds ``L`` to fractions ``n / 2^s`` and claims ``μ = μ' / 2``;
* it checks the claim exactly, as Lean will, before writing it.

Standard library only.
"""

from __future__ import annotations

import math
from collections import deque
from fractions import Fraction

from ._common import fraction_text

#: The names this module exports (re-exported by englib_cert, see scripts/py_exports.py).
__all__ = [
    "nested_dissection",
    "solve_spd",
    "sparse_system_certificate",
]

#: Factor of safety between the estimated smallest stiffness and the shift ``μ'`` used for the
#: factor (inverse iteration estimates it from above).
SHIFT_FRACTION = 0.8
#: The certificate claims ``μ = μ' · CLAIM_FRACTION``; the rest absorbs the rounding of ``L``.
CLAIM_FRACTION = 0.5
#: Parts of the graph this small are not cut further by nested dissection.
LEAF_SIZE = 64
#: Steps of inverse iteration for the smallest stiffness.
INVERSE_STEPS = 30


def _exact(x) -> Fraction:
    return x if isinstance(x, Fraction) else Fraction(x)


def _common_den(values) -> int:
    den = 1
    for x in values:
        den = math.lcm(den, x.denominator)
    return den


def _rows(n, entries):
    """Rows of ``K`` as dicts {column: Fraction}, equal places added up."""
    rows = [dict() for _ in range(n)]
    for i, j, a in entries:
        a = _exact(a)
        if a:
            rows[i][j] = rows[i].get(j, 0) + a
    return rows


def _components(adj, nodes):
    seen, out = set(), []
    inside = set(nodes)
    for s in nodes:
        if s in seen:
            continue
        comp, queue = [], deque([s])
        seen.add(s)
        while queue:
            u = queue.popleft()
            comp.append(u)
            for w in adj[u]:
                if w in inside and w not in seen:
                    seen.add(w)
                    queue.append(w)
        out.append(comp)
    return out


def _levels(adj, inside, start):
    level, depth, out = {start: 0}, 0, [[start]]
    while True:
        nxt = []
        for u in out[depth]:
            for w in adj[u]:
                if w in inside and w not in level:
                    level[w] = depth + 1
                    nxt.append(w)
        if not nxt:
            return out
        out.append(nxt)
        depth += 1


def nested_dissection(adj, nodes=None):
    """An elimination order: each part is cut by a middle level of a breadth-first search from
    a far node; the two halves come first, the cut last (George's nested dissection)."""
    if nodes is None:
        nodes = list(range(len(adj)))
    order, stack = [], [(nodes, False)]
    while stack:
        part, done = stack.pop()
        if done or len(part) <= LEAF_SIZE:
            order.extend(part)
            continue
        comps = _components(adj, part)
        if len(comps) > 1:
            stack.extend((c, False) for c in reversed(comps))
            continue
        inside = set(part)
        far = _levels(adj, inside, part[0])[-1][0]
        lev = _levels(adj, inside, far)
        if len(lev) < 3:
            order.extend(part)
            continue
        mid = len(lev) // 2
        a = [u for lv in lev[:mid] for u in lv]
        b = [u for lv in lev[mid + 1:] for u in lv]
        # pushed in reverse: a, then b, then the cut
        stack.append((lev[mid], True))
        stack.append((b, False))
        stack.append((a, False))
    return order


def _cholesky(n, rows, order, shift):
    """Columns of ``L`` (dicts in positions of ``order``) with ``L Lᵀ = P (K − shift I) Pᵀ``;
    None if a pivot is not positive."""
    pos = [0] * n
    for p, i in enumerate(order):
        pos[i] = p
    cols = [dict() for _ in range(n)]
    for i in range(n):
        for j, a in rows[i].items():
            pi, pj = pos[i], pos[j]
            if pi >= pj:
                cols[pj][pi] = cols[pj].get(pi, 0.0) + float(a)
    for k in range(n):
        ck = cols[k]
        d = ck.get(k, 0.0) - shift
        if d <= 0:
            return None
        s = math.sqrt(d)
        below = [(i, a / s) for i, a in ck.items() if i != k]
        cols[k] = {k: s, **dict(below)}
        for x in range(len(below)):
            i, ai = below[x]
            for y in range(x + 1):
                j, aj = below[y]
                lo, hi = (i, j) if i < j else (j, i)
                col = cols[lo]
                col[hi] = col.get(hi, 0.0) - ai * aj
    return cols


def _solve(cols, b):
    """Solve ``L Lᵀ y = b`` (positions of the order)."""
    x = list(b)
    for k, col in enumerate(cols):
        x[k] /= col[k]
        xk = x[k]
        for i, a in col.items():
            if i != k:
                x[i] -= a * xk
    for k in range(len(cols) - 1, -1, -1):
        col = cols[k]
        s = x[k]
        for i, a in col.items():
            if i != k:
                s -= a * x[i]
        x[k] = s / col[k]
    return x


def smallest_stiffness(n, rows, order, cols):
    """Estimate of the smallest eigenvalue of ``K`` by inverse iteration (from above)."""
    pos = [0] * n
    for p, i in enumerate(order):
        pos[i] = p
    x = [1.0 + 0.01 * ((7 * p) % 13) for p in range(n)]
    lam = None
    for _ in range(INVERSE_STEPS):
        norm = math.sqrt(sum(a * a for a in x))
        x = [a / norm for a in x]
        y = _solve(cols, x)
        # Rayleigh quotient of y with K
        kx = [0.0] * n
        for i in range(n):
            pi = pos[i]
            kx[pi] = sum(float(a) * y[pos[j]] for j, a in rows[i].items())
        lam = sum(a * b for a, b in zip(y, kx)) / sum(a * a for a in y)
        x = y
    return lam


def _psd_ok(n, rows, mu, lcols, den_l):
    """The exact check of Lean (``SparseSolve.psdOk`` of ``K − μ I − Σ ℓ ℓᵀ``), in integers."""
    den_k = _common_den(a for r in rows for a in r.values())
    big = math.lcm(den_k, mu.denominator, den_l * den_l)
    e = {}
    for i, r in enumerate(rows):
        for j, a in r.items():
            key = (i, j) if i <= j else (j, i)
            e[key] = e.get(key, 0) + a.numerator * (big // a.denominator)
    m = mu.numerator * (big // mu.denominator)
    for i in range(n):
        e[(i, i)] = e.get((i, i), 0) - m
    scale = big // (den_l * den_l)
    for col in lcols:
        items = list(col.items())
        for x in range(len(items)):
            i, a = items[x]
            for y in range(len(items)):
                j, b = items[y]
                key = (i, j) if i <= j else (j, i)
                e[key] = e.get(key, 0) - a * b * scale
    d = [0] * n  # twice the totals, to stay in integers
    for (i, j), a in e.items():
        if i == j:
            d[i] += 2 * a
        else:
            d[i] -= abs(a)
            d[j] -= abs(a)
    return all(x >= 0 for x in d)


def _flat(pairs, den):
    out = []
    for i, a in pairs:
        a = a * den
        if a.denominator != 1:
            raise ValueError("internal: value not on the common denominator")
        out += [i, a.numerator]
    return out


def _vec(values):
    vals = [_exact(x) for x in values]
    den = _common_den(vals)
    return {"den": den, "num": [int(x * den) for x in vals]}


def sparse_system_certificate(entries, f, v, *, limit=None, source=None, digits=None):
    """A ``sparse-system`` certificate for ``K u = f`` and the answer ``v``.

    ``entries`` lists the nonzero entries of ``K`` as ``(row, column, value)`` (0-based, both
    triangles, values as int, float or Fraction; floats are taken exactly). ``limit``
    (optional) gives the largest ``|uᵢ|`` allowed. ``digits`` fixes the binary digits of the
    rounded factor (default: chosen and raised until the exact check passes).
    """
    n = len(f)
    rows = _rows(n, entries)
    adj = [set() for _ in range(n)]
    for i, r in enumerate(rows):
        for j in r:
            if j != i:
                adj[i].add(j)
                adj[j].add(i)
    order = nested_dissection(adj)
    plain = _cholesky(n, rows, order, 0.0)
    if plain is None:
        raise ValueError("K is not positive definite (a pivot of its Cholesky factor is <= 0)")
    lam = smallest_stiffness(n, rows, order, plain)
    shift = SHIFT_FRACTION * lam
    while True:
        cols = _cholesky(n, rows, order, shift)
        if cols is not None:
            break
        shift /= 2
    mu = Fraction(shift * CLAIM_FRACTION)
    big = max(abs(a) for col in cols for a in col.values())
    width = max(len(col) for col in cols)
    # rounding each entry by 2^-s moves a row of L Lᵀ by about 2 · width · big · 2^-s
    s = digits or max(1, math.ceil(math.log2(8 * width * big / float(mu))) + 4)
    for _ in range(8):
        den_l = 2 ** s
        lcols = [{order[p]: round(a * den_l) for p, a in col.items()} for col in cols]
        lcols = [{i: a for i, a in col.items() if a} for col in lcols]
        if _psd_ok(n, rows, mu, lcols, den_l):
            break
        if digits:
            raise ValueError(f"the factor rounded to {digits} binary digits is not accurate enough")
        s += 8
    else:
        raise ValueError("could not round the factor accurately enough (K is badly conditioned?)")
    den_k = _common_den(a for r in rows for a in r.values())
    cert = {
        "kind": "sparse-system",
        "K": {"den": den_k, "rows": [_flat(sorted(r.items()), den_k) for r in rows]},
        "f": _vec(f),
        "v": _vec(v),
        "mu": fraction_text(mu),
        "factor": {"den": den_l,
                   "cols": [[x for i in sorted(c) for x in (i, c[i])] for c in lcols]},
    }
    if limit is not None:
        cert["limit"] = _vec(limit)
    if source:
        cert["source"] = source
    return cert


def solve_spd(entries, f):
    """A plain floating-point solver for ``K u = f`` (``K`` symmetric positive definite), by the
    same ordering and Cholesky factor. Its answer is *not* trusted: check it with
    ``sparse_system_certificate``."""
    n = len(f)
    rows = _rows(n, entries)
    adj = [set() for _ in range(n)]
    for i, r in enumerate(rows):
        for j in r:
            if j != i:
                adj[i].add(j)
                adj[j].add(i)
    order = nested_dissection(adj)
    cols = _cholesky(n, rows, order, 0.0)
    if cols is None:
        raise ValueError("K is not positive definite")
    y = _solve(cols, [float(f[i]) for i in order])
    u = [0.0] * n
    for p, i in enumerate(order):
        u[i] = y[p]
    return u
