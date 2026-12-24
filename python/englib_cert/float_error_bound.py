"""Producer of ``float-error-bound`` certificates: a proved bound on the rounding error of a sum,
a dot product or Horner's rule run in an IEEE 754 binary format, rounding to nearest.

The bound is computed exactly as the checker computes it (``Englib.Float.sumErrUp``,
``dotErrUp``, ``hornerErrUp``, ``triErrUp``, ``luErrUp``, ``ldltErrUp``, ``recErrUp``), so that the least claim the checker accepts can be written."""

from __future__ import annotations

import math
from fractions import Fraction

from ._common import fraction_text

__all__ = ["FORMATS", "float_error_bound", "float_error_bound_certificate", "loop_bounds",
           "recurrence_bounds"]

# (precision p, greatest exponent emax) of the binary formats, IEEE 754-2019 clause 3.6, and
# the least extended format of binary64 it recommends (clause 3.7, Table 3.7), such as x87's.
FORMATS = {"binary16": (11, 15), "binary32": (24, 127), "binary64": (53, 1023),
           "binary128": (113, 16383), "binary64Extended": (64, 16383),
           "bfloat16": (8, 127), "e5m2": (3, 15)}


ROUNDINGS = ("tiesToEven", "towardPositive", "towardNegative", "towardZero")


def _one(name, rounding, flush):
    p, emax = FORMATS[name]
    k = 1 if rounding == "tiesToEven" else 2
    u = Fraction(k, 2 ** p)
    eta = Fraction(k, 2 ** (p + emax - 1))
    if flush:
        eta += Fraction(1, 2 ** (emax - 1))
    mx = (2 - Fraction(2, 2 ** p)) * 2 ** emax
    return u, eta, mx


def _fmt(name):
    """``Fmt``: ``(u, eta, max)``; ``name`` a format, or ``(format, rounding)`` (``withDir``: a
    directed rounding doubles ``u`` and ``eta``), or ``(format, rounding, intermediate,
    subnormals)`` (``Fmt.flush`` adds the least normal number to ``eta``; ``Fmt.twice`` rounds in
    the intermediate format, then possibly in the format)."""
    if not isinstance(name, tuple):
        name = (name, "tiesToEven")
    name, rounding, inter, sub = (tuple(name) + (None, None))[:4]
    rounding = rounding or "tiesToEven"
    flush = sub == "flush"
    f = _one(name, rounding, flush)
    if inter is None:
        return f
    w = _one(inter, rounding, flush)
    return (w[0] + f[0] + w[0] * f[0], w[1] * (1 + f[0]) + f[1],
            min(w[2], (f[2] - w[1]) / (1 + w[0])))


def _key(fmt, rounding=None, intermediate=None, subnormals=None):
    """The format key of ``_fmt`` for these options, after checking them."""
    if fmt not in FORMATS:
        raise ValueError(f"format must be one of {sorted(FORMATS)}")
    if intermediate is not None and intermediate not in FORMATS:
        raise ValueError(f"intermediate must be one of {sorted(FORMATS)}")
    if rounding not in (None,) + ROUNDINGS:
        raise ValueError(f"rounding must be one of {ROUNDINGS}")
    if subnormals not in (None, "keep", "flush"):
        raise ValueError('subnormals must be "keep" or "flush"')
    if intermediate is None and subnormals in (None, "keep"):
        return fmt if rounding in (None, "tiesToEven") else (fmt, rounding)
    return (fmt, rounding or "tiesToEven", intermediate, subnormals)


def _log2(n: int) -> int:
    return n.bit_length() - 1 if n > 0 else 0


def _up(x: Fraction) -> Fraction:
    """``upQ``: ``x`` rounded up, about 64 significant bits."""
    x = Fraction(x)
    k = max(0, 64 + _log2(x.denominator) - _log2(abs(x.numerator)))
    s = 2 ** k
    return Fraction(-((-(x * s).numerator) // (x * s).denominator), s)


def _abs_sum_up(ts):
    s = Fraction(0)
    for t in ts:
        s = _up(s + abs(t))
    return s


def _pow_up(u, k):
    return _up(1 / (1 - k * u))


def _sum_err(fmt, ts):
    u, eta, mx = _fmt(fmt)
    n = len(ts)
    a = _abs_sum_up(ts)
    p = _pow_up(u, n - 1)
    if n == 0 or (n - 1) * u >= 1 or p * (a + (n - 1) * eta) > mx:
        return None
    return (p - 1) * a + (n - 1) * p * eta


def _dot_err(fmt, a, b):
    u, eta, mx = _fmt(fmt)
    ts = [x * y for x, y in zip(a, b)]
    n = len(ts)
    s = _abs_sum_up(ts)
    p = _pow_up(u, n - 1)
    if (len(a) != len(b) or n == 0 or (n - 1) * u >= 1 or any(abs(t) > mx for t in ts)
            or p * ((1 + u) * s + n * eta + (n - 1) * eta) > mx):
        return None
    return (p - 1) * ((1 + u) * s + n * eta) + (n - 1) * p * eta + u * s + n * eta


def _horner_err(fmt, coefficients, x):
    u, eta, mx = _fmt(fmt)
    cs = list(coefficients)
    if not cs or abs(cs[-1]) > mx:
        return None
    q, e = abs(cs[-1]), Fraction(0)
    for j, a in enumerate(reversed(cs[:-1]), start=1):
        q = _up(abs(a) + abs(x) * q)
        e = _up((1 + u) ** 2 * abs(x) * e + (2 + u) * eta)
        if 2 * j * u >= 1 or _pow_up(u, 2 * j) * q + e > mx:
            return None
    return (_pow_up(u, 2 * (len(cs) - 1)) - 1) * q + e


def _tri_step(fmt, row, d, b, ps):
    """``triStep``: the bounds ``(X, e)`` of one unknown from those already computed."""
    u, eta, mx = _fmt(fmt)
    n = len(row)
    prods = [l * X for l, (X, _) in zip(row, ps)]
    a = _up(abs(b) + _abs_sum_up(prods))
    p = _pow_up(u, n)
    e = (p - 1) * ((1 + u) * a + (n + 1) * eta) + n * p * eta + u * a + (n + 1) * eta
    r = e + u * (a + e) + eta * abs(d)
    if (len(row) != len(ps) or d == 0 or n * u >= 1 or abs(b) > mx
            or any(abs(t) > mx for t in prods)
            or p * ((1 + u) * a + (n + 1) * eta + n * eta) > mx
            or (a + e) / abs(d) > mx):
        return None
    errs = [l * err for l, (_, err) in zip(row, ps)]
    return _up((1 + u) * (a + e) / abs(d) + eta), _up((r + _abs_sum_up(errs)) / abs(d))


def _tri_rows(matrix, rhs, lower):
    """``lowerRows`` / ``upperRows``: the rows in the order they are solved, each with the
    coefficients of the unknowns already computed, newest first."""
    n = len(matrix)
    if lower:
        return [(list(reversed(matrix[i][:i])), matrix[i][i], rhs[i]) for i in range(n)]
    return [(matrix[i][i + 1:], matrix[i][i], rhs[i]) for i in reversed(range(n))]


def _tri_err(fmt, matrix, rhs, lower):
    n = len(matrix)
    if len(rhs) != n or any(len(r) != n for r in matrix):
        return None
    for i in range(n):
        if matrix[i][i] == 0:
            return None
        if any(matrix[i][j] != 0 for j in range(n) if (j > i if lower else j < i)):
            return None
    ps = []
    for row, d, b in _tri_rows(matrix, rhs, lower):
        q = _tri_step(fmt, row, d, b, ps)
        if q is None:
            return None
        ps.insert(0, q)
    return max([Fraction(0)] + [e for _, e in ps])


def _step_e(u, eta, n, a, p):
    return (p - 1) * ((1 + u) * a + (n + 1) * eta) + n * p * eta + u * a + (n + 1) * eta


def _slp_step(fmt, st, b, terms, d):
    """``slpStep``: the exact value of ``fl(fl(b - sum l x) / d)`` and a bound on its error,
    from a store of ``(exact, error)``."""
    u, eta, mx = _fmt(fmt)
    g = lambda i: st[i] if i < len(st) else (Fraction(0), Fraction(0))  # noqa: E731
    (bv, be), (dv, de) = g(b), g(d)
    ps = [(g(i), g(j)) for i, j in terms]
    n = len(ps)
    mags = [(abs(l) + el) * (abs(x) + ex) for (l, el), (x, ex) in ps]
    errs = [(abs(l) + el) * ex + el * abs(x) for (l, el), (x, ex) in ps]
    a = _up(abs(bv) + be + _abs_sum_up(mags))
    p = _pow_up(u, n)
    e = _step_e(u, eta, n, a, p)
    lo = abs(dv) - de
    if (lo <= 0 or n * u >= 1 or abs(bv) + be > mx or any(t > mx for t in mags)
            or p * ((1 + u) * a + (n + 1) * eta + n * eta) > mx or (a + e) / lo > mx):
        return None
    r = e + u * (a + e) + eta * (abs(dv) + de)
    big_x = _up((1 + u) * (a + e) / lo + eta)
    exact = (bv - sum(l * x for (l, _), (x, _) in ps)) / dv
    return exact, _up((de * big_x + r + be + _abs_sum_up(errs)) / abs(dv))


def _lu_program(n):
    """``luProgram``: the steps ``(b, terms, d)`` and the places of the unknowns."""
    one = n * n + n
    nxt = one + 1
    L = [[0] * n for _ in range(n)]
    U = [[0] * n for _ in range(n)]
    steps = []
    for k in range(n):
        for j in range(k, n):
            steps.append((k * n + j, [(L[k][m], U[m][j]) for m in range(k)], one))
            U[k][j] = nxt
            nxt += 1
        for i in range(k + 1, n):
            steps.append((i * n + k, [(L[i][m], U[m][k]) for m in range(k)], U[k][k]))
            L[i][k] = nxt
            nxt += 1
    Y = [0] * n
    for i in range(n):
        steps.append((n * n + i, [(L[i][j], Y[j]) for j in range(i)], one))
        Y[i] = nxt
        nxt += 1
    X = [0] * n
    for r in range(n):
        i = n - 1 - r
        steps.append((Y[i], [(U[i][i + 1 + t], X[i + 1 + t]) for t in range(r)], U[i][i]))
        X[i] = nxt
        nxt += 1
    return steps, X


def _ldlt_program(n):
    """``ldltProgram``: the steps ``(b, terms, d)`` and the places of the unknowns."""
    one = n * n + n
    zero, mone = one + 1, one + 2
    nxt = one + 3
    L = [[0] * n for _ in range(n)]
    W = [[0] * n for _ in range(n)]
    D = [0] * n
    steps = []
    for k in range(n):
        for m in range(k):
            steps.append((zero, [(L[k][m], D[m])], mone))
            W[k][m] = nxt
            nxt += 1
        steps.append((k * n + k, [(L[k][m], W[k][m]) for m in range(k)], one))
        D[k] = nxt
        nxt += 1
        for i in range(k + 1, n):
            steps.append((i * n + k, [(L[i][m], W[k][m]) for m in range(k)], D[k]))
            L[i][k] = nxt
            nxt += 1
    Y = [0] * n
    for i in range(n):
        steps.append((n * n + i, [(L[i][j], Y[j]) for j in range(i)], one))
        Y[i] = nxt
        nxt += 1
    Z = [0] * n
    for i in range(n):
        steps.append((Y[i], [], D[i]))
        Z[i] = nxt
        nxt += 1
    X = [0] * n
    for r in range(n):
        i = n - 1 - r
        steps.append((Z[i], [(L[i + 1 + t][i], X[i + 1 + t]) for t in range(r)], one))
        X[i] = nxt
        nxt += 1
    return steps, X


def _lu_err(fmt, matrix, rhs, ldlt=False):
    n = len(rhs)
    if len(matrix) != n or any(len(r) != n for r in matrix):
        return None
    if ldlt and any(matrix[i][j] != matrix[j][i] for i in range(n) for j in range(i)):
        return None
    st = [(v, Fraction(0)) for r in matrix for v in r] + [(v, Fraction(0)) for v in rhs]
    consts = [1, 0, -1] if ldlt else [1]
    st += [(Fraction(c), Fraction(0)) for c in consts]
    steps, X = _ldlt_program(n) if ldlt else _lu_program(n)
    for b, terms, d in steps:
        q = _slp_step(fmt, st, b, terms, d)
        if q is None:
            return None
        st.append(q)
    xs = [st[i][0] for i in X]
    if any(sum(a * x for a, x in zip(r, xs)) != bi for r, bi in zip(matrix, rhs)):
        return None
    return max([Fraction(0)] + [st[i][1] for i in X])


def _sqrt_near(a):
    """``sqrtNear``: ``(z, δ)``, ``z ≤ √a < z + δ`` with about 64 significant bits."""
    a = Fraction(a)
    k = max(0, 64 + _log2(a.denominator) // 2 - _log2(abs(a.numerator)) // 2)
    s = 2 ** k
    return Fraction(math.isqrt(max(0, math.floor(a * s * s))), s), Fraction(1, s)


def _root_step(fmt, st, p):
    """``rootStep``."""
    u, eta, mx = _fmt(fmt)
    v, e = st[p] if p < len(st) else (Fraction(0), Fraction(0))
    z, d = _sqrt_near(v)
    z2 = _sqrt_near(v - e)[0]
    w, o = _sqrt_near(v + e)
    S = w + o
    if (0 < z and 0 <= d and z * z <= v and v <= (z + d) * (z + d) and 0 < v - e
            and 0 <= z2 and z2 * z2 <= v - e and v + e <= S * S and 0 <= S and S <= mx):
        return z, _up(u * S + eta + e / (z + z2) + d)
    return None


def _chol_program(n):
    """``cholProgram``: the steps (``(b, terms, d)`` or ``("root", p)``) and the places of
    the unknowns."""
    one = n * n + n
    nxt = one + 1
    L = [[0] * n for _ in range(n)]
    steps = []
    for i in range(n):
        for j in range(i):
            steps.append((i * n + j, [(L[i][m], L[j][m]) for m in range(j)], L[j][j]))
            L[i][j] = nxt
            nxt += 1
        steps.append((i * n + i, [(L[i][m], L[i][m]) for m in range(i)], one))
        steps.append(("root", nxt))
        L[i][i] = nxt + 1
        nxt += 2
    Y = [0] * n
    for i in range(n):
        steps.append((n * n + i, [(L[i][j], Y[j]) for j in range(i)], L[i][i]))
        Y[i] = nxt
        nxt += 1
    X = [0] * n
    for k in range(n):
        i = n - 1 - k
        steps.append((Y[i], [(L[i + 1 + t][i], X[i + 1 + t]) for t in range(n - 1 - i)],
                      L[i][i]))
        X[i] = nxt
        nxt += 1
    return steps, X


def _exact_solve(matrix, rhs):
    """``exactSolve``: the LU program in exact fractions (a zero divisor gives 0, as in Lean)."""
    h = [v for r in matrix for v in r] + list(rhs) + [Fraction(1)]
    g = lambda i: h[i] if i < len(h) else Fraction(0)  # noqa: E731
    steps, X = _lu_program(len(rhs))
    for b, terms, d in steps:
        num = g(b) - sum((g(i) * g(j) for i, j in terms), Fraction(0))
        h.append(num / g(d) if g(d) != 0 else Fraction(0))
    return [g(i) for i in X]


def _chol_err(fmt, matrix, rhs):
    """``cholErrUp`` (the bound)."""
    n = len(rhs)
    if len(matrix) != n or any(len(r) != n for r in matrix):
        return None
    if any(matrix[i][j] != matrix[j][i] for i in range(n) for j in range(i)):
        return None
    xs = _exact_solve(matrix, rhs)
    if any(sum((a * x for a, x in zip(r, xs)), Fraction(0)) != bi for r, bi in zip(matrix, rhs)):
        return None
    st = [(v, Fraction(0)) for r in matrix for v in r] + [(v, Fraction(0)) for v in rhs]
    st.append((Fraction(1), Fraction(0)))
    steps, X = _chol_program(n)
    for step in steps:
        if step[0] == "root":
            q = _root_step(fmt, st, step[1])
        else:
            q = _slp_step(fmt, st, *step)
            if q is not None:
                r = _up(q[0])
                q = (r, _up(q[1] + (r - q[0])))
        if q is None:
            return None
        st.append(q)
    return max([Fraction(0)] + [_up(st[i][1] + abs(st[i][0] - x)) for i, x in zip(X, xs)])


def _dot_delta(u, eta, n, S):
    p = _pow_up(u, n - 1)
    return (p - 1) * ((1 + u) * S + n * eta) + (n - 1) * p * eta + u * S + n * eta


def _rec_step(fmt, A, B, X, E, U):
    """``recStepUp``: bounds on the next state and its error, or ``None``."""
    rows = _rec_rows(fmt, A, B, X, E, U)
    if rows is None:
        return None
    return (max([Fraction(0)] + [r[0] for r in rows]),
            max([Fraction(0)] + [r[1] for r in rows]))


def _rec_rows(fmt, A, B, X, E, U):
    """``recRow`` for each row: bounds on the next component and its error, or ``None``."""
    u, eta, mx = _fmt(fmt)
    rows = []
    for ra, rb in zip(A, B):
        n = len(ra) + len(rb)
        a = _abs_sum_up(ra)
        S = _up(a * X + _abs_sum_up(rb) * U)
        d = _dot_delta(u, eta, n, S)
        if (n == 0 or (n - 1) * u >= 1 or any(abs(c) * X > mx for c in ra)
                or any(abs(c) * U > mx for c in rb)
                or _pow_up(u, n - 1) * ((1 + u) * S + n * eta + (n - 1) * eta) > mx):
            return None
        rows.append((_up(S + d), _up(d + a * E)))
    return rows if len(A) == len(B) else None


def _loop_parts(A, B, x0, U, N):
    """The powers ``Aᵖ`` (``p < N``) and, from them, ``q``, ``W`` and ``X₀`` of ``loopErrUp``."""
    n = len(x0)
    P = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    low = []
    for _ in range(N):
        low.append(P)
        P = [[sum((A[i][k] * P[k][j] for k in range(n)), Fraction(0)) for j in range(n)]
             for i in range(n)]
    q = max([Fraction(0)] + [sum((abs(c) for c in r), Fraction(0)) for r in P])
    m = len(B[0]) if B else 0
    W = max([Fraction(0)] + [sum((abs(sum((Q[i][k] * B[k][j] for k in range(n)), Fraction(0)))
                                  * U for Q in low for j in range(m)), Fraction(0))
                             for i in range(n)])
    X0 = max([Fraction(0)] + [abs(sum((Q[i][j] * x0[j] for j in range(n)), Fraction(0)))
                              for Q in low for i in range(n)])
    return low, q, W, X0


def _loop_v(low, delta):
    n = len(delta)
    return max([Fraction(0)] + [sum((abs(Q[i][j]) * delta[j] for Q in low for j in range(n)),
                                    Fraction(0)) for i in range(n)])


def _loop_err(fmt, A, B, x0, U, X, N, parts=None):
    """``loopErrUp``."""
    n = len(x0)
    if (U < 0 or X < 0 or N <= 0 or len(A) != n or len(B) != n or any(len(r) != n for r in A)
            or any(len(r) != len(B[0] if B else []) for r in B)):
        return None
    rows = _rec_rows(fmt, A, B, X, Fraction(0), U)
    if rows is None:
        return None
    low, q, W, X0 = parts or _loop_parts(A, B, x0, U, N)
    V = _loop_v(low, [abs(r[1]) for r in rows])
    if q < 1 and X0 + W / (1 - q) + V / (1 - q) <= X:
        return V / (1 - q)
    return None


def loop_bounds(fmt: str, A, B, x0, U, contraction_steps=None, rounds: int = 40,
                max_steps: int = 1024):
    """A number of steps ``N``, a state bound and an error bound for ``"recurrence"`` with
    ``contractionSteps`` (``(N, X, E)``), or ``None``. Without ``contraction_steps``, ``N`` is
    the first power of two up to ``max_steps`` with ``|A^N|`` at most 1/2 (largest row sum).
    The state bound starts from ``X₀ + W / (1 − q)`` and grows to the fixed point."""
    fr = lambda v: [Fraction(t) for t in v]  # noqa: E731
    A, B, x0, U = [fr(r) for r in A], [fr(r) for r in B], fr(x0), Fraction(U)
    N = contraction_steps
    if N is None:
        N = 1
        while _loop_parts(A, B, x0, U, N)[1] > Fraction(1, 2):
            N *= 2
            if N > max_steps:
                return None
    parts = _loop_parts(A, B, x0, U, N)
    low, q, W, X0 = parts
    if q >= 1:
        return None
    X = _up(X0 + W / (1 - q))
    for _ in range(rounds):
        E = _loop_err(fmt, A, B, x0, U, X, N, parts)
        if E is not None:
            return N, X, E
        rows = _rec_rows(fmt, A, B, X, Fraction(0), U)
        if rows is None:
            return None
        V = _loop_v(low, [abs(r[1]) for r in rows])
        X = _up(max(X, X0 + (W + V) / (1 - q)) * (1 + Fraction(1, 2 ** 30)))
    return None


def _rec_err(fmt, A, B, x0, U, steps, X, E):
    """``recErrUp``."""
    n = len(x0)
    if (U < 0 or len(A) != n or len(B) != n or any(len(r) != n for r in A)
            or any(len(r) != len(B[0] if B else []) for r in B)):
        return None
    if steps is not None:
        X, E, m = max([Fraction(0)] + [abs(v) for v in x0]), Fraction(0), Fraction(0)
        for _ in range(steps):
            q = _rec_step(fmt, A, B, X, E, U)
            if q is None:
                return None
            X, E = q
            m = max(m, E)
        return m
    if X < 0 or E < 0 or any(abs(v) > X for v in x0):
        return None
    q = _rec_step(fmt, A, B, X, E, U)
    return E if q is not None and q[0] <= X and q[1] <= E else None


def recurrence_bounds(fmt: str, A, B, x0, U, rounds: int = 40):
    """A state bound and an error bound that one step of ``x' = A x + B u`` keeps (the input of
    ``"recurrence"`` without ``steps``), or ``None``: the loop must contract, ``L < 1`` with
    ``L`` the largest sum of ``|A|`` over a row. Starts from the fixed point of the bounds,
    ``X = (max b U + δ) / (1 − L)``, ``E = δ / (1 − L)``, and widens it until one step keeps it."""
    fr = lambda v: [Fraction(t) for t in v]  # noqa: E731
    A, B, x0, U = [fr(r) for r in A], [fr(r) for r in B], fr(x0), Fraction(U)
    L = max([Fraction(0)] + [_abs_sum_up(r) for r in A])
    if L >= 1:
        return None
    bU = max([Fraction(0)] + [_abs_sum_up(r) * U for r in B])
    x0m = max([Fraction(0)] + [abs(v) for v in x0])
    X, E = max(x0m, bU / (1 - L)), Fraction(0)
    widen = 1 + Fraction(1, 2 ** 30)
    for _ in range(rounds):
        q = _rec_step(fmt, A, B, X, E, U)
        if q is None:
            return None
        if q[0] <= X and q[1] <= E:
            return X, E
        d = _rec_step(fmt, A, B, X, Fraction(0), U)[1]
        X = _up(max(X, q[0], (bU + d) / (1 - L)) * widen)
        E = _up(max(E, q[1], d / (1 - L)) * widen)
    return None


def _rec_error_for(fmt, A, B, x0, U, X, rounds: int = 40):
    """An error bound that one step keeps with the state bound ``X``, or ``None``."""
    L = max([Fraction(0)] + [_abs_sum_up(r) for r in A])
    if L >= 1:
        return None
    q = _rec_step(fmt, A, B, X, Fraction(0), U)
    if q is None or q[0] > X:
        return None
    E = _up(q[1] / (1 - L))
    for _ in range(rounds):
        q = _rec_step(fmt, A, B, X, E, U)
        if q is None:
            return None
        if q[1] <= E:
            return E
        E = _up(q[1] * (1 + Fraction(1, 2 ** 30)))
    return None


def _round_up(x: Fraction, digits: int) -> Fraction:
    """``x > 0`` rounded up to ``digits`` significant decimal digits."""
    if x <= 0:
        return Fraction(0)
    k = 0
    while x * 10 ** k < 10 ** (digits - 1):
        k += 1
    while x * 10 ** k >= 10 ** digits:
        k -= 1
    scaled = x * Fraction(10) ** k
    return Fraction(-((-scaled.numerator) // scaled.denominator)) / Fraction(10) ** k


# ---- formulas (``Englib.Core.Float.Expr``) -----------------------------------------------------

OPS = {"add": 2, "sub": 2, "mul": 2, "div": 2, "fma": 3, "sqrt": 1, "neg": 1}


def _log2q(x: Fraction) -> int:
    n, d = abs(x.numerator), x.denominator
    a, b = _log2(n), _log2(d)
    return a - b if d * 2 ** a <= n * 2 ** b else a - b - 1


def _is_exact(name, flush, x: Fraction) -> bool:
    """``Binary.isExact``: ``x`` is a number of the format (normal or zero if ``flush``)."""
    p, emax = FORMATS[name]
    qmin = 2 - emax - p
    q = qmin if x == 0 else max(_log2q(x) - p + 1, qmin)
    mx = (2 - Fraction(2, 2 ** p)) * 2 ** emax
    ok = (x / Fraction(2) ** q).denominator == 1 and abs(x) <= mx
    return ok and (not flush or x == 0 or Fraction(1, 2 ** (emax - 1)) <= abs(x))


def _ex(key):
    if not isinstance(key, tuple):
        key = (key, "tiesToEven")
    name, _, inter, sub = (tuple(key) + (None, None))[:4]
    flush = sub == "flush"
    names = [name] if inter is None else [inter, name]
    return lambda x: all(_is_exact(m, flush, x) for m in names)


def _evalq(op, v):
    g = lambda k: v[k] if k < len(v) else Fraction(0)  # noqa: E731
    return {"add": lambda: g(0) + g(1), "sub": lambda: g(0) - g(1),
            "mul": lambda: g(0) * g(1), "div": lambda: g(0) / g(1) if g(1) != 0 else Fraction(0),
            "fma": lambda: g(0) * g(1) + g(2), "sqrt": lambda: Fraction(0),
            "neg": lambda: -g(0)}[op]()


def _center(op, c):
    return _sqrt_near(c[0])[0] if op == "sqrt" else _evalq(op, c)


def _rad(op, c, r):
    g = lambda v, k: v[k] if k < len(v) else Fraction(0)  # noqa: E731
    c0, c1, r0, r1 = g(c, 0), g(c, 1), g(r, 0), g(r, 1)
    if op in ("add", "sub"):
        return r0 + r1
    if op == "mul":
        return abs(c0) * r1 + abs(c1) * r0 + r0 * r1
    if op == "fma":
        return abs(c0) * r1 + abs(c1) * r0 + r0 * r1 + g(r, 2)
    if op == "neg":
        return r0
    if op == "div":
        lo = abs(c1) - r1
        return (r0 * abs(c1) + abs(c0) * r1) / (lo * abs(c1)) if lo > 0 else None
    z, d = _sqrt_near(c0)
    z2 = _sqrt_near(c0 - r0)[0]
    if (0 < z and 0 <= d and z * z <= c0 <= (z + d) * (z + d) and 0 <= c0 - r0 and 0 <= z2
            and z2 * z2 <= c0 - r0):
        return r0 / (z + z2) + d
    return None


def _formula_err(fmt, xs, program):
    """``exprErrUp``: the bound on the error of the formula's last step, or ``None``."""
    u, eta, mx = _fmt(fmt)
    ex = _ex(fmt)
    if not program:
        return None
    st = [(Fraction(x), Fraction(0), Fraction(0)) for x in xs]
    for step in program:
        op, args = step["op"], step["args"]
        get = lambda i: st[i] if i < len(st) else (Fraction(0),) * 3  # noqa: E731
        cs = [get(i)[0] for i in args]
        as_ = [get(i)[1] for i in args]
        rs = [get(i)[2] for i in args]
        c = _center(op, cs)
        G, R = _rad(op, cs, as_), _rad(op, cs, rs)
        if G is None or R is None:
            return None
        if op == "neg":
            a = G
        elif op != "sqrt" and all(t == 0 for t in as_) and ex(c):
            a = Fraction(0)
        elif abs(c) + G <= mx:
            a = G + u * (abs(c) + G) + eta
        else:
            return None
        if a == 0:
            st.append((c, Fraction(0), _up(R)))
        else:
            c2 = _up(c)
            st.append((c2, _up(a + (c2 - c)), _up(R + (c2 - c))))
    q = st[-1]
    return _up(q[1] + q[2])


def float_error_bound(fmt: str, algorithm: str, *, terms=None, a=None, b=None,
                      coefficients=None, x=None, matrix=None, rhs=None, input_matrix=None,
                      initial=None, input_bound=None, steps=None, state_bound=None,
                      contraction_steps=None, rounding=None, intermediate=None,
                      subnormals=None, inputs=None, program=None, digits=None):
    """The checker's bound on the rounding error, as a ``Fraction`` (``None`` if a condition
    fails: overflow, no term, too many terms). With ``digits``, rounded up to that many
    significant digits. For ``"lower"`` and ``"upper"`` (``matrix``, ``rhs``): the bound on
    every unknown of the triangular solve; for ``"lu"`` (``matrix``, ``rhs``), of the solution
    by LU factorization without pivoting (rows in the order of the pivots); for ``"ldlt"``,
    ``matrix`` symmetric, by ``L D Lᵀ`` factorization; for ``"cholesky"``, ``matrix`` symmetric
    positive definite, by Cholesky's method ``L Lᵀ`` (against the exact solution). For ``"recurrence"`` (``matrix`` A,
    ``input_matrix`` B, ``initial``, ``input_bound``, ``steps``): the bound on every state up
    to ``steps``, or, without ``steps``, an error bound that one step keeps with
    ``state_bound`` (found by ``recurrence_bounds`` if not given); with ``contraction_steps``
    ``N``, the bound at every step of a loop that contracts over ``N`` steps (``loop_bounds``
    finds ``state_bound`` if not given). With ``rounding`` (``"towardPositive"``,
    ``"towardNegative"``, ``"towardZero"``; default ``"tiesToEven"``), every operation rounds in
    that direction: the bound of a directed rounding uses twice ``u`` and ``eta``. With
    ``intermediate`` (a format name), every operation rounds first in that format, then possibly
    in ``fmt`` (x87 registers, a wider accumulator, double rounding); with ``subnormals="flush"``,
    subnormal results may be flushed to zero. For ``"formula"`` (``inputs``, ``program``: a list of
    ``{"op": ..., "args": [...]}``, ``op`` among ``OPS``, ``args`` the places of the operands,
    the inputs first, then the earlier steps), the bound on the error of the last step."""
    fmt = _key(fmt, rounding, intermediate, subnormals)
    fr = lambda v: [Fraction(t) for t in v]  # noqa: E731
    if algorithm == "formula":
        e = _formula_err(fmt, fr(inputs), program)
    elif algorithm == "sum":
        e = _sum_err(fmt, fr(terms))
    elif algorithm == "dot":
        e = _dot_err(fmt, fr(a), fr(b))
    elif algorithm == "horner":
        e = _horner_err(fmt, fr(coefficients), Fraction(x))
    elif algorithm in ("lower", "upper"):
        e = _tri_err(fmt, [fr(r) for r in matrix], fr(rhs), algorithm == "lower")
    elif algorithm == "cholesky":
        e = _chol_err(fmt, [fr(r) for r in matrix], fr(rhs))
    elif algorithm in ("lu", "ldlt"):
        e = _lu_err(fmt, [fr(r) for r in matrix], fr(rhs), algorithm == "ldlt")
    elif algorithm == "recurrence" and contraction_steps is not None:
        args = ([fr(r) for r in matrix], [fr(r) for r in input_matrix], fr(initial),
                Fraction(input_bound))
        if state_bound is None:
            found = loop_bounds(fmt, *args, contraction_steps)
            e = None if found is None else found[2]
        else:
            e = _loop_err(fmt, *args, Fraction(state_bound), contraction_steps)
    elif algorithm == "recurrence":
        if steps is not None:
            e = _rec_err(fmt, [fr(r) for r in matrix], [fr(r) for r in input_matrix],
                         fr(initial), Fraction(input_bound), steps, 0, 0)
        else:
            args = ([fr(r) for r in matrix], [fr(r) for r in input_matrix], fr(initial),
                    Fraction(input_bound))
            if state_bound is None:
                found = recurrence_bounds(fmt, *args)
                e = None if found is None else found[1]
            else:
                e = _rec_error_for(fmt, *args, Fraction(state_bound))
    else:
        raise ValueError(
            'algorithm must be "sum", "dot", "horner", "lower", "upper", "lu", "ldlt", "cholesky", '
            '"recurrence" or "formula"')
    return e if e is None or digits is None else _round_up(e, digits)


def float_error_bound_certificate(fmt: str, algorithm: str, *, terms=None, a=None, b=None,
                                  coefficients=None, x=None, matrix=None, rhs=None,
                                  input_matrix=None, initial=None, input_bound=None,
                                  steps=None, state_bound=None, contraction_steps=None,
                                  rounding=None, intermediate=None, subnormals=None,
                                  inputs=None, program=None, bound=None, digits=3) -> dict:
    """A ``float-error-bound`` certificate. The inputs are written exactly (give a float to get
    the double it holds). Without ``bound``, the checker's bound rounded up to ``digits``
    significant digits."""
    key = _key(fmt, rounding, intermediate, subnormals)
    if algorithm == "recurrence" and contraction_steps is not None and state_bound is None:
        found = loop_bounds(key, matrix, input_matrix, initial, input_bound, contraction_steps)
        if found is None:
            raise ValueError("no state bound found: |A^N| may not contract")
        state_bound = _round_up(found[1], digits)
    elif algorithm == "recurrence" and steps is None and state_bound is None:
        found = recurrence_bounds(key, matrix, input_matrix, initial, input_bound)
        if found is None:
            raise ValueError("no state bound found: the loop may not contract")
        state_bound = _round_up(found[0], digits)
    if bound is None:
        bound = float_error_bound(fmt, algorithm, terms=terms, a=a, b=b,
                                  coefficients=coefficients, x=x, matrix=matrix, rhs=rhs,
                                  input_matrix=input_matrix, initial=initial,
                                  input_bound=input_bound, steps=steps,
                                  state_bound=state_bound,
                                  contraction_steps=contraction_steps, rounding=rounding,
                                  intermediate=intermediate, subnormals=subnormals,
                                  inputs=inputs, program=program, digits=digits)
        if bound is None:
            raise ValueError("no bound: an intermediate result may overflow, or too many terms")
    txt = lambda v: [fraction_text(Fraction(t)) for t in v]  # noqa: E731
    c = {"kind": "float-error-bound", "format": fmt, "algorithm": algorithm}
    if rounding is not None:
        c["rounding"] = rounding
    if intermediate is not None:
        c["intermediate"] = intermediate
    if subnormals is not None:
        c["subnormals"] = subnormals
    if algorithm == "formula":
        c["inputs"] = txt(inputs)
        c["program"] = [{"op": s["op"], "args": list(s["args"])} for s in program]
    elif algorithm == "sum":
        c["terms"] = txt(terms)
    elif algorithm == "dot":
        c["a"], c["b"] = txt(a), txt(b)
    elif algorithm in ("lower", "upper", "lu", "ldlt", "cholesky"):
        c["matrix"], c["rhs"] = [txt(r) for r in matrix], txt(rhs)
    elif algorithm == "recurrence":
        c["matrix"], c["inputMatrix"] = [txt(r) for r in matrix], [txt(r) for r in input_matrix]
        c["initial"], c["inputBound"] = txt(initial), fraction_text(Fraction(input_bound))
        if steps is not None:
            c["steps"] = steps
        else:
            c["stateBound"] = fraction_text(Fraction(state_bound))
            if contraction_steps is not None:
                c["contractionSteps"] = contraction_steps
    else:
        c["coefficients"], c["x"] = txt(coefficients), fraction_text(Fraction(x))
    c["bound"] = fraction_text(Fraction(bound))
    return c
