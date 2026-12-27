"""Englib for daily use: claims beside your code, and numpy and scipy results checked in one line.

    import numpy as np, englib

    x = np.linalg.solve(K, f)
    englib.solve(K, f, x, limit=0.02)     # proved, or raises englib.NotProven

Each check builds a certificate with exact fractions and runs the Lean checker on it. The
numerical program is never trusted: the checker proves the claim again, or says why it cannot.

Four ways to use it:

* **A claim beside a function**, `@englib.proved(x=(0, 1), ensures=lambda y: y <= 3)`, for a
  neural network (`englib.network`) or a design formula. The first call proves the claim, and
  each call raises `OutsideProof` when an input is outside the ranges. `same_class`, `trend`,
  `close_to`, `error_rate`, `few_tests` and `vnnlib` answer common questions about a model.
* **Check functions** (`solve`, `frequencies`, `buckling`, `root`, `linprog`, `ivp`,
  `lyapunov`, `within`)
  return a `Proof`. By default they raise `NotProven` when the claim cannot be proved; pass
  `strict=False` to get the `Proof` back instead.
* **A decorator**, `@englib.robust(...)`, for a design formula written as a plain Python
  function: the function still computes numbers as usual, and `.check()` proves its limits for
  every input in the given ranges.
* **A block**, `with englib.checks():`, runs the checker once for every check inside it (faster
  for many checks) and raises at the end of the block if any failed.

Numbers: a float is read as the decimal it prints as (``0.1`` is exactly 1/10), so the
certificate is about the numbers you see. A `Fraction` or an `int` is exact.

What a proof means: the stated mathematical claim holds for the given model and numbers. It
says nothing about whether the model fits the real structure or device (see `Proof.evidence`).
"""

from __future__ import annotations

import ast
import functools
import inspect
import warnings
from fractions import Fraction

import englib_cert as _ec
from englib_cert import (PI, Formula, acos, asin, atan, clip, cos, exp, inp, log, maximum, minimum,
                         sin, sqrt, tan)

from ._network import Network, Output, network
from ._numbers import written as _q
from ._proved import around, explain, prove, proved, sample
from ._reading import Range, Symbol, pair, trace
from ._results import (CheckerMissing, Disproved, EnglibError, NotProven, OutsideProof, Proof,
                       StaleProof, checks, report)
from ._results import refused as _refused
from ._results import submit as _submit
from ._shortcuts import (close_to, error_rate, few_tests, load, require, same_class, trend,
                         vnnlib)

__all__ = ["Proof", "NotProven", "checks", "solve", "frequencies", "buckling", "root",
           "linprog", "ivp", "lyapunov", "within", "robust", "formula", "PI", "sqrt", "exp", "log",
           "sin", "cos", "tan", "atan", "asin", "acos", "minimum", "maximum", "clip",
           # machine learning, claims beside the code, stored proofs
           "network", "Network", "Output", "proved", "prove", "Range", "around", "same_class",
               "close_to", "trend",
           "error_rate", "few_tests", "vnnlib", "require", "load", "report",
           "EnglibError", "Disproved", "OutsideProof", "StaleProof", "CheckerMissing"]


# ---------------------------------------------------------------------------------------------
# Numbers
# ---------------------------------------------------------------------------------------------

def _show(x) -> str:
    """A number for messages: 6 significant digits."""
    return f"{float(_q(x)):.6g}"


def _list(a):
    if hasattr(a, "toarray"):       # scipy sparse
        a = a.toarray()
    if hasattr(a, "tolist"):
        a = a.tolist()
    return a


def _vec(v) -> list[Fraction]:
    v = _list(v)
    if not isinstance(v, (list, tuple)):
        v = [v]
    return [_q(x) for x in v]


def _mat(A) -> list[list[Fraction]]:
    return [[_q(x) for x in row] for row in _list(A)]


def _flt(a):
    """A number, vector or matrix as a numpy float array (text such as "1/3" allowed)."""
    np = _np()
    a = _list(a)
    if isinstance(a, (list, tuple)):
        return np.array([_flt(v) for v in a], dtype=float)
    return float(_q(a))


def _np():
    try:
        import numpy as np
    except ImportError as e:            # pragma: no cover
        raise ImportError("this check needs numpy: pip install numpy") from e
    return np


# ---------------------------------------------------------------------------------------------
# Linear systems
# ---------------------------------------------------------------------------------------------

def solve(K, f, x=None, *, limit=None, rel: float | None = 1e-3, strict: bool = True) -> Proof:
    """Prove that `x` is close to the exact solution of `K u = f`, and with `limit` (one number
    or one per entry) that every `|u_i|` of the exact solution is at most it.

    `x` must be close: an error above `rel` times its greatest entry (0.1 %) counts as not proved.
    With `rel=None`, any `x` is taken, and the summary says how far it is.

    Without `x`, numpy solves the system first. The proof's `value` is `x`; its summary gives
    the proved distance between `x` and the exact solution."""
    np = _np()
    Kf = _flt(K)
    if x is None:
        x = np.linalg.solve(Kf, _flt(f))
    n = len(Kf)
    try:
        R = _mat(np.linalg.inv(Kf))     # a near inverse makes the bound much tighter
    except np.linalg.LinAlgError:
        R = None
    lim = None
    if limit is not None:
        lim = _vec(limit)
        if len(lim) == 1:
            lim = lim * n
    Kq, fq, v = _mat(K), _vec(f), _vec(x)
    what = f"K u = f ({n} unknowns)" + (" within limits" if limit is not None else "")
    if rel is not None and R is not None and len(v) == len(fq) == n:
        rest = [b - sum((a * c for a, c in zip(row, v)), Fraction(0)) for row, b in zip(Kq, fq)]
        off = [abs(sum((a * c for a, c in zip(row, rest)), Fraction(0))) for row in R]
        size = max(map(abs, v), default=Fraction(0))
        if max(off, default=0) > _q(rel) * max(size, max(off, default=Fraction(0))):
            k = off.index(max(off))
            return _submit(_refused(what, f"x is not the solution: entry {k} is wrong by about "
                                          f"{_show(off[k])}", value=x), strict)
    cert = _ec.linear_system_certificate(K=Kq, f=fq, v=v, R=R, limit=lim)
    return _submit(Proof(what, [cert], value=x), strict)


# ---------------------------------------------------------------------------------------------
# Vibration and buckling
# ---------------------------------------------------------------------------------------------

def frequencies(K, M, *, count: int | None = None, above=None, avoid=(), shapes: bool = False,
                rel: float = 1e-6, strict: bool = True) -> Proof:
    """Locate the natural frequencies (hertz) of `M x'' + K x = 0`.

    Proves that frequency number k (k = 1 … `count`, default 3 or fewer) lies within `rel` of
    the computed value; with `above`, that every frequency is above it; with `avoid`, a list of
    bands `(low, high)` in hertz, that no frequency lies in them; with `shapes`, that the
    computed mode shapes match the true ones (MAC). `K` and `M` in consistent units (N/m and
    kg). The proof's `value` holds the computed frequencies."""
    np = _np()
    if len(avoid) == 2 and not hasattr(avoid[0], "__len__"):    # one band, without a list
        avoid = [avoid]
    Kq, Mq = _mat(K), _mat(M)
    Kf = _flt(K)
    Mf = _flt(M)
    try:
        from scipy.linalg import eigh
        lam = eigh(Kf, Mf, eigvals_only=True)
    except ImportError:
        lam = np.sort(np.real(np.linalg.eigvals(np.linalg.solve(Mf, Kf))))
    freqs = np.sqrt(np.maximum(lam, 0)) / (2 * np.pi)
    n = len(Kq)
    count = min(3, n) if count is None else count
    certs = []
    what = []
    if count:
        claims = (_ec.mode_shapes(Kq, Mq, count) if shapes
                  else _ec.mode_brackets(Kq, Mq, count, rel=rel, digits=9))
        certs.append(_ec.mode_frequencies_certificate(K=Kq, M=Mq, modes=claims))
        what.append(f"first {count} frequencies located" + (" with shapes" if shapes else ""))
    if above is not None or avoid:
        certs.append(_ec.frequency_bands_certificate(
            K=Kq, M=Mq, above=None if above is None else _q(above),
            bands=[(_q(a), _q(b)) for a, b in avoid]))
        what.append(" and ".join(x for x in [
            f"all above {_show(above)} Hz" if above is not None else "",
            "none in " + ", ".join(f"[{_show(a)}, {_show(b)}] Hz" for a, b in avoid)
            if avoid else ""] if x))
    return _submit(Proof("; ".join(what), certs, value=freqs), strict)


def buckling(K, KG, *, factor=None, count: int = 1, shapes: bool = False, required=None,
             strict: bool = True) -> Proof:
    """Buckling of a structure with stiffness `K` under a reference load with geometric
    stiffness `KG` (at load factor μ the stiffness is `K − μ KG`).

    Proves that the structure is stable for every load factor up to `factor` (by default just
    below the first buckling factor), that buckling factor number k (k = 1 … `count`) lies in a
    narrow range, and with `required` that the required factor is covered. The proof's `value`
    holds the computed buckling factors."""
    Kq, Gq = _mat(K), _mat(KG)
    claims = _ec.buckling_shapes(Kq, Gq, count) if shapes else \
        _ec.buckling_brackets(Kq, Gq, count, rel=1e-6, digits=9)
    first_lo = Fraction(claims[0][1])
    if factor is None:
        factor = first_lo * Fraction(999, 1000)
    cert = _ec.buckling_certificate(K=Kq, KG=Gq, factor=_q(factor), modes=claims,
                                    required=None if required is None else _q(required))
    values = [float((Fraction(c[1]) + Fraction(c[2])) / 2) for c in claims] if not shapes \
        else [float(Fraction(c[1])) for c in claims]
    return _submit(Proof(f"stable up to factor {float(_q(factor)):.6g}; first {count} "
                         "buckling factors located", [cert], value=values), strict)


# ---------------------------------------------------------------------------------------------
# Formulas: design checks and equations
# ---------------------------------------------------------------------------------------------

_FUNCS = {"sqrt": sqrt, "exp": exp, "log": log, "ln": log, "sin": sin, "cos": cos, "tan": tan,
          "atan": atan, "asin": asin, "acos": acos, "arctan": atan, "arcsin": asin,
          "arccos": acos, "abs": abs, "log10": lambda a: log(a) / log(Formula._w(10))}


#: Functions of two values in a text formula; more values are taken one after the other.
_FUNCS2 = {"min": minimum, "max": maximum, "minimum": minimum, "maximum": maximum}


def _const(n):
    """The value of a sub-formula made only of numbers and + - * /, else None."""
    if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
        return _q(n.value)
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
        v = _const(n.operand)
        return None if v is None else (-v if isinstance(n.op, ast.USub) else v)
    if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
        a, b = _const(n.left), _const(n.right)
        if a is None or b is None or (isinstance(n.op, ast.Div) and b == 0):
            return None
        return {ast.Add: lambda: a + b, ast.Sub: lambda: a - b, ast.Mult: lambda: a * b,
                ast.Div: lambda: a / b}[type(n.op)]()
    return None


def formula(text: str, names) -> Formula:
    """A formula from text, such as ``"P*L/(4*W)"``, with the given input names in order.
    Allowed: numbers, the names, + - * / ** ^ (also MATLAB's .* ./ .^), parentheses, pi, and
    sqrt, exp, log (ln), log10, sin, cos, tan, atan, asin, acos, abs, min, max."""
    names = list(names)
    src = text.replace(".^", "**").replace(".*", "*").replace("./", "/").replace("^", "**")

    def go(n):
        if isinstance(n, ast.Expression):
            return go(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
            return Formula._w(_q(n.value))
        if isinstance(n, ast.Name):
            if n.id in names:
                return inp(names.index(n.id))
            if n.id == "pi":
                return PI
            raise ValueError(f"unknown name {n.id!r} in {text!r}; inputs are {names}")
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
            v = go(n.operand)
            return -v if isinstance(n.op, ast.USub) else v
        if isinstance(n, ast.BinOp):
            a, b = go(n.left), go(n.right)
            ops = {ast.Add: lambda: a + b, ast.Sub: lambda: a - b, ast.Mult: lambda: a * b,
                   ast.Div: lambda: a / b}
            if type(n.op) in ops:
                return ops[type(n.op)]()
            if isinstance(n.op, ast.Pow):
                k = _const(n.right)
                return a ** b if k is None else a ** k
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in _FUNCS \
                and len(n.args) == 1:
            return _FUNCS[n.func.id](go(n.args[0]))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in _FUNCS2 \
                and len(n.args) >= 2 and not n.keywords:
            return functools.reduce(_FUNCS2[n.func.id], map(go, n.args))
        raise ValueError(f"not allowed in a formula: {ast.unparse(n)!r}")
    return go(ast.parse(src, mode="eval"))


def _trace(fn, names, ranges):
    """Call `fn` with formula inputs to get its formula; returns (formula, names, comparisons).
    `ranges` gives the box on which a comparison in it must have one answer."""
    if isinstance(fn, str):
        return formula(fn, names), list(names), []
    box = [tuple(map(_q, pair(nm, ranges[nm]))) for nm in names]
    got, taken = trace(fn, _name(fn), [Symbol(i, nm) for i, nm in enumerate(names)], names,
                       [a for a, _ in box], [b for _, b in box])
    return Formula._w(got), names, [
        f"the function was read with one answer to a comparison: {t} (worked out by the Python "
        "package, not by the checker)" for t in taken]


def _name(fn) -> str:
    """The name of a function in a sentence."""
    name = fn if isinstance(fn, str) else getattr(fn, "__name__", "the formula")
    return "the formula" if name == "<lambda>" else name


def within(fn, *, low=None, high=None, split=None, strict: bool = True, **ranges) -> Proof:
    """Prove that `fn` stays at least `low` and at most `high` for every value of its inputs in
    the given ranges: ``within(lambda P, L: P*L/4, P=(9e3, 11e3), L=(5.9, 6.1), high=2e4)``.

    `fn` is a plain Python function of numbers written with + - * / **, min, max, abs and numpy
    (np.sqrt, np.clip, ...) or englib functions; or a text formula. An `if` in it needs the same
    answer on the whole ranges. Each input needs a range
    `(lowest, highest)`, or a single value."""
    if low is None and high is None:
        raise ValueError("give low, high or both")
    names = list(ranges) if isinstance(fn, str) else list(inspect.signature(fn).parameters)
    for nm in names:
        if nm not in ranges:
            raise ValueError(f"input {nm!r} needs a range: {nm}=(lowest, highest)")
    for nm in set(ranges) - set(names):
        warnings.warn(f"englib.within: {_name(fn)} has no input {nm!r}; its range is not used",
                      stacklevel=2)
    f, names, taken = _trace(fn, names, ranges)
    lo, hi = zip(*[tuple(map(_q, pair(nm, ranges[nm]))) for nm in names]) if names else ((), ())
    if not isinstance(fn, str):
        sample(fn, list, f.tree, [(float(a), float(b)) for a, b in zip(lo, hi)])
    limits = [(_q(v), up) for v, up in ((low, False), (high, True)) if v is not None]
    cert = _ec.robust_certificate(formula=f, inputs=list(zip(names, lo, hi)),
                                  low=None if low is None else _q(low),
                                  high=None if high is None else _q(high), split=split)
    lim = " and ".join(x for x in [f"≥ {_show(low)}" if low is not None else "",
                                   f"≤ {_show(high)}" if high is not None else ""] if x)

    def then(proof, _):
        if not proof.ok:
            explain(proof, f.tree, names, list(lo), list(hi), limits)
    return _submit(Proof(f"{_name(fn)} {lim} for all inputs in range", [cert], evidence=taken,
                         then=then), strict)


def robust(*, low=None, high=None, split=None, **ranges):
    """Decorator for a design formula: the function still computes numbers as usual, and
    `.check()` proves `low ≤ f ≤ high` for every input in the ranges.

        @englib.robust(w=(20e3, 25e3), L=(5.8, 6.2), high=235e6)
        def stress(w, L):
            return w * L**2 / 8 / 557e-6

        stress(22e3, 6.0)      # 177.7e6, a number
        stress.check()         # proved for the whole ranges, or raises englib.NotProven"""
    def deco(fn):
        @functools.wraps(fn)
        def wrapper(*a, **k):
            return fn(*a, **k)

        def check(strict: bool = True) -> Proof:
            return within(fn, low=low, high=high, split=split, strict=strict, **ranges)
        wrapper.check = wrapper.prove = check
        wrapper.ranges = dict(ranges)
        return wrapper
    return deco


def root(f, x, *, rel: float = 1e-6, unique: bool = False, unknown: str = "x",
         strict: bool = True, **ranges) -> Proof:
    """Prove that the equation `f(x, ...) = 0` has a solution in a range of its first input.

    `x` is the range `(low, high)`, or a computed value (from scipy.optimize.brentq, say),
    widened by `rel` on both sides. Other inputs of `f` need a range (or one value). With
    `unique=True`, also that it is the only solution in the range. A text formula names its
    unknown with `unknown` (default "x")."""
    if isinstance(x, (tuple, list, Range)):
        lo, hi = map(_q, pair("x", x))
    else:
        c = _q(x)
        d = abs(c) * _q(rel) or _q(rel)
        lo, hi = c - d, c + d
    names = [unknown, *ranges] if isinstance(f, str) else list(inspect.signature(f).parameters)
    for nm in names[1:]:
        if nm not in ranges:
            raise ValueError(f"input {nm!r} needs a range: {nm}=(lowest, highest) or a value")
    box = {**{nm: ranges[nm] for nm in names[1:]}, names[0]: (lo, hi)}
    fm, names, taken = _trace(f, names, box)
    inputs = [(nm, *map(_q, pair(nm, box[nm]))) for nm in names]
    cert = _ec.root_certificate(formula=fm, inputs=inputs, unknown=0, unique=unique)
    return _submit(Proof(f"{'one and only one' if unique else 'a'} solution of "
                         f"{_name(f)} = 0 in [{float(lo):.9g}, {float(hi):.9g}]",
                         [cert], value=float((lo + hi) / 2), evidence=taken), strict)


# ---------------------------------------------------------------------------------------------
# Linear programs (scipy.optimize.linprog)
# ---------------------------------------------------------------------------------------------

def linprog(c, A_ub=None, b_ub=None, A_eq=None, b_eq=None, *, result=None, gap=0,
            den: int = 10 ** 9, strict: bool = True) -> Proof:
    """Prove that a plan is the cheapest: minimise `c·x` with `A_ub x ≤ b_ub`, `A_eq x = b_eq`
    and `x ≥ 0` (scipy's default bounds).

    Without `result`, scipy.optimize.linprog (HiGHS) solves it first. `result` can also be your
    own plan: a vector `x`, or a scipy result. Plans and prices are read as fractions with
    denominators up to `den`. Proves that `x` meets every constraint and that no plan is
    cheaper by more than `gap`."""
    np = _np()
    rows, rhs, kinds = [], [], []
    for A, b, sign in ((A_ub, b_ub, -1), (A_eq, b_eq, 0)):
        if A is None:
            continue
        for r, v in zip(_mat(A), _vec(b)):
            if sign == -1:
                rows.append([-a for a in r]); rhs.append(-v); kinds.append(("ub", 1))
            else:
                rows.append(r); rhs.append(v); kinds.append(("eq", 1))
                rows.append([-a for a in r]); rhs.append(-v); kinds.append(("eq", -1))
    cq = _vec(c)
    if result is None:
        from scipy.optimize import linprog as _lp
        result = _lp(_flt(c),
                     A_ub=None if A_ub is None else _flt(A_ub),
                     b_ub=None if b_ub is None else _flt(b_ub),
                     A_eq=None if A_eq is None else _flt(A_eq),
                     b_eq=None if b_eq is None else _flt(b_eq),
                     method="highs")
        if result.status != 0:
            return _submit(_refused("a plan that is the lowest", "scipy found no plan: "
                                    f"{result.message}", value=result), strict)
    xs = result.x if hasattr(result, "x") else result
    x = [_q(v).limit_denominator(den) for v in _list(xs)]
    # Prices: from scipy's marginals when the plan is scipy's; otherwise solve the dual.
    y = None
    if hasattr(result, "ineqlin"):
        mu = [] if A_ub is None else [-float(v) for v in result.ineqlin.marginals]
        nu = [] if A_eq is None else [float(v) for v in result.eqlin.marginals]
        y, iu, ie = [], 0, 0
        for kind, s in kinds:
            if kind == "ub":
                y.append(mu[iu]); iu += 1
            else:
                y.append(max(s * nu[ie], 0.0))
                if s == -1:
                    ie += 1
    else:
        from scipy.optimize import linprog as _lp
        A = np.asarray([[float(a) for a in r] for r in rows])
        d = _lp(-np.asarray([float(v) for v in rhs]), A_ub=A.T,
                b_ub=np.asarray([float(v) for v in cq]), method="highs")
        y = list(d.x)
    yq = [max(Fraction(float(v)).limit_denominator(den), Fraction(0)) for v in y]
    cert = _ec.lp_optimal_certificate(A=rows, b=rhs, c=cq, x=x, y=yq, gap=_q(gap))
    return _submit(Proof(f"plan cost {float(sum(a * b for a, b in zip(cq, x))):.9g} is the "
                         f"lowest (within {_show(gap)})", [cert], value=xs), strict)


# ---------------------------------------------------------------------------------------------
# Stability (a Lyapunov matrix from an LMI solver)
# ---------------------------------------------------------------------------------------------

def lyapunov(A, P=None, *, rho=None, strict: bool = True) -> Proof:
    """Prove that `x[k+1] = A x[k]` is exponentially stable; with a list of matrices (the
    modes of a switched system), that it is stable **whatever the mode at each step**: one
    `V(x) = xᵀ P x` shrinks at least by a factor `rho < 1` at every step, in every mode.

    `P` is a Lyapunov matrix from any solver, typically an LMI solved in floating point. It is
    rounded to fractions (coarse roundings first), made exactly symmetric, and the rate is then
    chosen exactly for the rounded `P`: a solver's own optimal rate sits where the LMI is
    singular, so the rounded `P` usually misses it by a little. With `rho` as well, exactly
    that rate is claimed for `P` read as printed, without a margin, and the checker says
    whether it holds. Without `P`, the library finds one itself. The proof's `value` is the
    rate proved."""
    a = _list(A)
    As = [_mat(M) for M in a] if hasattr(a[0][0], "__len__") else [_mat(a)]   # modes or one
    n = len(As[0])
    what = (f"x[k+1] = A x[k] stable ({n} states)" if len(As) == 1 else
            f"x[k+1] = A_s(k) x[k] stable for every switching ({len(As)} modes, {n} states)")
    if P is None:
        try:
            cert = _ec.switched_lyapunov_certificate(As)
        except ValueError as e:
            return _submit(_refused(what, e), strict)
    elif rho is not None:
        Pq = _mat(P)
        Pq = [[(Pq[i][j] + Pq[j][i]) / 2 for j in range(n)] for i in range(n)]
        cert = _ec.switched_lyapunov_certificate(As, P=Pq, rho=_q(rho))
        what += f", rho = {_show(rho)} claimed"
    else:
        Pf = _flt(P).tolist()
        cert = None
        for Pq in _ec._rounded_symmetric(Pf):
            try:
                cert = _ec.switched_lyapunov_certificate(As, P=Pq)
                break
            except ValueError:
                continue
        if cert is None:
            return _submit(_refused(
                what, "no rounding of P to fractions is a Lyapunov matrix for every mode (is the "
                      "solver's P accurate? try a solution with a margin)"), strict)
    r = cert["rho"]
    return _submit(Proof(what, [cert], value=float(_ec.read_fraction(r))), strict)


# ---------------------------------------------------------------------------------------------
# Differential equations (scipy.integrate.solve_ivp)
# ---------------------------------------------------------------------------------------------

#: Steps of a path that are tried first for `ivp`: the time of the check grows with their number.
PATH_STEPS = 100


def _path_certificate(given: dict, t, Y, trees: list, values: list) -> dict:
    """A trajectory certificate that the checker accepts, if one of the usual ways gives it, else
    the first one. A path with few steps is tried as it is. Then new coordinates are used, which a
    motion that swings needs, with cubic steps: on some of the points of the path, then on all."""
    np = _np()
    n = len(t) - 1

    def plain():
        return _ec.trajectory_certificate(times=list(t), states=[list(r) for r in Y], **given)

    def cubic(every: int):
        """Every so many points, with the middle of the cubic curve that has the slopes there."""
        at = sorted({*range(0, n, every), n})
        speed = [np.array([_ec.formula_value(f, [*Y[i], t[i], *values]) for f in trees])
                 for i in at]
        half = [(Y[i] + Y[j]) / 2 + (t[j] - t[i]) / 8 * (a - b)
                for i, j, a, b in zip(at, at[1:], speed, speed[1:])]
        return _ec.trajectory_certificate(
            times=[t[i] for i in at], states=[list(Y[i]) for i in at],
            mid_states=[list(h) for h in half], find_coordinates=True, **given)
    thin = max(1, n // PATH_STEPS)
    ways = [plain] if n <= PATH_STEPS else []
    ways += [lambda: cubic(thin)] + ([lambda: cubic(1)] if thin > 1 else [])
    ways += [plain] if n > PATH_STEPS else []
    for side, sign in (("low", 1), ("high", -1)):       # the path itself breaks a limit: one try
        for j, d in enumerate(given[side] or []):
            if d is not None and float(np.min(sign * (Y[:, j] - float(d)))) < 0:
                ways = ways[:1]
    first = None
    for way in ways:
        try:
            cert = way()
        except (ArithmeticError, ValueError):       # an equation without a value at a point
            continue
        if _results.ask([cert])[0].ok:
            return cert
        first = first or cert
    return first or plain()


def ivp(rhs, sol, *, low=None, high=None, start_error=0, radius=None, names=None,
        strict: bool = True, **parameters) -> Proof:
    """Prove that the true solution of `y' = rhs(t, y)` stays near the computed path `sol` (a
    scipy.integrate.solve_ivp result, or a pair `(t, Y)` with `Y[i]` the state at `t[i]`) and
    within the limits `low` / `high` (one number per state, None for no limit).

    `rhs` can also be a list of text formulas, one per state, in the names of the states, `t`
    and the parameters. `rhs(t, y, ...)` is written with + - * / ** and numpy functions, without
    `if`; extra arguments are parameters with ranges `name=(low, high)`. `start_error` is how far
    the true start may be from the first state; `radius` the width of the tube where the checker
    bounds the equations (default: 1 % of the largest state). The proof follows the path step by
    step, so it takes more time for a long path. If the path has too few points, use smaller steps
    (`max_step` in solve_ivp)."""
    np = _np()
    if hasattr(sol, "t"):
        t, Y = np.asarray(sol.t), np.asarray(sol.y).T
    else:
        t, Y = _flt(sol[0]), _flt(sol[1])
        if Y.ndim == 1:
            Y = Y.reshape(-1, 1)
    n = Y.shape[1]
    names = list(names or [f"y{i}" for i in range(n)])
    pnames = list(parameters) if isinstance(rhs, (list, tuple)) else \
        list(inspect.signature(rhs).parameters)[2:]
    params = []
    for nm in pnames:
        if nm not in parameters:
            raise ValueError(f"parameter {nm!r} needs a range: {nm}=(lowest, highest)")
        params.append((nm, *map(_q, pair(nm, parameters[nm]))))
    if radius is None:
        radius = max(float(np.max(np.abs(Y))), 1e-9) * 0.01
    taken: list = []
    every = names + ["t"] + pnames
    if isinstance(rhs, (list, tuple)):         # text equations, one per state
        eqs = [formula(e, every) for e in rhs]
    else:                                       # a comparison needs one answer in the whole tube
        r = _q(radius)
        low_ = [_q(v) - r for v in Y.min(axis=0)] + [_q(t.min())] + [p[1] for p in params]
        high_ = [_q(v) + r for v in Y.max(axis=0)] + [_q(t.max())] + [p[2] for p in params]
        x = [Symbol(i, nm) for i, nm in enumerate(every)]
        got, taken = trace(rhs, _name(rhs), [x[n], x[:n], *x[n + 1:]], every, low_, high_)
        eqs = [Formula._w(e) for e in _list(np.asarray(got, dtype=object).reshape(-1))]

    def lim(v):
        if v is None:
            return None
        v = list(v) if isinstance(v, (list, tuple)) else [v] * n
        return [None if a is None else _q(a) for a in v]
    given = dict(equations=eqs, state=names, start_error=_q(start_error), radius=_q(radius),
                 parameters=params, low=lim(low), high=lim(high))
    cert = _path_certificate(given, t, Y, [e.tree for e in eqs],
                             [float(p[1] + p[2]) / 2 for p in params])
    return _submit(Proof(f"path of {n} state(s) over t ∈ [{t[0]:.6g}, {t[-1]:.6g}] within "
                         "limits", [cert], value=sol, evidence=[
                             f"the equations were read with one answer to a comparison: {c} "
                             "(worked out by the Python package, not by the "
                             "checker)" for c in taken]),
                   strict)
