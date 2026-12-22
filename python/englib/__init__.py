"""Englib for daily use: check numpy and scipy results in one line.

    import numpy as np, englib

    x = np.linalg.solve(K, f)
    englib.solve(K, f, x, limit=0.02)     # proved, or raises englib.NotProven

Each check builds a certificate with exact fractions and runs the Lean checker on it. The
numerical program is never trusted: the checker proves the claim again, or says why it cannot.

Three ways to use it:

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
import json
from dataclasses import dataclass, field
from fractions import Fraction

import englib_cert as _ec
from englib_cert import PI, Formula, acos, asin, atan, cos, exp, inp, log, sin, sqrt, tan

__all__ = ["Proof", "NotProven", "checks", "solve", "frequencies", "buckling", "root",
           "linprog", "ivp", "lyapunov", "within", "robust", "formula", "PI", "sqrt", "exp", "log", "sin",
           "cos", "tan", "atan", "asin", "acos"]


# ---------------------------------------------------------------------------------------------
# Results
# ---------------------------------------------------------------------------------------------

class NotProven(Exception):
    """The checker could not prove the claim. `.proof` holds the details."""

    def __init__(self, proof: "Proof") -> None:
        self.proof = proof
        super().__init__(f"{proof.what}: {proof.error or proof.summary}")


@dataclass
class Proof:
    """The outcome of one check.

    `ok` is True when the claim is proved, False when not, and None while it waits inside a
    `with englib.checks()` block. `summary` says what was proved, `error` why not, `evidence`
    what the proof assumes and must be checked by other means. `value` is the numerical result
    (the solution, the frequencies, ...). `certificates` are the JSON certificates checked."""

    what: str
    certificates: list = field(repr=False)
    value: object = field(default=None, repr=False)
    ok: bool | None = None
    summary: str = ""
    error: str | None = None
    evidence: list = field(default_factory=list, repr=False)

    def __bool__(self) -> bool:
        if self.ok is None:
            raise RuntimeError("not checked yet: the result comes at the end of the "
                               "`with englib.checks()` block")
        return self.ok

    def raise_if_failed(self) -> "Proof":
        """Raise `NotProven` unless the claim is proved; return the proof."""
        if not self.ok:
            raise NotProven(self)
        return self

    def save(self, path) -> None:
        """Write the certificate(s) as JSON, to keep with the calculation file."""
        data = self.certificates[0] if len(self.certificates) == 1 else self.certificates
        with open(path, "w") as fh:
            json.dump(data, fh, indent=1)

    def __str__(self) -> str:
        if self.ok is None:
            return f"… {self.what}: waiting for the end of the checks() block"
        return f"{'PROVED' if self.ok else 'NOT PROVED'}  {self.what}: " + \
            (self.summary if self.ok else (self.error or self.summary))

    def _repr_markdown_(self) -> str:
        if self.ok is None:
            return f"⏳ **{self.what}**: waiting for the end of the `checks()` block"
        head = f"{'✅ **Proved**' if self.ok else '❌ **Not proved**'}: {self.what}"
        body = self.summary if self.ok else (self.error or self.summary)
        ev = "".join(f"\n- {e}" for e in self.evidence) if self.ok and self.evidence else ""
        return f"{head}\n\n{body}" + (f"\n\nStill to check by other means:{ev}" if ev else "")


_pending: list[list[Proof]] = []


def _run(proofs: list[Proof]) -> None:
    """Check every certificate of `proofs` in one run of the checker."""
    certs = [c for p in proofs for c in p.certificates]
    if not certs:
        return
    results = iter(_ec.check(certs))
    for p in proofs:
        rs = [next(results) for _ in p.certificates]
        p.ok = all(r.ok for r in rs)
        p.summary = "; ".join(_clean(r.summary or "") for r in rs if r.ok)
        p.error = "; ".join(r.error or "" for r in rs if not r.ok) or None
        p.evidence = list(dict.fromkeys(e for r in rs for e in (r.evidence_needed or [])))


def _clean(s: str) -> str:
    """The checker's summary without its trailing list of evidence."""
    s = s.split("; evidence still needed")[0].split("evidence still needed")[0]
    return s.strip().rstrip(";").rstrip(")").strip()


def _submit(proof: Proof, strict: bool) -> Proof:
    if _pending:
        _pending[-1].append(proof)
        return proof
    _run([proof])
    if strict and not proof.ok:
        raise NotProven(proof)
    return proof


class checks:
    """Run many checks with one call of the checker.

        with englib.checks() as c:
            englib.solve(K, f, x)
            stress.check()
        print(c)          # one line per check

    At the end of the block every proof is filled in. With `strict=True` (the default) the
    block raises `NotProven` if any check failed."""

    def __init__(self, strict: bool = True) -> None:
        self.strict = strict
        self.proofs: list[Proof] = []

    def __enter__(self) -> "checks":
        _pending.append(self.proofs)
        return self

    def __exit__(self, et, ev, tb) -> bool:
        _pending.pop()
        if et is not None:
            return False
        _run(self.proofs)
        bad = [p for p in self.proofs if not p.ok]
        if self.strict and bad:
            raise NotProven(bad[0]) if len(bad) == 1 else NotProven(Proof(
                f"{len(bad)} of {len(self.proofs)} checks", [], ok=False,
                error=" | ".join(str(p) for p in bad)))
        return False

    def __iter__(self):
        return iter(self.proofs)

    def __str__(self) -> str:
        return "\n".join(str(p) for p in self.proofs)

    def _repr_markdown_(self) -> str:
        return "\n\n".join(p._repr_markdown_() for p in self.proofs)


# ---------------------------------------------------------------------------------------------
# Numbers
# ---------------------------------------------------------------------------------------------

def _q(x) -> Fraction:
    """A number as an exact fraction: a float is read as the decimal it prints as."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, bool):
        return Fraction(int(x))
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, str):
        return Fraction(x)
    if hasattr(x, "item"):          # numpy scalar
        x = x.item()
    if isinstance(x, int):
        return Fraction(x)
    x = float(x)
    if x != x or x in (float("inf"), float("-inf")):
        raise ValueError("a number is NaN or infinite")
    return Fraction(repr(x))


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

def solve(K, f, x=None, *, limit=None, strict: bool = True) -> Proof:
    """Prove that `x` is close to the exact solution of `K u = f`, and with `limit` (one number
    or one per entry) that every `|u_i|` of the exact solution is at most it.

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
    cert = _ec.linear_system_certificate(K=_mat(K), f=_vec(f), v=_vec(x), R=R, limit=lim)
    return _submit(Proof(f"K u = f ({n} unknowns)" + (" within limits" if limit is not None
                                                     else ""), [cert], value=x), strict)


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
          "arccos": acos, "log10": lambda a: log(a) / log(Formula._w(10))}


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
    sqrt, exp, log (ln), log10, sin, cos, tan, atan, asin, acos."""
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
        raise ValueError(f"not allowed in a formula: {ast.unparse(n)!r}")
    return go(ast.parse(src, mode="eval"))


def _trace(fn, names=None):
    """Call `fn` with formula inputs to get its formula; returns (formula, names)."""
    if isinstance(fn, str):
        if names is None:
            raise ValueError("a formula given as text needs its input names")
        return formula(fn, names), list(names)
    names = list(inspect.signature(fn).parameters)
    return fn(*[inp(i) for i in range(len(names))]), names


def within(fn, *, low=None, high=None, split=None, strict: bool = True, **ranges) -> Proof:
    """Prove that `fn` stays at least `low` and at most `high` for every value of its inputs in
    the given ranges: ``within(lambda P, L: P*L/4, P=(9e3, 11e3), L=(5.9, 6.1), high=2e4)``.

    `fn` is a plain Python function of numbers written with + - * / ** and numpy (np.sqrt,
    np.exp, ...) or englib functions, without `if`; or a text formula. Each input needs a range
    `(lowest, highest)`, or a single value."""
    if low is None and high is None:
        raise ValueError("give low, high or both")
    f, names = _trace(fn, list(ranges) if isinstance(fn, str) else None)
    inputs = []
    for nm in names:
        if nm not in ranges:
            raise ValueError(f"input {nm!r} needs a range: {nm}=(lowest, highest)")
        r = ranges[nm]
        lo, hi = (r, r) if not isinstance(r, (tuple, list)) else r
        inputs.append((nm, _q(lo), _q(hi)))
    cert = _ec.robust_certificate(formula=f, inputs=inputs,
                                  low=None if low is None else _q(low),
                                  high=None if high is None else _q(high), split=split)
    name = getattr(fn, "__name__", "formula") if not isinstance(fn, str) else fn
    lim = " and ".join(x for x in [f"≥ {_show(low)}" if low is not None else "",
                                   f"≤ {_show(high)}" if high is not None else ""] if x)
    return _submit(Proof(f"{name} {lim} for all inputs in range", [cert]), strict)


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
        wrapper.check = check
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
    fm, names = _trace(f, None if not isinstance(f, str) else [unknown, *ranges])
    if isinstance(x, (tuple, list)):
        lo, hi = _q(x[0]), _q(x[1])
    else:
        c = _q(x)
        d = abs(c) * _q(rel) or _q(rel)
        lo, hi = c - d, c + d
    inputs = [(names[0], lo, hi)]
    for nm in names[1:]:
        if nm not in ranges:
            raise ValueError(f"input {nm!r} needs a range: {nm}=(lowest, highest) or a value")
        r = ranges[nm]
        a, b = (r, r) if not isinstance(r, (tuple, list)) else r
        inputs.append((nm, _q(a), _q(b)))
    cert = _ec.root_certificate(formula=fm, inputs=inputs, unknown=0, unique=unique)
    return _submit(Proof(f"{'one and only one' if unique else 'a'} solution of "
                         f"{getattr(f, '__name__', f)} = 0 in [{float(lo):.9g}, {float(hi):.9g}]",
                         [cert], value=float((lo + hi) / 2)), strict)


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
            raise ValueError(f"scipy could not solve the program: {result.message}")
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
        cert = _ec.switched_lyapunov_certificate(As)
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
            raise ValueError("no rounding of P to fractions is a Lyapunov matrix for every "
                             "mode (is the solver's P accurate? try a solution with a margin)")
    r = cert["rho"]
    return _submit(Proof(what, [cert], value=float(_ec.read_fraction(r))), strict)


# ---------------------------------------------------------------------------------------------
# Differential equations (scipy.integrate.solve_ivp)
# ---------------------------------------------------------------------------------------------

def ivp(rhs, sol, *, low=None, high=None, start_error=0, radius=None, names=None,
        strict: bool = True, **parameters) -> Proof:
    """Prove that the true solution of `y' = rhs(t, y)` stays near the computed path `sol` (a
    scipy.integrate.solve_ivp result, or a pair `(t, Y)` with `Y[i]` the state at `t[i]`) and
    within the limits `low` / `high` (one number per state, None for no limit).

    `rhs` can also be a list of text formulas, one per state, in the names of the states, `t`
    and the parameters. `rhs(t, y, ...)` is written with + - * / ** and numpy functions, without `if`; extra
    arguments are parameters with ranges `name=(low, high)`. `start_error` is how far the true
    start may be from the first state; `radius` the width of the tube where the checker bounds
    the equations (default: 1 % of the largest state). Use small steps (`max_step` in
    solve_ivp): the proof follows the path step by step."""
    np = _np()
    if hasattr(sol, "t"):
        t, Y = np.asarray(sol.t), np.asarray(sol.y).T
    else:
        t, Y = _flt(sol[0]), _flt(sol[1])
        if Y.ndim == 1:
            Y = Y.reshape(-1, 1)
    n = Y.shape[1]
    names = list(names or [f"y{i}" for i in range(n)])
    if isinstance(rhs, (list, tuple)):         # text equations, one per state
        pnames = list(parameters)
        eqs = [formula(e, names + ["t"] + pnames) for e in rhs]
    else:
        pnames = list(inspect.signature(rhs).parameters)[2:]
        ys = [inp(i) for i in range(n)]
        pars = [inp(n + 1 + k) for k in range(len(pnames))]
        eqs = list(_list(np.asarray(rhs(inp(n), ys, *pars), dtype=object)))
    params = []
    for nm in pnames:
        if nm not in parameters:
            raise ValueError(f"parameter {nm!r} needs a range: {nm}=(lowest, highest)")
        r = parameters[nm]
        a, b = (r, r) if not isinstance(r, (tuple, list)) else r
        params.append((nm, _q(a), _q(b)))
    if radius is None:
        radius = max(float(np.max(np.abs(Y))), 1e-9) * 0.01

    def lim(v):
        if v is None:
            return None
        v = list(v) if isinstance(v, (list, tuple)) else [v] * n
        return [None if a is None else _q(a) for a in v]
    cert = _ec.trajectory_certificate(equations=eqs, state=names, times=list(t),
                                      states=[list(r) for r in Y], start_error=_q(start_error),
                                      radius=_q(radius), parameters=params, low=lim(low),
                                      high=lim(high))
    return _submit(Proof(f"path of {n} state(s) over t ∈ [{t[0]:.6g}, {t[-1]:.6g}] within "
                         "limits", [cert], value=sol), strict)
