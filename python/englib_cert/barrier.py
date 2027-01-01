"""Barrier certificates: a polynomial system started in given sets never enters unsafe sets.

The conditions are ``B <= 0`` on the initial sets, ``B >= epsilon`` on the unsafe sets and
``dB/dt <= lambda B`` everywhere (``B(f(x)) <= lambda B(x)`` in discrete time), each shown by sums
of squares. The search is a small semidefinite program (no solver needed beyond this package); the
checker verifies the result with exact fractions (``Englib.Core.Dynamics.Barrier``).
"""

from __future__ import annotations

from fractions import Fraction

from ._common import _rat
from .core import (_gram_poly, _gram_search, _ldl_json, _monomials, _padd, _pcomp, _pd, _pmul)

__all__ = ["barrier_certificate"]

#: Values of ``lambda`` tried in turn, in continuous and in discrete time.
_LAMBDAS = {False: ("0", "-1", "-1/10", "1/10", "1"), True: ("1", "1/2", "9/10", "0")}


def _poly(p) -> dict:
    return {tuple(m): Fraction(c) for m, c in p.items() if Fraction(c) != 0}


def _degree(p: dict) -> int:
    return max((sum(m) for m in p), default=0)


def _search(fs, n, initial, unsafe, degree, discrete, lam, eps):
    """The sums of squares for a given ``lambda``, or ``None``."""
    df = max((_degree(p) for p in fs), default=0)
    one = {(0,) * n: Fraction(1)}
    zero = (0,) * n
    top = _monomials(n, 0, degree // 2)
    # the sums of squares that make up B: the first initial set's rest and multipliers
    makes_b = [(one, top)] + [(g, _monomials(n, 0, max(0, (degree - _degree(g)) // 2)))
                              for g in initial[0]]

    def tagged(k, p, c=1):
        return {(k, m): c * v for m, v in p.items()}

    def change(p):
        """``lambda p - dp/dt``."""
        if discrete:
            return _padd(_padd({}, p, lam), _pcomp(p, fs), -1)
        out = _padd({}, p, lam)
        for i in range(n):
            out = _padd(out, _pmul(_pd(p, i), fs[i]), -1)
        return out

    n_init, n_unsafe = len(initial) - 1, len(unsafe)
    blocks, roles = [], []

    def block(z, image, role):
        blocks.append({"z": z, "low": None, "margin": True, "keep": set(), "img": image})
        roles.append(role)

    def in_b(g):
        def image(z, E):
            p = _pmul(_gram_poly(z, E), g)          # B = -(sum of these)
            out = {}
            for k in range(n_init):                 # -B - (s g of set k) - rest = 0
                out.update(tagged(k, p))
            for k in range(n_unsafe):               # B - eps - (s g) - rest = 0
                out.update(tagged(n_init + k, p, -1))
            out.update(tagged(n_init + n_unsafe, change(p), -1))
            return out
        return image

    def own(identity, g):
        return lambda z, E: tagged(identity, _pmul(_gram_poly(z, E), g), -1)

    for j, (g, z) in enumerate(makes_b):
        block(z, in_b(g), ("b", j))
    sets = [("initial", k, initial[k + 1]) for k in range(n_init)]
    sets += [("unsafe", k, unsafe[k]) for k in range(n_unsafe)]
    for identity, (kind, k, gs) in enumerate(sets):
        high = max([degree] + [_degree(g) for g in gs])
        block(_monomials(n, 0, (high + 1) // 2), own(identity, one), (kind, k, None))
        for j, g in enumerate(gs):
            block(_monomials(n, 0, max(0, (degree - _degree(g)) // 2)), own(identity, g),
                  (kind, k, j))
    high = degree * df if discrete else degree - 1 + df
    block(_monomials(n, 0, (max(degree, high) + 1) // 2), own(n_init + n_unsafe, one), ("d",))
    const = {(n_init + k, zero): -eps for k in range(n_unsafe)}
    found = _gram_search(blocks, const)
    if found is None:
        return None
    return {role: (z, E) for role, z, E in zip(roles, *found)}, makes_b


def barrier_certificate(f, initial, unsafe, degree: int = 2, discrete: bool = False,
                        lam=None, epsilon=1) -> dict:
    """Build a ``barrier`` certificate for ``dx/dt = f(x)`` (``discrete``: ``x[k+1] = f(x[k])``).

    ``f``: one polynomial per state, each ``{exponents: coefficient}``; ``initial`` and
    ``unsafe``: lists of sets, each a list of polynomials ``g`` and meaning ``g(x) >= 0`` for all
    of them; ``degree``: of the barrier ``B``, even; ``lam``: the rate, searched if not given;
    ``epsilon``: the margin on the unsafe sets (it only scales ``B``).

    ``ValueError`` when nothing is found, which does not show that an unsafe set is reached."""
    n = len(f)
    fs = [_poly(p) for p in f]
    initial = [[_poly(g) for g in s] for s in initial]
    unsafe = [[_poly(g) for g in s] for s in unsafe]
    if degree < 2 or degree % 2:
        raise ValueError("degree must be even and at least 2")
    if not initial or not unsafe:
        raise ValueError("at least one initial and one unsafe set are needed")
    if any(len(m) != n for p in fs + [g for s in initial + unsafe for g in s] for m in p):
        raise ValueError(f"exponent tuples of length n = {n} are required")
    eps = Fraction(epsilon)
    for value in _LAMBDAS[discrete] if lam is None else (lam,):
        rate = Fraction(value)
        found = _search(fs, n, initial, unsafe, degree, discrete, rate, eps)
        if found:
            break
    else:
        raise ValueError("no barrier certificate found: try a higher degree")
    solved, makes_b = found

    def form(role):
        z, E = solved[role]
        L, D = _ldl_json(E)
        return {"z": [list(m) for m in z], "L": L, "D": D}

    def value(role):
        return _gram_poly(*solved[role])

    def poly(p):
        return [{"c": _rat(v), "e": list(m)} for m, v in sorted(p.items())]

    B: dict = {}
    for j, (g, _) in enumerate(makes_b):
        B = _padd(B, _pmul(value(("b", j)), g), -1)

    def region(gs, gram, multipliers):
        return {"g": [poly(g) for g in gs], "multipliers": [form(m) for m in multipliers],
                "gram": form(gram)}

    inits = [region(initial[0], ("b", 0), [("b", j + 1) for j in range(len(initial[0]))])]
    inits += [region(gs, ("initial", k, None), [("initial", k, j) for j in range(len(gs))])
              for k, gs in enumerate(initial[1:])]
    cert = {"kind": "barrier", "f": [poly(p) for p in fs], "B": poly(B), "lambda": _rat(rate),
            "epsilon": _rat(eps), "initial": inits,
            "unsafeSets": [region(gs, ("unsafe", k, None),
                                  [("unsafe", k, j) for j in range(len(gs))])
                           for k, gs in enumerate(unsafe)],
            "decrease": form(("d",))}
    if discrete:
        cert["discrete"] = True
    return cert
