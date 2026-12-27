"""Claims written with operators: ``lambda y: (y.normal > y.alarm) & (y.normal < 5)``.

The function that states a claim is called once, with symbols in place of numbers. Comparisons of
symbols give a ``Claim``, and ``&``, ``|`` and ``~`` join claims. Python cannot overload ``and``,
``or``, ``not``, ``if`` and chained comparisons: they all ask a claim whether it is true, and that
raises an error, so that none of them is ever read wrongly.
"""

from __future__ import annotations

import inspect
from fractions import Fraction
from itertools import product

from ._numbers import show, text, written

#: The greatest number of clauses that a claim may have in conjunctive normal form.
MAX_CLAUSES = 4096

_NOT_A_BOOL = ("a claim has no true/false value while Englib reads it. Write & for `and`, | for "
               "`or`, ~ for `not`, each comparison in parentheses: (y.a > 0) & (y.a < 1) in place "
               "of 0 < y.a < 1. `if`, `min`, `max`, `any` and `all` cannot be used; a list of "
               "claims means that all of them hold")


class Atom:
    """``Σ out[k] y_k + Σ inp[j] x_j ≤ bound``, or ``<`` when ``strict``."""

    __slots__ = ("out", "inp", "bound", "strict")

    def __init__(self, out: dict, inp: dict, bound: Fraction, strict: bool) -> None:
        self.out = {k: v for k, v in sorted(out.items()) if v}
        self.inp = {k: v for k, v in sorted(inp.items()) if v}
        self.bound, self.strict = bound, strict

    def excess(self, x, y) -> Fraction:
        """How far the left side is above the bound, exactly (``x``, ``y``: fractions)."""
        return sum((c * y[k] for k, c in self.out.items()), Fraction(0)) \
            + sum((c * x[j] for j, c in self.inp.items()), Fraction(0)) - self.bound

    def holds(self, x, y) -> bool:
        e = self.excess(x, y)
        return e < 0 or (e == 0 and not self.strict)

    def line(self) -> str:
        """The canonical text, as the stored proofs define it."""
        terms = [f"{text(c)}*y[{k}]" for k, c in self.out.items()]
        terms += [f"{text(c)}*x[{j}]" for j, c in self.inp.items()]
        return " + ".join(terms or ["0"]) + (" < " if self.strict else " <= ") + text(self.bound)


class Claim:
    """A claim about the outputs: comparisons joined by ``&``, ``|`` and ``~``."""

    __slots__ = ("op", "parts", "words")

    def __init__(self, op: str, parts: tuple, words: str) -> None:
        self.op, self.parts, self.words = op, parts, words

    def _join(self, other, op, first):
        if not isinstance(other, Claim):
            return NotImplemented
        a, b = (self, other) if first else (other, self)
        word = " and " if op == "and" else " or "
        return Claim(op, (a, b), word.join(
            f"({c.words})" if c.op not in ("atom", op) else c.words for c in (a, b)))

    def __and__(self, other): return self._join(other, "and", True)
    def __rand__(self, other): return self._join(other, "and", False)
    def __or__(self, other): return self._join(other, "or", True)
    def __ror__(self, other): return self._join(other, "or", False)

    def __invert__(self) -> "Claim":
        if self.op == "atom":
            a = self.parts[0]
            flip = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}
            left, sign, right = self.words.rsplit(" ", 2) if self.words.count(" ") == 2 \
                else ("", "", "")
            words = f"{left} {flip[sign]} {right}" if sign in flip else f"not ({self.words})"
            return Claim("atom", (Atom({k: -v for k, v in a.out.items()},
                                       {k: -v for k, v in a.inp.items()},
                                       -a.bound, not a.strict),), words)
        p, q = (~c for c in self.parts)
        return p | q if self.op == "and" else p & q

    def __bool__(self) -> bool:
        raise TypeError(_NOT_A_BOOL)

    def clauses(self) -> list[list[Atom]]:
        """The claim as a list of clauses that all hold, each a list of atoms of which one holds."""
        if self.op == "atom":
            return [[self.parts[0]]]
        a, b = (c.clauses() for c in self.parts)
        if self.op == "and":
            out = a + b
        else:
            if len(a) * len(b) > MAX_CLAUSES:
                raise ValueError(f"the claim has more than {MAX_CLAUSES} cases: make it simpler")
            out = [p + q for p, q in product(a, b)]
        if len(out) > MAX_CLAUSES:
            raise ValueError(f"the claim has more than {MAX_CLAUSES} cases: make it simpler")
        return out

    def __str__(self) -> str:
        return self.words


class Linear:
    """A weighted sum of outputs and inputs, and a number."""

    __slots__ = ("out", "inp", "const", "words", "whole")
    __array_ufunc__ = None          # numpy numbers leave the operators to this class

    def __init__(self, out: dict, inp: dict, const: Fraction, words: str,
                 whole: bool = True) -> None:
        self.out, self.inp, self.const, self.words, self.whole = out, inp, const, words, whole

    @staticmethod
    def of(v) -> "Linear":
        if isinstance(v, Linear):
            return v
        if isinstance(v, bool) or not (isinstance(v, (int, float, Fraction)) or
                                       (hasattr(v, "item") and getattr(v, "shape", ()) == ())
                                       or hasattr(v, "as_integer_ratio")):
            if isinstance(v, Claim):
                raise TypeError(f"the claim ({v}) stands where a number is expected. {_NOT_A_BOOL}")
            raise TypeError(f"a claim compares sums of outputs with numbers, not with {v!r}")
        q = Fraction(*v.as_integer_ratio()) if type(v).__name__ == "Decimal" else written(v)
        return Linear({}, {}, q, show(q))

    def _in(self) -> str:
        return self.words if self.whole else f"({self.words})"

    def _plus(self, other, sign, words) -> "Linear":
        def add(a, b):
            return {k: a.get(k, Fraction(0)) + sign * b.get(k, Fraction(0)) for k in {**a, **b}}
        return Linear(add(self.out, other.out), add(self.inp, other.inp),
                      self.const + sign * other.const, words, False)

    def _times(self, q: Fraction, words) -> "Linear":
        return Linear({k: q * v for k, v in self.out.items()},
                      {k: q * v for k, v in self.inp.items()}, q * self.const, words)

    def __add__(self, o): o = Linear.of(o); return self._plus(o, 1, f"{self.words} + {o.words}")
    def __radd__(self, o): return Linear.of(o) + self
    def __sub__(self, o): o = Linear.of(o); return self._plus(o, -1, f"{self.words} - {o._in()}")
    def __rsub__(self, o): return Linear.of(o) - self
    def __neg__(self): return self._times(Fraction(-1), f"-{self._in()}")
    def __pos__(self): return self

    def __mul__(self, o):
        o = Linear.of(o)
        if (self.out or self.inp) and (o.out or o.inp):
            raise TypeError(f"a claim is linear: {self} cannot be multiplied by {o}")
        a, k = (self, o) if not (o.out or o.inp) else (o, self)
        return a._times(k.const, f"{k._in()} * {a._in()}")
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Linear.of(o)
        if o.out or o.inp:
            raise TypeError(f"a claim is linear: nothing can be divided by {o}")
        return self._times(1 / o.const, f"{self._in()} / {o._in()}")

    def __rtruediv__(self, o):
        raise TypeError(f"a claim is linear: nothing can be divided by {self}")

    def __pow__(self, o): raise TypeError(f"a claim is linear: {self} has no powers here")
    __rpow__ = __pow__

    def __and__(self, o):           # y.a > 1 & y.b < 2 is read by Python as y.a > (1 & y.b) < 2
        raise TypeError("put each comparison in parentheses: (y.a > 1) & (y.b < 2)")
    __rand__ = __or__ = __ror__ = __and__

    def __abs__(self) -> "Absolute":
        return Absolute(self)

    def _compare(self, o, op) -> Claim:
        if isinstance(o, Absolute):
            return o._compare(self, {"<": ">", "<=": ">=", ">": "<", ">=": "<="}[op])
        o = Linear.of(o)
        words = f"{self.words} {op} {o.words}"
        d = self - o if op in ("<", "<=") else o - self
        atom = Atom(d.out, d.inp, -d.const, op in ("<", ">"))
        if not atom.out and not atom.inp:
            raise ValueError(f"the claim {words} says nothing of the outputs or the inputs")
        return Claim("atom", (atom,), words)

    def __lt__(self, o): return self._compare(o, "<")
    def __le__(self, o): return self._compare(o, "<=")
    def __gt__(self, o): return self._compare(o, ">")
    def __ge__(self, o): return self._compare(o, ">=")

    def __eq__(self, o):
        raise TypeError("a claim cannot say that two numbers are equal: rounding would break it. "
                        "Say how close they are: abs(y.a - y.b) <= 0.01")
    __ne__ = __eq__
    __hash__ = None

    def __bool__(self) -> bool:
        raise TypeError(_NOT_A_BOOL)

    def __float__(self) -> float:
        raise TypeError(f"{self} is not a number while Englib reads the claim: a claim is made of "
                        "sums, multiples and comparisons of the outputs")

    def __str__(self) -> str:
        return self.words
    __repr__ = __str__


class Absolute:
    """``abs(...)`` of a weighted sum, to compare with a number."""

    __slots__ = ("of",)
    __array_ufunc__ = None

    def __init__(self, of: Linear) -> None:
        self.of = of

    def _compare(self, o, op) -> Claim:
        o, words = Linear.of(o), f"abs({self.of.words}) {op} "
        up, down = self.of._compare(o, op), (-self.of)._compare(o, op)
        both = up & down if op in ("<", "<=") else up | down
        return Claim(both.op, both.parts, words + o.words)

    def __lt__(self, o): return self._compare(o, "<")
    def __le__(self, o): return self._compare(o, "<=")
    def __gt__(self, o): return self._compare(o, ">")
    def __ge__(self, o): return self._compare(o, ">=")

    def _no(self, *_):
        raise TypeError("abs(...) in a claim can only be compared: abs(y.a - y.b) <= 0.01")
    __eq__ = __ne__ = __add__ = __radd__ = __sub__ = __rsub__ = __mul__ = __rmul__ = _no
    __truediv__ = __neg__ = _no
    __hash__ = None

    def __bool__(self) -> bool:
        raise TypeError(_NOT_A_BOOL)


class Symbols:
    """The outputs in a claim: ``y.name``, ``y["name"]`` or ``y[0]``; ``y`` itself when there is
    only one."""

    __slots__ = ("_names", "_all")

    def __init__(self, names: list[str]) -> None:
        self._names = list(names)
        self._all = [output(k, nm) for k, nm in enumerate(names)]

    def __getattr__(self, name):
        if name.startswith("__"):
            raise AttributeError(name)
        return self[name]

    def __getitem__(self, k):
        if isinstance(k, str):
            if k not in self._names:
                raise AttributeError(f"there is no output {k!r}: the outputs are "
                                     f"{', '.join(self._names)}")
            k = self._names.index(k)
        return self._all[k]

    def __len__(self) -> int:
        return len(self._all)

    def __iter__(self):
        return iter(self._all)

    def wins(self, which, by=0) -> Claim:
        """The claim that the output ``which`` is greater than every other one, by more than
        ``by``."""
        a = self[which]
        rest = [b for b in self._all if b is not a]
        if not rest:
            raise ValueError("wins: there is only one output")
        out = None
        for b in rest:
            c = a - b > by if by else a > b
            out = c if out is None else out & c
        return Claim(out.op, out.parts, f"{a} wins" + (f" by more than {show(written(by))}"
                                                       if by else ""))

    def _one(self) -> Linear:
        if len(self._all) != 1:
            raise TypeError(f"there are {len(self._all)} outputs: name one, such as "
                            f"y{'.' + self._names[0] if self._names[0].isidentifier() else '[0]'}")
        return self._all[0]

    __array_ufunc__ = None
    __hash__ = None

    def __bool__(self) -> bool:
        raise TypeError(_NOT_A_BOOL)


def _forward(name):
    def method(self, *args):
        args = [a._one() if isinstance(a, Symbols) else a for a in args]
        return getattr(self._one(), name)(*args)
    return method


for _name in ("add", "radd", "sub", "rsub", "mul", "rmul", "truediv", "rtruediv", "neg", "pos",
              "abs", "lt", "le", "gt", "ge", "eq", "ne", "pow", "rpow", "float", "and", "rand",
              "or", "ror"):
    setattr(Symbols, f"__{_name}__", _forward(f"__{_name}__"))


def output(k: int, words: str) -> Linear:
    return Linear({k: Fraction(1)}, {}, Fraction(0), words)


def entry(j: int, words: str) -> Linear:
    return Linear({}, {j: Fraction(1)}, Fraction(0), words)


def read(ensures, outputs, inputs: dict) -> Claim:
    """The claim that the function ``ensures`` states. Its first parameter is the output
    (``outputs``); others are named after inputs (``inputs``: a symbol, or a list of them, each)."""
    if not callable(ensures):
        raise TypeError("ensures is a function of the output, such as "
                        "ensures=lambda y: y.normal > y.alarm")
    params = list(inspect.signature(ensures).parameters.values())
    if not params or params[0].kind not in (params[0].POSITIONAL_ONLY,
                                            params[0].POSITIONAL_OR_KEYWORD):
        raise TypeError("ensures needs a parameter for the output: lambda y: ...")
    more = {}
    for p in params[1:]:
        if p.name in inputs:
            more[p.name] = inputs[p.name]
        elif p.default is p.empty:
            raise TypeError(f"ensures: {p.name!r} is not an input; the inputs are "
                            f"{', '.join(inputs)}")
    claim = ensures(outputs, **more)
    if isinstance(claim, (list, tuple)) and claim and all(isinstance(c, Claim) for c in claim):
        first, *rest = claim
        for c in rest:
            first = first & c
        claim = first
    if not isinstance(claim, Claim):
        raise TypeError(f"ensures must give a claim, a comparison of outputs such as y > 0; it "
                        f"gave {claim!r}")
    if not any(a.out for clause in claim.clauses() for a in clause):
        raise ValueError(f"the claim {claim} says nothing of the outputs")
    return claim
