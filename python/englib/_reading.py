"""Reading a function: its inputs and their ranges, and what it does with symbols in place of
numbers.

A function is read by calling it once with symbols. ``min``, ``max`` and ``abs`` become operations
of the formula. A comparison in it (``if``, ``and``) is answered only when the answer is the same
for every input in the ranges, worked out with exact fractions. Everything else that cannot be read
raises an error that names the line of the function.
"""

from __future__ import annotations

import builtins
import copy
import dataclasses
import functools
import inspect
import linecache
import math
import re
import types
import typing
from fractions import Fraction
from pathlib import Path

from englib_cert import Formula, maximum, minimum
from englib_cert._common import Condition

from ._network import calls
from ._numbers import show, written

#: Square roots and pi are taken between two fractions this close, when a comparison needs them.
FINE = 2 ** 64
#: 3.14159265358979323846 and the next multiple of 1e-20.
PI_LOW = Fraction(314159265358979323846, 10 ** 20)
PI_HIGH = PI_LOW + Fraction(1, 10 ** 20)


@dataclasses.dataclass(frozen=True)
class Range:
    """The range of an input, both ends included: the same as the pair ``(low, high)``. It can stand
    in the annotation of a parameter, or of a field of a dataclass:

        def stress(w: Annotated[float, englib.Range(20e3, 25e3)]): ...
    """

    low: float
    high: float

    def __iter__(self):
        return iter((self.low, self.high))


class Symbol(Formula):
    """An input of the function while Englib reads it."""

    def __init__(self, k: int, name: str) -> None:
        super().__init__({"input": k})
        self.name = name

    def __repr__(self) -> str:
        return self.name

    def __getattr__(self, name):
        if name.startswith("__"):
            raise AttributeError(name)
        raise AttributeError(
            f"the input {self.name} is one number here, and {self.name}.{name} is not known. If "
            f"{self.name} is an object with several numbers, give a range for each: "
            f"{self.name}={{\"{name}\": (lowest, highest)}}, or an object with ranges in its "
                                     "fields")


def pair(name: str, r) -> tuple:
    """The ends of a range that a person wrote."""
    if isinstance(r, Range):
        return r.low, r.high
    if isinstance(r, (tuple, list)):
        if len(r) != 2:
            raise ValueError(f"{name}: give a range (lowest, highest), or one number")
        return r[0], r[1]
    if isinstance(r, str) or r is None:
        raise ValueError(f"{name}: give a range (lowest, highest), or one number, not {r!r}")
    return r, r


def numbers(name: str, r) -> tuple:
    """``pair`` for an input that is one number."""
    if getattr(r, "shape", ()) == (2,):
        r = tuple(r.tolist())
    a, b = pair(name, r)
    try:
        return written(a), written(b)
    except (TypeError, ValueError, AttributeError) as e:
        raise ValueError(f"{name}: a range (lowest, highest) of numbers is expected, not "
                         f"{r!r}") from e


# ---------------------------------------------------------------------------------------------
# The inputs
# ---------------------------------------------------------------------------------------------

class Inputs:
    """The numbers that a function takes. A parameter is one number (or a vector, for a network); or
    a dictionary or a dataclass with a range for some of its entries, each of which is an input."""

    def __init__(self, params: list[str], ranges: dict) -> None:
        self.params, self.names, self.ranges = params, [], {}
        self._fields: dict = {}         # parameter -> its entries with a range
        self._templates = {}
        for p in params:
            r = ranges[p]
            fields = r if isinstance(r, dict) else None
            if dataclasses.is_dataclass(r) and not isinstance(r, (type, Range)):
                fields = {f.name: getattr(r, f.name) for f in dataclasses.fields(r)}
            if fields is None:
                self.names.append(p)
                self.ranges[p] = r
                continue
            keep = {k: v for k, v in fields.items() if isinstance(v, (tuple, list, Range)) or (
                isinstance(v, (int, float, Fraction)) and not isinstance(v, bool))}
            if not keep:
                raise ValueError(f"{p}: give a range for at least one of its entries")
            self._fields[p], self._templates[p] = list(keep), r
            for k, v in keep.items():
                self.names.append(f"{p}.{k}")
                self.ranges[f"{p}.{k}"] = v
        self.plain = not self._fields

    def symbols(self, bound=None) -> list:
        """The arguments with symbols in place of their numbers. The other entries of an object are
        those of the call (``bound``)."""
        if self.plain:
            return [Symbol(k, p) for k, p in enumerate(self.params)]
        return self.arguments([Symbol(k, n) for k, n in enumerate(self.names)], bound)

    def arguments(self, values, bound=None) -> list:
        """The arguments with the given numbers, one for each input."""
        k = iter(values)
        out = []
        for i, p in enumerate(self.params):
            if p not in self._fields:
                out.append(next(k))
                continue
            source = self._templates[p] if bound is None else bound[i]
            new = {f: next(k) for f in self._fields[p]}
            if isinstance(source, dict):
                out.append({**source, **new})
            else:
                obj = copy.copy(source)
                for f, v in new.items():
                    object.__setattr__(obj, f, v)       # also in a frozen dataclass
                out.append(obj)
        return out

    def values(self, bound) -> list:
        """The numbers in the arguments of a call."""
        if self.plain:
            return list(bound)
        out = []
        for p, a in zip(self.params, bound):
            if p not in self._fields:
                out.append(a)
                continue
            try:
                out += [a[f] if isinstance(a, dict) else getattr(a, f) for f in self._fields[p]]
            except (KeyError, AttributeError) as e:
                raise TypeError(f"{p}: {type(a).__name__} without the entry {e}") from None
        return out

    def named(self, values) -> dict:
        """Numbers as the arguments of the function, by name: an entry of an object as
        ``p.entry``."""
        return dict(zip(self.names, values))


def annotated(fn, params: list[str]) -> dict:
    """The ranges in the annotations of a function, and in those of its dataclass parameters."""
    if not getattr(fn, "__annotations__", None):
        return {}
    try:
        hints = typing.get_type_hints(fn, include_extras=True)
    except Exception:                   # a name that exists for type checkers only
        return {}

    def find(hint):
        return next((m for m in getattr(hint, "__metadata__", ()) if isinstance(m, Range)), None)
    out = {}
    for p in params:
        hint = hints.get(p)
        if (r := find(hint)) is not None:
            out[p] = r
        elif isinstance(hint, type) and dataclasses.is_dataclass(hint):
            try:
                inner = typing.get_type_hints(hint, include_extras=True)
            except Exception:
                continue
            found = {f: r for f, h in inner.items() if (r := find(h)) is not None}
            if found:
                out[p] = found
    return out


# ---------------------------------------------------------------------------------------------
# Comparisons
# ---------------------------------------------------------------------------------------------

def _root(x: Fraction, up: bool) -> Fraction:
    n = math.isqrt(math.floor(x * FINE * FINE))
    return Fraction(n + up, FINE)


def interval(tree: dict, low, high):
    """A range that holds every value of a formula on a box, in exact arithmetic, or None if it is
    not known for some operation."""
    if "input" in tree:
        k = tree["input"]
        return None if low[k] is None else (low[k], high[k])
    if "const" in tree:
        v = tree["const"]
        v = Fraction(repr(v)) if isinstance(v, float) else Fraction(v)
        return v, v
    op = tree["op"]
    if op == "pi":
        return PI_LOW, PI_HIGH
    args = [interval(a, low, high) for a in tree.get("args", [])]
    if None in args or op not in ("add", "sub", "mul", "div", "neg", "pow", "sqrt", "min",
                                    "max", "abs"):
        return None
    (a, b), (c, d) = args[0], args[-1]
    if op == "add":
        return a + c, b + d
    if op == "sub":
        return a - d, b - c
    if op == "neg":
        return -b, -a
    if op == "min":
        return min(a, c), min(b, d)
    if op == "max":
        return max(a, c), max(b, d)
    if op == "abs":
        return max(Fraction(0), a, -b), max(-a, b)
    if op == "sqrt":
        return (_root(a, False), _root(b, True)) if a >= 0 else None
    if op == "pow":
        n = tree["n"]
        ends = sorted((a ** n, b ** n))
        return (Fraction(0), ends[1]) if n % 2 == 0 and a < 0 < b else tuple(ends)
    if op == "div":
        if c <= 0 <= d:
            return None
        c, d = 1 / d, 1 / c
    products = (a * c, a * d, b * c, b * d)
    return min(products), max(products)


def words(tree: dict, names: list[str], top: bool = True) -> str:
    """A formula as a person writes it."""
    if "input" in tree:
        return names[tree["input"]]
    if "const" in tree:
        v = tree["const"]
        return v if isinstance(v, str) else show(v)
    op, args = tree["op"], [words(a, names, False) for a in tree.get("args", [])]
    signs = {"add": "+", "sub": "-", "mul": "*", "div": "/"}
    if op in signs:
        s = f"{args[0]} {signs[op]} {args[1]}"
    elif op == "neg":
        s = f"-{args[0]}"
    elif op == "pow":
        s = f"{args[0]}**{tree['n']}"
    else:
        return f"{op}({', '.join(args)})" if args else op
    return s if top else f"({s})"


def undefined(tree: dict, names, low, high, surely: bool = False) -> str | None:
    """The first operation of a formula that may have no value on the box, in words. ``surely``:
    only one that has none at any point of the box, which is then one point."""
    for a in tree.get("args", []):
        if found := undefined(a, names, low, high, surely):
            return found
    op = tree.get("op")
    if op not in ("div", "sqrt", "log"):
        return None
    arg = tree["args"][-1]
    r = interval(arg, low, high)
    text = words(arg, names)
    text = text if len(text) <= 120 else text[:117] + "..."
    if r is None:
        return None
    least = r[1] if surely else r[0]            # what has to be wrong: the best case, or the worst
    may = "is" if surely else "may be"
    if op == "div" and (r == (0, 0) if surely else r[0] <= 0 <= r[1]):
        return f"the divisor {text} {may} 0"
    if op == "sqrt" and least < 0:
        return f"the square root of {text}, which {may} negative"
    if op == "log" and least <= 0:
        return f"the logarithm of {text}, which {may} 0 or negative"
    return None


class Undecided(TypeError):
    """A comparison in the function has no single answer on the ranges."""


def _decider(names, low, high, taken: list):
    def decide(c: Condition) -> bool:
        a, b = interval(c.left.tree, low, high), interval(c.right.tree, low, high)
        said = f"{words(c.left.tree, names)} {c.sign} {words(c.right.tree, names)}"
        if len(said) > 100:
            said = said[:97] + "..."
        answer = None
        if a and b:
            below, above = a[1] < b[0], a[0] > b[1]         # surely smaller, surely greater
            most, least = a[1] <= b[0], a[0] >= b[1]
            same = a == b and a[0] == a[1]
            yes, no = {"<": (below, least), "<=": (most, above), ">": (above, most),
                       ">=": (least, below), "==": (same, below or above),
                       "!=": (below or above, same)}[c.sign]
            answer = True if yes else False if no else None
        if answer is None:
            Condition.decide.refused = f"{said} does not have one answer"
            raise Undecided(f"{said} does not have one answer for all inputs in the ranges, or "
                            "Englib cannot see it")
        line = f"{said} is {str(answer).lower()} on the whole ranges"
        if line not in taken:
            taken.append(line)
        return answer
    return decide


# ---------------------------------------------------------------------------------------------
# The call with symbols
# ---------------------------------------------------------------------------------------------

def _where(fn, error) -> tuple[str, str]:
    """The line of the function in which an error came up, as ``(file, line n: text)``, and its
    text."""
    code = getattr(fn, "__code__", None)
    found, tb = None, error.__traceback__
    own = Path(__file__).parent
    while tb is not None:
        file = tb.tb_frame.f_code.co_filename
        if code is not None and file == code.co_filename and Path(file).parent != own:
            found = tb
        tb = tb.tb_next
    if found is None:
        return "", ""
    file, line = found.tb_frame.f_code.co_filename, found.tb_lineno
    text = linecache.getline(file, line).strip()
    if len(text) > 80:
        text = text[:77] + "..."
    return f" ({Path(file).name}, line {line}{': `' + text + '`' if text else ''})", text


#: What a function may be made of, for the errors.
ALLOWED = ("a design formula is made of + - * / **, numbers, min, max, abs, numpy functions "
           "(np.sqrt, np.exp, np.log, np.sin, np.clip, ...) and other such functions")


def _chosen(usual, pick):
    """``min`` or ``max`` for a function while it is read: an operation of the formula when one of
    the values is a formula, and the usual function otherwise."""
    def choose(*args, **options):
        values = list(args[0]) if len(args) == 1 else args
        if options or not any(isinstance(v, Formula) for v in values):
            return usual(values if len(args) == 1 else args, **options)
        return functools.reduce(pick, values)
    return choose


_CHOSEN = {"min": _chosen(builtins.min, minimum), "max": _chosen(builtins.max, maximum)}


def _uses(code, name: str) -> bool:
    return name in code.co_names or any(
        _uses(c, name) for c in code.co_consts if isinstance(c, types.CodeType))


def readable(fn):
    """``fn`` with ``min`` and ``max`` that read formulas: a copy, for reading only. Functions that
    it calls are not changed."""
    while isinstance(fn, types.FunctionType) and hasattr(fn, "__wrapped__") and \
            Path(fn.__code__.co_filename).parent == Path(__file__).parent:
        fn = fn.__wrapped__                     # under ``englib.robust``
    own = getattr(fn, "__func__", fn)
    if not isinstance(own, types.FunctionType):
        return fn
    new = {k: v for k, v in _CHOSEN.items()
           if k not in own.__globals__ and _uses(own.__code__, k)}
    if not new:
        return fn
    out = types.FunctionType(own.__code__, {**own.__globals__, **new}, own.__name__,
                             own.__defaults__, own.__closure__)
    out.__kwdefaults__ = own.__kwdefaults__
    return out if own is fn else types.MethodType(out, fn.__self__)


def trace(fn, name: str, args: list, names: list[str], low, high) -> tuple:
    """What ``fn`` gives for symbols, and the comparisons that it made, as sentences. The box
    ``low``, ``high`` belongs to ``names``."""
    taken: list[str] = []
    before = getattr(calls, "tracing", False), getattr(Condition.decide, "by", None)
    calls.tracing, Condition.decide.by = True, _decider(names, low, high, taken)
    Condition.decide.refused = None
    try:
        got = readable(fn)(*args)
        if Condition.decide.refused:            # the function caught the error and went on
            raise TypeError(f"{Condition.decide.refused}, and the function goes on after this "
                            "error")
        return got, taken
    except (TypeError, ValueError, AttributeError, IndexError) as e:
        where, line = _where(fn, e)
        why = str(e)
        if isinstance(e, Undecided):
            why += (". Write np.minimum(a, b) and np.maximum(a, b) in place of min and max"
                    if re.search(r"\b(a?min|a?max|sorted)\(", line) else
                    ". State one claim for each side, with ranges on which the answer stays the "
                    "same")
        elif any(w in why for w in ("Symbol", "Formula", "Condition")):
            why = f"{ALLOWED}. Python says: {why}"
        raise (ValueError if isinstance(e, ValueError) else TypeError)(
            f"{name}: Englib cannot read this function{where}: {why}") from e
    finally:
        calls.tracing, Condition.decide.by = before


def parameters(fn) -> tuple[inspect.Signature, list[str]]:
    """The signature of a function, and the names of its parameters."""
    sig = inspect.signature(fn)
    if any(p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD) for p in sig.parameters.values()):
        raise TypeError("the function needs named inputs, without * or **")
    return sig, list(sig.parameters)


def fractions(ranges: dict) -> tuple[list, list]:
    """The ends of ranges of single numbers, wide enough for doubles, for ``trace``. A range of
    vectors, or one that is wrong, gives 0 here: it is looked at later."""
    low, high = [], []
    for name, r in ranges.items():
        try:
            a, b = numbers(name, r)
            a, b = min(a, Fraction(float(a))), max(b, Fraction(float(b)))
        except (TypeError, ValueError, OverflowError, AttributeError):
            a, b = None, None
        low.append(a)
        high.append(b)
    return low, high
