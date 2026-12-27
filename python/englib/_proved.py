"""``@englib.proved``: a function with a claim about it, proved once and guarded at each call.

The function is read once with symbols in place of numbers. It either passes its inputs to a network
(``englib.network``) and returns the network's output, or it is a design formula. The claim is about
what it returns, for every input in the given ranges. The proof is searched, checked by the Lean
checker and stored in a file; each call then checks only that its inputs are in the proved ranges,
and that the function still is the one that was proved.
"""

from __future__ import annotations

import functools
import inspect
import itertools
import math
import os
import random
import re
import sys
import threading
import warnings
import weakref
from fractions import Fraction
from pathlib import Path

import englib_cert as _ec
from englib_cert import Formula

from . import _results, _stored
from ._claims import Atom, Symbols, entry, output, read
from ._network import Network, Traced, as_written, calls, canonical_text, digest
from ._numbers import exact, show, written
from ._results import (Disproved, EnglibError, NotProven, OutsideProof, Proof, StaleProof, remark,
                       submit)

#: What the modes do is in ``proved``.
MODES = ("auto", "stored", "check")

#: The default folder of the stored proofs, beside the file of the function.
FOLDER = "englib_proofs"

#: The greatest number of cases (parts of the ranges, or signs of neurons) that a search may try.
CASES = 4096

#: A strict claim ``a < b`` is first proved as ``a <= b - ROOM``, together with the others.
ROOM = Fraction(1, 2 ** 40)

#: Corners and random points at which a design formula is tried when its claim was refused.
MAX_CORNERS, RANDOM_POINTS = 1024, 200

#: How finely the ranges are cut to bound the rounding errors, when one piece is not enough: for at
#: most this many inputs, into this many parts each.
CUT_INPUTS, CUTS = 3, (4, 8)

EXACT_FORMULA = ("the calculation in exact arithmetic: the rounding of the program that computes "
                 "the formula is not covered")

class Symbol(Formula):
    """An input of the function while Englib reads it."""

    def __init__(self, k: int, name: str) -> None:
        super().__init__({"input": k})
        self.name = name


def ends(low, high, rnd) -> tuple[Fraction, Fraction]:
    """The range that a person wrote, as fractions. It is widened, if needed, to hold the two
    numbers as the program stores them: 0.7 is stored as a number a little below 7/10."""
    a, b = written(low), written(high)
    return min(a, Fraction(rnd(float(a)))), max(b, Fraction(rnd(float(b))))


def _pair(name, r):
    if isinstance(r, (tuple, list)):
        if len(r) != 2:
            raise ValueError(f"{name}: give a range (lowest, highest), or one number")
        return r[0], r[1]
    return r, r


def _vector(name, v, n):
    v = v.tolist() if hasattr(v, "tolist") else v
    flat = []

    def walk(x):
        for y in x:
            walk(y) if isinstance(y, (list, tuple)) else flat.append(y)
    if not isinstance(v, (list, tuple)):
        return [v] * n
    walk(v)
    if len(flat) != n:
        raise ValueError(f"{name}: {len(flat)} numbers, but the network reads {n}")
    return flat


def around(point, radius, low=None, high=None) -> tuple[list, list]:
    """The range of every vector within ``radius`` of ``point`` in each entry, as a pair for
    ``proved``. ``low`` and ``high`` cut it, for example 0 and 1 for the brightness of pixels."""
    p = [exact(v) for v in _vector("point", point, 0 if not hasattr(point, "__len__") else
                                   _size(point))]
    r = written(radius)
    if r < 0:
        raise ValueError("radius: a number that is not negative is expected")
    a = [v - r if low is None else max(v - r, written(low)) for v in p]
    b = [v + r if high is None else min(v + r, written(high)) for v in p]
    if any(x > y for x, y in zip(a, b)):
        raise ValueError("the point is not between low and high")
    return a, b


def _size(v) -> int:
    v = v.tolist() if hasattr(v, "tolist") else v
    return sum(map(_size, v)) if isinstance(v, (list, tuple)) else 1


# ---------------------------------------------------------------------------------------------
# What is to be proved
# ---------------------------------------------------------------------------------------------

class Problem:
    """A claim about a network or a formula on a domain."""

    function: str               # "network" or "formula"
    arithmetic: str
    domain: _stored.Domain
    words: str                  # the claim as it was written
    clauses: list

    def fingerprint(self) -> str:
        """The SHA-256 of the canonical text of the network or the formula."""
        raise NotImplementedError

    def refused(self, proof) -> None:
        """Called when the checker refuses: a chance to find a counterexample."""

    def parts(self) -> dict:
        return {self.function: self.fingerprint(), "domain": digest(self.domain.text()),
                "claim": digest(_stored.claim_text(**self.claim())), "arithmetic": self.arithmetic}

    def claim(self) -> dict:
        return {"words": self.words, "clauses": [_stored.clause_line(c) for c in self.clauses]}

    def failed(self, what, error, counterexample=None, result=None) -> EnglibError:
        """The exception for a claim that was refused before the checker."""
        proof = Proof(what, [], ok=False, error=error, how="refused by the search")
        proof.failure = NotProven(proof) if counterexample is None else \
            Disproved(proof, counterexample, result)
        return proof.failure

    def _tests(self):
        """The clauses with floats, for ``broken``."""
        return [[([(k, float(c)) for k, c in a.out.items()],
                  [(j, float(c)) for j, c in a.inp.items()], -float(a.bound), a.strict)
                 for a in clause] for clause in self.clauses]


def broken(tests, x, y) -> bool:
    """Whether the numbers ``y`` that the function returned break the claim. This is not a proof,
    but a last look: with a proof it can only happen for a reason that the proof leaves out."""
    for clause in tests:
        for out, inp, d, strict in clause:
            e = math.fsum([d, *(c * y[k] for k, c in out), *(c * x[j] for j, c in inp)])
            if e < 0 or (e == 0 and not strict):
                break
        else:
            return True
    return False


class NetworkProblem(Problem):
    function = "network"

    def __init__(self, net: Network, slots: list, ranges: dict, ensures, arithmetic, cases) -> None:
        """``slots``: for each input of the network, the parameter that gives it; or one parameter
        that gives them all."""
        self.net, self.slots, self.cases = net, slots, cases
        if arithmetic not in (None, "real", net.arithmetic):
            raise ValueError(f"arithmetic: the network runs in {net.arithmetic}. Leave arithmetic "
                             "out to prove the claim for it, or write arithmetic=\"real\" to leave "
                             "the rounding out (or give another format to englib.network)")
        self.arithmetic = arithmetic or net.arithmetic
        first = ranges[slots[0]]
        self.whole = len(slots) == 1 and (net.n_inputs > 1 or (isinstance(first, tuple) and any(
            hasattr(v, "__len__") and not isinstance(v, str) for v in first)))
        low, high, names, inputs = [], [], [], {}
        for s in slots:
            a, b = _pair(s, ranges[s])
            if self.whole:
                a, b = _vector(s, a, net.n_inputs), _vector(s, b, net.n_inputs)
                names = [f"{s}[{j}]" for j in range(net.n_inputs)]
                inputs[s] = [entry(j, nm) for j, nm in enumerate(names)]
            else:
                names.append(s)
                inputs[s] = entry(len(names) - 1, s)
                a, b = [a], [b]
            for u, v in zip(a, b):
                u, v = ends(u, v, net.rounded)
                low.append(u)
                high.append(v)
        self.domain = _stored.Domain(names, low, high)
        outs = net.outputs or tuple(f"y[{k}]" for k in range(net.n_outputs))
        claim = read(ensures, Symbols(outs), inputs)
        self.words, self.clauses = claim.words, claim.clauses()
        self.tests = self._tests()

    def fingerprint(self) -> str:
        return self.net.fingerprint(library=self.arithmetic != "real")

    # -- the call ------------------------------------------------------------------------------

    def values(self, args: list) -> list[float]:
        """The inputs of the network for the arguments, as the network rounds them."""
        rounded, net = self.net.rounded, self.net
        if self.whole:
            args = net.read_inputs((args[0],), {})
        try:
            return [rounded(a) for a in args]
        except (TypeError, ValueError, OverflowError) as e:
            raise OutsideProof(f"an input is not a number that the network can read: {e}") from None

    def call(self, fn, args, kwargs, bound):
        x = self.values(bound)
        self.domain.require(x)
        stack = calls.__dict__.setdefault("stack", [])
        stack.append([])
        try:
            y = fn(*args, **kwargs)
        finally:
            made = stack.pop()
        run = next((r for r in made if r[2] is y), None)
        if run is None:
            raise OutsideProof("the function did not return the output that the network gave in "
                               "this call: only the network's own output is proved")
        if run[0] is not self.net:
            raise StaleProof("the function now uses another network than the one that was proved: "
                             "call .prove() again")
        if run[1] != x:
            raise OutsideProof("the function gave the network other numbers than its own inputs: "
                               "nothing is proved for them")
        if broken(self.tests, x, y):
            raise OutsideProof(self.surprise(y))
        return y

    def surprise(self, y) -> str:
        why = "the proof leaves out the rounding (arithmetic=\"real\")"
        if self.arithmetic != "real":
            why = "something outside of the proof changed it, such as the rounding mode of the " \
                  "processor"
        return (f"the output {y} breaks the claim {self.words}, although the inputs are in the "
                f"proved ranges: {why}")

    # -- the search ----------------------------------------------------------------------------

    def named(self, x) -> dict:
        """A point as the arguments of the function."""
        if self.whole:
            return {self.slots[0]: list(x)}
        return dict(zip(self.slots, x))

    def disproof(self, x):
        """``(point, output)`` if the claim is false at ``x`` for certain, else None. In a number
        format: at the nearest number of the format, by running the network."""
        if self.arithmetic == "real":
            try:
                lo, hi = _ec.graph_bounds(self.net.nodes, x, x)
            except (ValueError, OverflowError):
                return None

            def false(a: Atom) -> bool:
                least = sum((c * (lo[k] if c > 0 else hi[k]) for k, c in a.out.items()),
                            sum((c * x[j] for j, c in a.inp.items()), Fraction(0))) - a.bound
                return least > 0 or (least == 0 and a.strict)
            if any(all(map(false, clause)) for clause in self.clauses):
                return list(x), [float(a + b) / 2 for a, b in zip(lo, hi)]
            return None
        p = [self.net.rounded(v) for v in x]
        y = self.net.run(p)
        if not all(map(math.isfinite, y)):
            return p, list(y)
        px, py = [Fraction(v) for v in p], [Fraction(v) for v in y]
        if any(not any(a.holds(px, py) for a in clause) for clause in self.clauses):
            return p, list(y)
        return None

    def search(self, what: str) -> list[dict]:
        """Certificates that together claim every clause. Raises ``Disproved`` or ``NotProven``."""
        errors, missing = [], None
        for attempt in self.attempts():
            try:
                return attempt()
            except (_ec.ReluCounterexample, _ec.GraphCounterexample) as e:
                found = self.disproof(e.input)
                if found:
                    x, y = found
                    shown = ", ".join(f"{n} = {show(v)}" for n, v in
                                      zip(self.domain.names[:6], x)) + (" …" if len(x) > 6 else "")
                    names = self.net.outputs or [f"y[{k}]" for k in range(len(y))]
                    result = ", ".join(f"{n} = {show(v)}" for n, v in zip(names, y))
                    raise self.failed(what, f"at {shown} the output is {result}",
                                      self.named(x), y) \
                        from None
                errors.append("the claim is false in exact arithmetic at "
                              f"{[float(v) for v in e.input[:6]]}, but this could not be confirmed "
                              f"for the network as it runs, in {self.arithmetic}")
            except ImportError as e:
                missing = e
            except ValueError as e:
                errors.append(str(e))
        if missing:
            raise ImportError("no proof was found without numpy, which a wider search needs: "
                              f"pip install numpy ({missing})") from missing
        hint = "" if self.arithmetic == "real" else (
            "; the proof includes the rounding of " + self.arithmetic)
        raise self.failed(what, f"no proof was found, and no counterexample: {errors[-1]}{hint}") \
            from None

    def attempts(self):
        net, real = self.net, self.arithmetic == "real"
        lo, hi = self.domain.low, self.domain.high
        box = {"input_low": lo, "input_high": hi}
        units = [c[0] for c in self.clauses if len(c) == 1 and not c[0].inp]
        others = [c for c in self.clauses if len(c) > 1 or c[0].inp]
        n = net.n_outputs
        fmt = {} if real else {"fmt": net.format}

        def row(d, size):
            return [d.get(k, Fraction(0)) for k in range(size)]

        def tight(a: Atom) -> Fraction:
            return a.bound - ROOM if a.strict else a.bound

        def bounds():
            """Interval bounds: the least work, for limits on single outputs."""
            single = all(len(a.out) == 1 and set(map(abs, a.out.values())) == {1} for a in units)
            if others or not single:
                raise ValueError("ranges do not apply")
            if net.integers is not None:
                raise ValueError("ranges do not apply to integers here")
            lib = {} if real or not net.library else {"library": net.library}
            if net.layers and real:
                low, high = _ec.relu_bounds(net.layers, lo, hi)
            elif net.layers:
                low, high = _ec.relu_float_bounds(net.layers, lo, hi, **fmt)
            elif real:
                low, high = _ec.graph_bounds(net.nodes, lo, hi)
            else:
                low, high = _ec.graph_float_bounds(net.nodes, lo, hi, **fmt, **lib)
            for a in units:
                (k, c), d = next(iter(a.out.items())), tight(a)
                if (high[k] if c > 0 else -low[k]) > d:
                    raise ValueError("the ranges of the outputs are too wide")
                if c > 0:
                    high[k] = d
                else:
                    low[k] = -d
            both = {"output_low": low, "output_high": high}
            if net.layers:
                make = _ec.relu_bounds_certificate if real else _ec.relu_float_bounds_certificate
                return [make(layers=net.layers, **box, **fmt, **both)]
            make = _ec.net_graph_bounds_certificate if real else \
                _ec.net_graph_float_bounds_certificate
            return [make(nodes=net.nodes, **box, **fmt, **both, **lib)]

        def prove(make):
            """Lines and cases. ``make`` takes the claims and gives a certificate."""
            out = []
            if units:
                claims = [(row(a.out, n), tight(a)) for a in units]
                try:
                    out.append(make(claims=claims))
                except ValueError:
                    if not any(a.strict for a in units):
                        raise
                    out += [make(any_of=[one(a)]) for a in units]       # with no room at all
            out += [make(any_of=[one(a) for a in clause]) for clause in others]
            return out

        def one(a: Atom) -> dict:
            o = {"objective": row(a.out, n), "bound": a.bound, "strict": a.strict}
            if a.inp:
                o["inputs"] = row(a.inp, net.n_inputs)
            if not a.out:
                del o["objective"]
            return o

        limit = {"max_leaves": self.cases}
        yield bounds
        if net.integers is not None:
            for splits in [None, *([k] * net.n_inputs for k in CUTS if net.n_inputs <= CUT_INPUTS),
                           *([[32] * net.n_inputs] if net.n_inputs <= 2 else [])]:
                yield functools.partial(prove, functools.partial(
                    _ec.relu_deployed_certificate, layers=net.layers, **box, integers=net.integers,
                    splits=splits, **limit))
            return
        if real:
            plain = functools.partial(_ec.relu_proof_certificate, layers=net.layers, **box,
                                      **limit)
            graph = functools.partial(_ec.net_graph_proof_certificate, nodes=net.nodes, **box,
                                      **limit)
        else:
            plain = functools.partial(_ec.relu_deployed_certificate, layers=net.layers, **box,
                                      **fmt, **limit)
            graph = functools.partial(_ec.net_graph_deployed_certificate, nodes=net.nodes, **box,
                                      library=net.library, **fmt, **limit)
        # With rounding, the check for graphs is several times faster than that for plain layers,
        # from some ten neurons on, and its bounds of the errors are tighter. The other needs no
        # numpy.
        for make in ([plain, graph] if real else [graph, plain]) if net.layers else [graph]:
            yield functools.partial(prove, make)
        if real:
            return
        if net.layers and net.n_inputs <= CUT_INPUTS:
            for k in CUTS:
                yield functools.partial(prove, functools.partial(
                    _ec.relu_deployed_certificate, layers=net.layers, **box, **fmt, **limit,
                    splits=[k] * net.n_inputs))

    def evidence(self) -> list[str]:
        return []                   # the checker names it all


class FormulaProblem(Problem):
    function = "formula"

    def __init__(self, tree: Formula, names: list, ranges: dict, ensures, arithmetic,
                 cases) -> None:
        if arithmetic not in (None, "real"):
            raise ValueError("arithmetic: a design formula is proved in exact arithmetic "
                             "(\"real\")")
        self.arithmetic, self.tree, self.cases = "real", tree.tree, cases
        pairs = [ends(*_pair(n, ranges[n]), float) for n in names]
        self.domain = _stored.Domain(list(names), [a for a, _ in pairs], [b for _, b in pairs])
        claim = read(ensures, output(0, "result"),
                     {n: entry(j, n) for j, n in enumerate(names)})
        self.words, self.clauses = claim.words, []
        self.low = self.high = None
        for clause in claim.clauses():
            a = clause[0]
            if len(clause) > 1 or a.inp:
                raise ValueError("the claim about a design formula gives limits of its result, "
                                 "such as s <= 235e6: | and the inputs cannot be used. Put what "
                                 "depends on the inputs in the formula")
            c = a.out[0]
            d = a.bound / abs(c)
            self.clauses.append([Atom({0: c / abs(c)}, {}, d, a.strict)])
            if a.strict:
                d -= ROOM * max(1, abs(d))
            if c > 0:
                self.high = d if self.high is None else min(self.high, d)
            else:
                self.low = -d if self.low is None else max(self.low, -d)
        self.tests = self._tests()

    def fingerprint(self) -> str:
        return digest(canonical_text(as_written(self.tree)))

    def call(self, fn, args, kwargs, bound):
        for k, a in enumerate(bound):
            if getattr(a, "shape", ()) != ():           # an array: its least and greatest entry
                import numpy as np
                v = np.asarray(a)
                if v.size == 0 or v.dtype.kind not in "fiu":
                    raise OutsideProof(f"{self.domain.names[k]}: numbers are expected")
                a = [v.min(), v.max()]
            else:
                a = [a]
            for x in a:
                self._inside(k, x)
        now = fn(*[Symbol(k, n) for k, n in enumerate(self.domain.names)])
        if not isinstance(now, Formula) or now.tree != self.tree:
            raise StaleProof("the function no longer computes the formula that was proved (a "
                             "number that it uses has changed): call .prove() again")
        y = fn(*args, **kwargs)
        if getattr(y, "shape", ()) != ():
            import numpy as np
            v = np.asarray(y)
            found = [float(v.min()), float(v.max())] if v.size else [math.nan]
        else:
            found = [float(y)]
        if any(broken(self.tests, (), (v,)) for v in found):
            raise OutsideProof(f"the result {show(found[0])} breaks the claim {self.words}, "
                               "although the inputs are in the proved ranges: the proof leaves out "
                               "the rounding of the program")
        return y

    def _inside(self, k: int, x) -> None:
        a, b = self.domain.ends[k]
        if type(x) is not float:
            try:
                x = exact(x)
            except (TypeError, ValueError) as e:
                raise OutsideProof(f"{self.domain.names[k]}: {e}") from None
        if not (a <= x <= b or (type(x) is Fraction and
                                self.domain.low[k] <= x <= self.domain.high[k])):
            raise OutsideProof(self.domain.why(k, x))

    def search(self, what: str) -> list[dict]:
        return [self.certificate(self.domain.low, self.domain.high, self.low, self.high,
                                 split=max(1, math.ceil(math.log2(self.cases))))]

    def certificate(self, lo, hi, low, high, split=None) -> dict:
        return _ec.robust_certificate(formula=Formula(self.tree), low=low, high=high, split=split,
                                      inputs=list(zip(self.domain.names, lo, hi)))

    def evidence(self) -> list[str]:
        return [EXACT_FORMULA]

    def refused(self, proof) -> None:
        """Look for a point that breaks the claim, and let the checker confirm it."""
        lo, hi = self.domain.low, self.domain.high
        rng = random.Random(0)
        n = len(lo)
        corners = itertools.islice(itertools.product(*zip(lo, hi)), MAX_CORNERS)
        inner = ([a + (b - a) * Fraction(rng.randrange(1025), 1024) for a, b in zip(lo, hi)]
                 for _ in range(RANDOM_POINTS))
        points = itertools.chain(corners, inner)
        worst = None
        for p in points:
            try:
                v = _ec.formula_value(self.tree, [float(a) for a in p])
                by = max((v - float(a.bound)) if a.out[0] > 0 else (-v - float(a.bound))
                         for (a,) in self.clauses)
            except (ArithmeticError, ValueError):
                continue
            if by > 0 and (worst is None or by > worst[0]):
                worst = (by, list(p), v)
        if worst is None or not n:
            return
        _, p, v = worst
        for (a,) in self.clauses:                       # which limit is broken, by at least a half
            d, up = a.bound, a.out[0] > 0
            by = (Fraction(v) - d) if up else (-Fraction(v) - d)
            if by <= 0:
                continue
            limit = {"low": d + by / 2, "high": None} if up else {"low": None, "high": -d - by / 2}
            if _results.ask([self.certificate(p, p, **limit)])[0].ok:
                shown = ", ".join(f"{m} = {show(x)}" for m, x in zip(self.domain.names, p))
                proof.failure = Disproved(proof, dict(zip(self.domain.names, map(float, p))), v)
                fix = (proof.error or "").partition("A fix that passes the check")
                proof.error = f"at {shown} the result is {show(v)}." + \
                    (f" {fix[1]}{fix[2]}" if fix[1] else "")
                proof.failure.args = (f"{proof.what}: {proof.error}",)
                return


# ---------------------------------------------------------------------------------------------
# The decorator
# ---------------------------------------------------------------------------------------------

_files: dict = {}               # path -> (subject, weak reference to the guard) in this process


def mode_of(mode) -> str:
    """The mode: the argument, else the environment variable ``ENGLIB_MODE``, else ``auto``."""
    where = "mode" if mode else "the environment variable ENGLIB_MODE"
    mode = mode or os.environ.get("ENGLIB_MODE") or "auto"
    if mode not in MODES:
        raise ValueError(f"{where}: {mode!r} is not one of {', '.join(MODES)}")
    return mode


class Guarded:
    """A function with a claim about it (``englib.proved``). Call it as before: the first call
    proves the claim, and each call checks that its inputs are in the proved ranges. ``prove()``
    proves it now; ``proof`` is the outcome, or None before."""

    def __init__(self, fn, ranges, ensures, arithmetic, name, store, mode, cases) -> None:
        if isinstance(fn, Network):
            net = fn
            self._names = [net.inputs] if isinstance(net.inputs, str) else list(net.inputs)

            def fn(*args):
                return net(*args)
            if name is None:
                raise ValueError("give a name, for the stored proof: englib.proved(..., "
                                 "name=\"pump\")")
        else:
            if not callable(fn) or inspect.iscoroutinefunction(fn) or \
                    inspect.isgeneratorfunction(fn) or inspect.isclass(fn):
                raise TypeError("englib.proved is for an ordinary function, or for a network")
            self._signature = inspect.signature(fn)
            self._names = list(self._signature.parameters)
            if any(p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD)
                   for p in self._signature.parameters.values()):
                raise TypeError("englib.proved: the function needs named inputs, without * or **")
        for n in self._names:
            if n not in ranges:
                raise ValueError(f"the input {n!r} needs a range: {n}=(lowest, highest)")
        extra = [n for n in ranges if n not in self._names]
        if extra:
            raise ValueError(f"the function has no input {extra[0]!r}: its inputs are "
                             f"{', '.join(self._names)}")
        self._fn, self._ranges, self._ensures = fn, ranges, ensures
        self._arithmetic, self._cases, self._mode = arithmetic, cases, mode
        functools.update_wrapper(self, fn)
        self.name = name or _own_name(fn)
        self._path = _path_of(fn, self.name, store)
        self._problem = self._failure = None
        self.proof: Proof | None = None
        self._lock = threading.RLock()
        mode_of(mode)
        _results.guards.append((weakref.ref(self, _forget), self.name))

    def __repr__(self) -> str:
        state = "not proved yet" if self.proof is None else self.proof
        return f"<englib.proved {self.name}: {state}>"

    def __get__(self, obj, owner=None):
        raise TypeError("englib.proved is for functions, not for methods: decorate a function "
                        "outside of the class")

    # -- calls ---------------------------------------------------------------------------------

    def __call__(self, *args, **kwargs):
        if getattr(calls, "tracing", False):            # inside another decorated function
            return self._fn(*args, **kwargs)
        problem = self._problem
        if problem is None:
            self._prove(now=True)
            problem = self._problem
        if kwargs or len(args) != len(self._names):
            if not hasattr(self, "_signature"):
                b = dict(zip(self._names, args))
                if len(args) > len(self._names) or set(b) & set(kwargs) or \
                        set(b) | set(kwargs) != set(self._names):
                    raise TypeError(f"the inputs are {', '.join(self._names)}, each once")
                b.update(kwargs)
                args, kwargs = tuple(b[n] for n in self._names), {}
                bound = args
            else:
                b = self._signature.bind(*args, **kwargs)
                b.apply_defaults()
                bound = list(b.arguments.values())
        else:
            bound = args
        return problem.call(self._fn, args, kwargs, bound)

    # -- the proof -----------------------------------------------------------------------------

    def prove(self, strict: bool = True) -> Proof:
        """Prove the claim now, or take the stored proof (see ``mode`` in ``englib.proved``). Gives
        the ``Proof``, or raises ``Disproved`` or ``NotProven``; with ``strict=False`` a claim that
        is not proved gives a ``Proof`` that is not ``ok``."""
        with self._lock:
            self._problem = self._failure = self.proof = None
            return self._prove(now=False, strict=strict)

    def _read(self) -> Problem:
        """Read the function and the claim."""
        symbols = [Symbol(k, n) for k, n in enumerate(self._names)]
        before, calls.tracing = getattr(calls, "tracing", False), True
        try:
            got = self._fn(*symbols)
        except (ValueError, TypeError) as e:
            raise type(e)(f"{self.name}: {e}") from e
        finally:
            calls.tracing = before
        if isinstance(got, Traced):
            for v in got.inputs:
                if not isinstance(v, Symbol):
                    raise ValueError(
                        f"{self.name}: the network must get the inputs of the function as they "
                        "are. If they are scaled first, that belongs to the calculation: put it in "
                        "the first layer, or let the function take the scaled inputs")
            slots = [v.name for v in got.inputs]
            if len(set(slots)) != len(slots) or set(slots) != set(self._names):
                raise ValueError(f"{self.name}: each input of the function must be one input of "
                                 "the network, once")
            if len(slots) not in (1, got.net.n_inputs):
                raise ValueError(f"{self.name}: the network takes {got.net.n_inputs} inputs, not "
                                 f"{len(slots)}")
            return NetworkProblem(got.net, slots, self._ranges, self._ensures, self._arithmetic,
                                  self._cases)
        if isinstance(got, Formula):
            return FormulaProblem(got, self._names, self._ranges, self._ensures, self._arithmetic,
                                  self._cases)
        raise ValueError(f"{self.name}: the function must return the output of a network, or a "
                         f"formula of its inputs; it returned {type(got).__name__}")

    def _prove(self, now: bool, strict: bool = True) -> Proof:
        with self._lock:
            if self._problem is not None:               # another thread was faster
                return self.proof
            if self._failure is not None:
                raise self._failure.with_traceback(None)
            problem = self._read()
            if isinstance(problem, NetworkProblem):
                problem.net.unchanged()
            mode = mode_of(self._mode)
            what = f"{self.name}: {problem.words}, for {problem.domain.words()}"
            if problem.function == "network":
                real = problem.arithmetic == "real"
                what += ", in exact arithmetic (rounding left out)" if real else \
                    f", in {problem.arithmetic}"
            stored = None
            if self._path is not None:
                try:
                    stored = self._current(problem)
                except StaleProof as e:
                    if mode != "auto":
                        _results._failed.append(f"STALE  {self.name}: {e}")
                        raise
                    if self._path.exists():
                        remark(f"{self.name}: proved again, because {e}")
            elif mode != "auto":
                raise ValueError(f"{self.name}: store=False has no stored proof for the mode "
                                 f"{mode!r}")
            if stored is not None:
                return self._from_store(problem, stored, what, mode, now, strict)
            return self._from_search(problem, what, now, strict)

    def _current(self, problem: Problem) -> _stored.Stored:
        """The stored proof, if it is about this problem."""
        stored = _stored.read(self._path)
        live, kept = problem.parts(), stored.data["parts"]
        changed = [k for k in live if live[k] != kept.get(k)] + [k for k in kept if k not in live]
        if changed:
            raise StaleProof(f"the stored proof {self._path} is about something else: the "
                             f"{' and the '.join(changed)} changed since it was made. Prove the "
                             "claim again")
        return stored

    def _from_store(self, problem, stored, what, mode, now, strict) -> Proof:
        d = stored.data
        if mode == "check":
            shas = [sha for _, sha, _ in stored.certificates]

            def then(proof, answers):
                if proof.ok and [(r.raw or {}).get("sha256") for r in answers] != shas:
                    proof.ok, proof.error = False, "a certificate changed while it was checked"
                self._done(problem, proof)
            proof = Proof(what, [str(p) for p, _, _ in stored.certificates], then=then,
                          evidence=problem.evidence(), how="stored proof, checked again")
        else:
            proof = Proof(what, [c for _, _, c in stored.certificates], ok=True,
                          summary=d["summary"],
                          evidence=list(d["evidence"]), how="stored proof, not checked again now")
            self._done(problem, proof)
        return submit(proof, strict, now)

    def _from_search(self, problem, what, now, strict) -> Proof:
        try:
            certs = problem.search(what)
        except NotProven as e:
            if self.proof is None:
                self.proof, self._failure = e.proof, e
            return submit(e.proof, strict, now)
        if not _stored.covered(problem.clauses, [as_written(c) for c in certs]):
            raise RuntimeError(f"{self.name}: the certificates do not claim what was asked (an "
                               "error in Englib)")

        def then(proof, answers):
            if not proof.ok:
                problem.refused(proof)
            else:
                self._store(problem, proof, answers)
            self._done(problem, proof)
        return submit(Proof(what, certs, then=then, evidence=problem.evidence()), strict, now)

    def _done(self, problem, proof) -> None:
        self.proof = proof
        if proof.ok:
            self._problem = problem
        else:
            self._failure = proof.failure or NotProven(proof)

    def _store(self, problem, proof, answers) -> None:
        if self._path is None:
            remark(f"{self.name}: the proof was not stored (store=False)")
            return
        raw = answers[0].raw or {}
        parts = problem.parts()
        subject = _stored.subject_of(parts)
        before = _files.get(self._path)
        if before and before[0] != subject and before[1]() not in (None, self):
            _warn(f"two functions store their proof in {self._path}, and each replaces that of "
                  "the other: give one of them another name, englib.proved(..., name=...)")
        _files[self._path] = (subject, weakref.ref(self))
        file = problem.net.file if isinstance(problem, NetworkProblem) else None
        claim = problem.claim()
        try:
            _stored.write(self._path, name=self.name, function=problem.function, parts=parts,
                          domain=problem.domain,
                          claim={"text": claim["words"], "clauses": claim["clauses"]},
                          evidence=proof.evidence, summary=proof.summary,
                          checker={k: raw.get(k) for k in ("englib", "commit", "lean")},
                          certificates=proof.certificates,
                          network_file=file and {"file": file[0], "sha256": file[1]})
        except OSError as e:
            text = (f"{self.name}: proved, but the proof could not be stored in "
                    f"{self._path.parent} ({e}); it will be searched again next time")
            remark(text)
            _warn(text)


def _warn(message: str) -> None:
    """A warning at the line of the user's program that led here."""
    frame, level = sys._getframe(1), 2
    while frame.f_back and Path(frame.f_code.co_filename).parent == Path(__file__).parent:
        frame, level = frame.f_back, level + 1
    warnings.warn(message, stacklevel=level)


def _forget(ref) -> None:
    _results.guards[:] = [g for g in _results.guards if g[0] is not ref]


def _own_name(fn) -> str:
    qualified = fn.__qualname__.replace(".<locals>", "")
    if "<" in qualified:
        raise ValueError("a lambda has no name for its stored proof: give one, "
                         "englib.proved(..., name=\"pump\")")
    module = fn.__module__ or ""
    if module == "__main__":
        file = Path(fn.__code__.co_filename)
        module = file.stem if file.suffix == ".py" and file.exists() else "main"
    return f"{module}.{qualified}" if module else qualified


def _path_of(fn, name: str, store) -> Path | None:
    if store is False:
        return None
    folder = store if store not in (None, True) else os.environ.get("ENGLIB_PROOFS")
    if not folder:
        file = Path(fn.__code__.co_filename) if hasattr(fn, "__code__") else Path()
        own = Path(__file__).parent
        here = file.suffix == ".py" and file.exists() and file.resolve().parent != own and \
            "ipykernel" not in str(file)
        folder = (file.resolve().parent if here else Path.cwd()) / FOLDER
    safe = re.sub(r"[^A-Za-z0-9._-]+", "-", name).strip(".-")
    if not safe:
        raise ValueError(f"the name {name!r} cannot name a file")
    return Path(folder) / f"{safe}.json"


def proved(*, ensures, domain: dict | None = None, arithmetic: str | None = None,
           name: str | None = None, store=None, mode: str | None = None, cases: int = CASES,
           **ranges):
    """Decorator: prove a claim about what a function returns, for every input in the given ranges.

        monitor = englib.network(layers, ["flow", "vibration"], ["normal", "alarm"])

        @englib.proved(flow=(0, 1), vibration=(0, 0.3), ensures=lambda y: y.normal > y.alarm)
        def answer(flow, vibration):
            return monitor(flow, vibration)

        answer(0.5, 0.2)        # the output of the network; the first call proves the claim

    The function returns the output of an ``englib.network``, or is a design formula written with
    + - * / ** and numpy functions, without ``if``. A network can also be decorated itself.

    ``ensures`` states the claim about the result ``y``: comparisons of sums and multiples of the
    outputs, joined by ``&`` (and), ``|`` (or) and ``~`` (not), each in parentheses. More
    parameters, named after inputs, stand for these. ``y.wins("normal")``: this output is the
    greatest.

    Each input needs a range ``(lowest, highest)``, or one number; an input that is a vector takes a
    pair of vectors, see ``englib.around``. ``domain={"name": (0, 1)}`` gives the ranges of inputs
    whose names are those of an option.

    The first call, or ``.prove()``, proves the claim, and raises ``Disproved`` with a
    counterexample or ``NotProven``. Every call raises ``OutsideProof`` when an input is outside the
    ranges.

    ``arithmetic``: by default the claim is about the network as it runs, with its rounding.
    ``"real"`` leaves the rounding out. A design formula is always proved in exact arithmetic.

    ``mode`` (else the environment variable ``ENGLIB_MODE``): ``"auto"`` takes the stored proof when
    it is about the same network, claim and ranges, and searches otherwise; ``"stored"`` never
    searches: a missing or old proof raises ``StaleProof``; ``"check"`` does the same and runs the
    checker again.

    ``name`` and ``store`` (a folder; else ``ENGLIB_PROOFS``, else ``englib_proofs`` beside the file
    of the function; False: do not store) say where the proof is stored. ``cases``: how many cases
    the search may try."""
    both = {**ranges, **(domain or {})}
    if len(both) != len(ranges) + len(domain or {}):
        raise ValueError("a range is given twice")

    def deco(fn) -> Guarded:
        return Guarded(fn, both, ensures, arithmetic, name, store, mode, cases)
    return deco
