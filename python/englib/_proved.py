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
import types
import typing
import warnings
import weakref
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path

import englib_cert as _ec
from englib_cert import Formula

from . import _results, _stored
from ._claims import Atom, Symbols, entry, output, read
from ._network import (WrongShape, Network, Traced, _array, as_written, calls, canonical_text,
                       digest, row_label)
from ._reading import (Inputs, Range, Symbol, annotated, fractions, numbers, pair, parameters,
                       trace, undefined)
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

#: Random points at which a function is compared with the formula read from it, and how much they
#: may differ, relative to the greatest value: far more than rounding.
SAMPLES, NEAR = 3, 1e-6

#: How finely the ranges are cut to bound the rounding errors, when one piece is not enough: for at
#: most this many inputs, into this many parts each.
CUT_INPUTS, CUTS = 3, (4, 8)

EXACT_FORMULA = ("the calculation in exact arithmetic: the rounding of the program that computes "
                 "the formula is not covered")


def ends(low, high, rnd) -> tuple[Fraction, Fraction]:
    """The range that a person wrote, as fractions. It is widened, if needed, to hold the two
    numbers as the program stores them: 0.7 is stored as a number a little below 7/10."""
    a, b = written(low), written(high)
    return min(a, Fraction(rnd(float(a)))), max(b, Fraction(rnd(float(b))))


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
    #: the comparisons in the function that were answered while it was read, as evidence
    taken: list = []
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


def _objects(entries: dict) -> dict:
    """The inputs for a claim, by the name of the parameter: ``beam.w`` belongs to ``beam``."""
    out: dict = {}
    for name, v in entries.items():
        head, _, tail = name.partition(".")
        if tail:
            setattr(out.setdefault(head, types.SimpleNamespace()), tail, v)
        else:
            out[head] = v
    return out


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


def broken_row(tests, x, y):
    """The first row of the tables ``x`` and ``y`` (columns) in which the claim is broken, or
    None."""
    import numpy as np
    doubt = np.zeros(len(y[0]), dtype=bool)
    with np.errstate(all="ignore"):
        for clause in tests:
            sure = np.zeros(len(doubt), dtype=bool)
            for out, inp, d, _ in clause:
                terms = [np.full(len(doubt), d), *(c * y[k] for k, c in out),
                         *(c * x[:, j] for j, c in inp)]
                e, size = sum(terms), sum(map(np.abs, terms))
                sure |= e < -1e-9 * size                # far from the limit: no need to look closer
            doubt |= ~sure
    for i in np.flatnonzero(doubt).tolist():
        if broken(tests, x[i].tolist() if x is not None else (), [float(c[i]) for c in y]):
            return i
    return None


class NetworkProblem(Problem):
    function = "network"

    def __init__(self, net: Network, slots: list, inputs_: Inputs, ensures, arithmetic,
                 cases) -> None:
        """``slots``: for each input of the network, the input of the function that gives it; or one
        that gives them all."""
        ranges = inputs_.ranges
        self.net, self.slots, self.cases = net, slots, cases
        self.order = [inputs_.names.index(n) for n in slots]
        if arithmetic not in (None, "real", net.arithmetic):
            raise ValueError(f"arithmetic: the network runs in {net.arithmetic}. Leave arithmetic "
                             "out to prove the claim for it, or write arithmetic=\"real\" to leave "
                             "the rounding out (or give another format to englib.network)")
        self.arithmetic = arithmetic or net.arithmetic
        first = ranges[slots[0]]
        self.whole = len(slots) == 1 and (net.n_inputs > 1 or (isinstance(first, (tuple, Range))
                                                               and any(
            hasattr(v, "__len__") and not isinstance(v, str) for v in first)))
        low, high, names, inputs = [], [], [], {}
        for s in slots:
            a, b = pair(s, ranges[s]) if self.whole else numbers(s, ranges[s])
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
        claim = read(ensures, Symbols(outs), _objects(inputs))
        self.words, self.clauses = claim.words, claim.clauses()
        self.tests = self._tests()

    def fingerprint(self) -> str:
        return self.net.fingerprint(library=self.arithmetic != "real")

    # -- the call ------------------------------------------------------------------------------

    def values(self, args: list) -> tuple:
        """The inputs of the network for the numbers of a call, as the network rounds them: a list,
        or a table with a row for each item. And the columns as they were given."""
        rounded, net = self.net.rounded, self.net
        args = [args[k] for k in self.order]
        try:
            table = net.table(args, {})
            if table is not None:
                if len(args) == net.n_inputs:
                    return table, args
                return table, args * net.n_inputs
            if self.whole:
                args = net.read_inputs((args[0],), {})
            return [rounded(a) for a in args], None
        except WrongShape:
            raise
        except (TypeError, ValueError, OverflowError) as e:
            raise OutsideProof(f"an input is not a number that the network can read: {e}") from None

    def call(self, fn, args, kwargs, bound, symbols):
        x, columns = self.values(bound)
        if columns is None:
            self.domain.require(x)
        else:
            self.domain.require_table(x, columns)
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
        same = run[1] == x if columns is None and isinstance(run[1], list) else \
            columns is not None and not isinstance(run[1], list) and \
            run[1].shape == x.shape and bool((run[1] == x).all())
        if not same:
            raise OutsideProof("the function gave the network other numbers than its own inputs: "
                               "nothing is proved for them")
        if columns is None:
            if broken(self.tests, x, y):
                raise OutsideProof(self.surprise(y))
        elif len(x) and (i := broken_row(self.tests, x, list(y))) is not None:
            raise OutsideProof(f"{row_label(columns[0], i)}: "
                               + self.surprise([float(c[i]) for c in y]))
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
        return []                   # the checker names it all, and `call` watches the function


def sample(fn, arguments, tree: dict, box: list) -> None:
    """Compare a function with the formula that was read from it, at a few points of ``box``. A
    function that looks at the type of its inputs, or draws random numbers, is not a formula.
    ``arguments`` makes the arguments from a list of numbers."""
    rng = random.Random(0)
    points = [[(a + b) / 2 for a, b in box], [a for a, _ in box], [b for _, b in box],
              *([rng.uniform(a, b) for a, b in box] for _ in range(SAMPLES))]
    pairs = []
    for p in points:
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                pairs.append((float(fn(*arguments(p))), _ec.formula_value(tree, p)))
        except (ArithmeticError, ValueError, TypeError, LookupError):
            continue                            # no value there: the checker decides
    size = max((abs(v) for _, v in pairs if math.isfinite(v)), default=0.0)
    for a, b in pairs:
        if math.isfinite(b) and not abs(a - b) <= NEAR * size:
            raise ValueError(f"the function gives {show(a)} where the formula that was read from "
                             f"it gives {show(b)}: does it look at the type of its inputs, or use "
                             "random numbers? Only a formula can be proved")


class FormulaProblem(Problem):
    function = "formula"

    def __init__(self, tree: Formula, inputs: Inputs, ensures, arithmetic, cases) -> None:
        if arithmetic not in (None, "real"):
            raise ValueError("arithmetic: a design formula is proved in exact arithmetic "
                             "(\"real\")")
        self.arithmetic, self.tree, self.cases = "real", tree.tree, cases
        names, ranges = inputs.names, inputs.ranges
        pairs = [ends(*numbers(n, ranges[n]), float) for n in names]
        self.domain = _stored.Domain(list(names), [a for a, _ in pairs], [b for _, b in pairs])
        claim = read(ensures, output(0, "result"),
                     _objects({n: entry(j, n) for j, n in enumerate(names)}))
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

    def call(self, fn, args, kwargs, bound, symbols):
        column = None
        for k, a in enumerate(bound):
            if getattr(a, "shape", ()) != ():
                column = a
                self.domain.require_column(k, a)
            else:
                self._inside(k, a)
        now, _ = trace(fn, "", symbols, self.domain.names, self.domain.low, self.domain.high)
        if not isinstance(now, Formula) or now.tree != self.tree:
            raise StaleProof("the function no longer computes the formula that was proved (a "
                             "number that it uses has changed): call .prove() again")
        y = fn(*args, **kwargs)
        row = None
        if getattr(y, "shape", ()) != ():
            v = _array(y).reshape(-1).astype(float)
            i = broken_row(self.tests, None, [v])
            found = [] if i is None else [float(v[i])]
            row = None if i is None or column is None else row_label(column, i)
        else:
            found = [float(y)]
        if any(broken(self.tests, (), (v,)) for v in found):
            raise OutsideProof(f"{row + ': ' if row else ''}the result {show(found[0])} breaks the "
                               f"claim {self.words}, although the inputs are in the proved ranges: "
                               "the proof leaves out the rounding of the program")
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
        return [EXACT_FORMULA, *self.taken]

    def refused(self, proof) -> None:
        """Look for a point that breaks the claim, and let the checker confirm it."""
        explain(proof, self.tree, self.domain.names, self.domain.low, self.domain.high,
                [(a.bound, True) if a.out[0] > 0 else (-a.bound, False)
                 for (a,) in self.clauses])


def _point(names: list, p) -> str:
    return ", ".join(f"{m} = {show(x)}" for m, x in zip(names, p))


#: From how many points the search for inputs that break a limit climbs, and in how many rounds.
CLIMBS, ROUNDS = 4, 40


def climb(excess, by: float, p: list, lo: list, hi: list) -> tuple[float, list, float]:
    """Move one input at a time while the limit is broken by more, with shorter and shorter steps.
    The points stay in the ranges."""
    p, v = list(p), excess(p)[1]
    step = [(b - a) / 8 for a, b in zip(lo, hi)]
    for _ in range(ROUNDS):
        moved = False
        for j in range(len(p)):
            for way in (step[j], -step[j]):
                q = [*p]
                q[j] = min(max(p[j] + way, lo[j]), hi[j]).limit_denominator(10 ** 12)
                if not lo[j] <= q[j] <= hi[j]:
                    continue
                try:
                    more, w = excess(q)
                except (ArithmeticError, ValueError):
                    continue
                if more > by:
                    by, p, v, moved = more, q, w, True
        if not moved:
            step = [s / 4 for s in step]
    return by, p, v


def explain(proof: Proof, tree: dict, names: list, lo: list, hi: list, limits: list) -> None:
    """Say why a claim about a formula was refused, and look for inputs that break it: the checker
    confirms them. ``limits``: pairs of a limit and True for a greatest value, False for a least."""
    error = proof.error or ""
    proof.error = error.replace("allow more cuts with split", "allow more cases")
    if error.startswith("formula: ") and (op := undefined(tree, names, lo, hi)):
        proof.error = f"{op}, as far as its bounds show"

    def certificate(p, low, high):
        return _ec.robust_certificate(formula=Formula(tree), inputs=list(zip(names, p, p)),
                                      low=low, high=high)
    rng = random.Random(0)
    corners = itertools.islice(itertools.product(*zip(lo, hi)), MAX_CORNERS)
    inner = ([a + (b - a) * Fraction(rng.randrange(1025), 1024) for a, b in zip(lo, hi)]
             for _ in range(RANDOM_POINTS))
    worst = missing = None
    best: list = []                                     # the points nearest to a limit

    def excess(p) -> tuple[float, float]:
        """By how much the formula breaks a limit at ``p`` (below 0: it does not), and its value."""
        v = _ec.formula_value(tree, [float(a) for a in p])
        return max(v - float(d) if up else float(d) - v for d, up in limits), v

    for p in itertools.chain(corners, inner):
        try:
            by, v = excess(p)
            best = sorted([*best, (by, list(p))], key=lambda q: -q[0])[:CLIMBS]
        except (ArithmeticError, ValueError):
            if missing is None and (op := undefined(tree, names, p, p, True)):
                missing = (op, p)
            continue
        if by > 0 and (worst is None or by > worst[0]):
            worst = (by, list(p), v)
    if missing is not None and names:
        op, p = missing
        proof.error = f"the formula has no value at {_point(names, p)}: {op} there"
        return
    if names and worst is None:                         # a peak between the points tried?
        for by, p in best:
            by, p, v = climb(excess, by, p, lo, hi)
            if by > 0 and (worst is None or by > worst[0]):
                worst = (by, p, v)
    if worst is None or not names:
        return
    _, p, v = worst
    for d, up in limits:                                # which limit is broken, by at least a half
        by = Fraction(v) - d if up else d - Fraction(v)
        if by <= 0:
            continue
        cert = certificate(p, d + by / 2, None) if up else certificate(p, None, d - by / 2)
        if _results.ask([cert])[0].ok:
            shown = _point(names, p)
            fix = (proof.error or "").partition("A fix that passes the check")
            proof.error = f"at {shown} the result is {show(v)}." + \
                (f" {fix[1]}{fix[2]}" if fix[1] else "")
            proof.failure = Disproved(proof, dict(zip(names, map(float, p))), v)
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


P = typing.ParamSpec("P")
R = typing.TypeVar("R")

#: The folder of this package.
_OWN = os.path.dirname(os.path.abspath(__file__))

#: Where an object keeps the guards of its methods (in its ``__dict__``).
_KEPT = "_englib_guards"


class Guarded(typing.Generic[P, R]):
    """A function with a claim about it (``englib.proved``). Call it as before: the first call
    proves the claim, and each call checks that its inputs are in the proved ranges. ``prove()``
    proves it now; ``proof`` is the outcome, or None before."""

    def __init__(self, fn, ranges, ensures, arithmetic, name, store, mode, cases,
                 owner=None) -> None:
        self._signature = None
        self._given = (ranges, ensures, arithmetic, name, store, mode, cases)
        #: a method in a class: each object gets a guard of its own (``__get__``)
        self._method = False
        if isinstance(fn, Network):
            net = fn
            params = [net.inputs] if isinstance(net.inputs, str) else list(net.inputs)

            def fn(*args):
                return net(*args)
            if name is None and store is not False:
                raise ValueError("give a name, for the stored proof: englib.proved(..., "
                                 "name=\"pump\")")
            name = name or "network"
        else:
            if isinstance(fn, Guarded):
                raise TypeError(f"{fn.name} has a claim already: join the claims, "
                                "ensures=lambda y: (y > 0) & (y < 5)")
            if not callable(fn) or inspect.iscoroutinefunction(fn) or \
                    inspect.isgeneratorfunction(fn) or inspect.isclass(fn):
                raise TypeError("a claim is for an ordinary function, or for a network, not for "
                                f"{fn!r}"
                                + (": write @staticmethod above @englib.proved"
                                   if isinstance(fn, (staticmethod, classmethod)) else ""))
            self._signature, params = parameters(fn)
            fixed = {n: p.default for n, p in self._signature.parameters.items()
                     if isinstance(p.default, (int, float, Fraction))}
            ranges = {**fixed, **annotated(fn, params), **ranges}
            self._method = bool(params) and params[0] == "self" and "self" not in ranges
            params = params[self._method:]
        for n in params:
            if n not in ranges:
                raise ValueError(f"the input {n!r} needs a range: {n}=(lowest, highest)")
        extra = [n for n in ranges if n not in params]
        if extra:
            raise ValueError(f"the function has no input {extra[0]!r}: its inputs are "
                             f"{', '.join(params) or 'none'}")
        if not params:
            raise ValueError("the function has no input: there is nothing to prove for a range")
        self._fn, self._ensures = fn, ensures
        self._inputs = Inputs(params, {n: ranges[n] for n in params})
        self._arithmetic, self._cases, self._mode = arithmetic, cases, mode
        functools.update_wrapper(self, fn)
        self.name: str = name or _own_name(fn, store)
        self._path = _path_of(fn, self.name, store)
        self._owner = owner
        #: the file and the line of the function, or of the claim about a network
        code = getattr(fn, "__code__", None)
        if code is None or os.path.dirname(code.co_filename) == _OWN:
            frame = _caller()[0]
            self.where = (frame.f_code.co_filename, frame.f_lineno)
        else:
            self.where = (code.co_filename, code.co_firstlineno)
        self._problem = self._failure = None
        self.proof: Proof | None = None
        self._tried = False
        self._lock = threading.RLock()
        mode_of(mode)
        _results.guards.append((weakref.ref(self, _forget), self.name))

    def __repr__(self) -> str:
        state = "not proved yet" if self.proof is None else self.proof
        return f"<englib.proved {self.name}: {state}>"

    def _repr_markdown_(self) -> str:
        if self.proof is not None:
            return self.proof._repr_markdown_()
        return f"**{self.name}** has a claim that was not proved yet: call it, or `.prove()`"

    def __reduce__(self):
        return self.__qualname__            # a function of its module, as for any function

    def __get__(self, obj, owner=None):
        """The method of an object: what it computes depends on the object, so each object has its
        own proof."""
        if obj is None or not self._method:
            return self
        kept = getattr(obj, "__dict__", {})
        guards = kept.get(_KEPT)
        if not isinstance(guards, dict) or guards.get(None) != id(obj):     # a copy of an object
            guards = {None: id(obj)}
            if hasattr(obj, "__dict__"):
                obj.__dict__[_KEPT] = guards
        if self.name not in guards:
            ranges, ensures, arithmetic, _, store, mode, cases = self._given
            guards[self.name] = Guarded(types.MethodType(self._fn, obj),
                                        {**self._inputs_given(), **ranges}, ensures, arithmetic,
                                        self.name, store, mode, cases, owner=self)
            self._tried = True
        return guards[self.name]

    def _inputs_given(self) -> dict:
        return annotated(self._fn, self._inputs.params)

    # -- calls ---------------------------------------------------------------------------------

    def __call__(self, *args: P.args, **kwargs: P.kwargs) -> R:
        if getattr(calls, "tracing", False):            # inside another decorated function
            return self._fn(*args, **kwargs)
        if self._method:                                # Beam.stress(beam, ...)
            if not args:
                raise TypeError(f"{self.name} is a method: call it on an object")
            return self.__get__(args[0])(*args[1:], **kwargs)
        problem = self._problem
        if problem is None:
            self._prove(now=True)
            problem = self._problem
        params = self._inputs.params
        if kwargs or len(args) != len(params):
            if self._signature is None:
                b = dict(zip(params, args))
                if len(args) > len(params) or set(b) & set(kwargs) or \
                        set(b) | set(kwargs) != set(params):
                    raise TypeError(f"the inputs are {', '.join(params)}, each once")
                b.update(kwargs)
                args, kwargs = tuple(b[n] for n in params), {}
                bound = args
            else:
                b = self._signature.bind(*args, **kwargs)
                b.apply_defaults()
                bound = list(b.arguments.values())
        else:
            bound = args
        return problem.call(self._fn, args, kwargs, self._inputs.values(bound),
                            self._inputs.symbols(bound) if problem.function == "formula" else ())

    # -- the proof -----------------------------------------------------------------------------

    def prove(self, *, strict: bool = True, mode: str | None = None) -> Proof:
        """Prove the claim now, or take the stored proof (see ``mode`` in ``englib.proved``). Gives
        the ``Proof``, or raises ``Disproved`` or ``NotProven``; with ``strict=False`` a claim that
        is not proved gives a ``Proof`` that is not ``ok``."""
        if self._method:
            raise TypeError(f"{self.name} is a method: prove it for an object, "
                            f"{self.name.rpartition('.')[0]}(...).{self.__name__}.prove()")
        with self._lock:
            self._problem = self._failure = self.proof = None
            return self._prove(now=False, strict=strict, mode=mode)

    def _read(self) -> Problem:
        """Read the function and the claim."""
        inputs = self._inputs
        low, high = fractions(inputs.ranges)
        got, taken = trace(self._fn, self.name, inputs.symbols(), inputs.names, low, high)
        if isinstance(got, Traced):
            for v in got.inputs:
                if not isinstance(v, Symbol):
                    raise ValueError(
                        f"{self.name}: the network must get the inputs of the function as they "
                        "are. If they are scaled first, that belongs to the calculation: put it in "
                        "the first layer, or let the function take the scaled inputs")
            slots = [v.name for v in got.inputs]
            if len(set(slots)) != len(slots) or set(slots) != set(inputs.names):
                raise ValueError(f"{self.name}: each input of the function must be one input of "
                                 "the network, once")
            if len(slots) not in (1, got.net.n_inputs):
                raise ValueError(f"{self.name}: the network takes {got.net.n_inputs} inputs, not "
                                 f"{len(slots)}")
            return self._claim(NetworkProblem, got.net, slots, inputs, self._ensures,
                               self._arithmetic,
                                  self._cases)
        if isinstance(got, Formula):
            problem = self._claim(FormulaProblem, got, inputs, self._ensures, self._arithmetic,
                                  self._cases)
            sample(self._fn, inputs.arguments, problem.tree, problem.domain.ends)
            problem.taken = [f"the function was read with one answer to a comparison: {t} (worked "
                             "out by the Python package, not by the checker)" for t in taken]
            return problem
        raise ValueError(f"{self.name}: the function must return the output of a network, or a "
                         f"formula of its inputs; it returned {type(got).__name__}")

    def _claim(self, kind, *args) -> Problem:
        try:
            return kind(*args)
        except (TypeError, ValueError, AttributeError) as e:
            e.args = (f"{self.name}: {e}",)
            raise

    def _prove(self, now: bool, strict: bool = True, mode: str | None = None) -> Proof:
        with self._lock:
            if self._problem is not None:               # another thread was faster
                return self.proof
            if self._failure is not None:
                raise self._failure.with_traceback(None)
            self._tried = True
            if self._owner is not None:
                self._owner._tried = True
            try:
                return self._settle(now, strict, mode or self._mode)
            except (NotProven, StaleProof):
                raise                                   # these leave their own line
            except Exception as e:
                about = "" if str(e).startswith(self.name) else f"{self.name}: "
                _results._failed.append(f"NOT DECIDED  {about}{type(e).__name__}: {e}")
                raise

    def _settle(self, now: bool, strict: bool, mode: str | None) -> Proof:
        problem = self._read()
        if isinstance(problem, NetworkProblem):
            problem.net.unchanged()
        mode = mode_of(mode)
        path = self._path
        if path is not None and self._owner is not None:    # each object has its own numbers
            path = path.with_name(f"{path.stem}-{problem.fingerprint()[:8]}.json")
        what = f"{self.name}: {problem.words}, for {problem.domain.words()}"
        if problem.function == "network":
            real = problem.arithmetic == "real"
            what += ", in exact arithmetic (rounding left out)" if real else \
                f", in {problem.arithmetic}"
        stored = None
        if path is not None:
            try:
                stored = self._current(problem, path)
            except StaleProof as e:
                if mode != "auto":
                    _results._failed.append(f"STALE  {self.name}: {e}")
                    raise
                if path.exists():
                    remark(f"{self.name}: proved again, because {e}")
        elif mode != "auto":
            raise ValueError(f"{self.name}: store=False has no stored proof for the mode "
                             f"{mode!r}")
        if stored is not None:
            return self._from_store(problem, stored, what, mode, now, strict)
        return self._from_search(problem, path, what, now, strict)

    def _current(self, problem: Problem, path: Path) -> _stored.Stored:
        """The stored proof, if it is about this problem."""
        stored = _stored.read(path)
        live, kept = problem.parts(), stored.data["parts"]
        changed = [k for k in live if live[k] != kept.get(k)] + [k for k in kept if k not in live]
        if changed:
            raise StaleProof(f"the stored proof {path} is about something else: the "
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

    def _from_search(self, problem, path, what, now, strict) -> Proof:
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
                self._store(problem, path, proof, answers)
            self._done(problem, proof)
        return submit(Proof(what, certs, then=then, evidence=problem.evidence()), strict, now)

    def _done(self, problem, proof) -> None:
        self.proof = proof
        if proof.ok:
            self._problem = problem
        else:
            self._failure = proof.failure or NotProven(proof)

    def _store(self, problem, path, proof, answers) -> None:
        if path is None:
            return
        raw = answers[0].raw or {}
        parts = problem.parts()
        subject = _stored.subject_of(parts)
        before = _files.get(path)
        if before and before[0] != subject and before[1]() not in (None, self):
            _warn(f"two functions store their proof in {path}, and each replaces that of "
                  "the other: give one of them another name, englib.proved(..., name=...)")
        _files[path] = (subject, weakref.ref(self))
        file = problem.net.file if isinstance(problem, NetworkProblem) else None
        claim = problem.claim()
        try:
            _stored.write(path, name=self.name, function=problem.function, parts=parts,
                          domain=problem.domain,
                          claim={"text": claim["words"], "clauses": claim["clauses"]},
                          evidence=proof.evidence, summary=proof.summary,
                          checker={k: raw.get(k) for k in ("englib", "commit", "lean")},
                          certificates=proof.certificates,
                          network_file=file and {"file": file[0], "sha256": file[1]})
        except OSError as e:
            text = (f"{self.name}: proved, but the proof could not be stored in "
                    f"{path.parent} ({e}); it will be searched again next time")
            remark(text)
            _warn(text)


def _caller():
    """The frame of the user's program that led here, and how many frames it is away."""
    frame, level = sys._getframe(1), 1
    while frame.f_back and os.path.dirname(frame.f_code.co_filename) == _OWN:
        frame, level = frame.f_back, level + 1
    return frame, level


def _warn(message: str) -> None:
    """A warning at the line of the user's program that led here."""
    warnings.warn(message, stacklevel=_caller()[1])


def _forget(ref) -> None:
    _results.guards[:] = [g for g in _results.guards if g[0] is not ref]


def _own_name(fn, store) -> str:
    qualified = getattr(fn, "__qualname__", type(fn).__name__).replace(".<locals>", "")
    if "<" in qualified and store is False:
        return "the function"
    if "<" in qualified:
        raise ValueError("a lambda has no name for its stored proof: give one, "
                         "englib.proved(..., name=\"pump\")")
    module = getattr(fn, "__module__", None) or ""
    if module == "__main__":
        file = Path(fn.__code__.co_filename if hasattr(fn, "__code__") else "")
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


def _ranges(ranges: dict, domain: dict | None) -> dict:
    both = {**ranges, **(domain or {})}
    if len(both) != len(ranges) + len(domain or {}):
        raise ValueError("a range is given twice")
    return both


def proved(*, ensures, domain: dict | None = None, arithmetic: str | None = None,
           name: str | None = None, store: str | Path | bool | None = None,
           mode: str | None = None, cases: int = CASES,
           **ranges) -> Callable[[Callable[P, R]], Guarded[P, R]]:
    """Decorator: prove a claim about what a function returns, for every input in the given ranges.

        monitor = englib.network(layers, ["flow", "vibration"], ["normal", "alarm"])

        @englib.proved(flow=(0, 1), vibration=(0, 0.3), ensures=lambda y: y.normal > y.alarm)
        def answer(flow, vibration):
            return monitor(flow, vibration)

        answer(0.5, 0.2)        # the output of the network; the first call proves the claim

    The function returns the output of an ``englib.network``, or is a design formula written with
    + - * / **, ``min``, ``max``, ``abs`` and numpy functions. A comparison in it,
    such as ``if``, needs the same answer for all inputs in the ranges. To prove a claim once,
    without a function around it, see ``englib.prove``.

    ``ensures`` states the claim about the result ``y``: comparisons of sums and multiples of the
    outputs, joined by ``&`` (and), ``|`` (or) and ``~`` (not), each in parentheses. More
    parameters, named after inputs, stand for these. ``y.wins("normal")``: this output is the
    greatest.

    Each input needs a range ``(lowest, highest)``, or one number; an input that is a vector takes a
    pair of vectors, see ``englib.around``. An input that is a dictionary or a dataclass takes one
    with ranges for its numbers. ``domain={"name": (0, 1)}`` gives the ranges of inputs whose names
    are those of an option. An input with a default number and no range stays at this number. A
    range can also stand in the annotation of an input, see ``englib.Range``.

    The first call, or ``.prove()``, proves the claim, and raises ``Disproved`` with a
    counterexample or ``NotProven``. Every call raises ``OutsideProof`` when an input is outside the
    ranges. A call with numpy arrays or pandas columns is checked as a whole.

    ``arithmetic``: by default the claim is about the network as it runs, with its rounding.
    ``"real"`` leaves the rounding out. A design formula is always proved in exact arithmetic.

    ``mode`` (else the environment variable ``ENGLIB_MODE``): ``"auto"`` takes the stored proof when
    it is about the same network, claim and ranges, and searches otherwise; ``"stored"`` never
    searches: a missing or old proof raises ``StaleProof``; ``"check"`` does the same and runs the
    checker again.

    ``name`` and ``store`` (a folder; else ``ENGLIB_PROOFS``, else ``englib_proofs`` beside the file
    of the function; False: do not store) say where the proof is stored. ``cases``: how many cases
    the search may try."""
    both = _ranges(ranges, domain)

    def deco(fn: Callable[P, R]) -> Guarded[P, R]:
        return Guarded(fn, both, ensures, arithmetic, name, store, mode, cases)
    return deco


def prove(what: Network | Callable, ensures: Callable, *, domain: dict | None = None,
          arithmetic: str | None = None, cases: int = CASES, strict: bool = True,
          **ranges) -> Proof:
    """Prove a claim about a network or a design formula now, once.

        englib.prove(monitor, lambda y: y.normal > y.alarm, flow=(0, 1), vibration=(0, 0.3))

    Gives a ``Proof``, or raises ``Disproved`` with a counterexample, or ``NotProven``. With
    ``strict=False``, a claim that is not proved gives a ``Proof`` that is not ``ok``. Nothing is
    stored, and no call is guarded: ``englib.proved`` does both. The claim, the ranges and the other
    options are those of ``englib.proved``."""
    if isinstance(what, Guarded):
        what = what._fn
    return Guarded(what, _ranges(ranges, domain), ensures, arithmetic, None, False, "auto",
                   cases).prove(strict=strict)
