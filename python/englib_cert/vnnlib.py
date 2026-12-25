"""Properties in the VNN-LIB format, read and turned into ``relu-proof`` certificates.

VNN-LIB (https://www.vnnlib.org) is the property format of the neural-network verification
competition (arXiv:2301.05815): the network is an ONNX file and the property a text file in a
subset of SMT-LIB. This module reads the form the competition benchmarks use (version 1 of the
standard): the inputs ``X_0, X_1, ...`` and the outputs ``Y_0, Y_1, ...`` of the flattened
network are declared as real constants, and each ``assert`` is a formula built with ``and`` and
``or`` from comparisons of linear terms::

    ; a box of inputs, and the outputs that must not occur
    (declare-const X_0 Real)
    (declare-const X_1 Real)
    (declare-const Y_0 Real)
    (declare-const Y_1 Real)
    (assert (>= X_0 -1.0))
    (assert (<= X_0 1.0))
    (assert (>= X_1 0))
    (assert (<= X_1 2.5e-1))
    (assert (or (and (>= Y_1 Y_0)) (and (<= Y_0 0.5) (>= Y_1 0))))

The file describes the **counterexamples**: an input ``x`` with output ``y = N(x)`` that meets
every assertion. A verifier answers ``sat`` with such an input, or ``unsat``: there is none, the
property holds. The usual shape is a box on ``X`` and a disjunction of conjunctions on ``Y``,
the unsafe set. This is the competition's convention. The document of version 1 of the standard
writes in its examples the outputs that are *wanted* instead: such a file, read here, gets the
opposite answer, and nothing in its text tells the two apart. Negate its condition on the
outputs first.

What is read: comments (``;`` to the end of the line); ``declare-const`` (or ``declare-fun``
without arguments) of type ``Real``;
``assert`` with ``and``, ``or``, ``true``, ``false`` and the comparisons ``<=``, ``>=``, ``<``,
``>``, ``=`` (two or more terms, chained); terms with ``+``, ``-``, ``*`` (at most one factor
that is not a constant) and ``/`` (by a constant); decimal numbers with an optional exponent,
read as the exact decimal written (``0.1`` is 1/10). ``set-logic``, ``set-info``,
``set-option``, ``check-sat``, ``get-model`` and ``exit`` are skipped. Everything else is
refused with its line: ``not``, ``=>``, ``let``, ``ite``, products of variables, other types,
and the commands of version 2 of the standard (``declare-network``, ``declare-input``, tensors
with indices), which this reader does not take.

**From a property to certificates.** The formula is put in disjunctive normal form: the
counterexamples are the union of the *disjuncts*, each a conjunction of atoms
``a · x + g · y ≤ b`` (or ``<``). The property holds when every disjunct is empty. For one
disjunct, the atoms on one input give a box (which must bound every input) and those on several
inputs linear constraints; every other atom, on the outputs or on both, must be false for at least
one of them at each input of that set. That is what ``relu-proof`` states with ``anyOf``: at each
input **at least one** of the negated atoms ``−a · x − g · y < −b`` holds (``≤ −b`` for a strict
atom). One certificate per disjunct, with no margin and nothing lost: the claim of the certificate
is the emptiness of the disjunct itself.

**What is proved**: the Lean checker proves each certificate (theorem
``Cert.VerifiedReluProof.holds_any``). That the certificates are those of the property (the same
network, and for each disjunct its box, its constraints and its negated atoms) is a comparison of
data, made by ``vnnlib_plan_check`` in exact arithmetic but in Python, not in Lean; so are the
reading of the file and its normal form. Together: the VNN-LIB query is ``unsat``, there is no
counterexample.

**What is not proved**: the network is evaluated in exact arithmetic on the numbers of the
file, while the tools of the competition run it in floating point (see ``relu-float-gap`` for
the distance between the two); only dense ReLU networks are taken.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Sequence

from ._common import read_fraction
from .neural_net import ReluCounterexample, relu_eval, relu_proof_certificate

__all__ = [
    "VnnlibAtom",
    "VnnlibProperty",
    "VnnlibCase",
    "VnnlibCounterexample",
    "parse_vnnlib",
    "read_vnnlib",
    "vnnlib_cases",
    "vnnlib_unsafe",
    "dense_layers",
    "vnnlib_relu_proofs",
    "vnnlib_plan_check",
]

#: The default limit on the number of disjuncts of the normal form (a conjunction of ``or``
#: multiplies them), so that a file of an unexpected shape is refused rather than expanded.
DEFAULT_MAX_DISJUNCTS = 4096

_SKIPPED = ("set-logic", "set-info", "set-option", "check-sat", "get-model", "exit")
_VERSION_2 = ("vnnlib-version", "declare-network", "declare-input", "declare-output",
              "declare-hidden")
_NUMBER = re.compile(r"[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?\Z")
_VARIABLE = re.compile(r"([XY])_(\d+)\Z")
_TOKEN = re.compile(r'\s+|;[^\n]*|(?P<open>\()|(?P<close>\))|(?P<str>"(?:[^"]|"")*")'
                    r'|(?P<atom>[^\s()";]+)')


@dataclass(frozen=True)
class VnnlibAtom:
    """The atom ``x_coef · x + y_coef · y ≤ bound`` (``<`` when ``strict``)."""
    x_coef: tuple
    y_coef: tuple
    bound: Fraction
    strict: bool = False

    def holds(self, x: Sequence, y: Sequence) -> bool:
        """Whether the input ``x`` and the output ``y`` meet the atom, in exact arithmetic."""
        v = (sum((a * Fraction(b) for a, b in zip(self.x_coef, x)), Fraction(0))
             + sum((a * Fraction(b) for a, b in zip(self.y_coef, y)), Fraction(0)))
        return v < self.bound if self.strict else v <= self.bound


@dataclass(frozen=True)
class VnnlibProperty:
    """A property read from VNN-LIB: the numbers of inputs and outputs, and the disjuncts of
    its normal form. A pair (input, output) is a counterexample when it meets every atom of one
    disjunct; with no disjunct the property holds whatever the network."""
    n_inputs: int
    n_outputs: int
    disjuncts: tuple


@dataclass(frozen=True)
class VnnlibCase:
    """One disjunct as ``relu-proof`` states it: the box ``[input_low, input_high]``, the
    constraints ``a · x ≤ b`` (pairs ``(a, b)``), and the other atoms, those with an output
    (``VnnlibAtom``). ``empty``: the box has a lower bound above an upper bound, so
    the disjunct has no input at all."""
    input_low: tuple
    input_high: tuple
    input_constraints: tuple
    atoms: tuple
    empty: bool


class VnnlibCounterexample(ValueError):
    """The property is false: ``input`` gives ``output``, which meets every atom of the
    disjunct number ``disjunct`` (checked in exact arithmetic)."""

    def __init__(self, disjunct: int, x: Sequence, y: Sequence):
        self.disjunct, self.input, self.output = disjunct, list(x), list(y)
        super().__init__(f"the property is false: the input {[float(a) for a in x]} gives the "
                         f"output {[float(a) for a in y]}, a counterexample (disjunct "
                         f"{disjunct})")


# ---------------------------------------------------------------------------------------------
# s-expressions
# ---------------------------------------------------------------------------------------------

class _Sym(str):
    """A symbol with the line it was read on."""
    line = 0


def _sexprs(text: str) -> list:
    """The s-expressions of ``text``: nested lists of symbols; a list carries its line as its
    first element."""
    stack: list[list] = [[0]]
    pos, line = 0, 1
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if m is None:
            raise ValueError(f"VNN-LIB line {line}: unexpected character {text[pos]!r}")
        if m.group("open"):
            stack.append([line])
        elif m.group("close"):
            if len(stack) == 1:
                raise ValueError(f"VNN-LIB line {line}: ')' without '('")
            done = stack.pop()
            stack[-1].append(done)
        elif m.group("str") or m.group("atom"):
            s = _Sym(m.group(0))
            s.line = line
            stack[-1].append(s)
        line += m.group(0).count("\n")
        pos = m.end()
    if len(stack) > 1:
        raise ValueError(f"VNN-LIB line {stack[-1][0]}: '(' is never closed")
    return stack[0][1:]


def _line(e) -> int:
    return e[0] if isinstance(e, list) else e.line


def _show(e) -> str:
    return "(" + " ".join(_show(a) for a in e[1:]) + ")" if isinstance(e, list) else str(e)


def _fail(e, why: str):
    raise ValueError(f"VNN-LIB line {_line(e)}: {why}: {_show(e)[:80]}")


# ---------------------------------------------------------------------------------------------
# terms and formulas
# ---------------------------------------------------------------------------------------------

def _term(e, decl: dict) -> dict:
    """A linear term as a map from variables (``("X", i)``, ``("Y", j)``; ``None`` for the
    constant) to coefficients."""
    if not isinstance(e, list):
        if _NUMBER.match(e):
            return {None: Fraction(str(e))}
        if e in decl:
            return {decl[e]: Fraction(1)}
        _fail(e, "a number or a declared variable is expected")
    if len(e) < 2 or isinstance(e[1], list):
        _fail(e, "an operator is expected")
    op, args = e[1], [_term(a, decl) for a in e[2:]]
    if not args:
        _fail(e, "no argument")

    def const(t):
        return all(k is None or c == 0 for k, c in t.items())

    def scaled(t, f):
        return {k: c * f for k, c in t.items()}

    def added(s, t):
        out = dict(s)
        for k, c in t.items():
            out[k] = out.get(k, Fraction(0)) + c
        return out

    if op == "+":
        out = args[0]
        for t in args[1:]:
            out = added(out, t)
        return out
    if op == "-":
        if len(args) == 1:
            return scaled(args[0], Fraction(-1))
        out = args[0]
        for t in args[1:]:
            out = added(out, scaled(t, Fraction(-1)))
        return out
    if op == "*":
        out = {None: Fraction(1)}
        for t in args:
            if const(t):
                out = scaled(out, t.get(None, Fraction(0)))
            elif const(out):
                out = scaled(t, out.get(None, Fraction(0)))
            else:
                _fail(e, "a product of variables is not linear")
        return out
    if op == "/":
        out = args[0]
        for t in args[1:]:
            if not const(t):
                _fail(e, "a division by a variable is not linear")
            d = t.get(None, Fraction(0))
            if d == 0:
                _fail(e, "division by zero")
            out = scaled(out, 1 / d)
        return out
    _fail(e, f"the operator {op} is not taken in a term (linear terms only: + - * /)")


def _atom(s: dict, t: dict, strict: bool, n: int, m: int):
    """``s ≤ t`` (or ``<``) as an atom, or as ``True`` or ``False`` when it has no variable."""
    xc, yc = [Fraction(0)] * n, [Fraction(0)] * m
    bound = t.get(None, Fraction(0)) - s.get(None, Fraction(0))
    for sign, u in ((1, s), (-1, t)):
        for k, c in u.items():
            if k is not None:
                (xc if k[0] == "X" else yc)[k[1]] += sign * c
    if not any(xc) and not any(yc):
        return 0 < bound if strict else 0 <= bound
    return VnnlibAtom(tuple(xc), tuple(yc), bound, strict)


def _dnf(e, decl: dict, n: int, m: int, limit: int) -> list:
    """The disjunctive normal form of a formula: a list of conjunctions (lists of atoms)."""
    if not isinstance(e, list):
        if e == "true":
            return [[]]
        if e == "false":
            return []
        _fail(e, "a formula is expected")
    if len(e) < 2 or isinstance(e[1], list):
        _fail(e, "a formula is expected")
    op, args = e[1], e[2:]
    if op == "or":
        out = [c for a in args for c in _dnf(a, decl, n, m, limit)]
    elif op == "and":
        out = [[]]
        for a in args:
            out = _product(out, _dnf(a, decl, n, m, limit), limit, e)
    elif op in ("<=", ">=", "<", ">", "="):
        if len(args) < 2:
            _fail(e, "a comparison needs two terms")
        ts = [_term(a, decl) for a in args]
        out = [[]]
        for s, t in zip(ts, ts[1:]):
            if op in (">=", ">"):
                s, t = t, s
            atoms = [_atom(s, t, op in ("<", ">"), n, m)]
            if op == "=":
                atoms.append(_atom(t, s, False, n, m))
            if any(a is False for a in atoms):
                return []
            out = [c + [a for a in atoms if a is not True] for c in out]
    elif op in ("not", "=>", "let", "ite", "xor", "distinct", "forall", "exists"):
        _fail(e, f"{op} is not taken (only and, or and comparisons of linear terms)")
    else:
        _fail(e, f"{op} is not a connective or a comparison that is taken")
    if len(out) > limit:
        _fail(e, f"more than {limit} disjuncts in the normal form (max_disjuncts)")
    return out


def _product(a: list, b: list, limit: int, e) -> list:
    if len(a) * len(b) > limit:
        _fail(e, f"more than {limit} disjuncts in the normal form (max_disjuncts)")
    return [c + d for c in a for d in b]


def parse_vnnlib(text: str, *, max_disjuncts: int = DEFAULT_MAX_DISJUNCTS) -> VnnlibProperty:
    """The property written in ``text`` (VNN-LIB, the form described in this module).

    The inputs must be ``X_0 … X_{n-1}`` and the outputs ``Y_0 … Y_{m-1}``, all declared. Raises
    ``ValueError`` with the line for anything not taken, and when the normal form would have
    more than ``max_disjuncts`` disjuncts."""
    decl: dict = {}
    asserts = []
    for e in _sexprs(text):
        if not isinstance(e, list) or len(e) < 2 or isinstance(e[1], list):
            _fail(e, "a command is expected")
        cmd = e[1]
        if cmd == "declare-const" or cmd == "declare-fun":
            ok = len(e) == 4 if cmd == "declare-const" else len(e) == 5 and e[3] == [_line(e[3])]
            if not ok or isinstance(e[2], list):
                _fail(e, "declare-const NAME Real is expected")
            name, typ = e[2], e[-1]
            if typ != "Real":
                _fail(e, "only the type Real is taken")
            v = _VARIABLE.match(name)
            if v is None:
                _fail(e, "variables are named X_i (inputs) and Y_j (outputs)")
            if name in decl:
                _fail(e, "declared twice")
            decl[str(name)] = (v.group(1), int(v.group(2)))
        elif cmd == "assert":
            if len(e) != 3:
                _fail(e, "assert takes one formula")
            asserts.append(e[2])
        elif cmd in _SKIPPED:
            continue
        elif cmd in _VERSION_2:
            _fail(e, "this is version 2 of VNN-LIB; only the version 1 form is read "
                     "(declare-const X_i Real)")
        else:
            _fail(e, f"the command {cmd} is not taken")
    sizes = {}
    for letter in "XY":
        idx = sorted(i for l, i in decl.values() if l == letter)
        if idx != list(range(len(idx))):
            raise ValueError(f"VNN-LIB: the variables {letter}_i must be numbered from 0 "
                             f"without gaps, got {idx}")
        sizes[letter] = len(idx)
    n, m = sizes["X"], sizes["Y"]
    out: list = [[]]
    for a in asserts:
        out = _product(out, _dnf(a, decl, n, m, max_disjuncts), max_disjuncts, a)
    return VnnlibProperty(n, m, tuple(tuple(c) for c in out))


def read_vnnlib(path, *, max_disjuncts: int = DEFAULT_MAX_DISJUNCTS) -> VnnlibProperty:
    """The property of a VNN-LIB file (see ``parse_vnnlib``)."""
    return parse_vnnlib(Path(path).read_text(), max_disjuncts=max_disjuncts)


# ---------------------------------------------------------------------------------------------
# from a property to the data of relu-proof
# ---------------------------------------------------------------------------------------------

def vnnlib_cases(prop: VnnlibProperty) -> list[VnnlibCase]:
    """The disjuncts of ``prop`` as ``relu-proof`` states them, in order.

    An atom on one input alone narrows the box; an atom on several inputs is an input
    constraint (strict ones are taken as not strict: the input set may only grow); an atom with
    an output is kept. Raises ``ValueError`` for an input without a lower or an upper bound in a
    disjunct (the box is required)."""
    cases = []
    for i, conj in enumerate(prop.disjuncts):
        lo: list = [None] * prop.n_inputs
        hi: list = [None] * prop.n_inputs
        cons, outs = [], []
        for a in conj:
            nx = [j for j, c in enumerate(a.x_coef) if c != 0]
            if any(a.y_coef):
                outs.append(a)
            elif len(nx) == 1:
                j = nx[0]
                v = a.bound / a.x_coef[j]
                if a.x_coef[j] > 0:
                    hi[j] = v if hi[j] is None else min(hi[j], v)
                else:
                    lo[j] = v if lo[j] is None else max(lo[j], v)
            else:
                cons.append((a.x_coef, a.bound))
        for j in range(prop.n_inputs):
            for side, b in (("lower", lo), ("upper", hi)):
                if b[j] is None:
                    raise ValueError(f"VNN-LIB disjunct {i}: the input X_{j} has no {side} "
                                     "bound (a box on the inputs is required)")
        cases.append(VnnlibCase(tuple(lo), tuple(hi), tuple(cons), tuple(outs),
                                any(l > u for l, u in zip(lo, hi))))
    return cases


def vnnlib_unsafe(prop: VnnlibProperty, layers, x: Sequence):
    """The number of a disjunct of ``prop`` that the input ``x`` and the output of the network
    ``layers`` at ``x`` meet (then ``x`` is a counterexample), or ``None``. Exact arithmetic."""
    x = [Fraction(a) for a in x]
    y = relu_eval(layers, x)
    for i, conj in enumerate(prop.disjuncts):
        if all(a.holds(x, y) for a in conj):
            return i
    return None


def dense_layers(nodes: Sequence[dict]) -> list:
    """The layers ``(weights, bias)`` of a network given as the nodes that ``onnx_nodes``
    returns, when it is a chain of dense layers with a ReLU between each two and none after the
    last (the networks of ``relu-proof``). Raises ``ValueError`` otherwise."""
    layers = []
    for k, o in enumerate(nodes):
        if o.get("input", k) != k:
            raise ValueError(f"node {k}: not a chain (its input is not the previous node)")
        want = "dense" if k % 2 == 0 else "relu"
        if o["op"] != want:
            raise ValueError(f"node {k}: {o['op']} where {want} is expected (dense layers "
                             "with a ReLU between each two)")
        if want == "dense":
            layers.append(([[Fraction(w) for w in row] for row in o["weights"]],
                           [Fraction(b) for b in o["bias"]]))
    if len(nodes) % 2 == 0:
        raise ValueError("the network must end with a dense layer" if nodes
                         else "the network has no layer")
    return layers


def _any_of(case: VnnlibCase) -> list[dict]:
    """The claims of ``anyOf`` that say that the disjunct ``case`` is empty: the negated atoms. A
    disjunct without other atoms than those of its input set is empty only if that set is: the
    claim is then ``0 ≤ −1``, which no input meets."""
    if not case.atoms:
        return [{"inputs": [Fraction(0)] * len(case.input_low), "bound": Fraction(-1)}]
    out = []
    for a in case.atoms:
        cl: dict = {}
        if any(a.y_coef):
            cl["objective"] = [-c for c in a.y_coef]
        if any(a.x_coef):
            cl["inputs"] = [-c for c in a.x_coef]
        cl["bound"] = -a.bound
        if not a.strict:
            cl["strict"] = True
        out.append(cl)
    return out


def _fractions(layers) -> list:
    return [([[Fraction(w) for w in row] for row in W], [Fraction(b) for b in bias])
            for W, bias in layers]


def vnnlib_relu_proofs(prop, layers, *, max_leaves: int = 4096, lemmas: str = "none",
                       name: str | None = None) -> list[dict]:
    """A plan that proves the VNN-LIB property ``prop`` (a ``VnnlibProperty`` or its text) for
    the dense ReLU network ``layers``: the query is ``unsat``, there is no counterexample.

    The plan is a list ``{"disjunct": i, "certificate": {...}}``, one per disjunct: the
    ``relu-proof`` certificate proves that every input of the disjunct's input set makes at least
    one of its other atoms false. A disjunct whose box is empty needs no proof and has
    ``"certificate": None``. Check each certificate with the checker, and the plan against the
    property with ``vnnlib_plan_check``.

    Raises ``VnnlibCounterexample`` when an input that breaks the property is found (it is
    checked in exact arithmetic), and ``ValueError`` when neither a proof nor a counterexample
    is found within ``max_leaves`` leaves, or when the property cannot be stated (see
    ``vnnlib_cases``). ``max_leaves`` (per disjunct) and ``lemmas`` are passed to
    ``relu_proof_certificate``."""
    if isinstance(prop, str):
        prop = parse_vnnlib(prop)
    layers = _fractions(layers)
    if not layers or any(not W for W, _ in layers):
        raise ValueError("the network needs at least one layer, and no layer may be empty")
    if len(layers[0][0][0]) != prop.n_inputs or len(layers[-1][0]) != prop.n_outputs:
        raise ValueError(f"the property has {prop.n_inputs} inputs and {prop.n_outputs} "
                         f"outputs, the network {len(layers[0][0][0])} and "
                         f"{len(layers[-1][0])}")
    plan: list[dict] = []

    def tried(x):
        i = vnnlib_unsafe(prop, layers, x)
        if i is not None:
            raise VnnlibCounterexample(i, x, relu_eval(layers, x))

    for i, case in enumerate(vnnlib_cases(prop)):
        cert = None
        if not case.empty:
            lo, hi = case.input_low, case.input_high
            for x in ([(l + u) / 2 for l, u in zip(lo, hi)], lo, hi):
                tried(x)
            try:
                cert = relu_proof_certificate(
                    layers=layers, input_low=lo, input_high=hi, any_of=_any_of(case),
                    input_constraints=list(case.input_constraints) or None, lemmas=lemmas,
                    max_leaves=max_leaves,
                    name=None if name is None else f"{name}, disjunct {i}")
            except ReluCounterexample as err:
                tried(err.input)
                raise ValueError(f"VNN-LIB disjunct {i}: no proof and no counterexample found "
                                 "(an input on the edge of a strict bound)") from err
            except ValueError as err:
                raise ValueError(f"VNN-LIB disjunct {i}: {err}") from err
        plan.append({"disjunct": i, "certificate": cert})
    return plan


def vnnlib_plan_check(prop, layers, plan: Sequence[dict]) -> list[str]:
    """What is wrong in a plan of ``vnnlib_relu_proofs`` as a proof of ``prop`` for ``layers``;
    an empty list when nothing is. Exact arithmetic.

    Checked: each disjunct with a box that is not empty has a ``relu-proof`` certificate on the
    network ``layers``, with its box, its input constraints and, as ``anyOf``, its other atoms
    negated. **Not checked here**: the certificates themselves, which is the checker's work. When
    this list is empty and the checker accepts every certificate, no input and output of the
    network meet all the assertions of the property."""
    if isinstance(prop, str):
        prop = parse_vnnlib(prop)
    net = _fractions(layers)
    certs: dict = {}
    for p in plan:
        certs.setdefault(p.get("disjunct"), []).append(p.get("certificate"))

    def read(v):
        return [read_fraction(a) for a in v]

    def claim(cl, get):
        def weights(k):                 # no weights and zero weights are the same claim
            w = get(cl.get(k, []))
            return w if any(w) else []
        return (weights("objective"), weights("inputs"), get([cl["bound"]])[0],
                cl.get("strict", False) is True)

    problems: list[str] = []
    for i, case in enumerate(vnnlib_cases(prop)):
        if case.empty:
            continue
        got = certs.get(i, [])
        where = f"disjunct {i}"
        if len(got) != 1 or not isinstance(got[0], dict) or got[0].get("kind") != "relu-proof":
            problems.append(f"{where}: one relu-proof certificate is expected")
            continue
        c = got[0]
        if [([read(row) for row in L["weights"]], read(L["bias"])) for L in c["layers"]] != net:
            problems.append(f"{where}: the certificate is on another network")
        if (read(c["inputLow"]) != list(case.input_low)
                or read(c["inputHigh"]) != list(case.input_high)):
            problems.append(f"{where}: the certificate is on another box")
        if ([(read(k["a"]), read_fraction(k["b"])) for k in c.get("inputConstraints", [])]
                != [(list(a), b) for a, b in case.input_constraints]):
            problems.append(f"{where}: the input constraints are not those of the disjunct")
        if ([claim(cl, read) for cl in c.get("anyOf", [])]
                != [claim(cl, list) for cl in _any_of(case)]):
            problems.append(f"{where}: anyOf is not the negated atoms of the disjunct")
    return problems
