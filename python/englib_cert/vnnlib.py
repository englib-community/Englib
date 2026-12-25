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
disjunct, the atoms on ``x`` alone give its input set (a box, which must bound every input, cut
by the other linear constraints) and the atoms on ``y`` alone are ``g_k · y ≤ h_k``. If
multipliers ``λ_k ≥ 0`` and a margin ``m > 0`` are such that every input of the set gives
``Σ λ_k (g_k · y − h_k) ≥ m``, then no input of the set meets all the atoms (their left sides
would all be ``≤ 0``): the disjunct is empty. That inequality is one claim of ``relu-proof``,
``(−Σ λ_k g_k) · y ≤ −Σ λ_k h_k − m``, over the input set (``inputLow``, ``inputHigh``,
``inputConstraints``). When an atom with ``λ_k > 0`` is strict, ``m = 0`` is enough. With one
atom, ``λ = (1)``: the atom is false, with a margin, for every input. With several atoms, one
``λ`` may not serve the whole input set (different inputs break different atoms); the box is
then cut in pieces, each with its own ``λ`` and its own certificate.

So the result is a *plan*: for each disjunct, pieces that cover its box, each with its
multipliers and a ``relu-proof`` certificate. **What is proved**: the Lean checker proves each
certificate (every input of the piece that meets the constraints meets the claim, in exact
arithmetic). That these claims are the ones of the property (the same network, the input sets
of the disjuncts covered by the pieces, each claim a non-negative combination of the atoms) is
checked by ``vnnlib_plan_check``, in exact arithmetic but in Python, not in Lean: it is a
comparison of data, short enough to be read or redone. Together: the VNN-LIB query is
``unsat``, there is no counterexample.

**What is not proved**: the network is evaluated in exact arithmetic on the numbers of the
file, while the tools of the competition run it in floating point (see ``relu-float-gap`` for
the distance between the two); atoms that mix ``X`` and ``Y`` are read but cannot be translated
(a claim of ``relu-proof`` is on the outputs alone); only dense ReLU networks are taken.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Sequence

from ._common import read_fraction
from .neural_net import relu_eval, relu_proof_certificate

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

#: The default margin ``m`` by which a non-strict atom ``g · y ≤ h`` is shown false
#: (``g · y ≥ h + m``). Any positive number is sound; it is not a tolerance of the property. A
#: smaller margin proves properties that hold by less, with larger numbers in the certificate.
DEFAULT_MARGIN = Fraction(1, 10 ** 6)

#: The default limit on the number of disjuncts of the normal form (a conjunction of ``or``
#: multiplies them), so that a file of an unexpected shape is refused rather than expanded.
DEFAULT_MAX_DISJUNCTS = 4096

#: The default limit on the number of boxes tried for one disjunct: its box, then the halves
#: of each box that is not proved (a box that is halved counts, as do its two halves).
DEFAULT_MAX_PIECES = 64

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
    constraints ``a · x ≤ b`` (pairs ``(a, b)``), and the atoms on the output ``g · y ≤ h``
    (triples ``(g, h, strict)``). ``empty``: the box has a lower bound above an upper bound, so
    the disjunct has no input at all."""
    input_low: tuple
    input_high: tuple
    input_constraints: tuple
    output_atoms: tuple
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
    constraint; an atom on outputs alone is kept. Raises ``ValueError`` for an atom that mixes
    inputs and outputs, and for an input without a lower or an upper bound in a disjunct (the
    box is required)."""
    cases = []
    for i, conj in enumerate(prop.disjuncts):
        lo: list = [None] * prop.n_inputs
        hi: list = [None] * prop.n_inputs
        cons, outs = [], []
        for a in conj:
            nx = [j for j, c in enumerate(a.x_coef) if c != 0]
            if nx and any(a.y_coef):
                raise ValueError(f"VNN-LIB disjunct {i}: an atom mixes inputs and outputs, "
                                 "which relu-proof cannot state")
            if not nx:
                outs.append((a.y_coef, a.bound, a.strict))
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


def _dot(c, v):
    return sum((a * b for a, b in zip(c, v)), Fraction(0))


def _claim(atoms, lam, margin, m_out):
    """The claim ``(objective, bound)`` that shows ``Σ λ_k (g_k · y − h_k) ≥ m``, with ``m`` 0
    when a strict atom has a positive multiplier and ``margin`` otherwise."""
    strict = any(l > 0 and s for l, (_, _, s) in zip(lam, atoms))
    obj = [-sum((l * g[j] for l, (g, _, _) in zip(lam, atoms)), Fraction(0))
           for j in range(m_out)]
    bound = -sum((l * h for l, (_, h, _) in zip(lam, atoms)), Fraction(0))
    return obj, bound - (0 if strict else margin)


def _reported_input(message: str):
    m = re.search(r"the input (\[[^\]]*\])", message)
    return None if m is None else json.loads(m.group(1))


def vnnlib_relu_proofs(prop, layers, *, margin=DEFAULT_MARGIN,
                       max_pieces: int = DEFAULT_MAX_PIECES, max_leaves: int = 4096,
                       lemmas: str = "none", name: str | None = None) -> list[dict]:
    """A plan that proves the VNN-LIB property ``prop`` (a ``VnnlibProperty`` or its text) for
    the dense ReLU network ``layers``: the query is ``unsat``, there is no counterexample.

    The plan is a list of pieces ``{"disjunct": i, "inputLow": [...], "inputHigh": [...],
    "multipliers": [...], "certificate": {...}}``: the boxes of the pieces of disjunct ``i``
    cover its box, and the certificate (``relu-proof``) proves, for every input of the piece
    that meets the input constraints of the disjunct, ``Σ λ_k (g_k · y − h_k) ≥ m`` for the
    multipliers ``λ`` and the atoms ``g_k · y ≤ h_k`` of the disjunct, with ``m = margin``
    (``m = 0`` when a strict atom has a positive multiplier); so no input of the piece meets
    all the atoms. A disjunct whose box is empty gives one piece with ``"certificate": None``.
    For each piece the multipliers tried are each atom alone, then all atoms with weight 1;
    when none is proved the box is halved along its widest side, until ``max_pieces`` boxes
    have been tried for the disjunct (the boxes that were halved count too). Check each
    certificate with the checker, and the plan against the property with
    ``vnnlib_plan_check``.

    Raises ``VnnlibCounterexample`` when an input that breaks the property is found (it is
    checked in exact arithmetic), and ``ValueError`` when neither a proof nor a counterexample
    is found within the limits (the property may hold by less than ``margin``), or when the
    property cannot be stated (see ``vnnlib_cases``). ``max_leaves`` and ``lemmas`` are passed
    to ``relu_proof_certificate``."""
    if isinstance(prop, str):
        prop = parse_vnnlib(prop)
    margin = Fraction(margin)
    if margin <= 0:
        raise ValueError("margin must be positive")
    layers = [([[Fraction(w) for w in row] for row in W], [Fraction(b) for b in bias])
              for W, bias in layers]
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
        if case.empty:
            plan.append({"disjunct": i, "inputLow": list(case.input_low),
                         "inputHigh": list(case.input_high), "multipliers": [],
                         "certificate": None})
            continue
        atoms = case.output_atoms
        units = [[Fraction(int(j == k)) for j in range(len(atoms))] for k in range(len(atoms))]
        cands = units + ([[Fraction(1)] * len(atoms)] if len(atoms) != 1 else [])
        count = [0]

        def inside(x):
            return all(_dot(a, x) <= b for a, b in case.input_constraints)

        def piece(lo, hi):
            count[0] += 1
            if count[0] > max_pieces:
                raise ValueError(f"VNN-LIB disjunct {i}: no proof within {max_pieces} boxes "
                                 "(max_pieces); no counterexample found either")
            samples = [x for x in ([(l + u) / 2 for l, u in zip(lo, hi)], list(lo), list(hi))
                       if inside(x)]
            outs = []
            for x in samples:
                tried(x)
                outs.append(relu_eval(layers, x))
            for lam in cands:
                obj, bound = _claim(atoms, lam, margin, prop.n_outputs)
                if any(_dot(obj, y) > bound for y in outs):
                    continue
                label = None if name is None else f"{name}, disjunct {i}, piece {count[0]}"
                try:
                    cert = relu_proof_certificate(
                        layers=layers, input_low=lo, input_high=hi, objective=obj,
                        bound=bound, input_constraints=list(case.input_constraints) or None,
                        lemmas=lemmas, max_leaves=max_leaves, name=label)
                except ValueError as err:
                    x = _reported_input(str(err))
                    if x is not None:
                        for cand in ([Fraction(a) for a in x],
                                     [Fraction(a).limit_denominator(10 ** 9) for a in x]):
                            cand = [min(max(a, l), u) for a, l, u in zip(cand, lo, hi)]
                            tried(cand)
                    continue
                plan.append({"disjunct": i, "inputLow": list(lo), "inputHigh": list(hi),
                             "multipliers": lam, "certificate": cert})
                return
            j = max(range(len(lo)), key=lambda j: hi[j] - lo[j])
            if hi[j] == lo[j]:
                raise ValueError(f"VNN-LIB disjunct {i}: no proof and no counterexample found")
            mid = (lo[j] + hi[j]) / 2
            piece(lo, hi[:j] + [mid] + hi[j + 1:])
            piece(lo[:j] + [mid] + lo[j + 1:], hi)

        piece(list(case.input_low), list(case.input_high))
    return plan


def _covered(lo, hi, boxes) -> bool:
    """Whether the box ``[lo, hi]`` lies in the union of ``boxes`` (pairs of corners)."""
    for bl, bh in boxes:
        if all(a <= l and u <= b for a, b, l, u in zip(bl, bh, lo, hi)):
            return True
    for bl, bh in boxes:
        for j in range(len(lo)):
            for c in (bl[j], bh[j]):
                if lo[j] < c < hi[j]:
                    return (_covered(lo, hi[:j] + [c] + hi[j + 1:], boxes)
                            and _covered(lo[:j] + [c] + lo[j + 1:], hi, boxes))
    return False


def vnnlib_plan_check(prop, layers, plan: Sequence[dict]) -> list[str]:
    """What is wrong in a plan of ``vnnlib_relu_proofs`` as a proof of ``prop`` for ``layers``;
    an empty list when nothing is. Exact arithmetic.

    Checked: every certificate is a ``relu-proof`` on the network ``layers``, with the box of
    its piece, the input constraints of its disjunct and one claim; the multipliers are
    non-negative and the claim is at least as strong as ``Σ λ_k (g_k · y − h_k) ≥ 0``, strictly
    stronger unless a strict atom has a positive multiplier; the pieces of each disjunct cover
    its box. **Not checked here**: the certificates themselves, which is the checker's work.
    When this list is empty and the checker accepts every certificate, no input and output of
    the network meet all the assertions of the property."""
    if isinstance(prop, str):
        prop = parse_vnnlib(prop)
    net = [([[Fraction(w) for w in row] for row in W], [Fraction(b) for b in bias])
           for W, bias in layers]
    problems: list[str] = []
    for i, case in enumerate(vnnlib_cases(prop)):
        if case.empty:
            continue
        boxes = []
        cons = [([Fraction(a) for a in row], b) for row, b in case.input_constraints]
        for p in plan:
            if p.get("disjunct") != i:
                continue
            c = p.get("certificate")
            where = f"disjunct {i}, piece {len(boxes)}"
            lo = [Fraction(a) for a in p["inputLow"]]
            hi = [Fraction(a) for a in p["inputHigh"]]
            boxes.append((lo, hi))
            lam = [Fraction(a) for a in p["multipliers"]]
            if not isinstance(c, dict) or c.get("kind") != "relu-proof":
                problems.append(f"{where}: no relu-proof certificate")
                continue
            got = [([[read_fraction(w) for w in row] for row in L["weights"]],
                    [read_fraction(b) for b in L["bias"]]) for L in c["layers"]]
            if got != net:
                problems.append(f"{where}: the certificate is on another network")
            if ([read_fraction(a) for a in c["inputLow"]] != lo
                    or [read_fraction(a) for a in c["inputHigh"]] != hi):
                problems.append(f"{where}: the certificate is on another box")
            ccons = [([read_fraction(a) for a in k["a"]], read_fraction(k["b"]))
                     for k in c.get("inputConstraints", [])]
            if ccons != cons:
                problems.append(f"{where}: the input constraints are not those of the disjunct")
            if "objective" not in c or c.get("claims"):
                problems.append(f"{where}: one claim (objective, bound) is expected")
                continue
            if len(lam) != len(case.output_atoms) or any(l < 0 for l in lam):
                problems.append(f"{where}: one non-negative multiplier per atom is expected")
                continue
            obj, bound = _claim(case.output_atoms, lam, Fraction(0), prop.n_outputs)
            strict = any(l > 0 and s for l, (_, _, s) in zip(lam, case.output_atoms))
            cobj = [read_fraction(a) for a in c["objective"]]
            cb = read_fraction(c["bound"])
            if cobj != obj:
                problems.append(f"{where}: the objective is not the combination of the atoms")
            elif not (cb <= bound if strict else cb < bound):
                problems.append(f"{where}: the bound does not exclude the atoms")
        if not _covered(list(case.input_low), list(case.input_high), boxes):
            problems.append(f"disjunct {i}: the pieces do not cover its box")
    return problems
