# VNN-LIB properties as certificates

[VNN-LIB](https://www.vnnlib.org) is the property format of the neural-network verification
competition (its first years are described in [arXiv:2301.05815](https://arxiv.org/abs/2301.05815)):
the network is an ONNX file, the property a text file in a subset of SMT-LIB. The Python module
`englib_cert.vnnlib` reads such a file and, for a dense ReLU network, produces
[`relu-proof`](kinds/relu-proof.md) certificates that together prove the property. No new kind
is needed and nothing is added to the checker.

## The format that is read

The form of the competition benchmarks (names as in version 1 of the standard, flattened): the
inputs `X_0, X_1, …` and the outputs `Y_0, Y_1, …` of the flattened network are real constants,
and each `assert` is a formula built with `and` and `or` from comparisons of linear terms.

```smt2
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
```

The file describes the **counterexamples**: an input `x` with output `y = N(x)` that meets every
assertion. A verifier answers `sat` with such an input, or `unsat`: there is none, and the
property holds. The usual shape is a box on `X` and a disjunction of conjunctions on `Y`, the
unsafe set.

**Check which way your file is written.** This is the convention of the competition, whose
report encodes a problem as "a constraint set describing an adversarial example"
(arXiv:2301.05815, section 2). The document of version 1 of the standard, on the contrary, writes
in its examples the outputs that are *wanted* (its postcondition "defines the safe zone"). Read
here, such a file gets the opposite answer: `unsat` would mean that no input gives the wanted
outputs. The two cannot be told apart from the text of the file, so the reader cannot warn:
negate the condition on the outputs first.

| Read | Refused, with the line |
|---|---|
| comments, `;` to the end of the line | `not`, `=>`, `let`, `ite`, quantifiers |
| `declare-const X_i Real`, `declare-fun X_i () Real`, also `Y_j`, from 0 | other types, other names |
| `assert` with `and`, `or`, `true`, `false` | other commands (`define-fun`, …) |
| `<=`, `>=`, `<`, `>`, `=`, with two or more terms (chained) | products of variables |
| terms with `+`, `-`, `*` by a constant, `/` by a constant | division by a variable, `exp`, … |
| decimals, optional exponent, read exactly (`0.1` is 1/10) | version 2 (`declare-network`, …) |

`set-logic`, `set-info`, `set-option`, `check-sat`, `get-model` and `exit` are skipped. The
reader is a small s-expression parser in the module itself; no other package is needed.

## From a property to `relu-proof`

The formula is put in disjunctive normal form: the counterexamples are the union of the
*disjuncts*, each a conjunction of atoms `a · x + g · y ≤ b` (or `<`). **The property holds when
every disjunct is empty.** For one disjunct:

- an atom on one input narrows the box (`inputLow`, `inputHigh`; every input needs both bounds);
- an atom on several inputs is a linear constraint (`inputConstraints`);
- every other atom, on the outputs or on inputs and outputs together, is negated and becomes a
  claim of `anyOf`: `−a · x − g · y < −b` (`≤` when the atom is strict).

An input of this set is a counterexample when it meets all the other atoms, so the disjunct is
empty exactly when **every input of the set meets at least one of the claims of `anyOf`**: that is
what the certificate proves, one certificate per disjunct. There is no margin, and nothing is lost
in the translation. (A strict bound on the inputs is taken as not strict, which can only add
inputs.) A disjunct without other atoms is empty only if its input set is; the claim is then
`0 ≤ −1`, which no input meets.

The search may still stop without an answer, after `max_leaves` leaves or when the floating-point
linear programs do not give multipliers that the exact check accepts, as can happen when the
property holds by almost nothing. The producer then says so; it never reports a property as proved
or refuted without the certificates or the counterexample.

## What is proved, and by whom

`vnnlib_relu_proofs(property, layers)` returns a *plan*: a list `{"disjunct", "certificate"}`, one
per disjunct.

1. **The Lean checker** proves each certificate: every input of the box that meets the constraints
   meets at least one of the claims, in exact arithmetic (theorem
   `Cert.VerifiedReluProof.holds_any`).
2. **`vnnlib_plan_check(property, layers, plan)`** compares, in Python, the data of the
   certificates with the property: the same network, and for each disjunct its box, its
   constraints and its negated atoms. Reading the file and its normal form are Python too. This part
   is not proved in Lean; it holds no reasoning about the network, and what each certificate claims
   can be read in it.

Both together: **the VNN-LIB query is `unsat`; no input and output of the network meet all the
assertions.** When the property is false, `vnnlib_relu_proofs` raises `VnnlibCounterexample`
with an input, checked in exact arithmetic against the property (`vnnlib_unsafe`).

**What is not proved.** The network is evaluated in exact arithmetic on the numbers of the
files, while the tools of the competition run it in floating point: a property that holds by
less than the rounding may get a different answer there (see
[`relu-float-gap`](kinds/relu-float-gap.md) for the distance between the two). Only dense ReLU
networks are taken.

## Use

```python
from englib_cert import check, onnx_nodes
from englib_cert.vnnlib import (dense_layers, read_vnnlib, vnnlib_plan_check,
                                vnnlib_relu_proofs)

layers = dense_layers(onnx_nodes("net.onnx")[0])   # or a list of (weights, bias)
prop = read_vnnlib("prop.vnnlib")
plan = vnnlib_relu_proofs(prop, layers)            # raises VnnlibCounterexample if false
assert not vnnlib_plan_check(prop, layers, plan)
assert all(r.ok for r in check([p["certificate"] for p in plan if p["certificate"]]))
```

`dense_layers` takes the nodes that the ONNX reader returns when they are a chain of dense
layers with a ReLU between each two. A disjunct whose box is empty (a lower bound above an upper
bound) needs no proof and has `"certificate": None`.

Example: `examples/python/vnnlib_property.py` (a property that holds, with a disjunct of two
atoms of which neither is false everywhere, and the same property on a wider box, refuted by a counterexample).
Tests of the reader: `python/tests/test_vnnlib.py`.
