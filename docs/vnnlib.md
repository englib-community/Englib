# VNN-LIB properties as certificates

[VNN-LIB](https://www.vnnlib.org) is a text format for properties of neural networks. It is the format of the competition
of neural-network verifiers ([arXiv:2301.05815](https://arxiv.org/abs/2301.05815) describes its first years). The network
is an ONNX file, and the property is a text file. This page is for people who already have such files. If you start with
your own network in Python, the [machine-learning guide](machine-learning.md) is the better way.

**Two kinds of certificate** take a property:

| | [`onnx-vnnlib-proof`](kinds/onnx-vnnlib-proof.md) | [`vnnlib-proof`](kinds/vnnlib-proof.md), on this page |
|---|---|---|
| The network | the ONNX file itself, read by the checker | dense layers with ReLU; the weights are in the certificate |
| Layers | convolutions, residual connections, poolings and more | dense and ReLU only |
| VNN-LIB | versions 1 and 2.0, one or several networks | version 1 |
| The proof | backward bounds and case splits | the same, and multipliers |
| In Python | `englib.vnnlib("network.onnx", "property.vnnlib")` | `vnnlib_proof_certificate`, [below](#use) |

**Take the first one**, unless you need multipliers or a certificate without other files. Both need release 0.9.5 or later. The rest of this page describes
the form of version 1 that both of them read, and the search for `vnnlib-proof`.

[The format that is read](#the-format-that-is-read) · [From a property to a proof](#from-a-property-to-a-proof) ·
[What is proved, and by whom](#what-is-proved-and-by-whom) · [Use](#use) ·
[Proofs from other verifiers](#proofs-from-other-verifiers)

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
| decimals, optional exponent, read exactly (`0.1` is 1/10) | version 2 (`declare-network`, …; `onnx-vnnlib-proof` reads it) |

`set-logic`, `set-info`, `set-option`, `check-sat`, `get-model` and `exit` are skipped. The
reader is a small s-expression parser in the module itself; no other package is needed.

## From a property to a proof

The assertions are put in disjunctive normal form: the counterexamples are the union of the
*disjuncts*, each a conjunction of atoms `a · x + g · y ≤ b` (or `<`). **The property holds when
every disjunct is empty.** For one disjunct:

- an atom on one input narrows the box (every input needs both bounds);
- an atom on several inputs is a linear constraint;
- every other atom, on the outputs or on inputs and outputs together, must be false for at least one
  of them at each input of that set.

That last part is what [`relu-proof`](kinds/relu-proof.md) proves with `anyOf`, and a `vnnlib-proof`
certificate holds one such proof per disjunct, with no margin. One thing is lost in the translation: a
strict bound on the inputs is taken as not strict, which can only add inputs, so a property that
fails only on an edge that such a bound excludes gets no proof.

The search may stop without an answer, after `max_leaves` leaves or when the floating-point linear
programs do not give multipliers that the exact check accepts, as can happen when the property holds
by almost nothing. It then says so; it never reports a property as proved or refuted without the
certificate or the counterexample.

## What is proved, and by whom

The Lean checker reads the text and checks the proof; theorem `Cert.VerifiedVnnlib.unsat`: **no input
and output of the network meet all the assertions**. The step from the assertions as written to the
box, the constraints and the claims of each disjunct is part of that theorem. The Python module is
not trusted: a mistake in it gives a certificate that is refused.

**What is not proved.** The network is evaluated in exact arithmetic on the numbers of the
files, while the tools of the competition run it in floating point: a property that holds by
less than the rounding may get a different answer there (see
[`relu-float-gap`](kinds/relu-float-gap.md) for the distance between the two). Only dense ReLU
networks are taken. The layers are those in the certificate: that they are those of an ONNX file is
the ONNX reader's work, in Python. With [`onnx-vnnlib-proof`](kinds/onnx-vnnlib-proof.md) the checker
reads the ONNX file itself.

## Use

```python
from pathlib import Path
from englib_cert import check, onnx_nodes
from englib_cert.vnnlib import dense_layers, vnnlib_proof_certificate

layers = dense_layers(onnx_nodes("net.onnx")[0])   # or a list of (weights, bias)
text = Path("prop.vnnlib").read_text()
cert = vnnlib_proof_certificate(text, layers)      # raises VnnlibCounterexample if false
result = check([cert])[0]
assert result.verdict == "unsat"
```

`dense_layers` takes the nodes that the ONNX reader returns when they are a chain of dense
layers with a ReLU between each two.

## Proofs from other verifiers

Some verifiers can write how they divided the problem. `englib_cert.aptp` reads one such format, the
*activation pattern tree proof* (APTP; Duong and Nguyen, "Generating and Checking DNN Verification
Proofs", NeurIPS 2025, [PDF](https://roars.dev/pubs/duong2025generating.pdf)): a text file, in the
syntax of VNN-LIB, that lists the leaves of a tree, each by the signs of some neurons or by a box of
inputs.

```python
from englib_cert import vnnlib_proof_from_aptp

cert = vnnlib_proof_from_aptp(text, layers, [Path(p).read_text() for p in proof_files])
```

**Nothing in the file is trusted.** It has no bounds and no multipliers, so it only suggests where to
split; the multipliers are found again here, and a leaf that is not proved is split further. A
wrong or incomplete file costs time and never gives a wrong answer.

**How much it helps** the search by linear programs (`search="lp"`), the only one that follows it, measured
with the public verifier NeuralSAT on trained networks (2 and 4
hidden layers of 32 or 50 neurons; 5 or 64 inputs; at most 900 s each):

| Splits in the file | Properties | Both searches ended | Leaves without the file | Leaves with it |
|---|---|---|---|---|
| on neurons | 21 | 15 | 5919 | 5138 |
| on inputs | 10 | 9 | 6206 | 15208 |

The checker accepted every certificate that was made. With neuron splits there were 13 % fewer leaves, one
property was proved only without the file, and none only with it. Splits on inputs made the
proofs longer. The verifier closed its leaves with tighter bounds than a linear program over the
intervals of one propagation, and the file does not say which: 2 to 40 leaves there became 10 to 1145
here.

That is why the search now uses tighter bounds itself. By default, backward bounds are tried first
([how they work](kinds/relu-proof.md)), and they prove all the 68 properties of this test, where the linear
programs proved 54, with fewer leaves than the best of the two columns above. A file of another verifier
helps only where they do not succeed.

Example: `examples/python/vnnlib_property.py` (a property that holds, with a disjunct of two
atoms of which neither is false everywhere, and the same property on a wider box, refuted by a
counterexample). Tests of the Python reader: `python/tests/test_vnnlib.py`; of the checker's:
`Tests/VnnlibProof.lean`.
