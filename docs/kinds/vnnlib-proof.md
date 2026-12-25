# Neural networks: a VNN-LIB property

| `kind` | Claim |
|---|---|
| `"vnnlib-proof"` | no input of a feed-forward ReLU network, with the output it gives, meets all the assertions of a VNN-LIB file (the query is `unsat`) |

[VNN-LIB](https://www.vnnlib.org) is the property format of the neural-network verification
competition ([arXiv:2301.05815](https://arxiv.org/abs/2301.05815)). The certificate holds the text of
the file itself, the network, and a proof. **The checker reads the text**, so nothing between the
file and the result has to be believed: not the verifier, and not a translation of the property.

```json
{ "kind": "vnnlib-proof",
  "property": "(declare-const X_0 Real)\n(declare-const Y_0 Real)\n(assert ...)",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "proofs": [ [ {"split": [0, 1]}, {"leaf": [...]}, {"leaf": [...]} ], ... ] }
```

The form that is read, and what is refused, are on the page [VNN-LIB properties](../vnnlib.md). The
network is a list of affine layers with ReLU between them, as in [`relu-proof`](relu-proof.md).

**The proof.** The checker puts the assertions in disjunctive normal form: a counterexample meets all
the atoms `a · x + g · y ≤ b` (or `<`) of one of the *disjuncts*. `proofs` gives, in the order of the
disjuncts, why each is impossible:

- the atoms on one input bound it (each input needs a lower and an upper bound in each disjunct), and
  those on several inputs are constraints, numbered in order for the fact `[4, 0, i]`;
- the other atoms, numbered in order, cannot all hold: a tree of splits, lemmas and leaves as in
  `relu-proof` with `anyOf`, in which the fact `[5, 0, i]` says that atom `i` holds,
  `b − a · x − g · y ≥ 0`;
- when the box is empty (a lower bound above an upper bound), the list `[]` is enough.

The order of the disjuncts is that of the text: those of an `or` one after the other, and for a
conjunction every choice, the last one changing fastest. A comparison without variables is decided at
once. More than 4096 disjuncts are refused.

**What is proved.** Theorem `Cert.VerifiedVnnlib.unsat`: for every input `x` of the network, not every
assertion holds of `x` and the network's output. The meaning of an assertion is
`Vnnlib.Formula.Holds`, a few lines to read; the linear forms, the normal form, the box, the
constraints and the negated atoms are all proved from it (`Vnnlib.unsat_sound`).

**What it does not prove**: that the assertions describe the counterexamples and not the outputs that
are wanted (see [Check which way your file is written](../vnnlib.md#the-format-that-is-read)); that
the text is the file meant (it is in the certificate, to compare); that the weights are those of the deployed
network; and anything about inference in floating point, which rounds: the network is evaluated in
exact arithmetic, on inputs that are fractions. That the text is read as VNN-LIB means it is the
checker's reader (`Cert.parseVnnlib`), tested and not proved, like the reader of JSON.

Python: `vnnlib_proof_certificate(text, layers)` searches for the proof, and raises
`VnnlibCounterexample`, with the input, when the property is false. `vnnlib_proof_from_aptp` starts from
the case tree that another verifier wrote
([proofs from other verifiers](../vnnlib.md#proofs-from-other-verifiers)).

Schema: [`schemas/vnnlib-proof.schema.json`](../../schemas/vnnlib-proof.schema.json); authoritative
definitions: `Englib/Core/NeuralNet/Vnnlib/Defs.lean`, `Englib/Core/NeuralNet/Vnnlib.lean`,
`Englib/Cert/Core/NeuralNetVnnlib.lean`.
