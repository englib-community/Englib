# Neural networks: a property proved by case splits on neurons

| `kind` | Claim |
|---|---|
| `"relu-proof"` | every input in a box gives an output `y` of a feed-forward ReLU network with `objective · y ≤ bound`, proved by case splits on neurons and Farkas multipliers |

Interval propagation ([`relu-bounds`](relu-bounds.md)) is sound but loose, and may never prove a
property that holds. Search-based verifiers such as Reluplex (Katz, Barrett, Dill, Julian and
Kochenderfer, CAV 2017) and Marabou are complete: they split the cases of the neurons
(`max(0, z)` is `z` when `z ≥ 0`, active, and `0` when `z ≤ 0`, inactive) until a linear
argument works in each case. Isac, Barrett, Zhang and Katz (FMCAD 2022) showed how such a
verifier can write down its proof: a tree of case splits, with a Farkas vector at each leaf.
This kind checks a proof of that shape. The verifier is not trusted.

The network is a list of affine layers `x ↦ W x + b`, with ReLU between them and none after the
last, as for `relu-bounds`. The variables are the inputs of each layer and the outputs `z` of
its affine map; `a = max(0, z)` is the input of the next layer. Each variable lies in an
interval: the input box, interval propagation over the whole box, narrowed on a path of the tree
by the phases chosen (an active neuron has `z ≥ 0`, an inactive one `z ≤ 0` and `a = 0`). A leaf
lists multipliers `m` of facts that hold there:

| `fact` | Fact | Multiplier |
|---|---|---|
| `[0, ℓ, j]` | output `j` of layer `ℓ`: `z = W x + b` | any sign |
| `[1, ℓ, j]` | `a ≥ z` | `m ≥ 0` |
| `[2, ℓ, j]` | the triangle `a ≤ u (z − l) / (u − l)`, for `l < 0 < u` (the interval of `z`) | `m ≥ 0` |
| `[3, ℓ, j]` | `a = z`, for an active neuron (split so, or with `l ≥ 0`) | any sign |

The checker forms `(bound − objective · y) − Σ m · fact`, a linear form in the variables, and
bounds it from below over their intervals (each coefficient takes the end of the interval that
makes it least). If that is at least 0 for every leaf, then `objective · y ≤ bound` for every
input in the box. That is Lemma 2 of Isac et al.: a Farkas vector for a linear program whose
variables are bounded. Theorem `Cert.VerifiedReluProof.holds`: **every input in the box gives
`objective · y ≤ bound`**. Any multipliers are sound, so a producer may compute them in floating
point (the Python producer rounds the dual values of a linear program to fractions); only their
quality depends on it.

```json
{ "kind": "relu-proof",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...],
  "objective": [{"num": 1, "den": 1}], "bound": {"num": 1, "den": 50},
  "nodes": [ {"split": [1, 5]},
             {"leaf": [{"fact": [0, 0, 0], "m": {"num": 3, "den": 7}}, ...]},
             {"leaf": [...]} ] }
```

`nodes` lists the tree in preorder: a split on neuron `j` of layer `ℓ` (`"split": [ℓ, j]`, a
hidden neuron) is followed by the subtree of its inactive case, then that of its active case.
A lower bound `objective · y ≥ L` is the claim `(−objective) · y ≤ −L`; a property of several
outputs needs one certificate per linear claim. The Python producer `relu_proof_certificate`
searches for the tree: it solves a linear program at each node, keeps its dual values as a leaf
when the checker's computation accepts them, and otherwise splits the neuron whose ReLU the
solution violates most. When every neuron is split and the claim still fails, it reports an
input that breaks it.

**What it does not prove**: the network in exact arithmetic is checked, while inference in
floating point rounds at every operation (leave a margin); the weights are those given; the
intervals of the neurons that are not split come from interval propagation over the whole box,
so a deep network may need many splits (a lemma mechanism, as in Isac et al., is not supported);
whether the network is an accurate model of anything is a validation question.

Schema: [`schemas/relu-proof.schema.json`](../../schemas/relu-proof.schema.json);
authoritative definitions: `Englib/Core/NeuralNet/Farkas/Defs.lean`,
`Englib/Core/NeuralNet/Farkas.lean`, `Englib/Cert/Core/NeuralNetProof.lean`.
