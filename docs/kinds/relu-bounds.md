# Neural networks: output bounds over a box of inputs

| `kind` | Claim |
|---|---|
| `"relu-bounds"` | every input in a box gives outputs of a feed-forward ReLU network within the claimed bounds |

A trained network used as a surrogate (of a CFD code, a material law, a controller) can be
checked like any other function. The network is a list of affine layers `x ↦ W x + b`, with the
rectified linear unit `max(0, ·)` between them and none after the last; input normalisation must
be folded into the first layer. The checker propagates intervals through the network (each row
takes its least value at the lower end of the inputs with positive weights and at the upper end
of the others) on each cell of the input box split `splits[j]` times along input `j`, and
compares with `outputLow` and `outputHigh`. Theorem `Cert.VerifiedReluBounds.mem`: **every input
in the box gives outputs within the claimed bounds**.

With `training` (the training inputs), an input box that goes outside their range, one
coordinate at a time, is refused: a network is not validated there. As for every range of
validity in Englib, a combination of usual values that the training never saw is not detected.

```json
{ "kind": "relu-bounds",
  "layers": [ { "weights": [[{"num": 1, "den": 1}], [{"num": 1, "den": 1}]],
                "bias": [{"num": 0, "den": 1}, {"num": -4, "den": 1}] },
              { "weights": [[{"num": 11, "den": 100}, {"num": -1, "den": 200}]],
                "bias": [{"num": 1, "den": 5}] } ],
  "inputLow": [{"num": 0, "den": 1}], "inputHigh": [{"num": 8, "den": 1}], "splits": [8],
  "outputLow": [{"num": 0, "den": 1}], "outputHigh": [{"num": 11, "den": 10}] }
```

Weights stored as floating-point numbers are fractions with a power of two below; the Python
producer `relu_bounds_certificate` takes them exactly. Interval propagation is sound but loose:
a finer split tightens it, at one propagation per cell (the product of `splits`).

**What it does not prove**: the network in exact arithmetic is checked, while inference in
floating point rounds at every operation (leave a margin); the weights are those given; whether
the network is an accurate model of anything is a validation question
([`area-metric`](area-metric.md) compares predictions with data).

Schema: [`schemas/relu-bounds.schema.json`](../../schemas/relu-bounds.schema.json);
authoritative definitions: `Englib/Core/NeuralNet.lean`, `Englib/Cert/Core/NeuralNet.lean`.

Slides on machine learning in Englib: [text version](https://englib-community.github.io/Englib/slides/ml-validation.html)
and [PDF](https://englib-community.github.io/Englib/slides/ml-validation.pdf).
