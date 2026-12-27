# Network graphs: monotonicity and Lipschitz bounds over a box

| `kind` | Claim |
|---|---|
| `"net-graph-slopes"` | over a box of inputs, outputs of a network graph grow or fall with given inputs, and change by at most claimed Lipschitz bounds |

A surrogate model often has to respect trends its physics demands. Heat loss grows with the
difference of temperature; a price falls with a discount; a dose response does not fall as the
dose grows. A network that breaks such a trend somewhere in its range can mislead an optimiser
or a design. A Lipschitz bound says how far its outputs move when the inputs do, which bounds
the effect of measurement errors anywhere in the box.

```json
{ "kind": "net-graph-slopes",
  "nodes": [ { "op": "dense", "weights": [[...], ...], "bias": [...] }, { "op": "tanh" },
             { "op": "dense", ... }, { "op": "relu" }, { "op": "dense", ... } ],
  "inputLow": [0, 0, 0], "inputHigh": [1, 1, 1],
  "lipschitz": [["3.577637", "2.702149", "5.192139"]],
  "monotone": [ { "output": 0, "input": 0, "direction": "increasing" },
                { "output": 0, "input": 2, "direction": "decreasing" } ] }
```

The nodes are those of [`net-graph-bounds`](net-graph-bounds.md), except softmax. At least one
of `lipschitz` (one row per output, one entry per input) and `monotone` is needed.

**What the checker computes.** It propagates the boxes of all the nodes and intervals for
their **slopes** (difference quotients) with respect to each input
(`Englib/Core/NeuralNet/Slope.lean`):
- an affine map combines the slope intervals of its inputs by the sign of each weight;
- a sum adds them;
- ReLU multiplies them by 1 where its box is at least 0, by 0 where it is at most 0, else by
  `[0, 1]`; leaky ReLU likewise with its slope `a`, any fraction (`a` instead of 0, and the
  interval between `a` and 1 where the box contains 0);
- the sigmoid multiplies them by `[0, 1/4]` and tanh by `[0, 1]` (mean value theorem);
- a product `x y` adds the slopes of `x` times the interval of `y` and the slopes of `y` times that of `x`;
  `square`, `exp` and `reciprocal` multiply them by the slopes of the function over its interval, `sin` and
  `cos` by `[−1, 1]`;
- max pooling takes the least and greatest over each group.

For any two inputs `x`, `y` of the box, each output then changes by `Σ_j s_j (y_j − x_j)` with
every `s_j` in its interval. It checks:
- `lipschitz[k][j]` ≥ the greatest `|s_j|` of output `k`;
- `"increasing"`: the least slope at least 0; `"decreasing"`: the greatest at most 0.

The slopes hold over the whole box at once (there is no `splits`). A smaller box gives tighter
slopes.

**What it proves**:
- `Cert.VerifiedSlopes.lipschitz`: **for any real inputs `x`, `y` of the box,
  `|f_k(y) − f_k(x)| ≤ Σ_j lipschitz[k][j] |y_j − x_j|`**;
- `Cert.VerifiedSlopes.monotone`: **for inputs equal except input `j`, with `x_j ≤ y_j`,
  output `k` does not decrease (increasing) or does not increase (decreasing)**.

Both hold for the network's value over the real numbers. The proofs are in
`Englib/Core/NeuralNet/Slope.lean` and `Englib/Cert/Core/NeuralNetSlopes/Meaning.lean`.

**What it does not prove**:
- rounding: a network run in floating point may break monotonicity by a rounding error;
- anything outside the box;
- that the trends are the right ones: the certificate shows the network has them, not that the
  physics does.

A refused claim may be true but not shown by interval slopes, which widen through many layers.

**From ONNX.** `onnx_nodes` in `python/englib_cert/onnx_net.py` reads an ONNX file into these
nodes, with no `onnx` package. It takes inference graphs of the usual layers: `Gemm`, `MatMul`,
`Conv`, `BatchNormalization`, the activations, `Add`, `MaxPool` and `Flatten`. Its float
weights become exact fractions, except the batch normalisation's factor, computed in binary64.
Anything else is refused by name. Example: `examples/python/onnx_import.py`.

**Producer.** `graph_slopes` and `net_graph_slopes_certificate` in
`python/englib_cert/neural_net.py`. Example: `examples/python/monotone_surrogate.py`. Schema:
[`schemas/net-graph-slopes.schema.json`](../../schemas/net-graph-slopes.schema.json).

**Inputs refused**: no claim at all.
