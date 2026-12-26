# Network graphs (convolutions, residual connections, pooling): output bounds over a box

| `kind` | Claim |
|---|---|
| `"net-graph-bounds"` | every input in a box gives outputs of a network graph within the claimed bounds |

`relu-bounds` takes a chain of dense layers with ReLU between them. Networks in use have more
in them: convolutions, batch normalisations, residual connections, max pooling, leaky ReLUs,
sigmoids, tanh and softmax; attention multiplies two of its own values, and models of physics have
products, squares, sines and cosines.
This kind takes a network as a list of operations, each reading earlier nodes.

```json
{ "kind": "net-graph-bounds",
  "nodes": [ { "op": "conv2d", "channels": 1, "height": 6, "width": 6,
               "kernel": [[[["1/4", ...], ...]], ...], "bias": [...], "padding": [1, 1] },
             { "op": "scale", "channels": 2, "scale": ["5/4", "3/4"], "shift": [...] },
             { "op": "relu" },
             { "op": "conv2d", "channels": 2, ... },
             { "op": "add", "inputs": [3, 4] },
             { "op": "relu" },
             { "op": "maxpool2d", "channels": 2, "height": 6, "width": 6, "size": [2, 2] },
             { "op": "dense", "weights": [[...], ...], "bias": [0, 0] },
             { "op": "dense", "weights": [[1, -1]], "bias": [0] } ],
  "inputLow": [...], "inputHigh": [...], "outputLow": [0], "outputHigh": ["..."] }
```

**Nodes.** Node 0 is the input. Node `k + 1` is the output of `nodes[k]`, which reads node
`input` (by default the node just before it). The output of the network is the last node.

| `op` | Fields | Output |
|---|---|---|
| `dense` | `weights`, `bias` | `W x + b` |
| `sparse` | `rows` of `[index, weight]`, `bias` | the same, with sparse rows |
| `conv2d` | `channels`, `height`, `width`, `kernel[o][c][i][j]`, `bias[o]`, `stride`, `padding` | a 2-D convolution (cross-correlation, as in deep-learning libraries), zero padding |
| `scale` | `channels`, `scale`, `shift` | `scale_c x + shift_c` in each channel: a batch normalisation at inference |
| `relu` | | `max(0, x)` |
| `leakyRelu` | `slope`: any fraction | `x`, or `slope · x` below 0 (`slope = −1` gives `\|x\|`) |
| `add` | `inputs`: two nodes of the same size | their sum: a residual connection |
| `maxpool2d` | `channels`, `height`, `width`, `size`, `stride` (default `size`) | the maximum over each window, no padding |
| `maxpool` | `groups`: lists of indices of the input, each nonempty | output `k` is the maximum of the entries `groups[k]`: pooling of any shape (1-D, 3-D, overlapping, padded by repeating an index) or the maximum of several entries |
| `globalMaxPool` | `channels` (dividing the size of the input) | the maximum of each of `channels` equal blocks |
| `sigmoid` | | `1 / (1 + e^(−x))` |
| `tanh` | | `tanh x` |
| `softmax` | `row` (optional): the length of the rows | `e^(x_i) / Σ_j e^(x_j)` over the whole vector (probabilities), or over each row of `row` entries (the scores of an attention) |
| `mul` | `inputs`: two nodes of the same size | the products of their entries, one by one |
| `square` | | `x²`, with tighter bounds than `mul` of a node with itself |
| `exp` | | `e^x` |
| `reciprocal` | | `1 / x`; refused where the interval of an input holds 0 |
| `sin`, `cos` | | the sine and cosine, in radians |

**A matrix product** `C = A B` of two nodes is a `sparse` node that copies the entries of `A`, one that
copies those of `B`, a `mul`, and a `sparse` node that sums the products. `matmul_nodes` in the Python
package writes these four nodes. A quotient is a `reciprocal` and a `mul`, and a power is a product of
squares.

Images are stored channel first, then rows, then columns (entry `(c · height + y) · width + x`).
A property of the outputs is one more `dense` node, such as a margin `y₀ − y₁` between two
class scores. Its bounds are the property's: a margin above 0 over a box around an image shows
that no image in the box changes the class. After a softmax, a lower bound above 1/2 on one
probability does the same.

**What the checker computes.** It expands `dense`, `sparse`, `conv2d` and `scale` into sparse
affine maps and `maxpool2d`, `globalMaxPool` into groups of indices (`Cert.conv2dRows`,
`Cert.pool2dGroups`, `Cert.globalGroups`, `Cert.scaleRows`). Then it propagates boxes through
the graph (interval bound propagation), on each cell of an optional split of the input box
(`splits`). An affine map is bounded by the sign of each weight. ReLU, max pooling, the sigmoid, tanh and the leaky ReLU of slope at least 0
(also above 1) are monotone in each input, so their bounds come from the ends. The leaky ReLU
of a negative slope is not monotone: its least value over `[l, u]` is `l` if `l ≥ 0`,
`slope · u` if `u ≤ 0`, else 0 (at its kink); its greatest is at one of the ends
(`NeuralNet.leaky_mem`). Softmax entry `i` is `1 / (1 + e^(−x_i) Σ_{j ≠ i}
e^(x_j))`: it grows with `x_i` and falls with the others, so each bound takes `x_i` at one end
and the others at the other. A product is bounded by its values at the four corners, a square at the
ends and at 0, the exponential and the reciprocal at the ends. The sine and cosine are bounded on 8
equal cells, each from the value and the derivative at its middle (`Englib/Core/NeuralNet/TrigLine.lean`):
the range is off by about the square of the length of the interval over 512, so split a long one.

`e^x` is enclosed by `Englib.Core.Elementary.Exp`: 20 Taylor terms with a bound on the rest,
on a grid of `10⁻¹⁵`, its argument first rounded outward to that grid. `tanh x` is bounded as
`2 σ(2x) − 1` (`NeuralNet.tanh_eq` proves the identity).

The work grows linearly with the number of weights and cells: a convolution costs its kernel
size per output, not a dense matrix.

**What it proves**:
- `Cert.VerifiedGraphNet.mem`: **every input in the box gives outputs within the claimed
  bounds**, for the expanded graph with its value over the real numbers (`GOp.evalR`, with
  `Real.exp` and `Real.tanh`). The input is rational; without splits,
  `NeuralNet.gEval_mem_gBounds` covers every real input of the box.

The proofs are in `Englib/Core/NeuralNet/Graph.lean` and
`Englib/Cert/Core/NeuralNetGraph/Meaning.lean`. With `training`, the box must lie within the
range of the training inputs.

**What it does not prove**:
- rounding: the network's value is the exact real one. `relu-float-bounds` and
  `quantized-net-bounds` cover rounding for dense networks;
- that the expansions are those of a given framework. They follow the formulas above, which
  are the usual ones; compare the conventions (channel order, padding, cross-correlation) with
  the framework the network comes from.

Interval propagation through many layers widens the bounds. A refused claim may be true but not
shown by this method; a finer split tightens the bounds.

**From ONNX.** `onnx_nodes` in `python/englib_cert/onnx_net.py` reads an ONNX file into these
nodes, with no `onnx` package. It takes inference graphs of the usual layers: `Gemm`, `MatMul`,
`Conv`, `BatchNormalization`, the activations, `Add`, `MaxPool` and `Flatten`. Its float
weights become exact fractions, except the batch normalisation's factor, computed in binary64.
Anything else is refused by name. Example: `examples/python/onnx_import.py`.

**Producer.** `graph_bounds`, `graph_eval` and `net_graph_bounds_certificate` in
`python/englib_cert/neural_net.py`. Examples: `examples/python/residual_cnn.py`,
`examples/python/softmax_classifier.py`. Schema:
[`schemas/net-graph-bounds.schema.json`](../../schemas/net-graph-bounds.schema.json).
