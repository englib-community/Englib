# Network graphs run in floating point: output bounds over a box

| `kind` | Claim |
|---|---|
| `"net-graph-float-bounds"` | every input in a box gives outputs of a network graph, run in a floating-point format, within the claimed bounds |

A [`net-graph-bounds`](net-graph-bounds.md) certificate is about a network graph (convolutions,
batch normalisations, residual connections, max pooling, leaky ReLUs) in exact arithmetic. A
network runs in floating point: every product and every sum is rounded, in an order that depends
on the library. A `net-graph-float-bounds` certificate is the same JSON with the precisions of
[`relu-float-bounds`](relu-float-bounds.md): its claim holds for the network **as run**, for
every rounding the model allows and every order of its sums.

```json
{ "kind": "net-graph-float-bounds", "format": "binary16",
  "nodes": [ { "op": "conv2d", "channels": 1, "height": 4, "width": 4,
               "kernel": [[[[...]]], ...], "bias": [...], "padding": [1, 1] },
             { "op": "relu" },
             { "op": "conv2d", ... },
             { "op": "add", "inputs": [0, 3] },
             { "op": "leakyRelu", "slope": "1/8" },
             { "op": "maxpool2d", "channels": 1, "height": 4, "width": 4, "size": [2, 2] },
             { "op": "dense", "weights": [[...], ...], "bias": [...] } ],
  "inputLow": [...], "inputHigh": [...], "splits": [...],
  "outputLow": [...], "outputHigh": [...] }
```

**Precisions**, as in `relu-float-bounds`: `"format"` (`"binary16"`, `"binary32"`,
`"binary64"`, `"bfloat16"`, `"e5m2"` or `"e4m3"`) is the format of the sums; `"products"` that
of the products of affine maps, or `"exact"` (default: `format`); `"output"` the format each
output of an affine map, an `add` or the product of a leaky ReLU is rounded to after `format`
(default: none); `"subnormals": "flush"` if subnormal
results may be flushed to zero. Every rounding is to nearest, ties to even.

**The model of each operation as run** (`Englib/Core/NeuralNet/GraphFloat.lean`):
- `dense`, `sparse`, `conv2d`, `scale`: each output is a row of `relu-float-bounds`: the products
  of its terms rounded (or exact), summed with the bias in any order and grouping, each addition
  rounded, the result rounded once more to `output` if given. Terms with a zero weight and the
  zero padding of a convolution are left out of the sum: their products are 0, and adding 0 to
  a number is exact in floating point;
- `add`: each entry rounded in `format`, then in `output` if given (a sum rounded once, in either
  format, is covered as well);
- `relu`, `maxpool2d`, `maxpool`, `globalMaxPool`: exact;
- `leakyRelu`: `x` if `x ≥ 0`, otherwise the product `slope · x` rounded as an entry of an `add`
  (exact for the slopes 0 and 1);
- **`sigmoid`, `tanh` and `softmax` are refused**: their value in floating point depends on the
  library's exponential, whose accuracy is not proved. Bound them in exact arithmetic with
  `net-graph-bounds`, or end the certificate's graph before them.

**What the checker computes.** On each cell of the split input box, the boxes of
`net-graph-bounds`, each widened by a bound on its rounding error: for an affine row, the bound
of `relu-float-bounds`; for an entry of an `add` whose exact sum is at most `M` in magnitude,
`E₁ = u M + η`, then `u'' (M + E₁) + η''` for the rounding to `output`; for a leaky ReLU on
`[lo, hi]` with `lo < 0`, the same bound with `M = |slope · lo|`, at both ends of its exact
box. It refuses a cell where a rounded result may exceed the largest finite number of its format
(an overflow), or a row with `n u ≥ 1`. Bounds are rounded outward to fractions with about 64
significant bits.

**What it proves**: `Cert.VerifiedGraphFloat.mem`, **every input in the box gives, run in
floating point, outputs within the claimed bounds**, for every rounding the model allows and
every order of the sums (`NeuralNet.gEvalF_mem_gBoundsF`; with `Cert.rounds_fmtOfName` and its
siblings: rounding to nearest, flushing or not, meets the model;
`Englib/Cert/Core/NeuralNetGraphFloat.lean`).

**What it does not prove**: that the program follows the model. Not covered: other rounding
directions; flushing subnormal numbers to zero unless `"subnormals": "flush"`; approximate
operations a compiler may substitute; activations computed through the exponential. With
`"products": "exact"`, that the hardware computes the products exactly is evidence the checker
asks for. The operations, weights and slopes are those given: a value the program stores in
floating point (a slope of 0.01, say) must be given as the stored number. Whether the network
is an accurate model is a validation question.

**Producer.** `graph_float_bounds`, `graph_float_eval` (one run in a binary format, to test the
producer) and `net_graph_float_bounds_certificate` in
`python/englib_cert/neural_net_graph_float.py`. Example:
`examples/python/residual_graph_float.py`. Schema:
[`schemas/net-graph-float-bounds.schema.json`](../../schemas/net-graph-float-bounds.schema.json).
