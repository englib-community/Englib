# Network graphs run in floating point: output bounds over a box

| `kind` | Claim |
|---|---|
| `"net-graph-float-bounds"` | every input in a box gives outputs of a network graph, run in a floating-point format, within the claimed bounds |

A [`net-graph-bounds`](net-graph-bounds.md) certificate is about a network graph (convolutions,
batch normalisations, residual connections, max pooling, leaky ReLUs) in exact arithmetic. A
network runs in floating point: every product and every sum is rounded, in an order that depends
on the library. A `net-graph-float-bounds` certificate is the same JSON with the precisions of
[`relu-float-bounds`](relu-float-bounds.md): its claim holds for the network **as run**, for
every rounding the model allows and every order of its sums. With a sigmoid, tanh or softmax,
it also declares the accuracy of the library that computes them, and its claim then holds **if
the library meets that declared accuracy**, which the checker cannot verify.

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
- `mul`, `square`, `reciprocal`: each exact result rounded as an entry of an `add`. A device that rounds the
  products of a matrix product of two nodes to a lower precision than `format` is not this model;
- `sigmoid`, `tanh`, `softmax`, `exp`, `sin` and `cos`: their value in floating point depends on the library that
  computes them, whose accuracy is not proved. **They are refused unless the certificate
  declares that accuracy** in `"library"` (below); otherwise bound them in exact arithmetic with
  `net-graph-bounds`, or end the certificate's graph before them.

**The declared accuracy of the library** (optional field `"library"`):

```json
"library": { "exp": 4, "sigmoid": 4, "tanh": 4, "subtractMax": true }
```

Each accuracy `c` (a fraction above 0) is a number of unit roundoffs of `format`: the
library is **assumed** to return, for an exact value `r`, a number within `c (u |r| + η)` of `r`,
`u` and `η` those of `format` (`η` covers the subnormal numbers; with `"subnormals": "flush"`,
the least normal number is added to it). A correctly rounded function has `c = 1`; one whose
documentation states an error of at most `k` units in the last place has `c = 2 k` (an ulp of
`r` is at most `2 u |r|`, or `2 η` among the subnormal numbers). The exponential is also assumed
to return a number at least 0, and nothing is assumed where `e^x` exceeds the largest number of
`format` (the checker refuses a box where it may). An accuracy of 0 is refused: no library
returns the exact value of `e^x`, `σ(x)` or `tanh x`, and the claim would then say nothing.
- `sigmoid` needs `"sigmoid"` (a library sigmoid of that accuracy, its result rounded to
  `output` if given) or `"exp"`: then it is `1 / (1 + e^(−x))`, the exponential of the
  library, the sum `1 + e^(−x)` rounded in `format`, the quotient rounded in `format`, then in
  `output`. A library that computes the sigmoid by another formula (`e^x / (1 + e^x)` for
  `x < 0`, say) is not this model: declare `"sigmoid"` for it;
- `tanh` needs `"tanh"`, a library tanh of that accuracy (its result rounded to `output` if
  given); `sin` needs `"sin"`, `cos` needs `"cos"` and `exp` needs `"exp"`, in the same way;
- `softmax` needs `"exp"`: the largest input `m` is subtracted from each input, each difference
  rounded in `format` (`"subtractMax": false` if the program does not subtract it; an
  exponential may then overflow), the exponential of each is taken, they are summed in any order
  and grouping (each addition rounded in `format`), and each is divided by the sum, rounded in
  `format`, then in `output`.

**The result then depends on the declared accuracy, which the checker cannot verify**: its
report says "ASSUMING the declared library accuracy" and lists each assumption among the
evidence still needed. A library's documented accuracy is a claim of its vendor, for the
version and the hardware it names; check that the deployed program uses that library, that
version, and these formulas.

**What the checker computes.** On each cell of the split input box, the boxes of
`net-graph-bounds`, each widened by a bound on its rounding error: for an affine row, the bound
of `relu-float-bounds`; for an entry of an `add` whose exact sum is at most `M` in magnitude,
`E₁ = u M + η`, then `u'' (M + E₁) + η''` for the rounding to `output`; for a leaky ReLU on
`[lo, hi]` with `lo < 0`, the same bound with `M = |slope · lo|`, at both ends of its exact
box. For the smooth activations: the exact range of the function, from certified bounds of
`e^x` (those of `net-graph-bounds`), widened by the declared error `c (u M + η)` and by each
rounding; for the softmax, each quotient `e_i / S` is bounded with `S − e_i` between the sums of
the bounds of the other exponentials, less or plus the bound on the error of the sum, and `S`
bounded below also by the exponential of `m − m` (about 1). It refuses a cell where a rounded
result or an exponential may exceed the largest finite number of its format (an overflow), a
row or a softmax with `n u ≥ 1`, or a softmax whose sum may come near 0. Bounds are rounded
outward to fractions with about 64 significant bits.

**What it proves**: `Cert.VerifiedGraphFloat.mem`, **every input in the box gives, run in
floating point, outputs within the claimed bounds**, for every rounding the model allows and
every order of the sums, **if the library meets the accuracy the certificate declares** (an
assumption that is part of the model `NeuralNet.GEvalF`; `NeuralNet.gEvalF_mem_gBoundsF`; with
`Cert.rounds_fmtOfName` and its siblings: rounding to nearest, flushing or not, meets the model;
`Englib/Cert/Core/NeuralNetGraphFloat.lean`). Without `"library"`, the sigmoid, tanh and
softmax are refused (`Cert.okF_smooth_undeclared`).

**What it does not prove**: that the program follows the model. Not covered: other rounding
directions; flushing subnormal numbers to zero unless `"subnormals": "flush"`; approximate
operations a compiler may substitute; the accuracy of the library (declared, not proved), and
other formulas for the smooth activations than those above. With
`"products": "exact"`, that the hardware computes the products exactly is evidence the checker
asks for. The operations, weights and slopes are those given: a value the program stores in
floating point (a slope of 0.01, say) must be given as the stored number. Whether the network
is an accurate model is a validation question.

**Producer.** `graph_float_bounds`, `graph_float_eval` (one run in a binary format, to test the
producer) and `net_graph_float_bounds_certificate` in
`python/englib_cert/neural_net_graph_float.py`, each with an optional `library` dictionary.
Examples: `examples/python/residual_graph_float.py`, `examples/python/softmax_classifier_float.py`
(a classifier ending with a softmax in binary32, with a declared accuracy of the exponential).
Schema:
[`schemas/net-graph-float-bounds.schema.json`](../../schemas/net-graph-float-bounds.schema.json).
