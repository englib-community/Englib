# Integer networks with convolutions: a property proved for the integers that the device runs

| `kind` | Claim |
|---|---|
| `"quantized-graph-proof"` | every integer input in a box gives integer outputs `y` of an int8 network graph, under the requantisation rule of a named runtime, with `objective · y ≤ bound` (and each further claim), and no 32-bit accumulator overflows |

Networks on microcontrollers and phones usually run in integers: 8-bit weights and activations, sums in 32 bits, and
after each layer a **requantisation**, a multiplication by a real factor with a rounding back to 8 bits. This kind
proves claims on the integer outputs themselves, for networks with convolutions, depthwise convolutions, dense
layers, residual additions, pooling, and the ReLU or ReLU6 fused in the clamps.
[`quantized-net-bounds`](quantized-net-bounds.md) bounds the outputs of dense networks, by intervals.

```json
{ "kind": "quantized-graph-proof",
  "nodes": [ { "op": "conv2d", "channels": 1, "height": 8, "width": 8, "padding": [1, 1, 1, 1],
               "kernel": [...], "bias": [...], "inputZero": -128 },
             { "op": "requantize", "law": "litert-single-rounding-2.18",
               "multiplier": [1518500250, ...], "shift": [-7, ...], "outputZero": -128 },
             { "op": "clamp", "min": -128, "max": 127 }, ... ],
  "inputLow": [...], "inputHigh": [...],
  "claims": [ { "objective": [-1, 1, 0], "bound": -1 }, { "objective": [-1, 0, 1], "bound": -1 } ],
  "samples": [ { "input": [...], "output": [...] } ],
  "proof": [ {"ranges": true},
             {"split": [3, 40], "value": -128},
             {"backward": [{}, {}]},
             {"backward": [{}, {"slopes": [{"op": 2, "entries": [3], "values": ["1/4"]}]}]} ] }
```

**The network.** Node 0 is the input and node `k + 1` the output of `nodes[k]`, which reads the node before it unless
`input` names another. Every number is an integer, except the factors of the laws that take a real one. An image is
stored channel after channel, row after row; a network stored channel last is reordered first (a `select` can do it).

| Operation | Output |
|---|---|
| `conv2d` | `bias + Σ kernel · (x − inputZero)`, with `groups` (as many as the channels: depthwise), `stride`, `padding` |
| `dense` | `bias + Σ weights · (x − inputZero)` |
| `scale` | `factor · (x − inputZero)` |
| `add` | the sum of two nodes |
| `sumpool2d` | the sum of `x − inputZero` over a window |
| `maxpool2d`, `select` | the greatest entry of a window; copies of entries (a reordering, a part) |
| `requantize` | `outputZero + law(x)`, with a factor for all entries, per channel or per entry |
| `clamp` | `max(min, min(max, x))`: the saturation, with the ReLU or ReLU6 fused in it |

`conv2d`, `dense`, `scale`, `add` and `sumpool2d` give a sum in `accumulatorBits` bits (32 by default). The operations
of a runtime are written with them:

| Operation of the runtime | Nodes |
|---|---|
| ONNX `QLinearConv`, `QLinearMatMul`; LiteRT `CONV_2D`, `DEPTHWISE_CONV_2D`, `FULLY_CONNECTED` | `conv2d` or `dense`, `requantize`, `clamp` |
| LiteRT `ADD` | on each input, `scale` by `2^20` and `requantize`; then `add`, `requantize`, `clamp` |
| the formula of `QLinearAdd` (one rounding) | `scale` on each input and `add` with `accumulatorBits` 0, over a common denominator; `requantize`, `clamp` |
| LiteRT `AVERAGE_POOL_2D` | `sumpool2d`, `requantize` with `litert-average-2.18`, `clamp` |
| `MAX_POOL_2D` | `maxpool2d` (and `clamp`) |

**The laws.** Runtimes do not round in the same way, and one unit of difference in a layer may change the output. `law`
names the rule and its version; a released law never changes. The sources are listed in
`Englib/Core/NeuralNet/Requant.lean`.

| `law` | Rule | Parameters |
|---|---|---|
| `onnx-qlinear-10` | the exact product by the factor, to nearest, ties to even: the formula of the ONNX specification | `multiplier`: the exact factor |
| `onnxruntime-float32-1.20` | the portable kernel of ONNX Runtime: conversion to `binary32`, product in `binary32`, to nearest, ties to even | `multiplier`: a `binary32` number |
| `litert-xnnpack-float32-2.18` | the kernels of XNNPACK, which LiteRT uses by default on phones and computers for convolutions and dense layers: the same computation | `multiplier`: a `binary32` number |
| `litert-double-rounding-2.18` | `MultiplyByQuantizedMultiplier`: the high half of the doubled product, rounded, then a rounding shift | `multiplier` `M` (of `M / 2^31`), `shift` |
| `litert-single-rounding-2.18` | the same built with `TFLITE_SINGLE_ROUNDING`, the default of LiteRT for Microcontrollers in December 2026 | the same |
| `cmsis-nn-double-rounding-7.0` | `arm_nn_requantize` of CMSIS-NN 7.0.0 | the same |
| `cmsis-nn-single-rounding-7.0` | the same built with `CMSIS_NN_USE_SINGLE_ROUNDING` | the same |
| `litert-average-2.18` | a sum divided by a count, to nearest, ties away from zero | `divisor` |

The rules of CMSIS-NN and LiteRT are different programs; `Requant.cmsisDouble_eq` and `cmsisSingle_eq` prove that they
give the same integers. One rounding and two do not: the factor 1/4 makes −1 of −2 with two, and 0 with one.

### Compared with the runtimes

In December 2026 the laws were compared with the runtimes, output by output, on an x86-64 processor (AMD EPYC 7B13,
AVX2, no VNNI), with zero points and scales at random, a scale per channel, and sums near ties, beyond the range and
below 0. This is a test on one kind of processor, not a proof. `scripts/compare_runtimes.py` repeats the first four
rows where the runtimes are installed.

| Runtime and kernels | Operations | Law | Same outputs |
|---|---|---|---|
| ONNX Runtime 1.20.1 | `QLinearConv` (int8, uint8), `QLinearMatMul` (int8) | `onnxruntime-float32-1.20` | all of 122,880 |
| TensorFlow Lite 2.18.0, LiteRT 1.2.0: reference kernels | convolution, depthwise, dense; `ADD` | `litert-double-rounding-2.18` | all of 92,160; all of 786,432 (each runtime) |
| the same, default interpreter (XNNPACK) | convolution, depthwise, dense | `litert-xnnpack-float32-2.18` | all of 92,160 (each runtime) |
| the same, with all kinds of kernels | `AVERAGE_POOL_2D` | `litert-average-2.18` | all of 12,288 (each runtime and kind) |
| CMSIS-NN 7.0.0: `arm_nn_requantize`, compiled for x86-64 | – | `cmsis-nn-double-rounding-7.0`, `cmsis-nn-single-rounding-7.0`, by the build flag | all of 400,000 each |

What does **not** agree:

- **The default interpreter of LiteRT does not round as its reference kernels do**: about one output in ten differed by 1
  on these inputs, chosen near ties. Its law is `litert-xnnpack-float32-2.18`. Its `ADD` has an algorithm of its own, which is
  not among the laws: 7 of 786,432 outputs differed from `litert-single-rounding-2.18`.
- **The optimised kernels of LiteRT without XNNPACK** follow neither rule of LiteRT: their outputs were those of two
  roundings, the second with ties up, not away from zero. There is no law for them.
- `litert-single-rounding-2.18` is the rule of LiteRT for Microcontrollers, which was not run. It gives the integers
  of CMSIS-NN with one rounding (`Requant.cmsisSingle_eq`), which was.
- **`onnx-qlinear-10` is the formula of the specification, not what ONNX Runtime computes**: 1.5% of the outputs differed
  by 1, at ties and for sums above 2^24, which `binary32` does not hold exactly. `QLinearAdd` differed from the formula
  with one rounding on 7% of the inputs tried.
- **`QLinearMatMul` with uint8 inputs and weights beyond 7 bits**: 13% of the outputs differed, by more than 1. Its kernel for
  processors with AVX2 and without VNNI adds products in 16 bits that saturate, so the sums are not the exact ones.
  With weights up to 64 in size all 30,720 outputs agreed.
- **The factor**: LiteRT takes the product of the input and weight scales in `binary64` for convolutions, and in `binary32`
  for dense layers with one scale. Take the multipliers from the runtime, or compute them the same way.

`samples` in a certificate make this comparison for your own network and device.

**The claims.** Each one is `objective · y ≤ bound` with integers, or `anyOf`, a list of which every input must meet at
least one. "The class `c` stays the same" is `y_k − y_c ≤ −1` for each other class `k`.

**The samples** (optional) are inputs with the outputs that the runtime gave. The checker runs the network on them and
refuses the certificate if one differs: a direct test that the integers and the law are those of the device.

**The proof** is a tree in preorder:

- `{"ranges": true}`, followed by its subtree, narrows the boxes of the nodes, by backward bounds for the entries
  that a clamp may cut;
- `{"split": [i, j], "value": v}` is followed by the case where entry `j` of node `i` is at most `v`, then the case
  where it is at least `v + 1`. The nodes after `i` get their boxes again in each case;
- `{"backward": [...]}` is a leaf, with one entry per claim. An empty entry uses the checker's slopes. `slopes` gives
  others, for entries of the input of the `requantize` or `clamp` `nodes[op]` (for outputs of a `maxpool2d`, the entry to use in
  place of the maximum, or any number to use its greatest value). `parts` gives parts of the coefficients of a node that are bounded by its
  box at once: this is how a leaf uses a split. `weights` weighs the inequalities of an `anyOf`.

**What the checker computes.** First the boxes of the nodes, exactly at both ends as every operation but the sums is
monotone; there it checks that no accumulator, in any order of its sum, and no 32-bit step of a law can overflow. Then
it carries `bound − objective · y` back from the output to the input, as a linear form that stays a lower bound:

| Operation | With a coefficient `A` on an output |
|---|---|
| `conv2d`, `dense`, `scale`, `sumpool2d`, `add` | exact: the rows, times `A` |
| `requantize` | the line of the real factor, less `abs(A)` times the greatest error of the law, about 1/2; nothing is lost where the result is constant on the box |
| `clamp` | `A f(x) ≥ d x + k` on the box, for any slope `d`, with the best `k` |
| `maxpool2d` | `A ≥ 0`: any one entry; `A < 0`: the entry that dominates, a line above the maximum, or its greatest value |

Everything is in integers, with coefficients in units of `2^(−64)`. As the outputs are integers, a lower bound above
−1 proves a claim.

**What it proves** (`Englib/Cert/Core/NeuralNetIntGraph/Meaning.lean`):

- `VerifiedIntGraph.holds`: **every integer input of the box gives an output that meets every claim**, for
  `IntGraph.out`, the network in integer arithmetic under the laws named;
- `VerifiedIntGraph.fits`: **no accumulator and no 32-bit number overflows**, whatever the order of the sums;
- `VerifiedIntGraph.samples_eq`: the network gives the recorded outputs.

`IntGraph.convRow_sum` proves that a convolution read as sparse rows is the sum that defines it.

**What it does not prove**:

- that the runtime computes these operations and this law: an optimised kernel of a device may differ from the
  reference code. The samples test it;
- anything about the floating-point network that the integers come from:
  [`quantized-net-gap`](quantized-net-gap.md#integer-networks-with-convolutions) bounds how far it is;
- whether the network is an accurate model.

**Limits.** No softmax and no table of values. Each convolution is expanded to its sums, so memory grows with the
number of products. The additions of ONNX Runtime (`QLinearAdd` in `binary32`) and of XNNPACK are not among the laws. A refusal does not
say that the claim is false.

**Producer.** `quantized_graph_proof_certificate` in `python/englib_cert/neural_net_int_graph.py` (it needs numpy; scipy
keeps large sparse layers small). It looks for a counterexample first (`IntGraphCounterexample`, with the exact integer
output), then splits clamps, with slopes improved by going up the gradient of the bound. `quantize_graph` makes the
integers from a small floating-point network, `int_graph_eval` runs them exactly, and `requantize` is the laws. Example:
`examples/python/integer_cnn.py`. Schema:
[`schemas/quantized-graph-proof.schema.json`](../../schemas/quantized-graph-proof.schema.json); authoritative
definitions: `Englib/Core/NeuralNet/IntGraph/Defs.lean`, `Englib/Core/NeuralNet/Requant/Defs.lean`,
`Englib/Cert/Core/NeuralNetIntGraph.lean`.
