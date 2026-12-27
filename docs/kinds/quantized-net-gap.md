# Quantised neural networks: the gap to their reference network

| `kind` | Claim |
|---|---|
| `"quantized-net-gap"` | at every input of a box, a quantised network run in integer arithmetic on the quantised input gives dequantised outputs within the claimed gaps of its reference network at the same input |

A network deployed in 8-bit integers is made from a reference network, usually the float
network before quantisation. A property proved of the reference ([`relu-bounds`](relu-bounds.md),
[`relu-proof`](relu-proof.md)) holds for the deployed network only up to the distance between
the two at the same input. A `quantized-net-gap` certificate bounds that distance.

There are two forms: plain layers (`layers`), below, and an integer network graph (`nodes`), with
[convolutions, residual additions and pooling](#integer-networks-with-convolutions).

It has the quantised network of a [`quantized-net-bounds`](quantized-net-bounds.md) certificate
(`rounding`, `accumulatorBits`, `layers`), the quantisation of the input, the scale of the output
of each layer, the reference network (the `layers` of `relu-bounds`, as `reference`), the input
box and a claimed gap per output:

```json
{ "kind": "quantized-net-gap", "rounding": "tiesAway",
  "inputScale": "1/127", "inputMin": -128, "inputMax": 127,
  "layers": [ { "weights": [[...], ...], "bias": [...], "inputZero": 0,
                "multiplier": [...], "outputZero": -128,
                "outputMin": -128, "outputMax": 127 }, ... ],
  "outputScales": ["5176101/536870912", ...],
  "reference": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [-1, -1], "inputHigh": [1, 1], "splits": [4, 4],
  "gap": [0.26] }
```

**The model** (`Englib/Core/NeuralNet/QuantGap.lean`):
- the input `x` is any rational in the box. It is quantised as
  `q = clamp(inputMin, inputMax, inputZero + R(x / inputScale))`, with `R` the rounding of
  the certificate. `inputZero` is optional: by default the `inputZero` of the first layer;
- the quantised layers are those of `quantized-net-bounds`, in exact integer arithmetic;
- the output `q` of layer `i` dequantises to `outputScales[i] · (q − outputZero)`. The last
  scale and zero point dequantise the network's output;
- the reference has ReLU between its layers and none after the last. Each quantised hidden
  layer must clamp from its zero point (`outputMin = outputZero`, a fused ReLU). Each layer's
  `inputZero` must be the `outputZero` of the layer before. Each reference layer has the
  shape of its quantised layer.

It claims that for every input `x` of the box, `|s_out (q_y[k] − z_out) − y[k]| ≤ gap[k]` for
every output `k`, where `q_y` is the output of the quantised network and `y` that of the
reference at the same `x`.

**What the checker computes.** On each cell of the split box, layer by layer: the interval
`[l, u]` of each reference value (interval propagation, as in `relu-bounds`) and a bound `e` on
the distance between the dequantised value and the reference value. For the input,
`e = inputScale · (err + saturation)`. `err` is `1/2` for the roundings to nearest and `1`
for `floor`, `ceil` and `towardZero`. The saturation is how far `inputZero + x / inputScale`
may leave `[inputMin, inputMax]` over the cell.

A row with integer weights `w`, bias `b` and multiplier `m`, input scale `s_x`, output scale
`s_y`, and reference row `w_r`, `b_r`, has the dequantised weights `ŵ_j = s_y m w_j / s_x`.
Its requantised value before rounding, `s_y m (b + Σ w_j (q_j − z_x))`, is
`s_y m b + Σ ŵ_j x̂_j`, with `x̂` the dequantised input. Its distance to the reference
pre-activation `b_r + Σ w_rj x_j` is at most

`max |(s_y m b − b_r) + (ŵ − w_r) · x|` over the cell (exact) `+ Σ |ŵ_j| e_j`.

The first term is the quantisation of the weights and bias; the second carries in the error of
the inputs. The checker then adds:
- the rounding of the requantisation, `s_y · err`;
- the saturation of the clamp: `s_y` times the distance by which the reference value, in steps
  of `s_y` from the zero point, may leave the clamp's range. For a hidden layer only the top of
  the clamp counts, since its bottom is ReLU.

ReLU and clamps are 1-Lipschitz. When the reference value of a row is at most `h`, both
values after ReLU lie in `[0, max(0, h + g)]`, so the gap after ReLU is
`min(g, max(0, h + g))`: `0` for a row with `h + g ≤ 0`. Each
gap is rounded up to about 64 significant bits. The checker checks that the gaps of the last
layer are at most the claimed ones. It also refuses an accumulator that may exceed
`2^(accumulatorBits − 1) − 1` in magnitude for some input in the range of its layer's input
(the input range for the first layer, the clamp of the layer before for the others). Unlike
`quantized-net-bounds`, this check uses the whole range, not the propagated bounds.

**What it proves**:
- `Cert.VerifiedQuantGap.near` (and `abs_sub_le`, output by output): **for every input of
  the box, the quantised network run on the quantised input gives dequantised outputs within
  the claimed gaps of the reference outputs at the same input** (`NeuralNet.quant_near_of_cells`,
  through `NeuralNet.qgGaps_near`);
- `Cert.VerifiedQuantGap.acc`: no accumulator of any layer leaves its range, at any input
  (`NeuralNet.accFits_of`).

The proofs are in `Englib/Core/NeuralNet/QuantGap.lean` and
`Englib/Cert/Core/NeuralNetQuantGap/Meaning.lean`.

**With `relu-float-gap`.** The reference is often the float network itself, its weights given as
the exact values of the stored floats. A [`relu-float-gap`](relu-float-gap.md) certificate for
the same weights bounds the distance between the reference in exact arithmetic and the network
as run in floating point. By the triangle inequality, the sum of the two gaps bounds the distance
between the quantised network and the float network as run.

**What it does not prove**: that the runtime computes this formula (see
`quantized-net-bounds`), or that it quantises the input with the same rounding. The inputs are
rationals (every float is one); nothing is proved for an irrational input. The gaps are absolute, componentwise and worst-case. They grow with depth, by about
`Σ |ŵ_j|` per layer, and a run at random inputs usually stays far below them. The integers and
the reference weights are those given. Whether the reference network is an accurate model is a
validation question.

**Producer.** `quantize_input`, `dequantized_eval`, `quantized_net_gap` and
`quantized_net_gap_certificate` in `python/englib_cert/neural_net_quant_gap.py`; the layers
from `quantize_layer`. Example: `examples/python/quantized_net_gap.py`. Schema:
[`schemas/quantized-net-gap.schema.json`](../../schemas/quantized-net-gap.schema.json).

## Integer networks with convolutions

With `nodes`, the certificate is about an integer network graph and the network with real weights that it
was made from:

```json
{ "kind": "quantized-net-gap",
  "inputScale": "1/255", "inputZero": -128, "inputMin": -128, "inputMax": 127,
  "nodes": [ { "op": "conv2d", ... }, { "op": "requantize", ... }, { "op": "clamp", ... }, ... ],
  "reference": [ { "op": "conv2d", ... }, { "op": "relu" }, { "op": "dense", ... } ],
  "tensors": [ { "reference": 2, "node": 3, "scale": 0.0105, "zero": -128 },
               { "reference": 3, "node": 6, "scale": 0.0922, "zero": 21 } ],
  "inputLow": [...], "inputHigh": [...],
  "gap": [0.36, 0.31, ...],
  "margins": [ { "class": 2, "other": 0, "bound": 0.42 }, ... ] }
```

- `nodes` are those of [`quantized-graph-proof`](quantized-graph-proof.md), with the rounding rule of a named
  runtime, and `reference` those of [`net-graph-bounds`](net-graph-bounds.md). In both, node 0 is the input and
  node `k + 1` the output of operation `k`;
- `tensors` say which nodes are the same tensor: node `reference` of the original is near
  `scale · (q − zero)`, with `q` the integers of node `node`. These are the scales and zero points of the
  runtime. Every tensor that a convolution, a dense layer or a pooling reads must be there. The last one is the
  output of both networks, and its scale and zero point are part of the claim. The others only help to find
  close bounds: wrong ones make them weaker, not false;
- `gap[k]` bounds the distance of output `k`; `margins` bound what an output `other` gains on `class` from the
  original to the integer network. One of the two may be left out;
- `inputError` (default 1/2), `samples` and `proof` are optional.

**What it claims.** Let `x` be any real input of the box, and `q` integers with
`q = clamp(inputMin, inputMax, m)` for some integer `m` within `inputError` of `inputZero + x / inputScale`.
With 1/2, this is any rounding to nearest of the exact quotient. A runtime that divides in floating point may
need a little more. Then `|scale · (y_k − zero) − ref_k(x)| ≤ gap[k]`, with `y` the integer outputs for `q`, and
`(u_other − u_class) − (ref_other − ref_class) ≤ bound`, with `u = scale · (y − zero)`. All is counted: the
rounding of the input, of the weights and biases, of each requantisation, the saturation of each clamp, average
pooling, and additions with different scales.

**The same class.** Where the original prefers `class` to `other` by more than `bound`, the integer network
prefers it too. A [`net-graph-proof`](net-graph-proof.md) certificate for the `reference`, with the claim
`ref_other − ref_class ≤ −bound − δ` for some `δ > 0`, proves that margin on the whole box. The two certificates together prove
the class of the integer network. The bound of a margin is usually well below the sum of two gaps.

**What the checker computes.** It puts both networks into one graph over the real numbers. An integer node is
there as the real numbers `s (q − z)` that it stands for: a requantisation is an affine map with an error that its
law bounds, and a clamp is a sum of ReLUs. Each integer node is the *twin* of the node of the original that it
stands for: the checker bounds the difference of the two by linear forms carried back to the input, as in
`net-graph-proof`, and not each network alone. It makes the graph itself, and checks that each of its nodes
means what it should (`QuantGapGraph.make_near`).

**What it proves** (`Englib/Cert/Core/NeuralNetQuantGapGraph/Meaning.lean`):

- `VerifiedQuantGapGraph.near`: **every real input of the box gives outputs within the gaps**;
- `VerifiedQuantGapGraph.same_class_of_margin`, `same_class`: **where the original prefers a class by more than
  the bound (by more than the sum of the two gaps), so does the integer network**;
- `VerifiedQuantGapGraph.fits`: no 32-bit number of the integer network overflows;
  `samples_eq`: it gives the recorded outputs.

**What it does not prove**: that the runtime computes this integer network and this law (`samples` test it; see
[what was compared](quantized-graph-proof.md#compared-with-the-runtimes)), or that it quantises the input within
`inputError`; the rounding of the original when it runs in floating point (its value here is the exact real one).

**How close the bound is.** The next table compares it with the largest gap found by a search, for small
networks trained on the invented digits of `examples/models/make_digits_cnn.py` (images of 8 × 8 pixels), under the rule of
LiteRT with one rounding. Each number is a mean over 10 images; the ratios are medians. The bounds are those of the
producer, which agree with the checker's; the search tries random images of the box, then changes that help. The
largest gap that exists is somewhere between the two.

| Network | Step of the output | Change of a pixel | Bound | Found | Ratio |
|---|---|---|---|---|---|
| 1 convolution, dense | 0.23 | 1/255 | 1.00 | 0.54 | 1.8 |
| | | 8/255 | 1.66 | 0.78 | 2.0 |
| 2 convolutions, dense | 0.40 | 1/255 | 2.78 | 1.06 | 2.6 |
| | | 8/255 | 3.73 | 1.41 | 3.1 |
| 3 convolutions with a residual addition, average pooling, dense | 0.50 | 1/255 | 11.2 | 1.52 | 7.4 |
| | | 8/255 | 15.4 | 2.73 | 8.6 |
| `digits_cnn.json`: 4 convolutions, ReLU6, residual, average pooling, dense | 0.21 | 1/255 | 8.4 | 0.86 | 9.7 |
| | | 8/255 | 13.3 | 1.04 | 13.8 |
| 1 convolution, max pooling, dense | 0.18 | 1/255 | 2.94 | 0.38 | 7.7 |
| | | 8/255 | 15.3 | 0.69 | 43 |

The bound of the margins, at a change of 8/255, was below the lead of the best class at the image itself for 10, 9, 7, 1 and 0 of
the 10 images. So the kind is of use for networks with a few layers, and for deeper ones only where the lead is large.

A dense network 2-32-32-1 on its whole box (`examples/python/quantized_net_gap.py`), with the box cut in 4 × 4 parts: 0.130, where the form
with `layers` gives 0.253 and the search finds 0.023; with 32 × 32 parts, 0.089.

CPU time of the checker for a residual network with random weights (3 convolutions, an addition, an average pooling, a dense layer),
pixels within 1/255: 1.7 s and 113 MB with 1,536 neurons, 11 s and 375 MB with 6,144, 64 s and 1.2 GB with 12,288.
It grows faster than the size of the network.

**Limits.** The bound takes every rounding at its worst at the same time, so it is above the gaps that occur, more
so for deep and wide networks. It grows with the box, as more ReLUs may be on or off: cut the box (`splits` in the
producer, for few inputs) or take a smaller one. The difference of two max poolings is bounded entry by entry,
not by linear forms. The additions of ONNX Runtime and of XNNPACK are not among the laws. A refusal does not say that the claim is false.

**Producer.** `quantize_graph` makes the integers, the `reference` and the `tensors` from a small floating-point
network; `quantized_graph_gap_certificate` finds the gaps and the margins (it needs numpy; scipy keeps large sparse
layers small), and `quantized_graph_gap` gives them as numbers. Example: `examples/python/integer_cnn_gap.py`.
Authoritative definitions: `Englib/Core/NeuralNet/QuantGapGraph/Defs.lean`,
`Englib/Cert/Core/NeuralNetQuantGapGraph.lean`.
