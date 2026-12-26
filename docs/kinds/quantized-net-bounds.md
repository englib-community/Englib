# Quantised neural networks in integer arithmetic: output bounds over a box of inputs

| `kind` | Claim |
|---|---|
| `"quantized-net-bounds"` | every input in a box gives outputs of a quantised network, run in integer arithmetic, within the claimed bounds, and no accumulator overflows |

Networks deployed on microcontrollers and accelerators often run in integers:
- 8-bit weights and activations, with 32-bit accumulators;
- each output is requantised: multiplied by a fixed-point number, rounded to an integer, and
  clamped to the output type.

Integer arithmetic is exact. Such a network is a function of its integers, its zero points, its
multipliers and its rounding rule, with no rounding model to trust. The certificate bounds the
**deployed** network.

```json
{ "kind": "quantized-net-bounds", "rounding": "tiesAway", "accumulatorBits": 32,
  "layers": [ { "weights": [[12, -7], ...], "bias": [431, ...], "inputZero": 0,
                "multiplier": ["1488734/2147483648", ...], "outputZero": -128,
                "outputMin": -128, "outputMax": 127 }, ... ],
  "inputLow": [-127, -127], "inputHigh": [127, 127], "splits": [4, 4],
  "outputLow": [-127], "outputHigh": [108] }
```

**The model** (`Englib/Core/NeuralNet/Quantized.lean`). Output `i` of a layer is
`clamp(outputMin, outputMax, outputZero + R(multiplier_i · (bias_i + Σ_j weights_ij (x_j −
inputZero))))`:
- the weights, biases, zero points and clamp limits are integers;
- each row's multiplier is an exact fraction, at least 0. A runtime's fixed-point multiplier is
  `M₀ / 2^shift` exactly;
- `R` is the rounding named by `rounding`: `"tiesToEven"`, `"tiesUp"` (`⌊s + 1/2⌋`) or
  `"tiesAway"` to nearest; `"floor"` (an arithmetic shift right), `"ceil"` or `"towardZero"`;
- with `outputMin` equal to `outputZero`, the clamp is a fused ReLU.

The layers follow one another, with no other activation.

**What the checker computes.** Every step is monotone in the accumulator. On each cell of the
split box, the least and greatest outputs of a row therefore come from the least and greatest
values of its accumulator, with nothing widened. It refuses a row whose accumulator may exceed
`2^(accumulatorBits − 1) − 1` in magnitude, in any order of its sum: the bound is
`|bias| + Σ max |w (x − inputZero)|` over the cell. `accumulatorBits` is 32 by default.

**What it proves**:
- `Cert.VerifiedQuantNet.mem`: **every input in the box gives outputs within the claimed
  bounds**;
- `Cert.VerifiedQuantNet.acc`: no accumulator of the first layer leaves its range. The later
  layers are checked the same way, on the propagated boxes.

The proofs are in `Englib/Core/NeuralNet/Quantized.lean` and
`Englib/Cert/Core/NeuralNetQuantized/Meaning.lean`.

**What it does not prove**: that the runtime computes this formula. Some runtimes requantise in
two roundings: the product by `M₀` to the high 32 bits, then the shift. Their rule must be
written as this one, or the bound does not apply.
[`quantized-graph-proof`](quantized-graph-proof.md) has those rules by name, and convolutions. Compare it with the runtime's documentation.
How the float network was quantised (scales, zero points, multipliers) is the producer's choice.
The certificate is about the integer network that results; its accuracy against the float
network is a validation question.

**Producer.** `quantize_layer`, `quantized_bounds`, `quantized_eval` and
`quantized_net_bounds_certificate` in `python/englib_cert/neural_net.py`. Example:
`examples/python/quantized_net.py`. Schema:
[`schemas/quantized-net-bounds.schema.json`](../../schemas/quantized-net-bounds.schema.json).
