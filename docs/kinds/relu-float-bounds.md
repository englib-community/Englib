# Neural networks run in floating point: output bounds over a box of inputs

| `kind` | Claim |
|---|---|
| `"relu-float-bounds"` | every input in a box gives outputs of a feed-forward ReLU network, run in a binary floating-point format, within the claimed bounds |

A [`relu-bounds`](relu-bounds.md) certificate is about the network in exact arithmetic. A
network runs in floating point: every product and every sum is rounded, and the order of the
sums depends on the library (a BLAS kernel adds in blocks, with or without fused multiply-add).
A `relu-float-bounds` certificate is the same JSON with a `format`, `"binary16"`, `"binary32"` or
`"binary64"` (IEEE 754-2019, clause 3.6), and its claim holds for the network **as run** in that
format, whatever the order of its sums.

```json
{ "kind": "relu-float-bounds", "format": "binary32",
  "layers": [ ... ], "inputLow": [ ... ], "inputHigh": [ ... ], "splits": [4, 4],
  "outputLow": [ ... ], "outputHigh": [ ... ] }
```

**The model of floating point.** Rounding to nearest in a binary format of precision `p` and
greatest exponent `emax`: an exact result `x` with `|x|` at most the largest finite number
becomes `y` with `|y − x| ≤ u |x| + η`, where `u = 2^(−p)` and `η = 2^(emin − p)` (half the
spacing of the subnormal numbers, `emin = 1 − emax`). The output of a row is any sum, in any
order and grouping, of the bias and the rounded products `w_i x_i`, each addition rounded; a
product may be exact (fused multiply-add). `max(0, x)` is exact.

**What the checker computes.** For each row with `n` inputs, on each cell of the split box: `A`,
a bound on `|b| + Σ |w_i x_i|`; `P`, a bound on `(1 + u)^n` from `(1 + u)^n ≤ 1 / (1 − n u)`;
and the error bound `(P − 1) A' + n P η + u A + n η`, with `A' = (1 + u) A + n η`, by which it
widens the exact interval of the row. For a sum of `k` terms in any order, the error is at most
`((1 + u)^(k−1) − 1) Σ |t| + (k − 1)(1 + u)^(k−1) η` (`Englib.NeuralNet.TSum.err`): each term
goes through at most `k − 1` roundings. It refuses a row with `n u ≥ 1`, and a cell where a product
or a partial sum may exceed the largest finite number (an overflow). Bounds are rounded outward
to fractions with about 64 significant bits.

**What it proves**: `Cert.VerifiedReluFloat.mem`, **every input in the box gives, run in the
format, outputs within the claimed bounds**, for every order of the sums
(`Englib/Core/NeuralNet/Rounded.lean`, `Englib/Cert/Core/NeuralNetFloat.lean`).

**What it does not prove**: that the program follows the model. Not covered: other rounding
directions; flushing subnormal numbers to zero (some GPU modes); sums kept in a wider or a
narrower format than the products (mixed precision: give the format of the sums only if the
products are no less precise); approximate operations a compiler may substitute. The weights are
those given (floating-point weights are fractions with a power of two below; the producer takes
them exactly). Whether the network is an accurate model is a validation question.

**Producer.** `relu_float_bounds` and `relu_float_bounds_certificate` in
`python/englib_cert/neural_net.py`. Schema:
[`schemas/relu-float-bounds.schema.json`](../../schemas/relu-float-bounds.schema.json).
