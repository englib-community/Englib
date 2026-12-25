# Neural networks run in floating point: output bounds over a box of inputs

| `kind` | Claim |
|---|---|
| `"relu-float-bounds"` | every input in a box gives outputs of a feed-forward ReLU network, run in a binary floating-point format, within the claimed bounds |

A [`relu-bounds`](relu-bounds.md) certificate is about the network in exact arithmetic. A
network runs in floating point: every product and every sum is rounded, and the order of the
sums depends on the library (a BLAS kernel adds in blocks, with or without fused multiply-add).
A `relu-float-bounds` certificate is the same JSON with a `format`: `"binary16"`, `"binary32"` or
`"binary64"` (IEEE 754-2019, clause 3.6), `"bfloat16"`, or the 8-bit formats `"e5m2"` and
`"e4m3"` of the OCP 8-bit Floating Point Specification (OFP8), Revision 1.0, 2023. Its claim
holds for the network **as run** in that format, whatever the order of its sums. Every rounding
is to nearest, ties to even.

**bfloat16** has no standard: it is defined by its use, as the upper 16 bits of a `binary32`
encoding (1 sign bit, 8 exponent bits with bias 127, 7 trailing significand bits: OFP8,
clause 4.1; Google, "The bfloat16 numerical format"), so precision 8 and the exponent range of
`binary32` (`Float.Binary.bfloat16_decode` proves that decoding its 16 bits gives the number
the same bits give as the upper half of a `binary32` encoding). The model rounds to nearest,
ties to even, as Google's Cloud TPU documentation ("Improve your model's performance with
bfloat16") says of conversions from `binary32`: `|fl(x) − x| ≤ 2^(−8) |x| + 2^(−134)`
(`Float.Binary.bfloat16_roundRaw_err`).

**Mixed precision**, as GPUs and other accelerators run networks, uses two optional fields:
- `"products"`: the format of the products, or `"exact"`. Tensor cores compute the products of
  `binary16` or `bfloat16` numbers exactly, then add them in `binary32`.
- `"output"`: the format each output of a layer is rounded to, for example `binary16` when the
  next layer reads its inputs in it, or `e4m3` for activations stored in 8 bits.
- `"subnormals"`: `"flush"` if subnormal results may be flushed to zero, as Cloud TPUs do in
  `bfloat16` (the same documentation), `"keep"` (the default) if not. The least positive normal
  number of each format (`2^(1 − emax)`; `2^(−6)` for `E4M3`) is then added to the absolute
  error `η` of each of its roundings (`Float.Fmt.flush`; `Cert.rounds_fmtOfName_flush` and
  `Cert.rounds_fmtOfName_e4m3_flush` prove that flushing hardware meets this model).

A TPU-like run: `bfloat16` weights and inputs, exact products, sums in `binary32`, each output
rounded back to `bfloat16`. The product of two `bfloat16` numbers has at most 16 significant
bits, so it is a `binary32` number unless it is not zero and below `2^(−134)` in magnitude
(`Float.Binary.bfloat16_mul_isFloat_binary32`): a `binary32` multiply-accumulate unit that
keeps subnormal numbers computes it exactly. Hardware that flushes `binary32` subnormal results
may flush a product below `2^(−126)` in magnitude: `"products": "exact"` then assumes that no
product falls there, and `"products": "binary32"` with `"subnormals": "flush"` covers it, at
the cost of a relative error `2^(−24)` per product.

```json
{ "kind": "relu-float-bounds", "format": "binary32", "products": "exact",
  "output": "bfloat16", "subnormals": "flush", ... }
```

`"format"` is then the format of the sums. By default, the products are rounded in `format` and
the outputs are not rounded again.

```json
{ "kind": "relu-float-bounds", "format": "binary32", "products": "exact",
  "output": "binary16", ... }
```

The weights may come from NumPy files beside the certificate (`float16`, `bfloat16`,
`float8_e4m3fn` and others), read exactly; see [arrays in files](../certificate-format.md).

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
widens the exact interval of the row. In mixed precision, the products' own `u'` and `η'` (zero
if exact) replace `u` and `η` in `A'` and in the last two terms. The rounding of an output, at
most `A + E₁` in magnitude (`E₁` the error so far), adds `u'' (A + E₁) + η''`. For a sum of `k` terms in any order, the error is at most
`((1 + u)^(k−1) − 1) Σ |t| + (k − 1)(1 + u)^(k−1) η` (`Englib.Float.TSum.err`): each term
goes through at most `k − 1` roundings. It refuses a row with `n u ≥ 1` for the format of the sums (with
`E4M3` sums, already a row of 16 terms), and a cell where a product, a partial sum or an output
may exceed the largest finite number of its format (an overflow; for `E4M3`, 448: above it a
conversion saturates or gives NaN, OFP8 clause 5.2.1). Bounds are rounded outward
to fractions with about 64 significant bits.

**What it proves**: `Cert.VerifiedReluFloat.mem`, **every input in the box gives, run in the
format, outputs within the claimed bounds**, for every order of the sums (with
`Cert.rounds_fmtOfName`, `Cert.rounds_fmtOfName_flush`, `Float.rounds_e4m3` and
`Cert.rounds_fmtOfName_e4m3_flush`: rounding to nearest, flushing or not, meets the model;
`Englib/Core/NeuralNet/Rounded.lean`, `Englib/Cert/Core/NeuralNetFloat.lean`).

**What it does not prove**: that the program follows the model. Not covered: other rounding
directions; flushing subnormal numbers to zero unless `"subnormals": "flush"`; subnormal inputs
read as zero; approximate operations a compiler may substitute. With `"products": "exact"`,
that the hardware computes the products exactly is evidence the checker asks for: it does not
check that the weights and inputs are numbers of a format whose products fit the format of the
sums, nor that no product is flushed to zero. The weights are those given (floating-point
weights are fractions with a power of two below; the producer takes them exactly). Whether the
network is an accurate model is a validation question.

**Producer.** `relu_float_bounds` and `relu_float_bounds_certificate` in
`python/englib_cert/neural_net.py` (`subnormals="flush"`); example
`examples/python/bfloat16_net.py`. Schema:
[`schemas/relu-float-bounds.schema.json`](../../schemas/relu-float-bounds.schema.json).
