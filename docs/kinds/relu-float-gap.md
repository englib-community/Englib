# Neural networks: the gap between floating point and exact arithmetic

| `kind` | Claim |
|---|---|
| `"relu-float-gap"` | at every input of a box, a feed-forward ReLU network run in a binary floating-point format gives outputs within the claimed gaps of the same network in exact arithmetic |

A property proved of a network in exact arithmetic ([`relu-bounds`](relu-bounds.md),
[`relu-proof`](relu-proof.md)) holds for the network as deployed only up to the distance between
the two at the same input. A `relu-float-gap` certificate bounds that distance. It has the fields
of a [`relu-float-bounds`](relu-float-bounds.md) certificate (`format`, `products`, `output`,
`subnormals`, `layers`, `inputLow`, `inputHigh`, `splits`, `training`, `name`), with a claimed
gap per output, `gap`, instead of output bounds:

```json
{ "kind": "relu-float-gap", "format": "binary16",
  "layers": [ ... ], "inputLow": [-1, -1], "inputHigh": [1, 1], "splits": [4, 4],
  "gap": [0.08] }
```

It claims that for every input `x` of the box, every output `y'` of the network run at `x` in
the format (every rounding to nearest the model allows, the sums in any order and grouping,
with or without fused multiply-add) and the exact output `y` at the same `x` satisfy
`|y'[k] − y[k]| ≤ gap[k]` for every output `k`. The floating-point model, mixed precision and
`"subnormals": "flush"` are those of `relu-float-bounds`.

**What the checker computes.** On each cell of the split box, layer by layer: the interval
`[l, u]` of each exact value (interval propagation, as `relu-bounds`) and a bound `e` on the
distance of the value as run (`e = 0` for the inputs, read by both). A value as run then lies
in the widened box `[l − e, u + e]`, so a row `w, b` has the gap

`g = rowErr([l − e, u + e]) + Σ |w_i| e_i`, rounded up,

where `rowErr` is the bound on the rounding error of the row of `relu-float-bounds` over that
box, and `Σ |w_i| e_i` the error carried in from the inputs. ReLU does not increase a distance;
and when the exact value of a row is at most `h` with `h + g ≤ 0`, both values are at most `0`
and ReLU gives `0` to both, so the gap after ReLU is `min(g, max(0, h + g))`. It checks the
conditions of `rowErr` on each widened box (no product, partial sum or output may overflow,
`n u < 1` for the sums), and that the gaps of the last layer are at most the claimed ones.

**What it proves**: `Cert.VerifiedReluFloatGap.near` (and `abs_sub_le`, output by output):
**every input in the box gives, run in floating point, outputs within the claimed gaps of the
exact outputs at the same input** (`NeuralNet.evalF_near_of_cells`, through
`NeuralNet.evalF_near_gaps`; `Englib/Core/NeuralNet/FloatGap.lean`,
`Englib/Cert/Core/NeuralNetFloatGap.lean`). Rounding to nearest meets the model: as for
`relu-float-bounds` (`Cert.rounds_fmtOfName`, `Cert.rounds_fmtOfName_flush`).

**What it does not prove**: that the program follows the model (other rounding directions,
flushing subnormal numbers without `"subnormals": "flush"`, approximate operations are not
covered). Both networks read the same inputs: an input that is not a number of the format is
rounded before the network runs, and that rounding is not covered (put the rounded inputs in
the box). The gaps are absolute, componentwise; no relative or normwise form is checked. They
are worst-case bounds and grow with depth (by about `Σ |w_i|` per layer): a run at random inputs
usually stays far below them. The weights are those given. Whether the network is an accurate
model is a validation question.

**Producer.** `relu_float_gap` and `relu_float_gap_certificate` in
`python/englib_cert/neural_net_float_gap.py`; example `examples/python/relu_float_gap.py`.
Schema: [`schemas/relu-float-gap.schema.json`](../../schemas/relu-float-gap.schema.json).
