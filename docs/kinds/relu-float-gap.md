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
  "gap": [0.057] }
```

It claims that for every input `x` of the box, every output `y'` of the network run at `x` in
the format (every rounding to nearest the model allows, the sums in any order and grouping,
with or without fused multiply-add) and the exact output `y` at the same `x` satisfy
`|y'[k] − y[k]| ≤ gap[k]` for every output `k`. The floating-point model, mixed precision and
`"subnormals": "flush"` are those of `relu-float-bounds`.

**What the checker computes.** On each cell of the split box, layer by layer: the interval
`[l, u]` of each exact value (interval propagation, as `relu-bounds`), a bound `e` on the
distance of the value as run (`e = 0` for the inputs, read by both), and a box `[fl, fh]` of the
values as run (the cell itself for the inputs). A value as run then lies in the box
`B = [max(l − e, fl), min(u + e, fh)]` (each end kept inside `[l − e, u + e]`), so a row `w, b`
has the gap

`g = E + Σ |w_i| e_i`, rounded up,

where `E` bounds the rounding error of the row over `B` and `Σ |w_i| e_i` is the error carried in
from the inputs. `E` is the bound of `relu-float-bounds` with one change: every partial sum of the
row, whatever the order, is a part of its positive terms less a part of its negative ones, so the
rounding of the sums is bounded with `M`, the larger of the totals of the positive and of the
negative terms over `B` (bias included), instead of their sum `A`:

`E₁ = (P − 1) (M + u' A + n η') + n P η + u' A + n η'`, `E = E₁ + u'' (M + E₁) + η''`

(`u, η` of the sums, `u', η'` of the products, `u'', η''` of the rounding of the outputs if any,
`n` the length of the row, `P` an upper bound of `1 / (1 − n u)`). The value as run lies within
`E` of the range of `b + w · x` over `B` (rounded outward) and within `g` of the exact range:
the intersection is its new box. ReLU does not increase a distance; after it, both values lie in
`[0, max(0, h, f)]` where `h` and `f` are the upper bounds of the exact value and of the value as
run, and when `h + g ≤ 0` both are `0`, so the gap after ReLU is
`min(g, max(0, h + g), max(0, h, f))`; the boxes go through ReLU too (so the values as run are
at least `0`). The checker checks the conditions of the error bound on each `B` (no product,
partial sum or output may overflow, `n u < 1` for the sums), and that the gaps of the last layer
are at most the claimed ones.

Every step gives at most what the first version of the checker gave (the rounding error over the
whole widened box with `A`, and `min(g, max(0, h + g))` after ReLU), so a certificate accepted
then is still accepted (each step is monotone in the box and `M ≤ A`; this is checked by
the tests, it is not a Lean theorem). On the 2-16-16-1 example network in `binary16`, the
gap goes from about 56 to about 41 times the largest gap seen at random inputs; almost all of
it comes from `M`.

**What it proves**: `Cert.VerifiedReluFloatGap.near` (and `abs_sub_le`, output by output):
**every input in the box gives, run in floating point, outputs within the claimed gaps of the
exact outputs at the same input** (`NeuralNet.evalF_near_of_cellsT`, through
`NeuralNet.evalF_near_gapsT` and the error of a sum in any order bounded by the signs of its
terms, `NeuralNet.tsum_errPN`; `Englib/Core/NeuralNet/FloatGap.lean`,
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
