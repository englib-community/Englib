# Neural networks: equivalence of two networks over a box

| `kind` | Claim |
|---|---|
| `"relu-equivalence"` | at every input of a box, two feed-forward ReLU networks of the same shape (a network and its pruned, rounded or fused copy), both in exact arithmetic, give outputs within the claimed gaps of each other |

A network is rarely deployed as it was trained: small weights are pruned, weights are rounded to
a shorter format, an exporter fuses a normalisation into the dense layer before it. A property
proved of one network ([`relu-bounds`](relu-bounds.md), [`relu-proof`](relu-proof.md)) holds for
the other only up to the distance between their outputs at the same input. A `relu-equivalence`
certificate bounds that distance:

```json
{ "kind": "relu-equivalence",
  "layers":  [ { "weights": [[1], [1]], "bias": [0, -1] },
               { "weights": [[1, -1]], "bias": [0] } ],
  "layers2": [ { "weights": [[1], [0.9]], "bias": [0, -1] },
               { "weights": [[1, -1]], "bias": [0.01] } ],
  "inputLow": [-1], "inputHigh": [2], "splits": [3],
  "gap": [0.21] }
```

It claims that for every input `x` of the box, the outputs `y1` of the first network (`layers`)
and `y2` of the second (`layers2`) satisfy `|y2[k] − y1[k]| ≤ gap[k]` for every output `k`. Both
networks are as in `relu-bounds`: affine layers, ReLU between them, none after the last, in exact
arithmetic. `splits`, `training` and `name` are those of `relu-bounds`.

**The same shape.** The two networks must have as many layers, and layers of the same sizes. A
copy with other hidden widths (a distilled network, a pruned network with its zero rows removed)
is refused: pad the smaller network with zero rows and columns, which does not change what it
computes.

**An affine map per output.** A layer of the first network may have `scale` and `shift`, one
number per output (each optional): the layer computes `scale ⊙ (W x + b) + shift`, then ReLU
(except after the last layer). This is a batch normalisation at inference after a dense layer,
with `scale = γ / √(σ² + ε)` and `shift = β − scale · μ` given as exact numbers (the square root
is the number the runtime divides by; it is not checked). The checker fuses the map into the
dense layer in exact arithmetic, `(scale ⊙ W) x + (scale ⊙ b + shift)`, which is the same map
(`NeuralNet.PLayer.affine_fuse`). So when `layers2` is the exact fusion of `layers`, the
certificate may claim `"gap": [0, ...]`, and the checker proves that the two networks give the
same outputs (`scale` and `shift` on a layer of `layers2` are refused: give the second network
fused):

```json
{ "kind": "relu-equivalence",
  "layers":  [ { "weights": [[1], [1]], "bias": [0, -1], "scale": [2, "1/3"], "shift": [0.5, 0] },
               { "weights": [[1, -1]], "bias": [0] } ],
  "layers2": [ { "weights": [[2], ["1/3"]], "bias": [0.5, "-1/3"] },
               { "weights": [[1, -1]], "bias": [0] } ],
  "inputLow": [-1], "inputHigh": [2], "gap": [0] }
```

**What the checker computes.** On each cell of the split box, layer by layer: the box
`[l1, u1]` of the values of the first network (fused), the box `[l2, u2]` of those of the second
(interval propagation, as `relu-bounds`), and a bound `e` on their distance (`e = 0` for the
inputs, read by both). For a row `w1, b1` of the first network and the row `w2, b2` of the
second,

`w2 · x2 + b2 − (w1 · x1 + b1) = (w2 − w1) · x1 + (b2 − b1) + w2 · (x2 − x1)`,

so the difference is at most `max(hi, −lo) + Σ |w2_i| e_i` in magnitude, where `[lo, hi]` is the
range of `(w2 − w1) · x1 + (b2 − b1)` over `[l1, u1]` (at most
`Σ |w2_i − w1_i| |x1_i| + |b2 − b1|`, and `0` for equal rows). The same with the roles exchanged
gives a second bound, with the range over `[l2, u2]` and `Σ |w1_i| e_i`; the row's bound `g` is
the smaller. ReLU does not increase a distance; after it both values lie in
`[0, max(0, h1, h2)]`, `h1` and `h2` the upper bounds of the row in the two networks, and when
`h1 + g ≤ 0` both are `0`: the bound after ReLU is `min(g, max(0, h1 + g), max(0, h1, h2))`, `0`
for a row inactive in both. The checker checks that the bounds of the last layer are at most the
claimed gaps. The cost is that of interval propagation through both networks, a few passes over
the weights per cell.

**What it proves**: `Cert.VerifiedReluEquivalence.near` (and `abs_sub_le`, output by output):
**every input in the box gives outputs of the two networks within the claimed gaps of each
other**, the first network with its affine maps per output applied as written
(`NeuralNet.evalP`); `near_fused`: the same against the fused first network, a network of
`NeuralNet.eval` (`NeuralNet.evalP_eq_eval`); `eq_of_zero`: claimed gaps of `0` mean equal
outputs (`NeuralNet.evalP_near_of_cellsE`, through `NeuralNet.eval_near_gapsE` and
`NeuralNet.row_diff`; `Englib/Core/NeuralNet/Equiv.lean`,
`Englib/Cert/Core/NeuralNetEquiv.lean`).

**What it does not prove**: anything about either network as run in floating point or in
integers ([`relu-float-gap`](relu-float-gap.md) and [`quantized-net-gap`](quantized-net-gap.md)
bound those distances, and the distances add). The bound is by intervals: it grows with the depth
(by about `Σ |w_i|` per layer) and with the width of the box, so it may be well above the
greatest difference; a finer split tightens it. The gaps are absolute, componentwise. The
weights of each network are those given: that they are the weights of the trained and of the
deployed network is not checked. Whether either network is an accurate model is a validation
question.

**Producer.** `relu_equivalence` and `relu_equivalence_certificate` in
`python/englib_cert/neural_net_equiv.py`, with `prune_layers`, `round_layers` (decimal digits or
a binary format), `batch_norm_affine` and `fuse_layers` to make the copies; example
`examples/python/relu_equivalence.py`.
Schema: [`schemas/relu-equivalence.schema.json`](../../schemas/relu-equivalence.schema.json).
