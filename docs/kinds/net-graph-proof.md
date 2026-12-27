# Network graphs (convolutions, residual connections, pooling): a property proved by case splits

| `kind` | Claim |
|---|---|
| `"net-graph-proof"` | every input in a box gives an output `y` of a network graph with `objective · y ≤ bound` (and each further claim; or at least one of several claims), proved by case splits and backward linear bounds |

[`net-graph-bounds`](net-graph-bounds.md) carries intervals forward through a network graph. They widen at
each layer, and forget that two values come from the same input. A `net-graph-proof` certificate carries the
**claim** backward, from the output to the input, as [`relu-proof`](relu-proof.md) does for dense networks.
A residual connection, for one, then cancels exactly.

```json
{ "kind": "net-graph-proof",
  "nodes": [ { "op": "conv2d", ... }, { "op": "relu" }, { "op": "conv2d", ... },
             { "op": "add", "inputs": [2, 3] }, { "op": "dense", ... } ],
  "inputLow": [...], "inputHigh": [...],
  "claims": [ { "objective": [-1, 1, 0], "bound": 0 }, { "objective": [-1, 0, 1], "bound": 0 } ],
  "proof": [ {"ranges": true},
             {"split": [1, 40]},
             {"backward": [{}, {}]},
             {"backward": [{}, {"slopes": [{"op": 1, "entries": [3, 7], "values": [0.25, -1.5]}]}]} ] }
```

**The network.** `nodes` are the operations of `net-graph-bounds`: `dense`, `sparse`, `conv2d`, `scale` (a batch
normalisation at inference), `relu`, `leakyRelu`, `add`, `maxpool2d`, `maxpool`, `globalMaxPool`, `sigmoid`,
`tanh`, `softmax`, `mul`, `square`, `exp`, `reciprocal`, `sin`, `cos`. Node 0 is the input, and node `k + 1` the output of `nodes[k]`.

**The claims** are those of `relu-proof`: `objective` and `bound`, `claims` (all must hold), or `anyOf` (each
input meets at least one, which may also bear on the inputs).

**The proof** is a tree in preorder:

- `{"ranges": true}`, followed by its subtree, narrows the boxes of the nodes, one after the other: by the
  operation again, from the narrower boxes before it, then by backward bounds for the entries that matter
  (those of unknown sign that a ReLU reads; all those that a pooling, a product or a smooth function reads).
  It may have `slopes`, as below, the same for all its bounds: of use for the factors of a softmax;
- `{"split": [i, j]}` (node 0 is the input) cuts entry `j` of node `i` at `value` (default 0), and is followed by the case
  `≤ value`, then the case `≥ value`;
- `{"backward": [...]}` is a leaf, with one entry per claim (one entry with `anyOf`). An empty entry uses the
  checker's slopes. `slopes` gives others, for entries of the input of the operation `nodes[op]`, a ReLU or a
  leaky ReLU. For a `square` it gives slopes too, and for a `mul` entries `2 j` and `2 j + 1` are the slopes of
  output `j` for the first and the second factor. For a pooling or a smooth function it gives factors, for
  entries of its output: the part of the coefficient that uses the checker's line, 1 by default, 0 for the box;
  for a softmax the default is 0; `weights` weighs the claims of `anyOf` (1 each by default).

**What the checker computes.** It gathers, for each node, the coefficients of a linear form that is a lower bound
of `bound − objective · y`, starting from the output:

| Operation | With a coefficient `A` on an output |
|---|---|
| affine (`dense`, `sparse`, `conv2d`, `scale`) | its row, times `A` |
| `add` | `A` to both terms |
| `relu`, `leakyRelu` `f` | `A f(z) ≥ d z + k` on `[l, u]`, for any slope `d`; `k` is the least difference, at `l`, at `u` or at 0 |
| pooling | `A ≥ 0`: one entry, as the maximum is at least each of them; `A < 0`: the entry that dominates the others, or `A max(x) ≥ Σ d_j x_j + k` for slopes `d_j`, with `k` the least over the entry that is the maximum |
| `mul` | `A x y ≥ d x + e y + k` on the box, for any slopes `d` and `e`; the difference is linear in each variable, so `k` is its least value at the four corners. By default the slopes are `A` times the middles of the intervals of `y` and of `x` |
| `square` | `A x² ≥ d x + k`, for any slope `d` |
| `sigmoid`, `tanh`, `exp`, `reciprocal`, `sin`, `cos` | a line below (`A ≥ 0`) or above (`A < 0`) the curve, for a part of `A`, and the box of the output for the rest |
| `softmax` | a plane below or above the entry, for the part of `A` that its factor gives, and the box of the output for the rest |

At the input it takes the ends of the box. Any slopes give a true bound, so nothing in the proof has to be
trusted.

**Many bounds at once.** `ranges` needs two bounds for each entry that matters. The checker numbers all entries
of all nodes in one line, and puts each entry between two linear forms of entries before it: the lines and
planes of the table, for the slopes that it chooses itself. These forms are the same for every bound, so it
takes up to 256 bounds back in one sweep (`Englib/Core/NeuralNet/Sweep.lean`). The coefficients of an entry in
all the bounds are the *lanes* of one large integer (`Englib/Core/Lanes.lean`): one multiplication by a weight
acts on all of them. The leaves under the same `ranges` go back together too, each in its lane, with their
own slopes and cuts. All numbers are multiples of `2^(−44)` or finer, and each rounding is counted in the bound.
A claim that this does not prove, because of the rounding, is checked again one bound at a time, with exact
fractions: so nothing is refused for the speed (`GraphFast.check_of_check`).

**What it proves**: `Cert.VerifiedGraphProof.holds`: **every real input of the box gives an output that meets every
claim**, for the value of the network over the real numbers (`GOp.evalR`); `holds_any`: with `anyOf`, at least
one of its claims. The proofs are in `Englib/Core/NeuralNet/GraphFast.lean` (`planeOf_le`, `rangesFast_ok`,
`sound_all`), `Englib/Core/NeuralNet/Sweep.lean` (`run_le`) and `Englib/Core/NeuralNet/GraphProof.lean`
(`goBack_le`, `leakyConst_le`, `maxConst_le`, `ranges_inv`); those of the planes of a product in `Englib/Core/NeuralNet/ProductLine.lean`
(`mulConst_le`), and of a softmax in `Englib/Core/NeuralNet/SoftmaxLine.lean` (`plane_le`).

**What it does not prove**:

- rounding: the network's value is the exact real one
  ([`net-graph-deployed`](net-graph-deployed.md) proves the same claims with rounding included);
- that the operations are those of a given framework. Compare a few outputs with yours;
- whether the network is an accurate model.

**The lines.** The sigmoid is convex below 0 and concave above, so a line is below it on an interval as soon as
it is below a tangent on the one side and below the ends on the other
(`Englib/Core/NeuralNet/SmoothLine.lean`, `sigLines_mem`, `tanhLines_mem`). The checker chooses the lines with a
quick approximation that no proof depends on, and computes their constants with exact bounds of `e^x`. A split
and `ranges` compute them again. The exponential and the reciprocal have a tangent and a chord; the sine and
cosine a line that holds on each of 8 cells of the interval.

**The planes of a softmax.** Entry `i` is `s = 1 / Z` with `Z = Σ_j e^(x_j − x_i)`. For any `t`,
`s ≥ 2 t − t² Z`, and for `s` in `[L, H]`, `s ≤ L + H − L H Z`. Each term of `Z` is between two lines in
`x_j − x_i`. The planes of a row of `n` entries take a time in `n²`, once for each box and not for each bound.
For long rows, write the softmax with
`exp`, a sum, `reciprocal` and `mul`: the time is then in `n`, and the bounds are less tight.

**Size.** The work of `ranges` is about the number of entries that matter times the number of weights before them.
CPU time of the check, with the ranges found one bound at a time and as they are now, on a shared computer, for
networks trained on images of 8 × 8 pixels (all nine claims in one certificate, nothing split) and for attention
blocks with random weights:

| Network | ReLUs or products | Weights | One by one | Now | Memory now |
|---|---|---|---|---|---|
| residual convolutions, 16 channels | 3,328 | 0.3 million | 27 s | 2.4 s | 120 MB |
| residual convolutions, 64 channels | 13,312 | 4.5 million | 1421 s | 38 s | 0.3 to 0.6 GB |
| dense, 6 × 256 | 1,536 | 0.35 million | 56 s | 3.0 s | 150 MB |
| dense, 6 × 1024 | 6,144 | 5.3 million | 1428 s | 33 s | 0.7 to 0.8 GB |
| attention, 16 items | 2,048 | – | 158 s | 1.5 s | 80 MB |
| attention, 32 items | 8,192 | – | 2751 s | 13 s | 330 MB |
| attention, 64 items | 32,768 | – | not tried | 134 s | 470 MB |

For the large dense network much of the time goes to the reading of its weights, written as decimals (260 MB): a
network in an ONNX file is quicker to read ([`onnx-vnnlib-proof`](onnx-vnnlib-proof.md)).

**Limits.** The bounds of a product, a softmax or a curve lose something like the square of the width of its
inputs, so a wide box needs many splits. The best proofs split the inputs, which is only possible for a few of
them. A refusal does not say that the claim is false.

**Producer.** `net_graph_proof_certificate` in `python/englib_cert/neural_net_graph_proof.py` (it needs numpy;
scipy keeps large sparse layers small). It looks for a counterexample first (`GraphCounterexample`), then
splits ReLUs on their sign, poolings on which entry is the greatest, curves at 0 or in the middle, and
products on the wider of their factors. With a curve, a product or a softmax and at most 8 inputs, it halves the
input box instead, and finds the ranges again in each part. For a network of at most 1200 ReLUs and inputs it
also finds the best slopes by linear programming (with scipy), where its steps of ascent are not enough: the
multipliers of the solution are the slopes. `hints` starts from the splits and slopes that
another verifier found: a tree of `{"split": [k, j], "below": …, "above": …}` for the sign of ReLU `j` of the
`k`-th layer of ReLUs, `{"split": ["input", j], "value": v, "below": …, "above": …}` for a cut of an input, and
leaves `{"slopes": [[k, [0.5, null, …]]]}`, with the slope between 0 and 1 of the line below each ReLU. Hints are
not trusted, and the search goes on where they are not enough. `verifier_hints` makes this tree from the list
of the cases that a verifier proved ([an example with α,β-CROWN](onnx-vnnlib-proof.md#from-another-verifier)).
`onnx_nodes` reads the operations from an ONNX
file. Examples: `examples/python/cnn_proof.py`, `examples/python/attention_proof.py`
(a small attention block), `examples/python/pendulum_sine.py` (a nonlinear plant). Schema:
[`schemas/net-graph-proof.schema.json`](../../schemas/net-graph-proof.schema.json); authoritative
definitions: `Englib/Core/NeuralNet/GraphFast/Defs.lean`, `Englib/Core/NeuralNet/GraphProof/Defs.lean`,
`Englib/Cert/Core/NeuralNetGraphProof.lean`.
