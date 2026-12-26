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
`tanh`, `softmax`. Node 0 is the input, and node `k + 1` the output of `nodes[k]`.

**The claims** are those of `relu-proof`: `objective` and `bound`, `claims` (all must hold), or `anyOf` (each
input meets at least one, which may also bear on the inputs).

**The proof** is a tree in preorder:

- `{"ranges": true}`, followed by its subtree, narrows the boxes of the nodes, one after the other: by the
  operation again, from the narrower boxes before it, then by backward bounds for the entries that matter
  (those of unknown sign that a ReLU reads; all those that a pooling or a smooth activation reads);
- `{"split": [i, j]}` (node 0 is the input) cuts entry `j` of node `i` at `value` (default 0), and is followed by the case
  `≤ value`, then the case `≥ value`;
- `{"backward": [...]}` is a leaf, with one entry per claim (one entry with `anyOf`). An empty entry uses the
  checker's slopes. `slopes` gives others, for entries of the input of the operation `nodes[op]`, a ReLU or a
  leaky ReLU. For a pooling, a sigmoid or a tanh it gives factors, for entries of its output: the part of the
  coefficient that uses the checker's line, 1 by default, 0 for the box; `weights` weighs the claims of `anyOf` (1 each by default).

**What the checker computes.** It gathers, for each node, the coefficients of a linear form that is a lower bound
of `bound − objective · y`, starting from the output:

| Operation | With a coefficient `A` on an output |
|---|---|
| affine (`dense`, `sparse`, `conv2d`, `scale`) | its row, times `A` |
| `add` | `A` to both terms |
| `relu`, `leakyRelu` `f` | `A f(z) ≥ d z + k` on `[l, u]`, for any slope `d`; `k` is the least difference, at `l`, at `u` or at 0 |
| pooling | `A ≥ 0`: one entry, as the maximum is at least each of them; `A < 0`: the entry that dominates the others, or `A max(x) ≥ Σ d_j x_j + k` for slopes `d_j`, with `k` the least over the entry that is the maximum |
| `sigmoid`, `tanh` | a line below (`A ≥ 0`) or above (`A < 0`) the curve, for a part of `A`, and the box of the output for the rest |
| `softmax` | the box of the output |

At the input it takes the ends of the box. Any slopes give a true bound, so nothing in the proof has to be
trusted. Slopes are rounded to multiples of `2^(−40)`, and the sums over the rows are done in integers.

**What it proves**: `Cert.VerifiedGraphProof.holds`: **every real input of the box gives an output that meets every
claim**, for the value of the network over the real numbers (`GOp.evalR`); `holds_any`: with `anyOf`, at least
one of its claims. The proofs are in `Englib/Core/NeuralNet/GraphProof.lean` (`goBack_le`, `leakyConst_le`,
`maxConst_le`, `ranges_inv`).

**What it does not prove**:

- rounding: the network's value is the exact real one
  ([`net-graph-deployed`](net-graph-deployed.md) proves the same claims with rounding included);
- that the operations are those of a given framework. Compare a few outputs with yours;
- whether the network is an accurate model.

**The lines.** The sigmoid is convex below 0 and concave above, so a line is below it on an interval as soon as
it is below a tangent on the one side and below the ends on the other
(`Englib/Core/NeuralNet/SmoothLine.lean`, `sigLines_mem`, `tanhLines_mem`). The checker chooses the lines with a
quick approximation that no proof depends on, and computes their constants with exact bounds of `e^x`. A split
and `ranges` compute them again.

**Limits.** A softmax is bounded by its range only, so a claim that depends on how it follows its input needs a
small box. A refusal does not say that the claim is false.

**Producer.** `net_graph_proof_certificate` in `python/englib_cert/neural_net_graph_proof.py` (it needs numpy;
scipy keeps large sparse layers small). It looks for a counterexample first (`GraphCounterexample`), then
splits ReLUs on their sign, poolings on which entry is the greatest, and sigmoids and tanh at 0 or in the
middle. With a sigmoid or a tanh and at most 8 inputs, it halves the input box instead, and finds the ranges
again in each part. `onnx_nodes` reads the operations
from an ONNX file. Example: `examples/python/cnn_proof.py`. Schema:
[`schemas/net-graph-proof.schema.json`](../../schemas/net-graph-proof.schema.json); authoritative
definitions: `Englib/Core/NeuralNet/GraphProof/Defs.lean`, `Englib/Cert/Core/NeuralNetGraphProof.lean`.
