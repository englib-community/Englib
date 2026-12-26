# Network graphs (convolutions, residual connections, pooling): a property of the network as deployed

| `kind` | Claim |
|---|---|
| `"net-graph-deployed"` | every input in a box gives outputs `y` of a network graph, **as run** in floating point, with `objective · y ≤ bound` (and each further claim; or at least one of several claims) |

A [`net-graph-proof`](net-graph-proof.md) is about a network in exact arithmetic. A
[`net-graph-float-bounds`](net-graph-float-bounds.md) covers rounding, with interval bounds only. This kind
has the claims and the proofs of the first, and the arithmetic of the second.

```json
{ "kind": "net-graph-deployed", "format": "binary16",
  "nodes": [ { "op": "conv2d", ... }, { "op": "relu" }, { "op": "dense", ... } ],
  "inputLow": [...], "inputHigh": [...],
  "objective": [-1, 1, 0], "bound": 0,
  "proof": [ {"ranges": true}, {"backward": [{}]} ] }
```

- `format`, `products`, `output`, `subnormals` and `library` are those of `net-graph-float-bounds`;
- all the rest is that of `net-graph-proof`. **The bounds are on the outputs as computed.**

**What the checker computes.** On the boxes of the nodes, it bounds the rounding error `E_j` of each output
`y_j` of an operation, from the inputs as computed. Then `y_j` is the exact result plus an error of at most
`E_j`. When the claim is carried back, the operation costs `Σ |A_j| E_j`, with the coefficients `A_j` that
reach it. So each error counts for what it does to the claim, and an error that comes through two branches of a
residual connection may cancel. `{"ranges": true}` narrows the boxes, and bounds the errors again there.

**Products and softmax.** A `mul`, a `square` and a `reciprocal` have the error of one rounding, as an `add`.
`exp`, `sin` and `cos` have lines, moved apart by the declared accuracy of the library. A softmax as run is
within a computed bound of the exact softmax of the same inputs
(`Englib/Core/NeuralNet/SoftmaxError.lean`, `softF_err`), so it has the planes of `net-graph-proof`; this
needs the default `"subtractMax": true`, otherwise it is known by its box only.

The boxes and the errors of the affine maps are computed in integers, on a grid of `2^(−80)`, rounded
outward.

**What it proves**: `Cert.VerifiedGraphDeployed.holds`: **every input `x` of the box, and every output `y` that the
network may compute at `x`, meet every claim**; `holds_any`: with `anyOf`, at least one of its claims. "May
compute" (`NeuralNet.GEvalF`) is every rounding that the model allows and every order of the sums. The proofs
are in `Englib/Core/NeuralNet/GraphDeployed.lean` (`run_float`, `affineF_mem`, `soundF_all`).

**What it does not prove**:

- that the program follows the stated arithmetic (see
  [`net-graph-float-bounds`](net-graph-float-bounds.md) for what the model leaves out);
- that a sigmoid computed from the exponential follows its input: it is known by its box only (declare
  `"sigmoid"` to have lines);
- the accuracy of the library of a sigmoid, tanh, softmax, `exp`, `sin` or `cos`: it is declared, and the report says so;
- the rounding of an input before the network reads it: the box is that of the numbers it reads;
- that the operations and weights are those of the device;
- whether the network is an accurate model.

Integer networks are covered for dense networks only, by [`relu-deployed`](relu-deployed.md).

A refusal does not say that the claim is false for the device: the errors are worst cases.

**Producer.** `net_graph_deployed_certificate` in `python/englib_cert/neural_net_graph_deployed.py`: the arguments of
`net_graph_proof_certificate`, with `fmt`, `products`, `output`, `subnormals` and `library`. It needs numpy.
Example: `examples/python/cnn_deployed.py`. Schema:
[`schemas/net-graph-deployed.schema.json`](../../schemas/net-graph-deployed.schema.json); authoritative
definitions: `Englib/Core/NeuralNet/GraphDeployed/Defs.lean`, `Englib/Cert/Core/NeuralNetGraphDeployed.lean`.
