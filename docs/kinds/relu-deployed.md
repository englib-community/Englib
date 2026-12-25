# Neural networks: a property of the network as deployed

| `kind` | Claim |
|---|---|
| `"relu-deployed"` | every input in a box (cut by linear constraints, if given) gives outputs of a feed-forward ReLU network, **as run** in floating point or in integers, with `objective · y ≤ bound` (and each further claim; or at least one of several claims) |

A [`relu-proof`](relu-proof.md) is about a network in exact arithmetic. A
[`relu-float-gap`](relu-float-gap.md) or a [`quantized-net-gap`](quantized-net-gap.md) bounds the
distance between that network and the one that runs. This kind joins the two: one certificate, whose
claim is about the outputs that the device computes.

```json
{ "kind": "relu-deployed",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [0, 0], "inputHigh": [1, "3/10"], "splits": [32, 4],
  "objective": [-1, 1], "bound": 0,
  "float": { "format": "binary16" },
  "gap": [0.09, 0.09],
  "nodes": [ {"split": [1, 0]}, {"leaf": [...]}, {"leaf": [...]} ] }
```

- `objective` and `bound`, `claims`, `anyOf`, `inputConstraints` and `nodes` are those of `relu-proof`.
  **The bounds are on the outputs as deployed.**
- Give one of `float` and `integers`:
  - `float`: `format`, `products`, `output`, `subnormals`, as in `relu-float-gap`;
  - `integers`: `rounding`, `accumulatorBits`, `inputScale`, `inputZero`, `inputMin`, `inputMax`,
    `layers`, `outputScales`, as in `quantized-net-gap`. The reference network is `layers`, and the
    claims are about the dequantised outputs `s_out (q − z_out)`.
- `gap` bounds, for each output, the distance between its deployed and its exact value. `splits` cuts
  the box for the computation of these gaps only.

**What the checker computes.** It checks the gaps, as the two other kinds do, for the same network and the
same box. It lowers each bound by what the gaps may cost, `Σ |objective_k| gap_k`. Then it checks the
proof tree for these stricter claims on the network in exact arithmetic.

**What it proves**: `Cert.VerifiedReluDeployed.holds`: **every input `x` of the input set, and every
output `y` that the deployed network may give at `x`, meet every claim**; `holds_any`: with `anyOf`, at
least one of its claims. "May give" (`Cert.Deployment.Runs`) is, in floating point, every rounding the
model allows and every order of the sums; in integers, the one output of the integer network. The step
between the two networks is `NeuralNet.Deployed.claims_of_near`
(`Englib/Core/NeuralNet/Deployed.lean`).

**What it does not prove**: that the program follows the stated arithmetic (see
[`relu-float-bounds`](relu-float-bounds.md) and [`quantized-net-bounds`](quantized-net-bounds.md)).
In floating point, the rounding of an input before the network reads it is not covered; in integers it
is. The weights are those given. Whether the network is an accurate model is a validation question.

A refusal does not say that the claim is false for the device. The gaps are worst cases: finer
`splits`, or a wider format for the sums, lower them.

**Producer.** `relu_deployed_certificate` in `python/englib_cert/neural_net_deployed.py`: give `fmt`, or
`integers`. It raises `ReluCounterexample` when the claim is false for the exact network, and
`DeployedMarginError` when the claim holds there by less than the gap. Example:
`examples/python/deployed_network.py`. Schema:
[`schemas/relu-deployed.schema.json`](../../schemas/relu-deployed.schema.json); authoritative
definitions: `Englib/Core/NeuralNet/Deployed/Defs.lean`, `Englib/Cert/Core/NeuralNetDeployed.lean`.
