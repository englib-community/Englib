# A plant steered by a neural network, at every step

| `kind` | Claim |
|---|---|
| `"neural-loop"` | the state of a linear plant steered by a neural network stays in a chain of regions, and meets its limits, at every step, whatever the disturbances and errors within their bounds |

A property of a network says what it answers. It does not say what the machine does when the network steers
it, step after step. This kind is about the loop:

> `x⁺ = A x + B (u + v) + w + c`, with the command `u = net(x + e)`.

The disturbance `w`, the error `v` of the command and the error `e` of the measured state may take any value
within their bounds, and another one at each step.

```json
{ "kind": "neural-loop",
  "A": [["1.003924", "0.02"], ["0.3924", "1.003924"]], "B": [["0.0002"], ["0.02"]],
  "nodes": [ { "op": "dense", ... }, { "op": "tanh" }, ..., { "op": "dense", "weights": [[12]], "bias": [0] } ],
  "disturbance": ["1/20000", "1/200"], "commandError": ["1/20"], "measurementError": ["1/2000", "1/200"],
  "basis": [["0.19", "-0.09"], [-1, 1]], "inverse": [[...], [...]],
  "regions": [ {"low": ["-0.4", "-0.6"], "high": ["0.4", "0.6"]}, ... ],
  "limits": [ {"weights": [1, 0], "bound": "0.131"} ],
  "proofs": [ [ {"ranges": true}, {"backward": [{}, {}, {}, {}]} ], ... ] }
```

| Field | Type | Meaning |
|---|---|---|
| `A`, `B` | `n × n`, `n × m` rationals | the plant over a sampling step |
| `offset` | `n` rationals | the constant term `c` (default 0) |
| `nodes` | operations of [`net-graph-proof`](net-graph-proof.md) | the controller: node 0 is the measured state, the output the `m` commands |
| `disturbance`, `commandError`, `measurementError` | `n`, `m`, `n` rationals, at least 0 | bounds of each `\|w_i\|`, `\|v_j\|`, `\|e_i\|` (default 0) |
| `basis`, `inverse` | `n × n` rationals | the coordinates `T` of the regions, and `T⁻¹` (default: the identity) |
| `regions` | list of `low`, `high` (`n` rationals each) | region `k`: the states `x = T z` with `z` between the two |
| `limits` | list of `weights` (`n` rationals), `bound` | `weights · x ≤ bound`, to hold at every step |
| `proofs` | one tree of `net-graph-proof` per region | region `k` goes into region `k + 1`, the last one into itself |

**Why coordinates.** A box in the states themselves is hardly ever kept: from a corner with a large speed, the
position leaves it at the next step. Along the directions in which the controlled plant shrinks (the
eigenvectors of its linear part, for real eigenvalues), boxes are kept.

**What the checker computes.** A step of the loop is a network graph from `(z, w, v, e)` to the next `z`: the
measured state `T z + e`, the controller, then `T⁻¹ (A T z + B u + B v + w + c)`. The checker builds this
graph and its claims, two per coordinate: claim `2 i` for the upper end of coordinate `i`, claim `2 i + 1` for the
lower one. Then it checks each proof as for `net-graph-proof`, that `T T⁻¹` is the identity, and the limits.

**What it proves**: `Cert.VerifiedNeuralLoop.stays`: **for every motion of the loop that starts in the first region, the
state at time `t` is in region `min(t, N)`, for ever**, whatever `w`, `v` and `e` within their bounds at each step;
`limits_hold`: every limit holds at every time. The states are real numbers (`Control.NeuralLoop.Next`,
`Englib/Control/NeuralLoop.lean`).

**What it does not prove**:

- that the plant is linear. Put a bound of what the model leaves out into `disturbance`, and limit the states to
  where this bound holds with `limits`;
- the rounding of the network: it goes into `commandError`;
- anything between two sampling times, or about a delay;
- that the state gets close to a point: it gets into the last region, and stays there.

**Producer.** `neural_loop_certificate` in `python/englib_cert/neural_loop.py`: it raises `GraphCounterexample` with a
state that leaves its region. `neural_loop_regions` finds a chain from a first region. Both need numpy. Example:
`examples/python/neural_pendulum.py`. Schema:
[`schemas/neural-loop.schema.json`](../../schemas/neural-loop.schema.json); authoritative definitions:
`Englib/Control/NeuralLoop/Defs.lean`, `Englib/Cert/Control/NeuralLoop.lean`.
