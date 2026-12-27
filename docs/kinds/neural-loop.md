# A plant steered by a neural network, at every step or at every instant

| `kind` | Claim |
|---|---|
| `"neural-loop"` | the state of a plant steered by a neural network, linear or not, stays in a chain of regions, and meets its limits, at every step (at every instant for a differential equation), whatever the disturbances and errors within their bounds |

A property of a network says what it answers. It does not say what the machine does when the network steers
it, step after step. This kind is about the loop:

> `x⁺ = A x + B (u + v) + w + c`, with the command `u = net(x + e)`.

The disturbance `w`, the error `v` of the command and the error `e` of the measured state may take any value
within their bounds, and another one at each step.

The plant has one of three forms:

| Fields | The plant | What is proved |
|---|---|---|
| `A`, `B`, `offset` | linear: `x⁺ = A x + B (u + v) + w + c` | the state at every step |
| `plant` | any formula of the operations below: `x⁺ = F(x, u + v) + w` | the state at every step |
| `plant`, `period` | a differential equation: `x' = F(x, u + v) + w(t)`, the command held for one period | the state at **every real time** |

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
| `plant` | operations of `net-graph-proof` | instead of `A`, `B` and `offset`: node 0 is the state, then the applied command `u + v`; the last node has `n` entries |
| `period` | rational above 0 | with `plant`: the time `h` between two samples; the plant then gives the speed of the state |
| `nodes` | operations of [`net-graph-proof`](net-graph-proof.md) | the controller: node 0 is the measured state, the output the `m` commands |
| `disturbance`, `commandError`, `measurementError` | `n`, `m`, `n` rationals, at least 0 | bounds of each `\|w_i\|`, `\|v_j\|`, `\|e_i\|` (default 0) |
| `basis`, `inverse` | `n × n` rationals | the coordinates `T` of the regions, and `T⁻¹` (default: the identity) |
| `regions` | list of `low`, `high` (`n` rationals each) | region `k`: the states `x = T z` with `z` between the two. With `period`, also `drift` and `during` (`low` and `high` each), see below |
| `limits` | list of `weights` (`n` rationals), `bound` | `weights · x ≤ bound`, to hold at every step |
| `proofs` | one tree of `net-graph-proof` per region | region `k` goes into region `k + 1`, the last one into itself |

**Why coordinates.** A box in the states themselves is hardly ever kept: from a corner with a large speed, the
position leaves it at the next step. Along the directions in which the controlled plant shrinks (the
eigenvectors of its linear part, for real eigenvalues), boxes are kept.

**What the checker computes.** A step of the loop is a network graph from `(z, w, v, e)` to the next `z`: the
measured state `T z + e`, the controller, then `T⁻¹ (A T z + B u + B v + w + c)`. The checker builds this
graph and its claims, two per coordinate: claim `2 i` for the upper end of coordinate `i`, claim `2 i + 1` for the
lower one. Then it checks each proof as for `net-graph-proof`, that `T T⁻¹` is the identity, and the limits.

**A plant that is not linear.** Its operations stand after the controller, in the same graph: `mul` for a product of
states, `square`, `sin`, `cos`, `exp`, `reciprocal`, and all those of a network. The bounds go back through the plant
and then through the controller, so they see that the command depends on the state. This form is for a system that
does go step by step, or for the step of a solver. A solver's step is not the motion of a machine: its error must be
in `disturbance`. For a machine, give the differential equation and the `period`.

```json
{ "kind": "neural-loop", "period": "1/25",
  "plant": [ {"op": "sparse", "rows": [[[0, 1]]], "bias": [0]}, {"op": "sin"},
             {"op": "dense", "weights": [[0], ["19.62"]], "bias": [0, 0]},
             {"op": "sparse", "input": 0, "rows": [[[1, 1]], [[2, 1]]], "bias": [0, 0]},
             {"op": "add", "inputs": [3, 4]} ],
  "nodes": [...], "disturbance": [0, "1/10"], "basis": [[1, 1], [-4, -8]], "inverse": [[2, "1/4"], [-1, "-1/4"]],
  "regions": [ {"low": ["-0.8", "-0.4"], "high": ["0.8", "0.4"],
                "drift": {"low": [...], "high": [...]}, "during": {"low": [...], "high": [...]}}, ... ],
  "proofs": [...] }
```

**A plant that is a differential equation.** The network reads the state at the start of each period, and its command
is held until the next one. Nothing is replaced by a step of a solver. For a period that starts at `x₀ = T z`, write
the state as `x(t) = T (z + d(t))`. One graph, with inputs `(z, v, e, d, w)`, gives three groups of `n` numbers, and
the proof bounds each of them:

1. `h T⁻¹ F(T (z + d), u)` is in the box `drift`, for every `d` of this box, which holds 0 inside. A `d(t)` that starts
   at 0 with such a speed cannot reach the border of the box before the time `h`, so it stays in it. No Lipschitz
   constant is needed, and no exponential.
2. `z + h T⁻¹ F(x₀, u)`, an Euler step, is in the region `during`.
3. `z + h T⁻¹ F(x₀, u) + h²/2 T⁻¹ G` is in the next region, where `G` is how fast `F` changes along the motion: its
   derivative in the direction of the speed `F + w`. This is the Euler step with a bound of all that it leaves out.

At a time `s` of the period the same bound is `z + s T⁻¹ F(x₀, u) + s²/2 T⁻¹ G`, which is between the start, the Euler
step and the bound at the end. The region `during` must hold this region, the Euler step and the next region: then it
holds the state during the whole period.

The checker writes `G` itself, as more operations of the graph, by the rules of derivatives
(`Englib/Core/NeuralNet/Tangent.lean`). So with `period` the plant may only have `dense`, `sparse`, `conv2d`, `scale`,
`add`, `mul`, `square`, `sin`, `cos`, `exp` and `reciprocal`; the controller may have any operation. For the
claims, coordinates `0` to `n − 1` are the drift, the next `n` the Euler step, and the last `n` the next
sample. The disturbance may change at every instant and jump; what it adds, at most `h Σ_k |T⁻¹_ik| W_k` to coordinate
`i`, is taken off every bound.

**What it proves** for a linear plant: `Cert.VerifiedNeuralLoop.stays`: **for every motion of the loop that starts in the first region, the
state at time `t` is in region `min(t, N)`, for ever**, whatever `w`, `v` and `e` within their bounds at each step;
`limits_hold`: every limit holds at every time. The states are real numbers (`Control.NeuralLoop.Next`,
`Englib/Control/NeuralLoop.lean`).

With `plant`, `Cert.VerifiedPlantLoop.stays` and `limits_hold` say the same of every motion with
`x(t + 1) = F(x(t), net(x(t) + e) + v) + w`, `F` being the formula over the real numbers, with the true sine and the true
products (`Control.NeuralLoop.Plant.Next`, `Englib/Control/NeuralLoop/Plant.lean`).

With `period`, `Cert.VerifiedFlowLoop.stays` is about every solution `x(t)` of the differential equation, until any time
`H` (`Control.NeuralLoop.Flow.Motion`, `Englib/Control/NeuralLoop/Flow.lean`): **at the sample `k` the state is in region
`min(k, N)`, and until the next sample in its region `during`**. `limits_hold`: every limit holds at **every real time**
from 0 to `H`. The solution has no jumps, and its slope to the right is `F + w(t)`.

**What it does not prove**:

- that the plant follows the model, linear or not: friction, bending, slip of the tyres. Put a bound of what the model
  leaves out into `disturbance`, and limit the states to where this bound holds with `limits`;
- that the differential equation has a solution. The theorem holds for each one, as long as it lasts;
- with `period`: a delay between the reading and the command, samples that are not exactly one period apart, or an
  error of the command that changes during a period (what it does to the speed of the state may go into
  `disturbance`);
- the rounding of the network: it goes into `commandError`;
- without `period`: anything between two sampling times, or about a delay;
- that the state gets close to a point: it gets into the last region, and stays there.

**Limits.** The regions are boxes, in fixed coordinates. The work grows with the number of parts into which the
region must be cut, quickly with the number of states: the examples have two and three. With `period`, what the
Euler step leaves out is bounded over the whole box of the period: it is about `h²`, so long periods and wide regions do
not pass, though the claim may hold.

**Related work.** Akinwande, Kochenderfer and Barrett ([arXiv:2609.16298](https://arxiv.org/abs/2609.16298)) also carry
bounds back through the plant and the controller in one graph, over a chosen number of steps; they test their method
on differential equations replaced by Euler steps. Schilling, Forets and Guadalupe
([arXiv:2112.09197](https://arxiv.org/abs/2112.09197)) follow the differential equation, with the command held, until a
chosen time, with Taylor models and zonotopes. Here the regions are simple boxes and the last one goes into itself, so
the claim has no end in time, and a proved checker accepts it.

**Producer.** `neural_loop_certificate` in `python/englib_cert/neural_loop.py`: it raises `GraphCounterexample` with a
state that leaves its region; for a differential equation, a simulation finds it. `neural_loop_regions` finds a chain
from a first region; the certificate finds `drift` and `during`. Both need numpy. Examples:
`examples/python/neural_pendulum.py` (linear), `examples/python/neural_pendulum_instant.py` (a pendulum with its sine, at
every instant), `examples/python/neural_vehicle.py` (products of states, at every instant and by steps). Schema:
[`schemas/neural-loop.schema.json`](../../schemas/neural-loop.schema.json); authoritative definitions:
`Defs.lean` in `Englib/Control/NeuralLoop/`, `Englib/Control/NeuralLoop/Plant/` and `Englib/Control/NeuralLoop/Flow/`,
`Englib/Cert/Control/NeuralLoop.lean`.
