# Training step certificates

| `kind` | Claim |
|---|---|
| `"training-step"` | the stored weights of a ReLU network after one step of training are the step of gradient descent on the stated batch, within a tolerance |

A certificate of kind `training-step` gives the `layers` of the network before the step (`weights`,
one row per neuron, and `bias`; `max 0` between layers, not after the last), the batch (`inputs`,
`targets`), the learning `rate`, the network after the step (`newLayers`) and the `tolerance`:

```json
{ "kind": "training-step",
  "layers": [ { "weights": [[1]], "bias": [0] } ],
  "inputs": [[2]], "targets": [[0]], "rate": "1/10",
  "newLayers": [ { "weights": [["3/5"]], "bias": ["-1/5"] } ],
  "tolerance": 0 }
```

The loss is the mean over the batch of `½ Σ (output − target)²`. With `g` its gradient by the
weights `w`, the step is `v' = momentum · v + g + weightDecay · w` and `w' = w − rate · v'`;
`momentum`, `velocity` (`v`, 0 by default) and `weightDecay` are optional, and `newVelocity` is
compared too when given. The checker computes `g` by backpropagation in exact arithmetic and
compares every weight and bias. A refusal names the first neuron that differs.

Where a hidden neuron computes exactly 0 the loss may have no derivative; the derivative 0 is taken
there, as training libraries do, and the checker says at how many places.

Verdict: `step-verified`. At most 2 000 000 weights times examples.

Schema: [`schemas/training-step.schema.json`](../../schemas/training-step.schema.json);
definitions: `Englib/Core/NeuralNet/Training.lean`,
`Englib/Cert/Core/NeuralNetTraining.lean`. Python: `training_step_certificate(layers=..., inputs=...,
targets=..., rate=..., new_layers=..., tolerance=...)`.

**What it proves**: every stored number is within the tolerance of the step computed exactly
(`VerifiedTrainingStep.weights_near`), and the gradient used is the derivative of the mean loss
(`VerifiedTrainingStep.derivative`).

**What it does not prove**: that the batch and the rate are those the training used, that the rest
of the training took such steps, that the network learns what it should, or anything about other
optimisers (Adam) and losses (cross-entropy), which are not covered yet.
