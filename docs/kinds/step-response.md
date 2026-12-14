# First-order step response certificates

| `kind` | Claim |
|---|---|
| `"step-response"` | a first-order process has made at least a share of its change a time after a step, and at every later time |

A `step-response` certificate claims that a first-order process (a tank, a heater, a sensor) with
time constant `τ` has made at least a given share of its change a time `t` after a step, and at
every later time (`Englib.Chemical.FirstOrder`): the response is `G u (1 − e^(−t/τ))`. The checker
bounds the exponential exactly. Units: one time unit for `τ` and `t`; the share is a fraction.

**What it does not prove**: a first-order process with no dead time, starting at rest, with a time
constant identified for this operating point. Higher-order or nonlinear processes need other checks.

Schema: [`schemas/step-response.schema.json`](../../schemas/step-response.schema.json);
authoritative definitions: `Englib/Chemical/FirstOrder.lean`,
`Englib/Cert/Chemical/StepResponse.lean`.
