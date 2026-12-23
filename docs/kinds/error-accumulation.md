# Error accumulation certificates

| `kind` | Claim |
|---|---|
| `"error-accumulation"` | an error carried from step to step of a repeated computation, amplified by at most `L` and increased by at most `δ` at each step, stays within a bound |

A certificate of kind `error-accumulation` gives the `amplification` `L ≥ 0`, the error added
per step `perStep` `δ ≥ 0`, the error at the start `initial` `e₀ ≥ 0` (default `0`), optionally
the number of `steps`, and the claimed `bound`:

```json
{ "kind": "error-accumulation", "amplification": "9/10", "perStep": 1e-6, "bound": 1e-5 }
```

Schema: [`schemas/error-accumulation.schema.json`](../../schemas/error-accumulation.schema.json);
definitions: `Englib/Core/Accumulation.lean`, `Englib/Cert/Core/Accumulation.lean`.

An iteration, a recursion, a time-stepping loop or a feedback loop carries the errors of its
earlier steps and adds its own: if each step multiplies an earlier error by at most `L` (a
Lipschitz constant of the step, in the norm of the errors) and adds at most `δ` (its rounding,
truncation or model error), the error satisfies `e_{t+1} ≤ L e_t + δ`. After `k` steps it is at
most `Lᵏ e₀ + δ (1 − Lᵏ) / (1 − L)`. When `L < 1` it never exceeds `max e₀ (δ / (1 − L))`; when
`L ≥ 1` it may grow with every step, and a bound needs a number of steps.

**What it proves** (`VerifiedErrorAccumulation.le`, from `Accumulation.accumUp_spec`): every
error sequence with these `L`, `δ` and `e₀` stays within the claimed bound, at every step up to
`steps`, or at every step for ever if `steps` is not given (then the checker requires `L < 1`
and its bound is `max e₀ (δ / (1 − L))`). With `steps`, the checker follows the bound step by
step, rounded up to keep the numbers short.

**What it does not prove**: that a given computation has this amplification and error per step;
they are the evidence the verdict lists. For rounding in linear loops computed in floating
point, `float-error-bound` (algorithm `"recurrence"`) derives them from the loop itself.
