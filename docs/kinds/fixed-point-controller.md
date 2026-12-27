# Fixed-point controller certificates

| `kind` | Claim |
|---|---|
| `"fixed-point-controller"` | a state feedback computed with integers keeps every state within its bound, and its readings and accumulators within their integer types, at every step |

A digital controller reads each state as an integer `y_j` (`x_j ≈ step_j · y_j`), multiplies by
integer gains in an integer accumulator, and scales and rounds the result into the command. A
`fixed-point-controller` certificate claims that, from every start in an ellipsoid
`xᵀ P x ≤ 1`, the plant `x[k+1] = A x[k] + B u[k]` stays in it at every step, **whatever the
rounding does within its bounds**, so that every state stays within its bound and **no reading
or accumulator ever overflows**.

The checker builds the loop the integers really implement, with the effective gain
`K_q = scale · gain_ij / step_j`, and treats the errors as a disturbance of at most
`δ_i = Σ_j |K_q ij| · measurementError_j + commandError` on each command. It checks the
invariant ellipsoid of that loop (as for `dlti-invariant-ellipsoid`) with `μ ≥ Σ_i δ_i²`, one
limit `|x_j| ≤ stateBound_j` per state, and then that `(stateBound_j + measurementError_j) /
|step_j|` fits in `measurementBits` bits and `Σ_j |gain_ij| (stateBound_j + measurementError_j) /
|step_j|` in `accumulatorBits` bits (signed). A refusal names the first check that fails, for
instance the accumulator that would overflow and its largest term.

**Inputs refused**: a system with no state.

Schema: [`schemas/fixed-point-controller.schema.json`](../../schemas/fixed-point-controller.schema.json);
authoritative definitions: `Englib/Control/FixedPoint.lean`,
`Englib/Cert/Control/FixedPoint.lean`.

| Field | Type | Meaning |
|---|---|---|
| `A`, `B` | `n × n`, `n × m` rationals | the plant |
| `gain` | `m × n` integers | the gains as stored |
| `scale` | rational | command `i` is about `scale · Σ_j gain_ij y_j` |
| `step`, `measurementError` | `n` rationals | reading `j`: `|step_j y_j − x_j| ≤ measurementError_j` |
| `commandError` | rational | `|u_i − scale · accumulator_i| ≤ commandError` |
| `stateBound` | `n` rationals | `|x_j| ≤ stateBound_j` in the ellipsoid |
| `measurementBits`, `accumulatorBits` | integers | widths of the signed integer types |
| `P`, `lambda`, `kappa`, `mu`, `LM`, `DM` | as for `dlti-invariant-ellipsoid` | the ellipsoid of the loop `A + B K_q` |
| `stateLimits` | `n` × `{L, D}` | `[[X_j², e_jᵀ], [e_j, P]] = L · diag(D) · Lᵀ` |

What is still needed as evidence: the plant model, that each reading is within its error of the
state (the converter and the rounding of the code), that each command is within its error of the
scaled accumulator, and that the start is in the ellipsoid. That the compiled code computes what
its source says is a separate question.
