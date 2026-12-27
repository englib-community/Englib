# Optimal control (LQR) certificates

| `kind` | Claim |
|---|---|
| `"dlti-lqr"` | a state feedback `u = F x` costs at most `x₀ᵀPx₀`, no input sequence costs less than `x₀ᵀPl x₀`, so the gain is within `1 + gap` of the best (linear-quadratic regulator) |

A `dlti-lqr` certificate is about a state feedback `u = F x` on `x[k+1] = A x + B u`, judged by
the cost `J = Σ_k (x[k]ᵀ Q x[k] + u[k]ᵀ R u[k])`. It proves three things: the gain costs at
most `x₀ᵀ P x₀` from every starting state; **no input sequence** (whatever controller made it)
costs less than `x₀ᵀ Pl x₀`, counting its end state; and so the gain is within the factor
`1 + gap` of the best. The best gain (the linear-quadratic regulator) comes from a Riccati
equation whose solution is seldom rational: the certificate brackets it instead of trusting
it. Schema: [`schemas/dlti-lqr.schema.json`](../../schemas/dlti-lqr.schema.json); authoritative
definitions: `Englib/Control/LQR.lean`, `Englib/Cert/Control/LQR.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-lqr"` | |
| `A`, `B` | `n × n`, `n × m` rationals | the model |
| `Q`, `R` | `n × n`, `m × m` rationals | weights of the states and of the commands |
| `F` | `m × n` rationals | the gain: `u = F x` |
| `P` | `n × n` rationals | upper bound: the cost of `F` from `x₀` is at most `x₀ᵀ P x₀` |
| `Pl` | `n × n` rationals | lower bound: no input sequence costs less than `x₀ᵀ Pl x₀` |
| `gap` | rational `≥ 0` | `F` costs at most `1 + gap` times the best |
| `L0`, `D0` | `n × n`, `n` | `P = L0 · diag(D0) · L0ᵀ`, `D0 ≥ 0` |
| `LU`, `DU` | `n × n`, `n` | `P − (A+BF)ᵀP(A+BF) − Q − FᵀRF = LU · diag(DU) · LUᵀ`, `DU ≥ 0` |
| `LL`, `DL` | `(n+m) × (n+m)`, `n+m` | `[[Q + AᵀPlA − Pl, AᵀPlB], [BᵀPlA, R + BᵀPlB]] = LL · diag(DL) · LLᵀ` (states first, then inputs), `DL ≥ 0` |
| `LG`, `DG` | `n × n`, `n` | `(1 + gap) Pl − P = LG · diag(DG) · LGᵀ`, `DG ≥ 0` |

**What it proves.** The cost of `F` over any horizon is at most `x₀ᵀ P x₀`
(`Cert.VerifiedLQR.cost_le`); for every input sequence `u` and horizon `N`,
`x₀ᵀ Pl x₀ ≤ J_N(u) + x[N]ᵀ Pl x[N]` (`LQRCert.Valid.le_cost`); so the cost of `F` is at most
`(1 + gap)(J_N(u) + x[N]ᵀ Pl x[N])` (`LQRCert.Valid.cost_le_gap`), and at most
`(1 + gap) J_N(u)` for every `u` that brings the state to rest at step `N`
(`Cert.VerifiedLQR.cost_le_gap_of_rest`). `englib-check` reports `gap`.

**Producing one.** `lqr_certificate(A, B, Q, R, F=None)` (Python, standard library only)
solves the Riccati equation in floating point (`dare`, `lqr_gain`), rounds the gain to 9
significant digits (or takes the given `F`), solves the closed-loop equation exactly with
`Q + FᵀRF + εI` for `P`, shrinks the Riccati solution a little for `Pl` until its matrix
inequality holds exactly, and finds the gap. `lqr_cost_bounds(cert, x0)` gives
`(x₀ᵀ Pl x₀, x₀ᵀ P x₀)`. Example: [`lqr_servo.py`](../../examples/python/lqr_servo.py).

**Limits.** About the model `A`, `B` only: an uncertain plant needs a robust certificate. The
cost is deterministic (no noise). `Q` and `R` need not be positive semidefinite for the
theorems, but the producer needs `R + BᵀPB` positive definite and usually `Q` too.

**Error messages.**

| Message | Cause |
|---|---|
| `A: expected n rows ...` (and every matrix) | shapes |
| `the gap g is negative` | `gap < 0` |
| `P ≽ 0 is not proved: ...` | `D0` negative, or `P ≠ L0·diag(D0)·L0ᵀ` |
| `the cost of the gain F is not proved to be at most xᵀPx: ...` | `DU` negative, or the upper matrix differs from its factorisation (wrong `P`, or `F` changed) |
| `the lower bound Pl on every controller's cost is not proved: ...` | `DL` negative, or the lower matrix differs from its factorisation (`Pl` too large) |
| `the gap g is not proved: the cost of F may be more than 1 + gap times the best ...` | `(1 + gap) Pl − P` not certified: the claimed gap is too small |

**Inputs refused**: a system with no state.
