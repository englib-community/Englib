# Linear system certificates

| `kind` | Claim |
|---|---|
| `"linear-system"` | the floating-point answer of a linear model is close to the exact one, and within limits |

A `linear-system` certificate gives the matrix `K`, the right-hand side `f`, the answer `v` of the solver, and optionally a matrix `R` close to the inverse of `K` and a `limit` for each `|uᵢ|`. Without `R` the checker uses the inverse of the diagonal of `K`. Schema:
[`schemas/linear-system.schema.json`](../../schemas/linear-system.schema.json).

**What it proves**: the exact solution of `K u = f` exists, every entry is within `ρ / (1 − q)` of `v` (computed exactly from the residual), and every `|uᵢ|` is within its limit.

**Size.** `K` and `R` are full matrices, so the work grows with `n³`. Use `sparse-system` for
large models.
