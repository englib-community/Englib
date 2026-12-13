# Drift certificates

| `kind` | Claim |
|---|---|
| `"drift"` | a controlled machine never goes beyond its limits |

A `drift` certificate gives the matrix `A` of `x[k+1] = A x[k] + w[k]`, the tolerance
`spread` of each entry, the largest `disturbance` and `start`, a claimed `box` and the `limit`. Schema: [`schemas/drift.schema.json`](../../schemas/drift.schema.json);
definitions: `Englib/Control/Drift.lean`, `Englib/Cert/Control/Drift.lean`.

**What it proves**: no state ever goes beyond `limit`, for every matrix within the tolerance (it
may change at every step) and every disturbance within its bound. Nothing is claimed between steps.
