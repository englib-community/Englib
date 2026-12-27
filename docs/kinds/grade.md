# Grade certificates

| `kind` | Claim |
|---|---|
| `"grade"` | a vehicle can climb a grade |

A `grade` certificate gives the `mass` (kg), `gravity` (m/s²), the `rolling` coefficient, the `grade` (rise over run) and the `force` at the wheels (N). Schema:
[`schemas/grade.schema.json`](../../schemas/grade.schema.json).

**What it proves**: `m g (f + s)` is at most the force, so `s ≤ F / (m g) − f` (small grades).

**Inputs refused**: a negative `mass`, `gravity` or `rolling`.
