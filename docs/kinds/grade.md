# Grade certificates

| `kind` | Claim |
|---|---|
| `"grade"` | a vehicle can climb a grade |

A `grade` certificate gives the `mass` (kg), `gravity` (m/s²), the `rolling` coefficient, the `grade` (rise over run) and the `force` at the wheels (N). Schema:
[`schemas/grade.schema.json`](../../schemas/grade.schema.json).

**What it proves**: `m g (f + s)` is at most the force, so `s ≤ F / (m g) − f` (small grades).

**Inputs refused**: a negative `mass`, `gravity` or `rolling`.

<!-- validity -->
**Range of validity** (`grade`). The numbers `rolling`, `grade` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
