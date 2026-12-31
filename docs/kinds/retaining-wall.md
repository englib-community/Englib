# Retaining wall certificates

| `kind` | Claim |
|---|---|
| `"retaining-wall"` | a gravity retaining wall neither slides nor tips over |

A `retaining-wall` certificate gives, for one metre of wall, `k` (largest earth pressure coefficient), `soil` (kN/m³), `height` (m), `weight` (kN), `arm` (m, from the toe), `friction` and `factor` (at least 1). Schema:
[`schemas/retaining-wall.schema.json`](../../schemas/retaining-wall.schema.json).

**What it proves**: with the factor, the wall neither slides nor tips over, for any pressure coefficient up to `k`. Bearing, water and earthquakes are not checked.

**Inputs refused**: a negative `pressureCoefficient`.

<!-- validity -->
**Range of validity** (`retaining-wall`). The numbers `k`, `friction` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
