# Joist certificates

| `kind` | Claim |
|---|---|
| `"joists"` | each floor joist bends less than its limit |

A `joists` certificate gives, for each simply supported joist, `load` (N/m), `span` (m), `modulus` (Pa), `inertia` (m⁴) and `ratio` (the limit is `span / ratio`). Schema:
[`schemas/joists.schema.json`](../../schemas/joists.schema.json).

**What it proves**: each joist bends less than its limit, also under any smaller load. Only the bending is checked, not the strength.
