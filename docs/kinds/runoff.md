# Runoff certificates

| `kind` | Claim |
|---|---|
| `"runoff"` | the area-weighted runoff coefficient of a site is at most a limit |

A `runoff` certificate gives one `coefficient` and one `area` per surface, and the `limit`. Schema:
[`schemas/runoff.schema.json`](../../schemas/runoff.schema.json).

**What it proves**: the composite coefficient `∑ Cⱼ Aⱼ / ∑ Aⱼ` is at most the limit.

**Inputs refused**: a negative `coefficient`.
