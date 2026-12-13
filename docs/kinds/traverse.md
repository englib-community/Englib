# Traverse certificates

| `kind` | Claim |
|---|---|
| `"traverse"` | the corrected legs of a traverse follow the Bowditch rule, so the traverse closes |

A `traverse` certificate gives the measured `legs` (eastings or northings, m), their `lengths` (m) and the `corrected` values. Schema:
[`schemas/traverse.schema.json`](../../schemas/traverse.schema.json).

**What it proves**: each corrected value is the Bowditch value, so the corrected legs sum to exactly zero. It does not find a blunder in the measurements.
