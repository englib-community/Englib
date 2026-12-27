# Ramp certificates

| `kind` | Claim |
|---|---|
| `"ramp"` | a ramp is no steeper than allowed |

A `ramp` certificate gives `rise` (m), `run` (m) and `maxSlope` (rise over run, from the rule that applies). Schema:
[`schemas/ramp.schema.json`](../../schemas/ramp.schema.json).

**What it proves**: the ramp is at least as long as the shortest one allowed. When it fails, the checker gives that length.

**Sign**: a ramp that goes down (a negative `rise`) is held to the same slope.
