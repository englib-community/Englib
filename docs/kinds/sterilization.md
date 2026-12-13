# Sterilization certificates

| `kind` | Claim |
|---|---|
| `"sterilization"` | a number of decimal reductions leaves at most a target number of survivors |

A `sterilization` certificate gives the `initial` number alive, the number of decimal `reductions` and the `target`. Schema:
[`schemas/sterilization.schema.json`](../../schemas/sterilization.schema.json).

**What it proves**: `N₀ / 10ⁿ` is at most the target, also with more reductions.
