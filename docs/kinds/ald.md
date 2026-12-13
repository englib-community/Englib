# ALD certificates

| `kind` | Claim |
|---|---|
| `"ald"` | enough deposition cycles to reach a film thickness |

An `ald` certificate gives `target` (nm), `growth` (nm per cycle) and `cycles`. Schema:
[`schemas/ald.schema.json`](../../schemas/ald.schema.json).

**What it proves**: the film is at least the target, and the recipe uses at least the fewest cycles that work.
