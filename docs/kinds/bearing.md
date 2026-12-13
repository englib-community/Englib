# Bearing certificates

| `kind` | Claim |
|---|---|
| `"bearing"` | a rolling bearing survives its mix of loads |

A `bearing` certificate gives `rating` (`C`), `exponent` (a whole number, 3 for balls), one `turns` (millions) and one `load` per part of the duty, and `maxDamage` (usually 1). Schema:
[`schemas/bearing.schema.json`](../../schemas/bearing.schema.json).

**What it proves**: the share of the rated life used by the whole duty is at most `maxDamage`, also for any smaller loads. The rated life is statistical: some bearings fail earlier.
