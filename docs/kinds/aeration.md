# Aeration certificates

| `kind` | Claim |
|---|---|
| `"aeration"` | a tank supplies enough oxygen to its microbes |

An `aeration` certificate gives `kla` (1/h), `saturation` (mg/L), `uptake` (mg/(L h)) and `minimum` (mg/L). Schema:
[`schemas/aeration.schema.json`](../../schemas/aeration.schema.json).

**What it proves**: the steady oxygen level is at least the minimum, also for any lower demand. When it fails, the checker gives the `kLa` needed.

**Inputs refused**: a negative `uptake`.
