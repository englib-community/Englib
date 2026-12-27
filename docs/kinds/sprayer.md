# Sprayer certificates

| `kind` | Claim |
|---|---|
| `"sprayer"` | a sprayer applies no more than the largest rate allowed |

A `sprayer` certificate gives the total nozzle `flow` (m³/s), the `speed` (m/s), the swath `width` (m) and the `maxRate` (m³ per m²; 1 L/ha is 10⁻⁷ m³/m²). Schema:
[`schemas/sprayer.schema.json`](../../schemas/sprayer.schema.json).

**What it proves**: the rate `q / (v w)` is at most `maxRate`.

**Inputs refused**: a negative `flow`.
