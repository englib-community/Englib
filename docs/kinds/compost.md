# Compost certificates

| `kind` | Claim |
|---|---|
| `"compost"` | the C:N ratio of a compost mix lies in a target range |

A `compost` certificate gives one `mass` (kg), `carbon` and `nitrogen` fraction per ingredient, and the range `low` to `high`. Schema:
[`schemas/compost.schema.json`](../../schemas/compost.schema.json).

**What it proves**: the ratio `∑ mᵢ cᵢ / ∑ mᵢ nᵢ` lies between `low` and `high`.

**Inputs refused**: a negative `mass`, `carbon` or `nitrogen`.
