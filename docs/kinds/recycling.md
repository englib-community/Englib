# Recycling certificates

| `kind` | Claim |
|---|---|
| `"recycling"` | several waste streams together reach a recycling target |

A `recycling` certificate gives one `recycled` and one `generated` mass per stream, and the `target` rate. Schema:
[`schemas/recycling.schema.json`](../../schemas/recycling.schema.json).

**What it proves**: the total recycled is at least the target times the total generated.

**Inputs refused**: a negative mass in `recycled` or `generated`; more recycled in total than
generated.
