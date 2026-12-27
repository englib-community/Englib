# Deadweight certificates

| `kind` | Claim |
|---|---|
| `"deadweight"` | a cargo fits within the deadweight of a ship |

A `deadweight` certificate gives the `displacement` at the load line, the `lightship`, the `consumables` and the `cargo` (all in t). Schema:
[`schemas/deadweight.schema.json`](../../schemas/deadweight.schema.json).

**What it proves**: lightship, consumables and cargo weigh at most the displacement. Strength and stability are separate checks.

**Inputs refused**: a negative `lightship`, `consumables` or `cargo`.
