# Capacity certificates

| `kind` | Claim |
|---|---|
| `"capacity"` | every item carries its demand |

A `capacity` certificate gives one `capacity` and one `demand` per item, in the same unit for each item. Schema:
[`schemas/capacity.schema.json`](../../schemas/capacity.schema.json).

**What it proves**: every utilization is at most 1 and every margin is not negative.
