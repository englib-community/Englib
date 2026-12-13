# Break-even certificates

| `kind` | Claim |
|---|---|
| `"break-even"` | a planned quantity makes no loss |

A `break-even` certificate gives the `price` and `variableCost` per unit, the `fixedCost` and the planned `quantity`. Schema:
[`schemas/break-even.schema.json`](../../schemas/break-even.schema.json).

**What it proves**: the quantity is at least `F / (p − v)`, so the profit is not negative.
