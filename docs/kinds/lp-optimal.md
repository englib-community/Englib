# Optimal plan certificates

| `kind` | Claim |
|---|---|
| `"lp-optimal"` | a plan is the cheapest within a gap, among all plans that meet the constraints |

An `lp-optimal` certificate gives the constraints `A x ≥ b`, `x ≥ 0`, the costs `c`, the plan `x`, the prices `y` (dual solution) and the `gap`. Schema:
[`schemas/lp-optimal.schema.json`](../../schemas/lp-optimal.schema.json).

**What it proves**: `x` meets the constraints, `y` are valid prices, and no plan is cheaper than `x` by more than `gap`.
