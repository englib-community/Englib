# Scaffold certificates

| `kind` | Claim |
|---|---|
| `"scaffold"` | oxygen reaches every cell of a scaffold fed from one face |

A `scaffold` certificate gives the oxygen level at the open face, the `consumption` rate, the `diffusivity` and the `thickness`, in consistent units. Schema:
[`schemas/scaffold.schema.json`](../../schemas/scaffold.schema.json).

**What it proves**: `L² ≤ 2 D C₀ / Q`, so the oxygen level is not negative at any depth (steady state, far face sealed).
